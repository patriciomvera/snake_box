import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2755658 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1884195) (lf 57349) (lf 57349)) (lf 125905424130181) (lf 46734412161093) (lf 1941613)) (node (node (lf 92918464454789) (lf 16913031292) (lf 92918464454789) (lf 92918464454789)) (lf 12685025453) (lf 15906480269) (lf 1126034062429536434)) (node (lf 12147925139) (lf 12148170899) (lf 9002984002601856041108) (lf 3318163)) (node (lf 14832607387) (lf 12953559227) (lf 141302345474265) (lf 3260753))) (node (node (node (lf 4630814725) (lf 131952670539816) (lf 4630814725) (lf 4630814725)) (lf 100616656707719) (lf 1630279) (lf 139104127590605)) (node (node (lf 112711552835717) (lf 14227955796) (lf 112711552835717) (lf 112711552835717)) (lf 7449600047) (lf 1712209) (lf 8389492828)) (node (lf 10268893331) (lf 9002839869819446395028) (lf 123159866687640) (lf 3178789)) (node (lf 855771900466610318) (lf 1564735) (lf 59380608049220) (lf 3342703))) (node (node (node (lf 4764803079) (lf 12886392896) (lf 4764803079) (lf 4764803079)) (lf 101716705222823) (lf 468414498119122952) (lf 140203773452463)) (node (node (lf 2951695242168969035784) (lf 15772418144) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 35737416605737) (lf 132505178595473) (lf 9335178535360133824700)) (node (lf 1253401) (lf 106115288719529) (lf 68725987057741) (lf 3178801)) (node (lf 10805780625) (lf 12819292335) (lf 131407277777095) (lf 15436218384))) (node (node (node (lf 22541666164743) (lf 14362869824) (lf 22541666164743) (lf 22541666164743)) (lf 876591) (lf 1679437) (lf 9445818464107210014928)) (node (node (lf 12013723795) (lf 16913358972) (lf 12013723795) (lf 12013723795)) (lf 106114751766697) (lf 8043744303020015894674) (lf 141304224686305)) (node (lf 7969822190145161560200) (lf 12819325083) (lf 139103053717709) (lf 3195205)) (node (lf 303139) (lf 106115557171361) (lf 7584161865) (lf 15436283928)))) (node (node (node (node (lf 1106053) (lf 2080803) (lf 1106053) (lf 1106053)) (lf 125906229436549) (lf 55530236715013) (lf 68727060930637)) (node (node (lf 756683911430455428) (lf 15033172040) (lf 756683911430455428) (lf 756683911430455428)) (lf 15906218149) (lf 6376005711) (lf 16443547861)) (node (lf 12147957909) (lf 1482805) (lf 118211661586583) (lf 3260685)) (node (lf 990879889287708812) (lf 16980091067) (lf 141302345441441) (lf 3277149))) (node (node (node (lf 11074084997) (lf 105565196386356) (lf 11074084997) (lf 11074084997)) (lf 127005875364007) (lf 127007486173319) (lf 9298240007368016167084)) (node (node (lf 96216999387271) (lf 17047388244) (lf 96216999387271) (lf 96216999387271)) (lf 16040468655) (lf 53331750412305) (lf 68726725247036)) (node (lf 12282175639) (lf 105015777091735) (lf 14832853203) (lf 3326245)) (node (lf 104464343285902) (lf 106115691405495) (lf 486445941139210276) (lf 83572547584016))) (node (node (node (lf 4765048839) (lf 1753270) (lf 4765048839) (lf 4765048839)) (lf 6789194545579406164104) (lf 745549) (lf 8855513644349823500462)) (node (node (lf 114909770817673) (lf 15436906596) (lf 114909770817673) (lf 114909770817673)) (lf 62126769446953) (lf 132506252353681) (lf 140204578824383)) (node (lf 13745371906056) (lf 106115288703129) (lf 123709890978005) (lf 3326257)) (node (lf 15100813457) (lf 9371810785588751548590) (lf 1071984270166999238) (lf 17046831120))) (node (node (node (lf 40133852209157) (lf 12885778496) (lf 40133852209157) (lf 40133852209157)) (lf 1925293) (lf 6241755205) (lf 9445818464106941382832)) (node (node (lf 1220629) (lf 17047617648) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 6174711828) (lf 1157564759124345056)) (node (lf 12550627475) (lf 9224227824150620029082) (lf 9298167940976811344076) (lf 3211591)) (node (lf 55528357437477) (lf 141300197695649) (lf 132506789404901) (lf 138548666662936)))) (node (node (node (node (lf 1597575) (lf 13087604776) (lf 1597575) (lf 1597575)) (lf 1026919682362613892) (lf 11953940561512800755716) (lf 110016382146554406048989228)) (node (node (lf 1155085) (lf 1925192) (lf 1155085) (lf 1155085)) (lf 8707709976289488437388) (lf 7449862223) (lf 16980599003)) (node (lf 117110136316053) (lf 3557064724) (lf 118761685827734) (lf 3293461)) (node (lf 990895282853150860) (lf 12953559213) (lf 1153045214430625952) (lf 3318163))) (node (node (node (lf 13221601413) (lf 14362771508) (lf 13221601413) (lf 13221601413)) (lf 1384489) (lf 1035945575395639430) (lf 1957999)) (node (node (lf 11745222791) (lf 1753195) (lf 11745222791) (lf 11745222791)) (lf 12819226767) (lf 62128917192777) (lf 139105067180221)) (node (lf 118209782161559) (lf 855785096552530086) (lf 16846119067) (lf 3309863)) (node (lf 53328528744465) (lf 12953575607) (lf 128108474179749) (lf 12214992912))) (node (node (node (lf 10134610055) (lf 1491051) (lf 10134610055) (lf 10134610055)) (lf 8560118009301034123400) (lf 1695949) (lf 62129856946257)) (node (node (lf 7674638256168252850316) (lf 138553766936676) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 91882494582086001678942224) (lf 1080987069898670224) (lf 140754603065534)) (node (lf 119309428007061) (lf 833265998702641304) (lf 14832853205) (lf 3277117)) (node (lf 15100813465) (lf 35738221944865) (lf 1071983720075411622) (lf 12215058456))) (node (node (node (lf 40134926082057) (lf 17047224384) (lf 40134926082057) (lf 40134926082057)) (lf 3288703013) (lf 14832771277) (lf 2007251)) (node (lf 29138736029701) (lf 132503030800529) (lf 121510599237829) (lf 1157563658807279808)) (node (lf 10805797013) (lf 68723570860085) (lf 53332690051153) (lf 3195211)) (node (lf 88253503491431971867082756) (lf 9445602264933595480224) (lf 128108541542568) (lf 1490979)))) (node (node (node (node (lf 2483101701) (lf 123156577386536) (lf 2483101701) (lf 2483101701)) (lf 1324083581831888902) (lf 125907840311429) (lf 132507057823917)) (node (node (lf 11611021453) (lf 14363033684) (lf 11611021453) (lf 11611021453)) (lf 7449485359) (lf 16040714439) (lf 16846119099)) (node (lf 117110136283269) (lf 134702591025317) (lf 123709622509721) (lf 3227927)) (node (lf 10403111055) (lf 139100905971885) (lf 1053968771944571074) (lf 3309933))) (node (node (node (lf 7231862348606289805445) (lf 12080472116) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 468396903785332744) (lf 44535120437257) (lf 132507192058031)) (node (node (lf 1187857) (lf 2080982) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 101553901283135817486237712) (lf 9445872513900345131228)) (node (lf 12282159239) (lf 855784546461073558) (lf 68725987057755) (lf 3244331)) (node (lf 1319065) (lf 17114341567) (lf 8707908163813707907236) (lf 116557896908816))) (node (node (node (lf 13355901063) (lf 2080950) (lf 13355901063) (lf 13355901063)) (lf 483373) (lf 1794255) (lf 508967238012370992)) (node (node (lf 1543675923) (lf 16913318012) (lf 1543675923) (lf 1543675923)) (lf 132503030849705) (lf 14295916691) (lf 141304359002305)) (node (lf 7969714099905612644488) (lf 4228358203) (lf 15101305045) (lf 3211583)) (node (lf 106113677861009) (lf 35738154827808) (lf 62129454227497) (lf 116558433779736))) (node (node (node (lf 84122371432583) (lf 15033983072) (lf 84122371432583) (lf 84122371432583)) (lf 7315234853) (lf 15906480325) (lf 2056371)) (node (lf 10182981059645083369476) (lf 8855301943827497287824) (lf 134704738771093) (lf 3227907)) (node (lf 12684845205) (lf 68723570810925) (lf 53332622934048) (lf 3342667)) (node (lf 95119098552453) (lf 1630403) (lf 909419) (lf 14227767331))))) (node (node (node (node (node (lf 286725) (lf 1925155) (lf 286725) (lf 286725)) (lf 99517413499013) (lf 55530505183301) (lf 68727060930661)) (node (node (lf 92919001325701) (lf 2080963) (lf 92919001325701) (lf 92919001325701)) (lf 15906250925) (lf 8707854109071898083468) (lf 16980549861)) (node (lf 14295408787) (lf 12550856883) (lf 9003002017000365523092) (lf 3326211)) (node (lf 14832279693) (lf 139101174472891) (lf 141302345474257) (lf 3293521))) (node (node (node (lf 2508919334607006007301) (lf 138549740404776) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 127005875314855) (lf 179225630400518) (lf 139104127590573)) (node (node (lf 13758734477) (lf 15772319828) (lf 13758734477) (lf 13758734477)) (lf 11879702695) (lf 53331750412361) (lf 8389492796)) (node (lf 100615582834835) (lf 9002857884217955877012) (lf 123159866671256) (lf 3195173)) (node (lf 87971266216078) (lf 174826644299834) (lf 59380608049188) (lf 3252619))) (node (node (node (lf 1543626759) (lf 1597622) (lf 1543626759) (lf 1543626759)) (lf 97318121824393) (lf 468418346611163144) (lf 131407143362735)) (node (node (lf 97316511015053) (lf 131956428636256) (lf 97316511015053) (lf 97316511015053)) (lf 62125695672361) (lf 132506252353741) (lf 9445872510601273245884)) (node (lf 13745439023113) (lf 106115288719513) (lf 68725718556749) (lf 3211569)) (node (lf 12953329817) (lf 140200551833775) (lf 131407277777063) (lf 9664552976))) (node (node (node (lf 40133852209159) (lf 123158187999296) (lf 40133852209159) (lf 40133852209159)) (lf 10994736881380318609442) (lf 5436448837) (lf 9445818464107210014896)) (node (node (lf 14161207443) (lf 2080875) (lf 14161207443) (lf 14161207443)) (lf 97318390276241) (lf 1744981) (lf 141304224686273)) (node (lf 1269907) (lf 16845889723) (lf 14832804045) (lf 3227973)) (node (lf 319523) (lf 141300197728441) (lf 7584161833) (lf 10201423896)))) (node (node (node (node (lf 1204357) (lf 98967321215016) (lf 1204357) (lf 1204357)) (lf 810742502202318980) (lf 55531042086981) (lf 68727060930605)) (node (node (lf 756688309476966532) (lf 15301640264) (lf 756688309476966532) (lf 756688309476966532)) (lf 12684992653) (lf 7449747535) (lf 16443547829)) (node (lf 14295441557) (lf 33538661720085) (lf 118761685926086) (lf 3178773)) (node (lf 990895282853200020) (lf 106115557138605) (lf 1153045214430691536) (lf 3293533))) (node (node (node (lf 13221568645) (lf 13087703092) (lf 13221568645) (lf 13221568645)) (lf 127005875298439) (lf 127008023044231) (lf 8855504637150434525356)) (node (node (lf 113809185431687) (lf 15034138720) (lf 113809185431687) (lf 113809185431687)) (lf 12819226791) (lf 53331750395977) (lf 141304224768221)) (node (lf 14429659287) (lf 101717107859607) (lf 16846135515) (lf 3211559)) (node (lf 104463940632718) (lf 12953575611) (lf 125909316706469) (lf 9663963152))) (node (node (node (lf 10134560903) (lf 15033876576) (lf 10134560903) (lf 10134560903)) (lf 8560118009301034123428) (lf 745551) (lf 9372026984762365821102)) (node (node (lf 6493974569610265067656) (lf 15301697636) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695639569) (lf 1080987069898670284) (lf 140754603163886)) (node (lf 17593863946248) (lf 101716973658265) (lf 139103322218715) (lf 3178813)) (node (lf 15101075617) (lf 1581121) (lf 1071984270166999206) (lf 10200834072))) (node (node (node (lf 22541666230281) (lf 15772155968) (lf 22541666230281) (lf 22541666230281)) (lf 1532079) (lf 7315497029) (lf 9445818463007429755056)) (node (node (lf 29138736029715) (lf 17047715964) (lf 29138736029715) (lf 29138736029715)) (lf 132503030833297) (lf 5704810516) (lf 1157564759124345024)) (node (lf 14698111123) (lf 1548349) (lf 1576312652513886286) (lf 3227975)) (node (lf 55528894308389) (lf 7121298999747529801888) (lf 128108608659625) (lf 17046896664)))) (node (node (node (node (lf 1597587) (lf 11274879016) (lf 1597587) (lf 1597587)) (lf 1026919682631049348) (lf 11953940565911115702276) (lf 110016824881924623630434348)) (node (node (lf 1207006484530044932) (lf 16107044936) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 1433647) (lf 14027448519) (lf 16980598971)) (node (lf 12147925125) (lf 32988905898004) (lf 118211594469526) (lf 3326229)) (node (lf 10805797007) (lf 139101174472877) (lf 1153045214162190496) (lf 3178861))) (node (node (node (lf 11074183301) (lf 123157382692916) (lf 11074183301) (lf 11074183301)) (lf 26940786663433) (lf 44535120453701) (lf 1648378493627121710)) (node (node (lf 13892706439) (lf 1925334) (lf 13892706439) (lf 13892706439)) (lf 16040583343) (lf 53331750363153) (lf 141304224719037)) (node (lf 12282159251) (lf 855785096552530070) (lf 1126020867820241050) (lf 3326247)) (node (lf 53330676293657) (lf 140200686117047) (lf 130307497435301) (lf 105562780467216))) (node (node (node (lf 11208351879) (lf 1925302) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034107016) (lf 1679555) (lf 62129856716849)) (node (node (lf 7674638256168252850312) (lf 17047519332) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 91882494649641645491191824) (lf 1080987069898653840) (lf 140204511707326)) (node (lf 119309428072601) (lf 864792845495894168) (lf 16980353243) (lf 3309885)) (node (lf 12953329809) (lf 35738289143856) (lf 1908841) (lf 105563317338136))) (node (node (node (lf 79790579942186610048679940) (lf 1597512) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4094042157) (lf 15906513101) (lf 2007219)) (node (lf 46730922074117) (lf 132504104607889) (lf 134705007239381) (lf 3162371)) (node (lf 12684894363) (lf 35738221977645) (lf 53332689952801) (lf 3244363)) (node (lf 88255274378863047984037892) (lf 9445602264933327044768) (lf 131957033582760) (lf 12885426211)))) (node (node (node (node (lf 4630585349) (lf 125355600674856) (lf 4630585349) (lf 4630585349)) (lf 100617059377319) (lf 125908377182341) (lf 139104396091597)) (node (node (lf 13758505101) (lf 123159530176596) (lf 13758505101) (lf 13758505101)) (lf 4228243495) (lf 13893165199) (lf 9372081034554964132026)) (node (lf 7822230218758660702340) (lf 6936804533563976614036) (lf 123709622493337) (lf 3277079)) (node (lf 12819062935) (lf 16980091061) (lf 1876069) (lf 3342701))) (node (node (node (lf 1105927) (lf 131953475846196) (lf 1105927) (lf 1105927)) (lf 468400752277372936) (lf 57729259970569) (lf 140203907735759)) (node (node (lf 44533509398541) (lf 125359358771296) (lf 44533509398541) (lf 44533509398541)) (lf 35737416622121) (lf 101553901350691461298487312) (lf 9445872513900345131196)) (node (lf 14429642887) (lf 106115288719541) (lf 68725718605909) (lf 3260715)) (node (lf 1319057) (lf 12819325111) (lf 9003056068993060733092) (lf 14362476560))) (node (node (node (lf 13356032135) (lf 13087801408) (lf 13356032135) (lf 13356032135)) (lf 876589) (lf 1925327) (lf 508966138500743216)) (node (node (lf 10134659219) (lf 2080998) (lf 10134659219) (lf 10134659219)) (lf 106114751783057) (lf 14698602707) (lf 141304358904033)) (node (lf 7969822190145161576596) (lf 12819341499) (lf 139103322218701) (lf 3277119)) (node (lf 123705863905425) (lf 106115691421873) (lf 7047258185) (lf 14362542104))) (node (node (node (lf 92918464454791) (lf 15302418532) (lf 92918464454791) (lf 92918464454791)) (lf 4094009357) (lf 13758931085) (lf 1859795)) (node (lf 10268876947) (lf 8855301943827363070096) (lf 9003002018649834406084) (lf 3252619)) (node (lf 14832328853) (lf 11658630518499585720364) (lf 53332622835744) (lf 3178833)) (node (lf 125905692598437) (lf 1728707) (lf 1941739) (lf 1753123))))) (node (node (node (node (node (lf 286727) (lf 16107044899) (lf 286727) (lf 286727)) (lf 125906229502117) (lf 55531042054213) (lf 62129722662989)) (node (node (lf 92919001391241) (lf 14227767368) (lf 92919001391241) (lf 92919001391241)) (lf 12684992677) (lf 1695823) (lf 16980549845)) (node (lf 117110136283283) (lf 12282388627) (lf 9003002018649834291348) (lf 3350935)) (node (lf 14832607373) (lf 12685107381) (lf 123709890896033) (lf 3178845))) (node (node (node (lf 9463472261) (lf 17047027752) (lf 9463472261) (lf 9463472261)) (lf 127004935774343) (lf 127008023109831) (lf 130307497500845)) (node (node (lf 918828891648401540) (lf 131955623329876) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819243183) (lf 62127843434569) (lf 8389361724)) (node (lf 118207768879251) (lf 9002857885867424645268) (lf 1794139) (lf 3227941)) (node (lf 104464343318678) (lf 174826644299822) (lf 57181383196708) (lf 3187075))) (node (node (node (lf 2617434119) (lf 1491016) (lf 2617434119) (lf 2617434119)) (lf 101716168335497) (lf 468418346611146760) (lf 140203773255855)) (node (node (lf 114908697059469) (lf 138553498501216) (lf 114908697059469) (lf 114908697059469)) (lf 62126769446957) (lf 123709085556881) (lf 141304358985967)) (node (lf 18143619751945) (lf 101717107875993) (lf 12839492374438441861196) (lf 3260721)) (node (lf 15100813465) (lf 17114325175) (lf 128108608413863) (lf 131951059927056))) (node (node (node (lf 40134925950983) (lf 125357211287616) (lf 40134925950983) (lf 40134925950983)) (lf 1433773) (lf 6241787981) (lf 8892402629997261095088)) (node (node (lf 14161240211) (lf 2081003) (lf 14161240211) (lf 14161240211)) (lf 132503030833321) (lf 51132995510293) (lf 141304224555201)) (node (lf 1532059) (lf 12550824091) (lf 16980353237) (lf 3293509)) (node (lf 1351717) (lf 141300197728433) (lf 62129453998121) (lf 15771828248)))) (node (node (node (node (lf 1597573) (lf 12215189544) (lf 1597573) (lf 1597573)) (lf 1026919682631073957) (lf 55531042021381) (lf 68726792429645)) (node (node (lf 756688309946753158) (lf 1884232) (lf 756688309946753158) (lf 756688309946753158)) (lf 15906349229) (lf 6375989319) (lf 16443416757)) (node (lf 99516071190661) (lf 4026966052) (lf 118761685926038) (lf 3195157)) (node (lf 990895282853200012) (lf 12953559221) (lf 1013430876934635680) (lf 3162463))) (node (node (node (lf 10000375941) (lf 12080185396) (lf 10000375941) (lf 10000375941)) (lf 819750800968704134) (lf 963883583311200390) (lf 9298240007368015970476)) (node (node (lf 11745239183) (lf 15302574180) (lf 11745239183) (lf 11745239183)) (lf 11745419407) (lf 62127843418185) (lf 141304224768189)) (node (lf 100615582834823) (lf 100617327796375) (lf 14832853147) (lf 3227943)) (node (lf 1318945) (lf 140200686117051) (lf 130307766132933) (lf 92368640737296))) (node (node (node (lf 11208302727) (lf 15302312036) (lf 11208302727) (lf 11208302727)) (lf 8560081976655523119240) (lf 876623) (lf 9372022478413690945710)) (node (node (lf 7674566190327676371080) (lf 15772450916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446929) (lf 1008921229322190992) (lf 1153061709118554302)) (node (lf 17593863929864) (lf 106115288604825) (lf 15101305051) (lf 3195197)) (node (lf 10805780625) (lf 35738356260897) (lf 1044962122311188646) (lf 92369177608216))) (node (node (node (lf 40133852274697) (lf 131954281152576) (lf 40133852274697) (lf 40133852274697)) (lf 128655344124076) (lf 7315628109) (lf 2056437)) (node (lf 46730922074131) (lf 106114751733905) (lf 50583239688212) (lf 1157564759124213952)) (node (lf 14698373275) (lf 35738222026805) (lf 192420910940238) (lf 3342663)) (node (lf 55528088969221) (lf 9445602264933595545776) (lf 132506789404841) (lf 11274616867)))) (node (node (node (node (lf 106662426886276) (lf 116559507521576) (lf 106662426886276) (lf 106662426886276)) (lf 1368103) (lf 125908377247941) (lf 139104396091621)) (node (node (lf 9731940485) (lf 16912449608) (lf 9731940485) (lf 9731940485)) (lf 3288719399) (lf 16040730831) (lf 17114816731)) (node (lf 14295408773) (lf 103916265447589) (lf 123709622509781) (lf 3162391)) (node (lf 12819112091) (lf 16980123837) (lf 9445746396616225063072) (lf 3195245))) (node (node (node (lf 13221666949) (lf 125356405981236) (lf 13221666949) (lf 13221666949)) (lf 26940786647049) (lf 40136939708425) (lf 140203907735783)) (node (node (lf 13892968591) (lf 16107880560) (lf 13892968591) (lf 13892968591)) (lf 16040452239) (lf 62127843385361) (lf 141304224653501)) (node (lf 14429642899) (lf 828762948696850582) (lf 1810525) (lf 3162411)) (node (lf 53330676293649) (lf 12953575599) (lf 9003074085041039229124) (lf 13087408144))) (node (node (node (lf 13355835527) (lf 16107618416) (lf 13355835527) (lf 13355835527)) (lf 385069) (lf 1794253) (lf 508967238281003088)) (node (node (lf 7674638256168252833928) (lf 1884267) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783081) (lf 14430150867) (lf 141304359002353)) (node (lf 119309428007049) (lf 864792845361676440) (lf 123709890928845) (lf 3326269)) (node (lf 15100813457) (lf 35738289143840) (lf 7584161893) (lf 13087473688))) (node (node (node (lf 79791760533807327459983364) (lf 14228676692) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315267629) (lf 14027432077) (lf 2056419)) (node (lf 46732801155093) (lf 8855301943827497320616) (lf 134704738771141) (lf 3187075)) (node (lf 14832378011) (lf 68723839311925) (lf 53332555735073) (lf 3260747)) (node (lf 88255274414894044026257412) (lf 9445602263833815416992) (lf 131957033566376) (lf 1597475)))) (node (node (node (node (lf 2483200005) (lf 15436415016) (lf 2483200005) (lf 2483200005)) (lf 96218610196615) (lf 954875284410613892) (lf 139104396091565)) (node (node (lf 11610988677) (lf 125358553464916) (lf 11610988677) (lf 11610988677)) (lf 7449468967) (lf 16040714383) (lf 2072701)) (node (lf 1237015) (lf 9002857885867424759972) (lf 123159866687700) (lf 3293463)) (node (lf 12819062927) (lf 16980091053) (lf 57731139018789) (lf 3162479))) (node (node (node (lf 1543577607) (lf 138550545711156) (lf 1543577607) (lf 1543577607)) (lf 468400752277356552) (lf 468418346611163204) (lf 140203907735727)) (node (node (lf 2951623176328392572936) (lf 15436873824) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 62125695688745) (lf 132506252353743) (lf 9445872513900345000124)) (node (lf 14429905047) (lf 101717107974313) (lf 53332555767885) (lf 3309867)) (node (lf 1581217) (lf 140200551866551) (lf 9003074083391570215076) (lf 123154966773776))) (node (node (node (lf 7305658333200028598407) (lf 12885491776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 385059) (lf 1794243) (lf 141303419363565)) (node (node (lf 10403094675) (lf 16107044971) (lf 10403094675) (lf 10403094675)) (lf 132504104607919) (lf 14430134419) (lf 141304358904001)) (node (lf 7969822186296669536392) (lf 12685107355) (lf 15101305037) (lf 3350935)) (node (lf 123708011454617) (lf 106115691421857) (lf 7047258153) (lf 123155503644696))) (node (node (node (lf 92919001325703) (lf 1884355) (lf 92919001325703) (lf 92919001325703)) (lf 7315365933) (lf 15906611405) (lf 1859763)) (node (lf 99516071190675) (lf 12282405043) (lf 8117540287063797563540) (lf 3260675)) (node (lf 12684845197) (lf 11658900734477227950124) (lf 53332488618016) (lf 3211601)) (node (lf 99517145063557) (lf 1859779) (lf 1958123) (lf 15033172003))))) (node (node (node (node (node (lf 1161947396767268868) (lf 16912449571) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 125905692565637) (lf 46734143692805) (lf 62129722662957)) (node (node (lf 684626317392527492) (lf 1753160) (lf 684626317392527492) (lf 684626317392527492)) (lf 11611185293) (lf 5436465223) (lf 16980549813)) (node (lf 10268876933) (lf 12550824083) (lf 119311441649815) (lf 3211529)) (node (lf 846764701211852940) (lf 139100906021045) (lf 141302345441489) (lf 3244381))) (node (node (node (lf 10000343173) (lf 12215287860) (lf 10000343173) (lf 10000343173)) (lf 100617059360903) (lf 118211393151111) (lf 139104127393965)) (node (node (lf 9731956871) (lf 138552693194836) (lf 9731956871) (lf 9731956871)) (lf 11879702671) (lf 62128917192783) (lf 68726725247036)) (node (lf 10268893319) (lf 105015777091751) (lf 6376104027) (lf 3309861)) (node (lf 104464343318670) (lf 174826577149998) (lf 59380406452260) (lf 3219847))) (node (node (node (lf 4764917767) (lf 14228570196) (lf 4764917767) (lf 4764917767)) (lf 101716168319113) (lf 647245) (lf 9372026984762366017710)) (node (node (lf 114908697059465) (lf 17047486560) (lf 114908697059465) (lf 114908697059465)) (lf 35737416572945) (lf 132505178579089) (lf 141304358887615)) (node (lf 17593863946260) (lf 106115288703145) (lf 12839492372788973043788) (lf 3309873)) (node (lf 12953329809) (lf 17114325167) (lf 131407143297191) (lf 138548129792016))) (node (node (node (lf 22541666164741) (lf 15436611648) (lf 22541666164741) (lf 22541666164741)) (lf 1532077) (lf 7315529805) (lf 9445818464107209818288)) (node (node (lf 7748434236364146507923) (lf 138554572243056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766673) (lf 6174711876) (lf 141303419248833)) (node (lf 1794203) (lf 16845856923) (lf 16980353229) (lf 3342661)) (node (lf 29140078370853) (lf 141300197695665) (lf 7047028777) (lf 131951596797976)))) (node (node (node (node (lf 1204359) (lf 105564391079976) (lf 1204359) (lf 1204359)) (lf 1026915284316102788) (lf 11953868503918762827780) (lf 68726792429613)) (node (node (lf 756688309946753156) (lf 876616) (lf 756688309946753156) (lf 756688309946753156)) (lf 15906218125) (lf 7449731143) (lf 17114833147)) (node (lf 117108257235077) (lf 4026966036) (lf 972895731106496662) (lf 3277077)) (node (lf 990895282450497676) (lf 139101174472885) (lf 1153045214430691488) (lf 3211615))) (node (node (node (lf 11074117765) (lf 116560312827956) (lf 11074117765) (lf 11074117765)) (lf 1035923583082487942) (lf 1035941177349128326) (lf 9298226494919463764140)) (node (node (lf 13892722831) (lf 1884374) (lf 13892722831) (lf 13892722831)) (lf 16040452263) (lf 62128917192781) (lf 139105067180253)) (node (lf 118207768879239) (lf 105015642742935) (lf 14698569883) (lf 3260711)) (node (lf 35736342700049) (lf 106115691372719) (lf 130307766132901) (lf 98965710602256))) (node (node (node (lf 13355786375) (lf 1884342) (lf 13355786375) (lf 13355786375)) (lf 8560118005452542083208) (lf 1486246157188972620) (lf 1974385)) (node (node (lf 7674638247921714299016) (lf 131956697071716) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 91880723694654925561987088) (lf 1080978823360118928) (lf 140754603163838)) (node (lf 119309428007063) (lf 864792845495992488) (lf 139103053766869) (lf 3244349)) (node (lf 12953329817) (lf 35738356162593) (lf 1071984270166769830) (lf 98966247473176))) (node (node (node (lf 40134926016521) (lf 138551351017536) (lf 40134926016521) (lf 40134926016521)) (lf 1417261) (lf 14027432133) (lf 2007267)) (node (lf 46732801122323) (lf 132504104607913) (lf 117112149942421) (lf 1157564758318907584)) (node (lf 12550627475) (lf 68723839311931) (lf 1843297) (lf 3162443)) (node (lf 55528894275589) (lf 9445602264933595545760) (lf 132506789388457) (lf 12080021539)))) (node (node (node (node (lf 1409359877) (lf 14362673192) (lf 1409359877) (lf 1409359877)) (lf 25841275035655) (lf 117111747289221) (lf 132507057823949)) (node (node (lf 95117487743109) (lf 2080840) (lf 95117487743109) (lf 95117487743109)) (lf 4228259887) (lf 14027448463) (lf 17114816699)) (node (lf 14295670933) (lf 101716973625493) (lf 119311441764505) (lf 3211543)) (node (lf 12819112087) (lf 12685058221) (lf 15504023779) (lf 3244397))) (node (node (node (lf 13221798021) (lf 15436513332) (lf 13221798021) (lf 13221798021)) (lf 468400752277372964) (lf 44535120453641) (lf 132507192058063)) (node (node (lf 927837190414786694) (lf 16913186940) (lf 927837190414786694) (lf 927837190414786694)) (lf 8781505959783715618958) (lf 62128917192721) (lf 139104127525053)) (node (lf 118209782145171) (lf 855785096552431766) (lf 53332555817045) (lf 3195179)) (node (lf 1297089473536073744) (lf 140200686117039) (lf 9003074085041039229092) (lf 9664266256))) (node (node (node (lf 11208417415) (lf 16912924796) (lf 11208417415) (lf 11208417415)) (lf 368675) (lf 1695939) (lf 508967238281003056)) (node (node (lf 1204243) (lf 16108011632) (lf 1204243) (lf 1204243)) (lf 97318524493969) (lf 14698586323) (lf 141304359002337)) (node (lf 6789122479188201341064) (lf 1531963) (lf 139103322218709) (lf 3162431)) (node (lf 15101075617) (lf 35738289045536) (lf 62129454227529) (lf 10201137176))) (node (node (node (lf 79791760605864921497911300) (lf 1753283) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094009381) (lf 14832738501) (lf 2056403)) (node (lf 46732801122309) (lf 8855234388183685070992) (lf 119311307415701) (lf 3195139)) (node (lf 10403094669) (lf 68723839311917) (lf 53332622934096) (lf 3293515)) (node (lf 99517413531813) (lf 1614019) (lf 893035) (lf 589859)))) (node (node (node (node (lf 4630683653) (lf 11275165736) (lf 4630683653) (lf 4630683653)) (lf 127005338443943) (lf 1026932878448541828) (lf 132507057627309)) (node (node (lf 13758472325) (lf 15436775508) (lf 13758472325) (lf 13758472325)) (lf 4228243471) (lf 1071971074416623758) (lf 68726792364093)) (node (lf 152833659912198) (lf 9002857885867424759956) (lf 119311374647448) (lf 3293473)) (node (lf 12819030159) (lf 9298023808194401697964) (lf 59930162274341) (lf 3285391))) (node (node (node (lf 2617319431) (lf 17047126068) (lf 2617319431) (lf 2617319431)) (lf 128104447402149) (lf 360328107062231048) (lf 140203773452495)) (node (node (lf 2951695242168969052168) (lf 15033262176) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 62126769446959) (lf 123709085573265) (lf 9445872513899808129212)) (node (lf 118209782145159) (lf 101717107974297) (lf 68725987057749) (lf 3326251)) (node (lf 1843361) (lf 17114325179) (lf 9003074085041038983332) (lf 125353990062096))) (node (node (node (lf 1122313) (lf 116561118134336) (lf 1122313) (lf 1122313)) (lf 483375) (lf 1053962173398220994) (lf 141303419347177)) (node (node (lf 14161191059) (lf 16912449643) (lf 14161191059) (lf 14161191059)) (lf 132503030849681) (lf 14698569875) (lf 141304358772929)) (node (lf 7969822190145161576584) (lf 16845873339) (lf 16980386013) (lf 3178821)) (node (lf 123708011454609) (lf 106115691389105) (lf 57731139051561) (lf 125354526933016))) (node (node (node (lf 84122371432581) (lf 16107724912) (lf 84122371432581) (lf 84122371432581)) (lf 11879686309) (lf 14832738445) (lf 1728691)) (node (lf 117108257235091) (lf 12550840499) (lf 9003002018649834406036) (lf 3293443)) (node (lf 14832328845) (lf 106115557187765) (lf 123709890961617) (lf 3244369)) (node (lf 125906229469349) (lf 1613893) (lf 2056427) (lf 15301640227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc92476c0f5028d 0xe5c18dc31b0ce6 0xcca477c1130406 0x7f418d48f185fa) (w 0xedc13648f38226 0x1b7c2ca43ad875a 0x23de23d80a491eb 0x1afe361866d0d7d)) (q (w 0xc7a361c0f5061d 0x16fa47cc38d0692 0xfaa2dcc5b90cde 0x172a121c2450486) (w 0x19dc36542458cfa 0x141433884fc8b7f 0x141633b84fe89fb 0x1ae247dc6850d72))) (q (q (w 0xf2247ec6850d1e 0x143247fc307060a 0x4040c349018256 0x49c00a490382c6) (w 0x1e7c39749058242 0x241e0e2815e8e5f 0x24261d583b504d9 0x1af2485c1c302bd)) (q (w 0x1dc2486c68f0db2 0x1a3c35e47718f4e 0xe3c343890c921f 0x244e36f858e9223) (w 0x7140ac49158396 0x24661e3826c922f 0x246e4448519110d 0xcda48ec3b90d9d)))) (q (q (q (w 0xf14199491f878a 0x203c1a288409243 0xd0c1a6880c9247 0x1f4a491c923069b) (w 0x248c3e887cd0682 0x249e34786ba924b 0x243a494c22500b9 0xb84136492b8dae)) (q (w 0x24be0dc81a2925b 0x1b02498c3a107ad 0x1afa499c5350c02 0x1c0438e49358c2a) (w 0x19cc33c86ba8e03 0x24de342882e8e3b 0x24e641f81111151 0x1dda49bc687126d))) (q (q (w 0x98c227873d0f22 0x24f611083349277 0xc6a49fc301063d 0xee41f9494183ee) (w 0x1c1439f49438386 0x135427f473f84c6 0x251e1d983ee928b 0x25261cd86870d79)) (q (w 0x1c624a5c69304d9 0x1a1427f47198f46 0xd14413494d8aca 0xcfc406494f9016) (w 0x9b21a5c94f0696 0x186c35f494f84fe 0x39a4a9c56712a3 0x255e182895582c6))))) (q (q (q (q (w 0xc7a4acc2230b9d 0x45c342895b8736 0x45c17e895a92bb 0xef4136495f8d0a) (w 0x258e30187de92c3 0x21824b2c3b10665 0x218a4b3c8ab03ba 0x1afa4b4c1d1039e)) (q (w 0x19fc19a496b8c02 0x25be348853292db 0x98a4b8c55b0b15 0x155c495473d8e7a) (w 0x157c4a449738d0a 0x25d633986b89293 0x137e26f816b0a65 0x241609588771209))) (q (q (w 0x256e17e868712b5 0x1a024bbc6030d51 0xb341ec46ab8d56 0x25ee083816092f3) (w 0x8da4bec6990d01 0xffc21e497f83ca 0x260e34786ca9303 0x18b24c2c06f0f51)) (q (w 0x261e2da85bb0512 0x140a4c4c39904d9 0xe1c4c4498b8a6a 0x263630086a29313) (w 0x14ca4c7c6790da5 0x16da4c8c1670aa6 0x26c06649938c42 0xe241ce826c932b)))) (q (q (q (w 0x68c1b083c88713 0x1c1438143c98352 0x1c1618080e68e07 0xc7c1dd828504d9) (w 0x265e17e88f10642 0x1a644ccc3030d01 0xffc2da499b89b6 0x24fe080893e933b)) (q (w 0x17644cfc1eb046d 0x268e181826c9343 0xc424d2c6910d01 0x177c2d249a783ca) (w 0xea41f749a983d6 0x2194202885c9357 0x21343018854935b 0x26c6258857c935f))) (q (q (w 0x198c249861f08bd 0x19824d9c3f90cd2 0x18bc4dac6690506 0x1a5c13649b78cc2) (w 0x26ee2f2823a9373 0xfd41f983911211 0x4740a549bd837a 0x270620284e6937f)) (q (w 0x1a4e1c6010d41 0xfb237cc6fb0df2 0xfc237dc2ab0546 0x11024e2c2ab0546) (w 0x5940d249c78bbe 0x272e035814a9393 0x271a4bec4db12f9 0x101441a49c780e2)))))) (q (q (q (q (q (w 0xdd435249cd905a 0x27463008664939f 0x274e42684051089 0x275611489a30665) (w 0x1a024ebc2fd0639 0x9b44ea830306c6 0x87c13649d98452 0x12c42f2844293b7)) (q (w 0x6324efc07113bb 0x8144eb49e182ca 0x2796258882093c7 0x16ea4f3c4b30af9) (w 0x202a4f4c1e507fe 0x1a024f5c80f139e 0x10f24f6c697060e 0x1ce413149ef8962))) (q (q (w 0x27c60d6814c8e73 0x9b23b9c773089d 0xe1413649f386fe 0x27de43589f5872e) (w 0x27e620285d70879 0x14ca4fdc6790645 0x27fe34a89fd82ce 0x2682500c6250b6d)) (q (w 0x6ec06a49a18592 0x2816142831e9407 0xa42503c0f50621 0x12dc3db4a098132) (w 0x2540c84a0b8962 0x1c403687ac941b 0x284631185b6941f 0x1a509c3ff09d5)))) (q (q (q (w 0x692379c6f50de6 0xec41f546f582c6 0x26e62ff89b8942b 0x219250bc1e1140d) (w 0x28660f281eb0b76 0x1eea50dc68f0d99 0x6ec0c84a1d838e 0x288620d85ba943f)) (q (w 0x642511c6030d41 0xf143694a25837a 0x28a6078814c944f 0x28ae0f585df0471) (w 0x62a516c11d0a19 0x2640684a2f82c6 0x28ce17580d09463 0x140a51ac41b09f9))) (q (q (w 0x1c45154a3781d2 0x28ee08189549473 0x203a51ec3bf0da5 0x132a51fc8410446) (w 0x290606580d30136 0x159427f4a43839a 0x37606e81a2948b 0x1432523c0e909d1)) (q (w 0xd943404a4989aa 0x1dc43c7436586ce 0x1dc62b68367889e 0x1b4a1aec35d073d) (w 0x9ac34b822d077a 0x1e3e34b8a3c873f 0xf6251ec2ad016d 0xe2c4f94a4b858e))))) (q (q (q (q (w 0x29361ff84fc93e7 0x1402527c4930b19 0x11cc3314a5189aa 0x1c44dd4a538cd2) (w 0x2956038823a9377 0x1aec33c827f0639 0x12d42214a578506 0x296e05a81a694b3)) (q (w 0x64252ec0ad01a5 0x19041364a5f8132 0xaa414082f694c3 0x142a531c3f307de) (w 0xecc3674a6589b6 0x1c403587b694cf 0xe041c8826c94d3 0x29b64d684ea94d7))) (q (q (w 0x1df43b0c7a70ec1 0xbfc107831c94df 0x16c19a426784ce 0x79418d4a7180b2) (w 0x29d624c864a94e7 0x172a53bc2870321 0xb741f94a798b2e 0xfd41d78a6a94f7)) (q (w 0x29ac4d54a7d87e6 0x29f417482dd04da 0xfd417489089357 0x12f42c94a7d87de) (w 0x130c2ae859494ff 0x2a0e2a6858e9503 0x1742542c6030d45 0x18c43654a878842)))) (q (q (q (w 0x2a2e30185a89513 0x2a3610a811d0669 0x2a3e0af802702b5 0x1112548c1090635) (w 0x2a560378a93896a 0x242254bc2a307e5 0x2a661f783f505ce 0xea41d782e904d9)) (q (w 0x9b254dc3ef07ea 0x5941b44a9d8752 0x2a861d98330953f 0xc6a551c5151491) (w 0x29ca552c0270052 0x1b7c5334aa781d2 0x2aae2f3888c9553 0xcbc556c0570459))) (q (q (w 0x185435d4aaf8556 0x253e152894e9563 0x253a559c04f0b99 0xfd418f832505fe) (w 0x2ad60888500864b 0x16ea55bc5d10be5 0x19f418e4ab98056 0xffc2224abb8cde)) (q (w 0x1a3426a8ab4957b 0xfcc15486cc956b 0x1c0c0034abf875a 0x165c2f485cc8e07) (w 0x2b0e03784449583 0xcc2562c4b50cb5 0xcd2563c3af152e 0x2b40d44ac98456))))))) (q (q (q (q (q (q (w 0x25861e189609597 0x2b3634582090641 0x1b34567c2af0661 0xcd2568c68f0786) (w 0x2b4e17e88f10556 0x29ca502ca050641 0x18c43694a7386d6 0xb2416387c495ab)) (q (w 0x2b661af868095af 0xf0419b82ad0351 0x2b76151833695b7 0x35256fc96111e1) (w 0xbc0c84ae18992 0x2b9613f82f495c7 0x23c24cbcad3132d 0x2bc24f4ae78766))) (q (q (w 0xbf4568898895d3 0x2bae4dc86cc95a3 0x2bb63dc82cb1149 0x2bbe02680530195) (w 0x26e2578c55709fd 0xe0c1364af38552 0xffc01c4af58726 0x2bd41548a1a95ef)) (q (w 0x2bee33c86cc95f3 0xfca57ec5970b91 0x16da56ec3af15ba 0xb2c4364aff8506) (w 0x26e2581c7b31603 0x2c1636886cf0c7a 0x2c1e2f385e31125 0x2c2617e81291241)))) (q (q (q (w 0x18d43c789191609 0xe2c17483f49233 0x2c3633a85bc9617 0x26e413683bf0d9d) (w 0x19e42fd86ba961f 0xe3c1f7831f064a 0x225420288d0864b 0xbc143820e9623)) (q (w 0x23de01888f69627 0x1a6a51ec0531479 0x17f4326469b8bfe 0x19262fe86488c9b) (w 0x10ba323c5fd0c8d 0xff42cc442f87f2 0x10b61fc842c8b33 0x1072270c3fb09c1))) (q (q (w 0xfdc20f441d87ee 0x10c61fc8430883f 0x18aa325c5fd0c95 0x17ec316462b8bf6) (w 0x18a62fd86288c5b 0x2b9a2fdc5fb0c5d 0xcfc584462f8676 0x2ad628b8ab495cf)) (q (w 0x23e253ac5fd14e9 0x17dc30948f98212 0x18462fb86108c27 0x7c210cc1e30431) (w 0x17e431941f183c2 0x7ce0f081f28c67 0x264a0fac1e103e9 0x1a0c50849938d06))))) (q (q (q (q (w 0x28863448a209423 0x26ca52bc39914ad 0x71c54c426984d2 0xf961f28af89367) (w 0x1a37fc6ff000d 0x1bf400346f78dee 0x1bf639a8262800f 0x98a39ac73704c5)) (q (w 0x1dbc22742638e76 0x1cee3ba844e8e6f 0x113a3b7c777089d 0x1e943ab444f8ef2) (w 0x1c563d287148eaf 0x1e723bac7a50f19 0x1e9437e47778f4a 0x1cde3d287368dfb))) (q (q (w 0x1c8a386c7a70e19 0x1e9c3a647238f4e 0x1de63d387948e9b 0x1cd237bc7a70ded) (w 0x1e8c39247358f4e 0x1cb63d1872c8e4b 0x1daa3b1c7a30ec5 0x1e7c384476b8f46)) (q (w 0x1d163cf87448e13 0x1a3c0c79f0f01 0x1e7c13140078f3e 0x1cee3cf873a84c7) (w 0x1c7a388c7910e21 0x1e443b2471f8f22 0x1e0e3c887828ecb 0x1bfa3c5c7910f15)))) (q (q (q (w 0x1e443b746ff8f22 0x1ca63ae87288edf 0x1c4a399c75d0e65 0x1d743aa47138eba) (w 0x1d263ae87488eab 0x5222bc4570029 0xfdc00a43fb87f6 0x1d763fa801487ef)) (q (w 0x521fcc3f90029 0x114c00a43fd87fa 0x117622e801488a7 0x523c6c8110029) (w 0x21cc00a479190f6 0x1e7643a80148f2b 0x523cfc85b0029 0x220c00a47a39102))) (q (q (w 0x1e9e43f80148f4b 0x523fac8770029 0x21f400a48119086 0x1f563ea80149087) (w 0x5242dc8790029 0x1ed400a482b9056 0x4e009845e802b 0x117a006c00d08bd)) (q (w 0x1a1c52b40118022 0x1ed64ea833688bf 0xf92439c5e51529 0x7ac18843db87b6) (w 0x21d60f585a887cb 0x222a43bc1eb0619 0x83a43cc5e70bba 0x21ee1908a050052)))))) (q (q (q (q (q (w 0x198243ec2230b99 0x1af243fc6170986 0x220e3158881851a 0x13fc27e84790cee) (w 0x23ee2ab88fb0d0a 0x2b124eac9610665 0x24ea52bc2cd0c06 0x16942fb827508d6)) (q (w 0x18d43314a958b46 0x101444b4a998bda 0xb341eb4af991a6 0xbf40fe83209613) (w 0x176c4694b158d0e 0x17844454b17912e 0x176c4224b198baa 0x17544524b1b909a))) (q (q (w 0x8841fd4b1d913a 0x220c35c4b1f92da 0x2c8625e858a9107 0x220a591c4d907ed) (w 0x23f434784fb08f2 0x20d2592c5570d0a 0x2252593c82d0bb6 0x2b12594c8d10bb6)) (q (w 0x87c4dc4ac58bc2 0x2a6436685cb0c32 0x2cae2f785970c6a 0x2cb631a82230b95) (w 0x8f2597c5ef0b2e 0xa045794b3180d6 0xfcc1f786cf0da2 0xb2c5984af38772)))) (q (q (q (w 0xf6c1db83f29663 0xb9c54e43db95ea 0x2a761fa83ef05b6 0xb6c599c3af07e5) (w 0x140a59aca9d15ea 0xf6c1f74b3787fe 0x4fc577833487b7 0x2cee0d989b09673)) (q (w 0x2cf615282b10195 0xbfc59fc0330639 0x117c152826d04ce 0x99e19283f507de) (w 0xc6c192cb130321 0x2d06258844488bf 0x12bc2be4b4380e2 0x1af4141894a968b))) (q (q (w 0x1a3c367494b8d7e 0x18043188656968f 0x2d2645489271436 0xf5c1ec83a106d6) (w 0x2c7434381b30592 0x1a1c1334b4b8c9e 0x71c3dc4267871e 0x2d360d6857d096e)) (q (w 0xc7c0198289041d 0x1afc35e8679063a 0x99c5a68535169f 0x8c45a5885f071e) (w 0x8da5a5c8a30d0e 0xcc45a6c1e5042a 0xdf25a8c2fd13ae 0x211a5a9c6fd0e96))))) (q (q (q (q (w 0xf641d0836b16a2 0x1a1c0d982c907ae 0xb9c16d826c96ab 0x8f402f80d496af) (w 0x2d6611881e51626 0x2d5442f86d91151 0x2d2e3278b1d1696 0x2d5625384af089d)) (q (w 0xc8c31586790d81 0x64458980990136 0xcec4234b5b8d0e 0x2d7e5a5885f16bb) (w 0x2d86003871b023d 0xb4029879d01ae 0x47406a80d30672 0x51c02f806700c2))) (q (q (w 0x2d6419180e9029a 0x1fe425084b70f72 0xbf41d082c90366 0x15f4499865a96c7) (w 0x1cd43ac83a69267 0x6925b3c35916cb 0xc8c09e86c102f6 0xa4c17a8ae50506)) (q (w 0xbf41d083cb0d0e 0x7a42d14b698d1e 0x2da45b386078c0e 0xf64347893316c6) (w 0xb241eb83530dde 0x5045af83cb0366 0x227434382310ade 0x193c58e88a10ff2)))) (q (q (q (w 0x1ee25afc8991696 0x24cc25b8b638376 0x1bbc42f868f0592 0x15bc5af81ad07d2) (w 0x2d2c3278b1d0d0e 0x2d9e17f8a9e96bf 0xfc45ab8b698d26 0x2d2e5ae8b4a96d7)) (q (w 0x2d225aec1e916a5 0x6cc16483d70742 0x1a1c5af8b4b10be 0xf625a4c64f163a) (w 0xe6c5a44b4b8592 0x5142ba84e89693 0x17dc2fc865696bf 0x78c0f0823696db))) (q (q (w 0x1a4426d899096df 0x137409a80e69323 0x4040b1830116e3 0x1ec44298b5696e7) (w 0x2545b9879096eb 0x1e003871a96ef 0x3cc076804516c1 0x2dbc0a6814b0476)) (q (w 0x2de60e987b08e37 0xc0413680a90f49 0x425bdc8e505fe 0x1b043d286910156) (w 0x2dec19181830202 0x25404d80990c56 0x1a1c5ac80d501a6 0xcec5a8418391ca)))))))) (q (q (q (q (q (q (q (w 0x4f44b24b518762 0x2d6617e833b12cb 0x1b643438b5110b1 0x28560d68a1496f7) (w 0x2dd25bec53709cd 0xfbc1f8833b16d2 0x51a5b4c1ad0362 0x1f22546c237151a)) (q (w 0x1f240e988e516d6 0x14d44b54b7f968e 0x2e0e2be865b1703 0xe8e1d1825f0749) (w 0xe961d883b910b1 0x12dc5bf4b6996d2 0x2da61d28b691706 0x2da25bfc33b13ad))) (q (q (w 0x19625b4c5e316f6 0x854318823b16be 0x4f41e283390da6 0x6cc430884105fa) (w 0xa6c10c4b5f8d1e 0x167c37f82370e62 0x14d427484e701da 0x2b5432b86010d82)) (q (w 0x1c6c03380610e63 0x2dee1d086870d1e 0x9b408982030645 0x29c0568791170b) (w 0x2dcc0d281a902ca 0x213417e813d0376 0x12dc5bd88cd0f7e 0x1a1c3478b5f1266)))) (q (q (q (w 0x7941914b7b8742 0x1e7a5c4c0e9170f 0x59405380ad170a 0xbf41e281a50352) (w 0x210409e81bb16e6 0x2dec1eb886b0f66 0x1a1c3478933096e 0xf143984b7b96be)) (q (w 0x22b4430884907ae 0x1c6c033806116f6 0x2da4343868f16be 0x1cc62f18b4916de) (w 0x291a5afc1b310e1 0x2b944a583230a6a 0xa8c19c4b7b8d0e 0x60c5bd88b9027a))) (q (q (w 0xf5c0dd82fd0742 0x21c447287c910b2 0x128425b871b00be 0x1cc43778b5f1706) (w 0x178c32782310ade 0x6a20c1cb691692 0x14f45a24731814e 0x2d6c14788f696bf)) (q (w 0x45c36081910a06 0x19e45b4c6870aca 0x13540d6864f0462 0x644589832296f7) (w 0x2e163438565022e 0x2dee0d6823116f6 0x2d6e2b2811716b5 0x2da65b486791709))))) (q (q (q (q (w 0x2d1a5adcb5b0f75 0x2d6a5c2c6d90772 0x8c40d681b116f6 0x7b42074b7b8c9e) (w 0x2da25c5c5a10b46 0x8c43278b6989aa 0x2a325c7c183171b 0x275c18f81e501d2)) (q (w 0x1e142a34a8d8676 0x2e4629387858e6e 0x196c32c846d0922 0x138c34e857d0af6) (w 0x71c5a887b09727 0x2a3617e8a8c96a3 0x2e4c25b8b51171d 0x1a1c0c18b7b16da))) (q (q (w 0x6ec3d94b518bc6 0xc8c01b841e9727 0x1afc281867908f2 0x1a1c2b281170d7a) (w 0x15bc3778b9589aa 0x2e5e5a881830c9e 0x1b025ccc27d16a5 0x195c3008b9b8aca)) (q (w 0xf5c1d086d30c62 0x24cc25b868f1726 0x2e3c34385e30d1e 0x60c5bd8b51172e) (w 0x2d6c0dd87ba96a3 0x2e5e0388886971f 0x275c0f28b9d847a 0x2d442f188490d0e)))) (q (q (q (w 0x2e3e25b8b8e973f 0x8c42b786ef1706 0x21245cf833b0c9e 0x178c0c18b7b16a2) (w 0x1a3c5c789329707 0x8c45bd8b511706 0x60c34385e30c9e 0x2d4623e86bc8307)) (q (w 0x3400880130f3d 0x8f42cf865a96f7 0x2e0e03884b1088a 0x3520c1c39b0305) (w 0x10142224b8f812a 0x148c2864b9f80e2 0x3400887a49743 0x1b645a34ba391ca))) (q (q (w 0x2e9e3008654974b 0xfaa5d4c3b907e1 0x2640654bab8676 0xcec1994bad814e) (w 0x2ec65ac8844975f 0x21945d9cb591099 0x212419d8a14976b 0x2eae1d88baa942b)) (q (w 0x2eac42289d31685 0x2e7c42e4b438572 0x12c442e4bb790ca 0xb245a18bb71773) (w 0x2ede29185109687 0x10340114bbb8b8e 0x8e0f6806701e6 0x1ec2206c5e31685)))))) (q (q (q (q (q (w 0xb2c5a1c1c716b2 0xb241658b92977b 0x1952206c40d177a 0x1ffa5dec5f70bf2) (w 0x19525dfc1e10b46 0x6f45c94bc18922 0x2d2420681829727 0xae45d58848881b)) (q (w 0x1eec0e382c910c2 0xb24165840d10c2 0x52a206c39b0306 0x277c42e4b4980e2) (w 0x4f426a85130842 0x262e074898a9757 0x11140a6857d07fe 0x21025e1c0710962))) (q (q (w 0x2d6a5d5c2c91756 0xb2c3278231171a 0x2eaa5adc40d0306 0x1e925c6c2cb1686) (w 0x28744304bab827e 0xb241658b5b171a 0x60e1cd840d0306 0x237a206c53f0af9)) (q (w 0xfca5adc5f70d46 0x14fc3504b8d8762 0x215c4268bc58c06 0xfac1d986e8978f) (w 0xcec5a18bc987ea 0xb2c327856f178e 0x2f225e3c1830572 0x2bb4423833b03a6)))) (q (q (q (w 0xae4327856f178e 0x61a576c38d0306 0xa425e3c0cb0332 0x44c0c8820308fa) (w 0x1e445bb826d001a 0x2bc056816702ca 0x23340d481a5014e 0x2f1442f4b7796e6)) (q (w 0xb24576886f10ca 0x2f145da4aed8306 0x2f365ac88569797 0x113c32c84910af5) (w 0x2f325aacb6d16aa 0x2f2e1e581831796 0x2f2c44e8b831109 0xe25e5c5e315da))) (q (q (w 0x3a41ff80950406 0x13a427387a304da 0x69405380ad02ca 0x4f40dd805f0352) (w 0x12dc3e3871b16e6 0x2f3e42b88e10afa 0x2d543aa860706f9 0x2d7c1848bcf0a6e)) (q (w 0xf641eb83a106b2 0x181e468886f0366 0x1d560d98bc510c9 0x2b943c880e915ed) (w 0xa9c05384e909ce 0x17c5bb81a90186 0x1c6c5b9813d0376 0x1efc3278231109a))))) (q (q (q (q (w 0xf641b5857d096e 0x2f1443283d70742 0x30e303853f0eaa 0x1cfc350853916a9) (w 0xdbc1bb84af0542 0xf641eb865b0cae 0x227442f86030366 0x2db45e580c3114e)) (q (w 0x178c0c18aed16de 0x10844ef88948187 0x1d565e6886e8c0f 0xffc2d04ae58592) (w 0x135434681170a06 0x107a57bc60315db 0x140c5aac47b0062 0x2dde34681170322))) (q (q (w 0x180c350853515ed 0x2ed2572c5e315ca 0x2f0c4454af78592 0x60c5728af69787) (w 0x2e0c44a4ae58186 0x19c2074af791a2 0x2e2a5e5c23d0b52 0x14e439b8bcd8ebe)) (q (w 0x196c25384af0d42 0x129e5b686031706 0x129c5e181b31769 0x1a3426a8ae515ee) (w 0x178c0c180c309c6 0xc8c33f8b768187 0xe340e981911626 0x14fc44c868d022e)))) (q (q (q (w 0x1eec43086a10a6a 0x180c11882cb0592 0x2f1425344af915a 0x30c45688b7095e) (w 0x249a061c1830bc6 0x98416941838db2 0xeb45a3426184b6 0x129e37181830c3a)) (q (w 0xd4a257c0e90299 0x2b9618d832305fa 0x1840a580450471 0x2e0e1e28b4695ef) (w 0x6f45d44bc38daa 0x184a5e7c6dd178b 0x2be25e8c7370f26 0x101444989d31786))) (q (q (w 0x30c2738b1109ce 0x2f56033823897a7 0xfc25e8c5f717a1 0x22925ebc61d1212) (w 0x2e544234b6996d2 0xe3c5b48b590dc6 0x2dda5b4c1ad0462 0x217c26a85650736)) (q (w 0x2da60d981ad16d2 0x1d025d4c6dd1751 0x1d525ecc2d30dfa 0x2f4c06181b316d2) (w 0x1dee39b877a8eab 0xc7a5b4c2750c25 0x3e25edc2fd0676 0x260a5eec6f30e16))))))) (q (q (q (q (q (q (w 0x2f8631a8bdf8daa 0x2f8e42a884f10b2 0x5325f2c6351305 0x129c42a4be7803e) (w 0x2d64253c85910a6 0x26225f4c38f0d0e 0x12cc42e4beb8452 0x18d42cc4bed858e)) (q (w 0x1b544c182fd0d02 0x21142ccc4d50d1e 0x224c4428891112e 0x167c4e34bef8d0e) (w 0x1c5408f8af7008e 0x36413a86130f26 0x2fc6038814b029a 0x21425f9c6d5168d))) (q (q (w 0x1dc446e88e31786 0x21042cc887097eb 0x1a1c42f886d10d6 0x47c20480068b33) (w 0x53406c8af70b52 0x2152003c0710296 0x236a5fbc85917e6 0x26225f5c8e517d6)) (q (w 0x1b4a5fcc5fd055e 0x2fe45f58bfb8d1e 0xe845fb82fd0672 0x794572836b07aa) (w 0x2fc45df8599000e 0x5340a580e9023a 0x5045f780710956 0x2fa434380c30462)))) (q (q (q (w 0x1d542be8bd30186 0xfb41c58b048b33 0x2fa636e833b0766 0x71c582838b1751) (w 0x225425987c70772 0x1e8a5f7c2b90dba 0x27d25fbc13f026e 0x2b9446c8bfd8452)) (q (w 0x1c1e281e50672 0x52c5f880e9023a 0x225403884ab029a 0x8c40a0885705fa) (w 0x2fbc34688e1100e 0x166445388e711d6 0x30c5e987550afa 0x1d563a4844e8b33))) (q (q (w 0xcec42c8ba910a9 0x23861d2838d07d6 0x2ea60d981ad10ba 0x2f4e2b982b9173e) (w 0x13545f7c13d0a25 0x110c42f88410842 0x6b45d488e100e2 0x7b411c4bf18366)) (q (w 0x30062fb86a097ff 0xae42b98bd317e1 0x78c0f082388ae7 0x18344e084b897a7) (w 0xb4c3a387830d42 0x9cc3544bf18912 0x12e2602c60f1807 0x139c3a884050f02))))) (q (q (q (q (w 0x15f424486a506f6 0x102e20584e6980f 0x30145f8825f180d 0x12e25f8c40b0afa) (w 0x139c39e84050f06 0x122460086a506de 0x30261b786a4980f 0x1fda603cc070af9)) (q (w 0x301c605cbd300e2 0x102c6028bf10576 0x167c57b8b6097e3 0x8c07686a109ce) (w 0x2ec0a6814b17a6 0x8e2be8bf100d6 0x36407c8001023d 0x12e4038814d0296))) (q (q (w 0x1e0c350860d0177 0x1d043a3870d0e2a 0x122460282d30e86 0x1a3442f470d8afa) (w 0x211417e833b0646 0xc6c5b08047138e 0x3640f281ed0b3e 0x5340a5823901d2)) (q (w 0x1df43a6837a8e2b 0x1a8438a80710972 0x122418486a506d6 0x183435047158afa) (w 0x97c14a87148c1b 0x183460283090e1a 0x1d943a3425f8ae6 0x16941698071081e)))) (q (q (q (w 0xc0f0825d17a6 0x9763068c0504be 0x1c4438087830175 0x18342448c010e7a) (w 0x12e205dcc090afa 0x1c4207825f94de 0xc0f08bd30b4a 0xc2412e82bb0176)) (q (w 0x15f43068489180a 0x2f3c449425d8ae6 0x2fb4352836b112e 0x15f4011825d0966) (w 0xae406183090ae6 0x27045d4425d8b32 0x79457242d38572 0x2b411c89f70ae7))) (q (q (w 0x4f419c81a9042a 0x1a3408b83c505fa 0x217c3d988711082 0x5045d488e100e2) (w 0x6c40d981ad0462 0x9742bc82d30b33 0x215a12ec2b90186 0x3cc0a642d397c6)) (q (w 0x19c5f3470180ce 0x52c06c87028e1b 0x1c5611a81ed029a 0x1d1e343838f17b5) (w 0x21bc4388b831081 0x29be0d688e093ef 0x19a25d4c463081d 0x1c411c4be38c6a)))))) (q (q (q (q (q (w 0x1bcc38a8bd497cf 0x275a38ac7930f36 0x2f5619d8687071e 0x112622584490971) (w 0x2104343838f094d 0x1b8c42a44a790ae 0x2f425f6c8571082 0x2a542d1825908da)) (q (w 0x11a423685a8952b 0x2fc6076854697a3 0x1dcc39d86f90f12 0x301e09e8338980b) (w 0x13942d04c0d85fa 0x18744844b8b9716 0x2f5e5eb86be981f 0xc8c608c6790d79))) (q (q (w 0x1b5436c886c9827 0x21c437188e8982b 0x1dd42b64c15982a 0x111c29e80f90e16) (w 0x1dc260bc0d90a4e 0x1b744754c198a4e 0x305660a88e710de 0x306e19d838d0635)) (q (w 0x30542538b5913ed 0x307e23685a0983b 0x1b42609c6871825 0x23ac46c8c218c6a) (w 0x1a344534c2391ce 0x1d8c3c38546984b 0x3072613c4e5081e 0x2fd446f4c1d8186)))) (q (q (q (w 0xc8a5fac5271832 0x3a444a86870736 0x304a614c2d305fa 0xf146114c2b8736) (w 0x110c6144c2391d6 0x30c2b88bf5091a 0x8d40a681e504ba 0x2e2a5facc1d0366)) (q (w 0x1df43b0877916d2 0x1b5442a47618972 0x2fe43694b8b90b2 0x2e2c17e833917d6) (w 0xdac35683d50742 0x1ab61e5868715ca 0x1a345c5c4d50a05 0x139435688a7185b))) (q (q (w 0x2d8402389c707fe 0x47429a82310282 0x7b40f280d901d2 0x6cc11a814b029a) (w 0x2fac5fc8a1a8d5b 0xdac1ea83a10672 0xb4c61182fd1826 0x14d43b086ad023a)) (q (w 0x53407481e5058e 0x1ab60d982350296 0x15ec35684a31851 0x79412e80c317ea) (w 0x30740d98235029a 0x119460b857a8d5b 0x7b40a5814d0d5a 0x6cc12e8309046a))))) (q (q (q (q (w 0x149c54a46ad983a 0x2a543b0857a952b 0x52c038814717a2 0x1c543c58bf08ec3) (w 0x309c2d48b690f32 0x19c11987610896 0x2bdc0a5814700e2 0x1cac10c423397a2)) (q (w 0x8e40a680d90dee 0x225c36a88928897 0x2fe419c4715912a 0xdac1ea83a11436) (w 0x1a1c44b868f0d7a 0xb4c17e87151846 0x2bdc29a844b00e2 0xb1c15d8233023a))) (q (q (w 0x1c342d242338366 0x30c35682330897 0x8ce60e81b304ba 0x1b5434786010d71) (w 0x20244028bbf0d0e 0x14d40618233100e 0x1c4221423384ba 0x3642258bdc8d5b)) (q (w 0x17dc2d14715829a 0x183c13986a28ec3 0x135408b8b3684e7 0x1fe42d2860f8d1a) (w 0xae42cc4a9583c2 0x18bc4284b378a7e 0x12cc39b885d11c6 0x211205ec0bd0952)))) (q (q (q (w 0x2eba254c8970c5e 0x12a442e4b6985fa 0x12a425184428953 0x24c05e82610e6e) (w 0x11c02187090e8a 0x3e45ee870b0e1e 0x52c0a6811d01b2 0x14e42a08309166e)) (q (w 0x9c429a853f152a 0x15ea021c1ed046a 0x2232049c56d0972 0x227a05ec89117fa) (w 0x1a3436985130b8e 0x2f4572866d0ce2 0x225c42282fd0672 0xdbc1ea83a104c3))) (q (q (w 0x1504049844d0dfa 0x14d429f8a950a72 0x24e3ba83cb03ca 0xffc39b8c2d1141) (w 0x24c22189c70946 0x1c2c38780470f02 0x3a406c80f917ba 0xaec0a5814d023a)) (q (w 0x7b402181b3058e 0xc240a08271046a 0x2a5429c85410462 0x2f72021c5350a7e) (w 0x2e2c5b1409381b2 0x98458983190322 0xbf419c80bd0666 0x8ac44640bd908a))))))))) (q (q (q (q (q (q (q (q (w 0x113601b83f68633 0xce418c8261017a 0x1e7205ec84505fa 0xc6405e81170226) (w 0xdbc1ea83a10672 0x2f642282fd0796 0xf54130c69f0b51 0x1d643af83a7081e)) (q (w 0x103e3b087350dfa 0x5045b080d7017a 0x14fc54a85410462 0x4740d98af70a6a) (w 0x1c26038814c8953 0xc2422580930952 0x2bdc29a853f152a 0x4f405e44a98366))) (q (q (w 0x14fc54a8541081e 0x2f7406b88450a6a 0x52c0a3807100ce 0x8c418481410952) (w 0x2bdc29a853f152a 0xb1c15d82c10366 0x30c12e82330086 0x21745a188e0817b)) (q (w 0x24c0a68071081f 0x112c54a82b90612 0x112c03587148897 0x103a225ca950612) (w 0x112c0a5807100d6 0x103e15c859915ee 0x103a225c4b30889 0x8cc29f8043017a)))) (q (q (q (w 0x10e061825d0a6a 0x1dcc023876b0845 0x11042ba84a30296 0xffc4458071088a) (w 0x227434681171716 0x232c29f85410a72 0x222a05ec5350086 0x9760a5823380e2)) (q (w 0x13541cd81bb16ed 0x103e29a82c70f7e 0x21941c786e31729 0x2e240a6440f881e) (w 0x532254c06115ee 0x1ffc5b080ed0466 0x1a1c254825d0e02 0x213417e88d10736))) (q (q (w 0x103e468840f113a 0x1b8c35f8c0f16d5 0x6c443287bf0736 0x234420781ad0366) (w 0x233c4668535017a 0x104a05ec0c30086 0x1c425584410e1a 0x1354289888b0842)) (q (w 0x47412e440f913a 0x7d457b87028b33 0x52c0a6870d01b2 0x1d9c03884410e52) (w 0x144c207888b0842 0x13543ff83090b32 0x103e16081b3113a 0x2bda2ccc0ed09d1))))) (q (q (q (q (w 0x1ce437f872503ea 0xe6c254470b8e7a 0x3024468868716c2 0x232c18485990e16) (w 0xbf40d987010ffe 0xb0415d825d109a 0x6cc2be840f0366 0x443c8425d976a)) (q (w 0x972207c00d0026 0x300a021c043017a 0x2dbc5b240bd84ea 0x9761ec83d706b2) (w 0x2b9428681170a45 0x1bc2254c66d0cee 0x166636786d30c6a 0x12a4385c6350da5))) (q (q (w 0xbf419c8319045e 0x45c5724319908a 0x224a254c8a90d1a 0x79403884a90632) (w 0xa4c14d82370476 0x15bc0a0811d04ba 0xf641b583cb0462 0x2f3212ec3d70742)) (q (w 0xc64452470d8dfa 0x7942548ae50d1a 0xa4c14d8237027a 0x1c407488450e1a) (w 0x50412e814b028e 0x2dbc1e582310ade 0xf5c1ac83a106d6 0x228212ec3d906ee)))) (q (q (q (w 0x150434f825d15da 0x2d4a12ec3d90a6a 0xf5c1ec835916de 0x86439987668e1b) (w 0x2f4457b80071796 0x1c340f4827d046e 0x8f2003cb6f07b2 0x223a0f6c1ed00ce)) (q (w 0x79457280e90e12 0x50446f87610d0e 0x11242bd470d8462 0x15b42bd470f8a4e) (w 0x1c3c2a3844708ca 0x1d4c3ba87810f16 0x1ac1be874b0ea2 0x95414d823b00e2))) (q (q (w 0xf641eb83590612 0xc2412e870d000e 0x1e1ec836b0796 0x2d4c0f4827d0b45) (w 0x97629f835916de 0xdf43a58757074d 0xd64184825d04b6 0x44c3d3425b8a7e)) (q (w 0x1af436a88d70456 0x2254343868f15ca 0x51c08e8339112e 0x1bcc17e80d701da) (w 0x1c403081e505a6 0xdf438d82370e96 0x50412d82550536 0xf2c29a82310612)))))) (q (q (q (q (q (w 0xd641d0836b16de 0x14fc0f683d907ae 0x1e0618043000e 0x52c0a680450125) (w 0x309212acb6f0476 0x7b412a425b8d0e 0xb4e0f2823c84bb 0x217c1cd811715ca)) (q (w 0x111e12d823110de 0x13543db81d316ed 0x1ac386c885071a 0x7b412a807110ba) (w 0x29c3ce470f8612 0x1c3442e471596e6 0x14d4021870e8e37 0x1c442e470f800e))) (q (q (w 0x8f407485728e67 0xe6c3998573829a 0x8c40a0886f0d0e 0x2a32399c53f0086) (w 0x1c442288950d0e 0x304c42b4745871a 0xb4c1c68c1b17da 0x1d14169c14d01d2)) (q (w 0x10c06187330a6a 0x1e387853f000e 0x217c038860f0889 0x1c32307c1b310ba) (w 0x45c281470f80e2 0x2dfc423873389aa 0x1c3422283ff071a 0x183c387823d03ca)))) (q (q (q (w 0x10c29a81b10aea 0x1a34291850a8e8b 0x110c21087450ce2 0x504307870f0e1a) (w 0x15d40d885350ade 0xc94572460f800e 0x1c360d9885c864b 0x1edc37182f317ad)) (q (w 0xe3444a88931122 0x183c29f8b9f0e1a 0x1c0d681b10aea 0x1eda003c0c30a6a) (w 0x95403585758376 0x6a2307c30903da 0x44c0a3811d0e2a 0xc943db80e9022e))) (q (q (w 0x1ac30783a10282 0xf5c0f6836b04aa 0x8c4184885d07b2 0x1c412e460f8086) (w 0x183e02183090c1e 0x15ce11881410ae5 0x227a38ac86b16f5 0xf5c1d088970e16)) (q (w 0x229442f825d00e2 0xc24307866d0d1a 0x1c3a12ec0430186 0xc240f6825500d6) (w 0x1dfa12ec25d0086 0x13a425c80ed0df2 0x1a92307c06100d6 0x1c3e2b9870b86d6))))) (q (q (q (q (w 0x1224380840b0c1e 0x1d1623184e68817 0xdac1ec839b10dd 0x1d14380860f0ae6) (w 0x15f42bc84890816 0x1442205c0c316de 0x110408e87538842 0x1c420285230296)) (q (w 0x10c2b781410816 0x1d5e12e84e3000e 0x8f4273859f0d41 0x1d6624487010c1e) (w 0x8ec1ac829b16b9 0x183c1ec83d7047a 0x12243ac88df10de 0x1c042be85790e8a))) (q (q (w 0x28b40a5477f96de 0x1a1c3bf80710a46 0x15bc0a087570ce2 0x1c02180c30612) (w 0xb4a3abc25d09c6 0x12243ac860f0796 0x1c042be85790e8a 0x1c02180c316de)) (q (w 0x9744e0875704ba 0x1c2c192425d800e 0x217c22381170d1a 0x1c6c03882310282) (w 0xb4e0d681b30362 0xc9642a82f30f61 0x6b447083a5181a 0x1c411d82150362)))) (q (q (q (w 0xb4c0d981b10e36 0x30c021800704ba 0x111e4e0870c85a7 0x183e3e482f311d1) (w 0xb4c4e08bb1088d 0xc6212ec00704ba 0x12a44498845027a 0xa4c14d823703ca)) (q (w 0xdac1bb83a10e6a 0x5041ec83d71812 0x30045b782310ade 0x12e43be804310ba) (w 0x15f42bc84890c1a 0xb4e03580c3000e 0xa6c39c8719023d 0x30045b783d71812))) (q (q (w 0x53406c823b008a 0x1a3438743198296 0x8f40f4831910be 0xc6403882d28633) (w 0x97a169c0070086 0x2e6212fcba908c6 0x8dc3b085a90536 0x15b2223c35916de)) (q (w 0x1d443ba87810892 0x111c0f4837d0e96 0x1ac12f83590912 0xf641eb836b0ae6) (w 0x15e424481ed0612 0x30c42e825b0afa 0x96e16980070086 0x96c169c07104a9))))))) (q (q (q (q (q (q (w 0x96e02181ed0612 0xd5c5ba8b7911c1 0xc242d281e906f6 0x2d643a6806b0796) (w 0x97c25c877d0d4a 0x15e424481ed00d6 0x95212fc57d0c1a 0x9560f6825f0612)) (q (w 0x129a12fc5f70b41 0x9541bdcb590796 0xc240f6825b05a6 0x7b600380430186) (w 0x1dfa12ac63b1305 0xc244e0840b0d0e 0x1874493425b8186 0x96a169c6870732))) (q (q (w 0x102e0f680070086 0x15e43a2875906f5 0x30c4e08b6f0afa 0x102c0f680070086) (w 0x79423b8038800f 0x8dc3cf871500be 0x14b40bd817f0476 0x69410a8053015e)) (q (w 0x4f41e28c0d0352 0x6b4420887116e6 0x10c0d881b30f66 0xc920f6c00704ba) (w 0x30c0d88a6f16b2 0x342003c1ed000e 0x243a0f6c0af0982 0x85419c425d8daa)))) (q (q (q (w 0x8ec4268673023a 0x8cc1d085730296 0x6cc1eb83d906d6 0x10e00388650086) (w 0xfc2119c4670d41 0xee40de8b0505d2 0x2ecc02143258dba 0x2abc2894007800e)) (q (w 0x14fc2bc40438da6 0x1e43c800686f7 0x1da410a8bff0ded 0x108431a84230ba2) (w 0x11140238487115e 0x13fc1ff867b0882 0x1fec45a868d09fa 0x102e06c80e90bba))) (q (q (w 0x1014220804716c1 0x52c0a680d90e02 0x22e2223c5dd00e2 0x53422388990816) (w 0x221c29080710296 0x1fec061856f0282 0x2ea205c007115a 0x15e416382bb0582)) (q (w 0xa6c4bf8ae4888f 0xddc03580bb022e 0xf641eb831906d6 0xb0439e40bb888e) (w 0x8a42e543198576 0x50405d44478c72 0x15e43fd82310612 0x1a3427185dd10c2))))) (q (q (q (q (w 0x2d1c4b088488177 0x1b5416986d51166 0x22d405d8449916e 0x22b420585350186) (w 0x1b5416940bb800e 0x96c0118448894f 0x22d418480bb1132 0x102c29a85790186)) (q (w 0x22e400388ad0bba 0xba45824023800e 0x2ee36e83b317d2 0x4c00680110fe9) (w 0x2ec424425b9166 0x45c5ed440b916a 0x8c20588b88893 0x2852011c0070186))) (q (q (w 0x21843dd838d05e6 0x22d401181b30362 0xe9a003c0c3000e 0x19d436940238eb6) (w 0xb4c4b086ce8187 0x144a1d3c68f0daa 0x85411c440b89aa 0x15b634986c08953)) (q (w 0x15ce36e83ad1609 0xba416e83ad15d5 0x10942e8470d8dba 0x102620484408e1f) (w 0x1126346838d0891 0xfc238cc1e50951 0x342179c2f3038e 0x11dc20f471b812a)))) (q (q (q (w 0x1aea39ac4ff0a02 0xacc58747458d26 0xb4e1698b471306 0x11323a5c61d0d75) (w 0x3420f474d8022 0x1b2c33a85c88ea3 0x1d661e38b048eaf 0x1da647280131745)) (q (w 0x196a3bac13d1241 0x1264369477d8c06 0x1e0624984ca8eff 0x1e2e17482dd04d9) (w 0xcd23cfc4b30af5 0x19e419047a78952 0x474210851290d7 0x144c33d85cc9117))) (q (q (w 0x22ce29f88569123 0x139a470c42b0a1d 0x2c4c0c3490f8a7e 0x4141fc4a158646) (w 0x29be1bb83d8945b 0x17342e482af0459 0x2a561638b00951b 0x1922557cb3f063d)) (q (w 0x2d1c4c18aeb8566 0x2bde295869a95db 0x1dd2580c4dd07f5 0x18ec4db4b3785fa) (w 0x2cfe04d8190936f 0x2d0e30d856111f9 0x2d4e16f80ad01a1 0x2d7608b89f5063d)))))) (q (q (q (q (q (w 0x192a5b1c0a70195 0x1b42254b65892a 0x10f4246857a8897 0x45c1914b6b8946) (w 0x2dee23c841e96f3 0x10443ccc7650f31 0x108421e4b898c22 0x17b431a8664972b)) (q (w 0x2e8e13c81f09733 0x1a8a596c5ed1659 0x12642174ba986ea 0x2ec607184e0975f) (w 0x6940d182b1016d 0x185435c4bb388b2 0x2f2e14182f6976b 0x1afa1edc3b307b5))) (q (q (w 0x2cca5e5c3f51796 0x2a6c1c18af50f16 0x2f36026822e9537 0x1c325e8c6190759) (w 0x1014220470d8c6a 0x2fa628c890097af 0x2a12559c04d1565 0x4c42864beb86ea)) (q (w 0xf6e36c83da97db 0x16c15785c7045d 0x2fd636c8a1a97e3 0x15ea54dc6e31535) (w 0x2b40d04bf98962 0xe4455f8a6a97fb 0x2ffe25b857c957f 0x57a601c07f0f19)))) (q (q (q (w 0x303603c81c1024e 0x303e58583ad07dd 0x305e01b85b1041d 0x306e0ad804b02c1) (w 0x3076379875f0821 0x1b02611c09901a9 0x135c2814c258c46 0x101429a84e6984f)) (q (w 0x16da616c45f1853 0x2082617c619040a 0x41c3c64c318bc2 0x165c2db4c3381f6) (w 0x41c03f8156986b 0x2b415180ca986f 0xacc5674c39845a 0x4cc09c878c959f))) (q (q (w 0x30f626a850e9877 0x2a8261fc1010f19 0x3106114864115f6 0xcda621c057045d) (w 0x2d5c4de4c45842a 0x15944864c478702 0xa0c1f64c49872a 0x313639287729897)) (q (w 0x26ca167c755059d 0x2b3c4dc4755988e 0x26ce4b086d10d9e 0xfaa623c4050b49) (w 0x2512627c1c716ae 0x1b45494c518a2a 0x31562ab86be98a7 0x278a59ac1df1669))))) (q (q (q (q (w 0x44c56649e3872e 0x30fe0898c3e98af 0x2f61bb80bd07b1 0x13fa62cc52709d1) (w 0x113262dc4fb006a 0x140c18d831f0602 0x317e08b838d18bb 0x6a2630c63d0da1)) (q (w 0x1632631c6d1056a 0x13242c84c658392 0x1b2a634c6e118cf 0x145c4804c6b8c6a) (w 0x18ec368490189aa 0x31be2f3844098db 0x56a638c3950d7d 0x18fc2e84c738386))) (q (q (w 0x7fc1a3831a98eb 0x2e6e3428b9a98ef 0x1a0c34783930d75 0x1a145784c798c46) (w 0x644012815898f7 0x11dc2804025820e 0x10942854c7d89fe 0x320616383d698ff)) (q (w 0x13f2641c1d70b21 0x1642864c858aaa 0x109c2884c878a16 0x322e09d85129913) (w 0x163a646c6150b6d 0x1b40a54c8f837e 0x1b2c57586ce9923 0x324e213851295d7)))) (q (q (q (w 0x2916342810b1489 0x2ed264ac4d50a2e 0x2cc0d44bb58d06 0x326633b8c86992f) (w 0x39a64dc06b0299 0x49407e830109ba 0x327e26c84fe993b 0x199a3a2c6150e89)) (q (w 0x4bc6444ca1854a 0x328e147862c9913 0x2ac2652c5970b75 0x1a146244ab18d06) (w 0x329e24a86d09893 0x1ae2654cc8707f1 0x11bc23984fb0cee 0x6fc2c64cab8d0a))) (q (q (w 0x12d432c4cad8aba 0x18b2658c2cd195f 0x136c6434cb3851a 0x32de1648658996b) (w 0x35265cc3750619 0x2ac265dc4c70136 0xb4a65ec68f0736 0x8c42f842d38daa)) (q (w 0x330631d8668997f 0x2512661c42f0a15 0xce24a2c1110a2e 0x136c2864cc58742) (w 0x2c260da8b08998f 0x93a664c68f1551 0x7440ad4ccb8446 0x333e1e28338999b)))))))) (q (q (q (q (q (q (q (w 0x1b8449a4cd18cfe 0x185436a86b899a7 0x289a66ac6830d1e 0xecc19b4cd78d1e) (w 0x155c34284fa99b3 0x155c36b88fc99b7 0x337e0e8859099bb 0xc82670c2230669)) (q (w 0x241a671c1110d1a 0x312c4934ce58262 0xbf434583209897 0x33a60e8815699cf) (w 0x82a675c72d0431 0x7fc6734ced850e 0x263c6674cef867a 0x33ce1ba83d499e3))) (q (q (w 0x1b6c22884bd136d 0x34009879c936f 0x2d9a3cec8a30022 0x26e44fa88a3877e) (w 0x2d9e17582df04da 0x1444286842b1601 0x10ac05389289603 0xaa6154864a9253)) (q (w 0x173a496c2d51259 0xdc1054cf58c6a 0x33e62cb887c99ef 0x2bce36f81cb15e5) (w 0x15b613683890ad9 0x33ee07780f70e05 0x3400880130fa9 0x41438247e58fca)))) (q (q (q (w 0x36c06e4cfd89b2 0x152c26d896e81bb 0x2624612826c92df 0x235a612c3c10776) (w 0x258450d4cff8bc2 0x340e1ad826c9a03 0x341635e86b9051a 0x341e07a85651149)) (q (w 0x932684c51d02b5 0x342e04081f905c6 0x343609885190a21 0x33e2687c6250b79) (w 0x12743244cf98bd6 0x19e45634d11856a 0xfbc5358abf158f 0x2afe1a183b30dbe))) (q (q (w 0x32e63f781e11971 0x2b32689c46f0cc9 0x4b4091875d021a 0x44c3ae4d1585fa) (w 0x34663018bbe9a2f 0x78c5f34d1b8ffe 0x4fc49e4d1d83c2 0x8fc4b08330927b)) (q (w 0xbf44018321140a 0x4e419a4d1f867a 0x4143ae82211a43 0x202417e833d1a3e) (w 0x15c4904d238d1a 0x1a92690c2fd1a42 0xdac60b85030a6a 0x136418f8321140a))))) (q (q (q (q (w 0xbf4690875d020a 0x305e691868d1012 0x1f2a690c5d31815 0x305c19f8d259816) (w 0x1fe42e98d230fda 0xcc41148b5c982f 0x281456689610be2 0x46468f82fd1006)) (q (w 0x20243fc868d182e 0xcfc68e87ca8be3 0x347c3f687f70be2 0x1fe43468c170232) (w 0x1fb22f8c8090ba6 0x174c19e833f1a4a 0x347e1648b6e982f 0x2002623c1e1188d))) (q (q (w 0x174c62387ff0bd6 0x2b7a691c5f10fee 0x1ffc3458d1513c6 0x1fb468e87cb188e) (w 0x174c40187f71a46 0x17c660b85f11012 0x1fe260bcc470fed 0xcf44af495d92ba)) (q (w 0xc724afc5f1100e 0x345634381ff0736 0x1ffa691c9310665 0x174c17e8d15182e) (w 0x1fe419e85f1100e 0x17a4400495f92be 0x174c5b782c9100a 0x1c1a60bc95f0fda)))) (q (q (q (w 0x11ac03a86130ef2 0x1ffc5df85a5188e 0x8e416482c7182e 0x1400181e316de) (w 0x1fb42f8825703c2 0x1fca001c5d312be 0x1a1c17e800311f2 0x25743e585f1100e)) (q (w 0xcfc2f8880705fa 0x34843f640038f96 0x3402001c00312be 0x27d418d40058c62) (w 0x95e1d887f280eb 0xcd411081011a2d 0x93a2f8c33d05fa 0x1d72309c1fd004e))) (q (q (w 0xc19786130272 0x345a309c0db067a 0x36c309833100ae 0x17c619e82fd0be2) (w 0x92a309c1fd00e9 0x4dc152875d03fa 0xc10d8ad30662 0xe17e833d127a)) (q (w 0x184a3bcc13d0ff5 0xcf400185f11006 0x7dc03a46138ff6 0x1374073836104da) (w 0x1de447886130eba 0x200c3fd893d0006 0xe2f8833d05fa 0x1fda03ac22914f1)))))) (q (q (q (q (q (w 0xc3f685f18bce 0x1eac16382568c27 0x23c40848157039a 0x78c11c805f16de) (w 0xc3f6861303c2 0x1fb46928129067e 0x347a001c6130006 0x4c3ae42578bc6)) (q (w 0x2842309c00d0022 0x70c1f74779840a 0x257631a8a1a927b 0x14d4300836b0d81) (w 0x6d42be865b07b2 0x24a24afc2cd096e 0x6b41eb492980f6 0x2dbe23c841c94f3))) (q (q (w 0x305e36986770a25 0x346268ac6770a19 0x29ea68bc7ff0baa 0x303c58589f3075a) (w 0xe00187f094f7 0x55a585c4990859 0x1d72607c12d00fa 0x55c19a8083060a)) (q (w 0x8e23aec223181e 0x1d7402f87ed0bce 0x1d760f081e302ae 0x32e2607c6310ca9) (w 0x15443094cb98006 0x2012309c8030ac6 0x34662f685eb1a36 0x18dc280866f0b95)))) (q (q (q (w 0x346c2d2880507fe 0x302a68dc1e10ffe 0x347e3f68c0b8be2 0x2a665958bd11531) (w 0x2f3a526c6131499 0x1b7454c4b2b86d6 0x20143ff87f30e1a 0x176c65c88010fda)) (q (w 0x2a6640185e70bc2 0x1f2a5e7c3030661 0x285c3f74bd1942e 0x176c6234d218006) (w 0x25ae1b5896a988f 0x3496240828f0c55 0x8e2693c12902ad 0x7841884d298be2))) (q (q (w 0x3a4695c0030fde 0x34be33b85029a5b 0xfc4698c36b0619 0x34d631e8af49a67) (w 0x2efa69bc2d714b9 0x2a7a5dfc7ff0baa 0xc0c4964d398606 0x34f60d983d89a77)) (q (w 0x2e0269fc53f0d49 0x4ac3fd4b8186d6 0x350e34788089a83 0x17c1a28d290fd9) (w 0x3a40f1815902b6 0x1fc40dc81e11a56 0x20245f2880083c7 0x78e6a081e29a53))))) (q (q (q (q (w 0x180431180050ca9 0x1a0c186836b124e 0x17842588c470ffe 0x1fc44048d29100a) (w 0xc3f781e11006 0x145c3fc85190ffa 0x163fd81e30fee 0xfc20f1c0370839)) (q (w 0x285c3fc4d29839e 0xc3f785651a8b 0x1fbc0f08d309a8f 0x34c435e4d498006) (w 0x1fbc0f086831a86 0x143e58d470006 0x140c1ff85a69a87 0x3d43fc84d50d0a))) (q (q (w 0x1fec0f08d2b01d2 0x1afc30080030fde 0x351c6a187ff1a92 0x19aa002c0050f96) (w 0x2bc22d3c61b0986 0x2bc626a86850a2a 0x254a002c005100d 0x32e40024d43872a)) (q (w 0x13f43448b549a8f 0x26aa5aac4ff0322 0x1e2c6994d498686 0x1fbc0f088030d2e) (w 0x1fcc3f883b30006 0x2002699c8091a8e 0xecc69986cd0c6a 0x20246a387f30fe2)))) (q (q (q (w 0x34762f38d1c9a67 0x1fc44008b2d1a3d 0x1fcc0de8d329a3f 0xd0c4a34d339a8e) (w 0xc341b587f11012 0xc3f781e1039e 0x1fbc5e88d470fe6 0x34ec19849478006)) (q (w 0x1fb41a0822307da 0x1fcc1b583b31816 0x20244008cb9061a 0x1fbc0f088030fe2) (w 0x2602401c0050006 0x1fdc5c584b10bc2 0x33e421084250c26 0x11124c0c6890ff6))) (q (q (w 0x73c1ff815900be 0x17843f986890a02 0x32e40858d170962 0x34cc4028d410fee) (w 0x1f2c28b84d5000a 0x251c3fc87fb1006 0x1fec5f687f09007 0x2f4665c87f2928f)) (q (w 0x1fc440486771551 0x1ff46a387f3128e 0xdac5aa49479006 0x75c2ac84d5061a) (w 0x34ac07480f50ff2 0x200c3fe87fb03c2 0xc3f789470f96 0x1f2a002c00517a2))))))) (q (q (q (q (q (q (w 0x1428c85151a8a 0x1fbc3fd88030ffa 0x347c40440058006 0x2a6436a88069007) (w 0x251e2f08805000a 0x20043ff85971005 0x200e2f085db100a 0x1b543f98cb9100d)) (q (w 0x2a6600288090dba 0x345c3f889811001 0x3a450b87f9100e 0x78468e87ed0622) (w 0x20143fe80030fde 0x1b4c19487f09303 0x16cc318851304a6 0xae4210805f0b5a))) (q (q (w 0x10f42228bbf0caa 0x6cc1ff86011266 0x1a3c3f98b8b1736 0x260436c86850aca) (w 0x1354074830d06d6 0xc443fd8a170ff2 0x7840028d1d0fda 0x201425880030fde)) (q (w 0x200c54c88090ffa 0x1fec50b87f90a2a 0x20222d6c0030fde 0x1fc2401c0050db2) (w 0x7340428157068a 0x1a3c3f6895f0f56 0x200c3f986ef04ae 0x311c07487ff0d06)))) (q (q (q (w 0x78440285e10622 0x1f2c6a080030fde 0x202212bc7fd000a 0x1fe400282570daa) (w 0x16b43e585190a2e 0x90c5e642578ff6 0x1d740ab83370546 0xdac1a183b31792)) (q (w 0x1fbc18880e9061a 0x1fcc36e81e10006 0x1fc400288071972 0x20240d687cb1a82) (w 0x202436e8bd08487 0x90c2be84b1100a 0x1440387fd0a7e 0x145c28c87f904ae))) (q (q (w 0x1fdc3fd85ad0f96 0x346c52685a4800b 0x140f0859b0bb6 0x184a121c7fb09aa) (w 0x1a2467c84ff084a 0x1411182430ffe 0x572121c7fb09aa 0xd1458f80831a5a)) (q (w 0x1fec26e80050262 0x57469087ca82bb 0x5763fd84d50ff2 0x1fda12bc9470fed) (w 0x25344038d190486 0x78418880e904ae 0x1fbc0ae8809000a 0x200469087f90006))))) (q (q (q (q (w 0x90c5f687ca8487 0x1fc400287fb02ba 0x35040e6815882bb 0x347403787cb0f56) (w 0x3a45e9805f000a 0x1fbc0ae87ed0622 0x17c43fb81e10006 0x328a001c15d0fda)) (q (w 0x1b6463c40058902 0x78636a895c82bb 0x350a121c68d1289 0xcf458a42578dc6) (w 0x17c636d8b208b5b 0x278a309c68d0e65 0x11c465547338d16 0x1d1634187448ebb))) (q (q (w 0x24a23d5c6d51979 0x175c52b47cb8276 0x18362a1860c8fdb 0x2c9222dc45b136d) (w 0x177c5cf47ef8dae 0x1fce3468b5c8fe3 0x29ea3fbc687169d 0x1a3462e47f98dba)) (q (w 0x1ff63728b348ff7 0x2afa3ffc68d18bd 0xb145374801839e 0x234004808e9007) (w 0xbe413282fa811b 0x134c22884d0811f 0xbee1e18c4085f3 0x2322119c5430465)))) (q (q (q (w 0x14f422744d18bba 0x4c3a644d38a6e 0x2016555881c8e9b 0x201e53489850fad) (w 0x21d2404c13d1081 0x176c43b89c11702 0x251669281909253 0x7bc18849478d7e)) (q (w 0x25360018c1c83df 0x319a4aec6d71305 0x6fc0c849818db6 0x11e435f49859626) (w 0x278e23b81e2936f 0x107a50bc51f0b1d 0x293663e80370b62 0x1a02207c8cd081d))) (q (q (w 0x2b9c47548cd8d1e 0x20f43f48a5790ae 0x1f4110824e94d3 0x4bc09287a494f7) (w 0x2afe2ee88249533 0x144a516c1191459 0x6e40d44b1589b6 0x2cd629d84e6964b)) (q (w 0x2d3e09280fd02b5 0x2d7628d81dd02c1 0x2c6446785db1125 0x2e0632085ce9633) (w 0x29825cfc6410da5 0x224a530c5d10bfa 0x15da5dfc4b70966 0x1a7c27445778a7e)))))) (q (q (q (q (q (w 0x2f362af86c09793 0x2f46261855d0b21 0x2f4e1d88341066d 0x2a82605c51519b5) (w 0x296a60ec3410446 0xa2c6814a5b878e 0x24bc0c4818b0562 0x13c288428b834a)) (q (w 0x7240d142b18096 0x311e2ed843c9883 0x317626284bf0019 0x140a62fc6d71705) (w 0x1bca633c66f0cf6 0xc37b46f38006 0x1c0e00187028def 0x1bfa37cc0030df1))) (q (q (w 0xc39e46ff8006 0x1cfe001873e8e7b 0x1bf239cc0030e71 0xc13146fd8006) (w 0x2d860018b6084c7 0xc6249dc0031275 0xc5ec43198006 0x30160018c0497b3)) (q (w 0x24a5eec00317b9 0xc67d40938006 0x31e6081878c8007 0xcd2651c6ff0e79) (w 0x17ac2e54cab848a 0x205a65cc5970446 0x1f1a65ec8ad03d6 0x199267dc8950966)))) (q (q (q (w 0x1c9a681c28904fe 0x196268bc1f30dfe 0x4442d4d198962 0x23064608013001a) (w 0x1f9268dc703089d 0x143268ec5670aa6 0x26da68fc4dd026e 0x34d45fa49b788ee)) (q (w 0x25d633c89749a43 0x3496147828d0321 0x562695c33f15a5 0xcca696c12f0562) (w 0x34ce33f81310686 0x144269ac1311491 0x345a69dcb01085e 0x345e186830f003a))) (q (q (w 0x3506146828307e1 0x16a26a1c2070b71 0x10142ed84eb0616 0x8e13180229a8b) (w 0x1732131c33d13ad 0x268a6a3c2250856 0x268e19b89d50436 0x352e086833f1599)) (q (w 0x16326a6c9610da5 0x140a6a7c47d08e6 0x2a1a6a8c68d0232 0x157c35f4a87842a) (w 0x355610a85d09aa7 0x56a6abc53f09d1 0x17a42e54d598216 0x35760f5823c9ab7))))) (q (q (q (q (w 0x357e2e5805b0b91 0x17426b0c42b1915 0x4c419a4d63885a 0x2ffe0d88bfe9acb) (w 0x5226b3c1b10af9 0x310c1994d6981ea 0x43c5ae4c438662 0x35ae0e581a896bb)) (q (w 0x33de2db8cf70b69 0x16426b6c13102bd 0x10844fc4d6f8ab2 0x35ce08983f89ae3) (w 0x316a605c4d51815 0x35d62ab868509aa 0x23926bbc96d0a19 0xbf41984d798da6))) (q (q (w 0x35f609581569af7 0xcc26bfc13d066d 0x4f42884d818ce6 0x36160b181a29b07) (w 0x1a826c3c1b307ad 0x4c419b4d898a76 0x3636038823c9b17 0x10ba3d0c73f0f41)) (q (w 0x14fc4e74d8f80b6 0x364e0f283129b23 0x2c026cac3b11afd 0x365e0e2812b151e) (w 0x110a6ccc055085d 0xcc1054d9b80da 0x367e29f89c09b3b 0x16826d0c3e30321)))) (q (q (q (w 0x24a5d1c5a51746 0xdd443b4da3803e 0x369e28a858c9b4b 0x369a651c2731945) (w 0x101459a4da98ab2 0x36b637e87929b57 0x8f26d7c6ff0631 0x12ea0f4c1e90582)) (q (w 0x4cc51d44bb8ef6 0x15f23bdc4d9060a 0x28ee255844508d2 0x12ac2018c1f0af9) (w 0x18c37b87428807 0x11123a1c2d100d2 0xb241e94c1f80e2 0x36ce1dc86d29b63))) (q (q (w 0x23c26dac3710d45 0x1642164db7867a 0xddc16283d29b73 0x33ce0d98cf2858b) (w 0x151639d87890a89 0x1dc239dc53d0af9 0x10f23c4c6550922 0x2a8a6ddc489091a)) (q (w 0x28f40d44dbd827a 0x37063388be89b7f 0x31c6372855f18e1 0x13f251ac1151469) (w 0x9c41864dc38ab2 0x37161ca83f084e3 0x17f62fe85ff1af1 0x17f62fe83c511c9)))))))))) (q (q (q (q (w 0x214a2ffc0e9061d 0x10144d445fd8bfa 0x23960e78d5890a7 0x17424d4c1b51901) (w 0x13c2894c818856 0x35e607b86f89ab3 0x371e24884890cb1 0x8ba6e4c6d7168d)) (q (w 0xf140d48053055a 0x30aa6e5c1bf199e 0x1b42615c6e10abe 0x373631a83c50db6) (w 0x8626e7c3c503c1 0x374611c823d052a 0x374e2a6855d0e29 0x37561c786e50fed))) (q (q (w 0x213442a87ab10b1 0x375e17e8cce8f57 0x21c26ecc85711d6 0x23726ebc8411bae) (w 0xae41f84ddb8caa 0x377e164823a9bbb 0x21626f0cc0f0da5 0x682488c8571222)) (q (w 0xb3432d41a182ca 0x3796490883e9bc7 0x2c126e2c6e51b89 0x15f2192c3250722) (w 0x271419c4de78366 0x1a0c37283f11296 0x2b9c42249c58bfa 0x4241c6845e9bd3)))) (q (q (w 0xcfc4ad445f8692 0x2b9c4254deb8212 0x37be0fa82369bdb 0x33626f8c36f0d45) (w 0xb245b64df38686 0x33ae67587389beb 0x1faa6fbcae710a9 0x117a6fcc7e9170a)) (w 0x45f839e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1842018980395655174),(2,138554573168781),(3,1026920227352682521),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,657604719426961424),(17,477416199010238508),(18,66498889919009148279898245),(33,631424986680888422989613564071),(58,8781695141208258961583),(70,92369178460297),(71,1080969475564830864),(73,3099287204209620992004),(93,1148550409084133557),(94,563000535318634528),(97,140203706310846),(110,87970930647182),(174,1148557008569901229),(193,9408979022453853921468),(208,855786744276238478),(240,1148557009375518910),(241,116561924366501),(244,3837377666631099293704),(246,8892262985418631422092),(247,55528894136325),(248,10773132750418941878276),(249,10773348923201055662084),(250,10773348927599370608644),(268,161631296610310),(281,68725181653069),(289,990910129817165977),(290,1071984270166614182),(298,1153061709319905487),(299,139104395829441),(301,119861130412236),(302,9408979022454189686972),(303,58830852235332),(304,37782769240639187515318308),(305,9002857885317668872356),(307,5192923326925279062998908862267552),(308,633898146676441616215547707565),(312,32988906004525),(313,68726255132717),(325,70730277735508851966525588),(340,1144046262788145329),(344,118761685328007),(354,563012080190865453),(359,17614096554156082046809542748197421072),(361,1148557009375543477),(377,9445818439365111021713),(380,131956429430928),(381,77380661335251488196714671),(396,14905446628855839596585),(397,846777897163456660),(402,1153061708514205886),(421,101715093651496),(422,106115288473640),(430,9298023808193998979227),(434,1099002567986733211),(435,1580821749363753036),(445,563003286044188704),(452,139103925936302),(463,9408911437118798356614),(465,21341143103),(466,1581247),(467,9408979020804452180149),(470,1148546560793501868),(484,76773873915004057493356686),(493,77078356106882334946943136),(498,55528894308372),(507,108311694327940),(508,109411205955716),(509,116008275722372),(510,124804368744580),(513,3837377684225433083936),(516,3837377671030823256069),(517,118211795796118),(518,563003285440167968),(519,1026940575633997924),(526,116561924366468),(527,125358017388676),(534,117661570228358),(535,126457663250566),(536,126458200121478),(547,8892375605650314944687),(548,117110941868213),(549,3837359656632179695633),(550,108312969494662),(551,1837526928123871308),(553,112709740839044),(555,113809252466820),(557,77078319244940828349309135),(558,120406322233476),(559,8412706195644597207193),(595,1148557009375109293),(596,752158315127275528),(599,81915763957768),(605,277330608876325199904686833680),(616,126459138875433),(617,15053020599040051159118),(623,137453719216275),(624,981902380739747986),(638,990910679573102740),(642,9261364524272049627284),(674,37480611550193828399530060),(694,76473561164711435246616748),(697,1148550411835678892),(698,10805116944),(699,563003286044188752),(716,77078319285472674971123902),(723,77380587593332632860598448),(726,9334876759545986842757),(732,1062977070777794724),(735,140754603065555),(760,9408924968811891458255),(765,1135037413527748780),(766,235),(767,9999712309),(771,76169668998371457118838809),(774,68726255427661),(775,1144020420103372816),(776,13429734148748914294828),(777,990910129817288885),(788,1135039063399366828),(789,1080994217999302828),(790,1135039063399170220),(791,1148524020133961878),(793,201218077605934),(803,1144046262788341934),(804,1080995317645164718),(805,1144046262788145326),(806,1144045712428351662),(845,1144052860663316666),(853,77682819061743790233108658),(854,3837283095438648746009),(863,1153060608667254972),(865,46733271146521),(889,213856219611140),(890,104464343285907),(891,216055242866692),(892,218254266122244),(893,9445602263833815408807),(894,1751958533056086060),(895,222652312633348),(896,382828510462550021),(897,224851335888900),(898,7748447747163028619411),(900,328785314934104084),(901,12684599388),(902,9408924973760431792305),(903,8781690634858913194150),(904,3318037),(905,3350805),(906,981897982156210240),(908,752191854459822088),(909,7674638256168252850309),(910,1153060608666992819),(911,3318049),(913,3219749),(914,3252517),(916,3350821),(918,3252519),(919,3285287),(920,855771900198133895),(921,1031425482020004013),(922,73752887684684622807072900),(923,1751958535203831884),(924,1783483730447679532),(925,436895898468458528),(926,1819512527466643500),(927,1842030525603495980),(929,18610672678221916912980718385530798089),(930,9445872508951535780027),(931,1139516820879220884),(932,3350833),(933,77380587633871627650302125),(934,8634058124478226407589),(936,8634103167071704154309),(937,118761685434439),(938,1153050160420814993),(939,9445881514501724758214),(940,1153061708514058412),(942,9445872495206566863053),(944,58830852235300),(945,3252549),(946,3318085),(948,139652608147660),(949,3252551),(951,1824016129241759820),(952,477433793344028748),(953,1783483732595425356),(954,1148536114828992690),(955,3187055),(956,9335097462319832539309),(957,14295687315),(958,4612194982366664065072),(959,1148555357826113726),(960,1080987069898653895),(961,3318097),(962,37480611536681379847323724),(964,279807093786803707335433388108),(965,1085496166010273969),(966,756685010740740136),(967,17114710203),(968,1026900988382969956),(970,80273342496840),(972,2990405),(974,981901280825409620),(975,436900845800652817),(976,1652879341253935148),(977,1134987379439861884),(978,139647775719556),(979,455617249380983797809682874376),(981,1139510773430485092),(986,70730683699002957085638806),(997,1040449722765156487),(1002,684627416702812184),(1010,981897982155882520),(1014,4612194980715517452305),(1015,631425893449098665299034153170),(1016,3726625152843020312601),(1017,8634035594383917990062),(1018,117657543164036),(1019,633901773084911518939671339176),(1020,77077913385024565917687968),(1021,544758000333941088814342766726),(1022,76473192180267822750294161),(1023,66498779337642041847226502),(1024,9408893443612687655065),(1025,563012080190726176),(1026,15436415081),(1027,83572547723273),(1028,118210386124864),(1032,100065357119620),(1045,810728206269186100),(1057,126453636186244),(1065,454910296507981865),(1069,1008886589873487968),(1077,9261364504478491115668),(1081,508946894631018513),(1082,3984965149812410720297),(1083,55529364168745),(1084,15301681193),(1085,604183654732200676539210301577),(1086,8560329705973257527465),(1087,77380144857964065217847501),(1088,77380587633871627382128813),(1089,633901773896676373164203933900),(1093,118211593429015),(1096,8560329699925943435414),(1105,1148555356550946997),(1113,1135007168165814357),(1120,1008926177124515936),(1126,9408979022453182972082),(1136,8523368657784918950023),(1138,7969952812678377578646),(1142,382835107532316694),(1143,101167217877125),(1144,855785096552554646),(1145,846777897163497605),(1146,77077323026176458423279776),(1147,108313439240333),(1148,1098984424098644121),(1149,633901773527669425848832401556),(1150,9445881522748330311893),(1151,9371810785588281720979),(1152,14430150809),(1153,846776246486589580),(1154,10268893316),(1155,8302007711854148894856),(1156,128655814025388),(1157,7969862735735947444360),(1158,9408979022452780179644),(1159,68725986992196),(1160,990898033108885628),(1161,9408852908468805836960),(1162,1148541614803321025),(1163,8302007694811517321352),(1164,9445881516151126417580),(1165,119307280056392),(1166,140754603163841),(1167,1148519072331514006),(1168,1148519072331612310),(1169,101715093749800),(1170,101709120864280),(1171,9445881522748867313852),(1172,633901768398830475038045937705),(1173,9408979022453115945148),(1174,1053948428160475305),(1175,84672664223886),(1176,105007722922016),(1177,42041906573270440252408935167459459104),(1178,9445872508951536042172),(1179,139104663273524),(1180,1143998427991539764),(1181,32039854985043497118449708),(1182,9445602264933595545753),(1183,1098981675520925843),(1184,6936804533563641110676),(1185,9445881489759491457177),(1186,72544293960510362747142292),(1187,633901773527669423098173849748),(1188,1153060609606820021),(1189,633901773675270397285614624942),(1190,30225949719762040749342724),(1191,1053947328648847525),(1192,9445872508950931939516),(1193,1153060609002676412),(1194,945853788350218387),(1195,945856537129287827),(1196,8781695141206178586793),(1197,1139511873076895892),(1198,140204713033953),(1199,626473226744648405331644784657),(1200,1148546560659218604),(1201,8412399913481976782872),(1202,968380035106267314),(1203,963858841211764800),(1204,88520954478656),(1205,1153060607592603709),(1206,950360688727212182),(1207,1139534415481462938),(1208,9445872500154570506445),(1209,1148557008301629628),(1210,1153060608667254963),(1211,563012082607030332),(1212,508942496047562769),(1213,7969822190145161461893),(1214,9003029041897000100018),(1215,743151116342337574),(1216,9408924968811890999441),(1217,140754603188462),(1218,68917073743762315646640276),(1219,5111771407403575510474127448834244),(1220,1139539361270243502),(1221,9002970490152766119957),(1222,15905824828),(1223,140203706007731),(1224,16980336855),(1225,9335097462319832735908),(1226,7674768860557446594696),(1227,73753108901481824625279124),(1228,9224471039422762541239),(1229,9003029041897000100023),(1230,9003074085041039228997),(1231,3837377660034230853670),(1232,4169419059958408093734),(1233,631420149206582906963197501590),(1234,9335151503865624019122),(1235,11073396756),(1236,436884902143926289),(1237,77380144839928223211380896),(1238,1026926273861558336),(1239,1080989267109322861),(1240,508960090381426720),(1241,77380661348757339209351340),(1242,9445818464106941382829),(1243,1153060606586691772),(1244,140204578291884),(1245,4169292949822187552793),(1246,1153050160420815024),(1247,83015275585544),(1248,55531511914569),(1249,15905824860),(1250,344403809039455981018389792838351624339606),(1251,3726571104149598183449),(1252,104466155307158),(1253,184665178586136593),(1254,1026919676791791668),(1255,68725651284021),(1256,8892402627796626964589),(1257,125356540076101),(1258,77077654905422054654574742),(1259,9002857885867559002276),(1260,40546200527283798821560506453423612054),(1261,8634116660276118233255),(1262,4169401049959085973512),(1263,4169401049959085973529),(1264,990895284665188492),(1265,121510263562405),(1266,8855193813449733382184),(1267,436899746289025041),(1268,9003056068993059692581),(1269,7084360464604760604712),(1270,9408938480159858057363),(1271,4169432588350818664516),(1272,88512363921416),(1273,1053948428361834670),(1274,128655545508014),(1275,140750374273088),(1276,4169419070955336572998),(1277,9261364506677514371220),(1278,137453719216338),(1279,140202498285778),(1280,73753035317191154129543332),(1281,936845489248239752),(1282,9002839869819446468756),(1283,46732801245209),(1284,8707709976289488437393),(1285,79172421296209),(1286,8117414157133011886213),(1287,756683907134595081),(1288,9335097462319832473764),(1289,13221142548),(1290,4949472500775113761823840770670740),(1291,77379554481079016473493656),(1292,4949482415780776796520441406890021),(1293,1153061709319880894),(1294,117660697501712),(1295,990895282047819916),(1296,8560320698775009263749),(1297,68727060865116),(1298,990898033511268492),(1299,140204511707319),(1300,238708374114467845),(1301,3726571094801937383432),(1302,959376134184804486),(1303,990895282853150867),(1304,7674638263316085088398),(1305,72845455256526777146785932),(1306,1031445275444158597),(1307,9003002017000365522965),(1308,3726571094801937383449),(1309,3837359658831538552840),(1310,113260906021007),(1311,1040437078246555688),(1312,594278926303732231058777817224),(1313,594278926303732227210487120008),(1314,1139529467276443801),(1315,9999974485),(1316,118761685950614),(1317,292766963879641105),(1318,604185167070210948325298184340),(1319,8302025743848468701344),(1320,9002984003701568995476),(1321,9445818464106941358256),(1322,3837251556495415623705),(1323,138550613057660),(1324,4169432575156477370376),(1325,1148531716178313370),(1326,7674638264415596716168),(1327,8117414164280642797713),(1328,77077544414117043620905126),(1329,5192891141994123632034088530215056),(1330,120411020517574),(1331,1153061709118185655),(1332,138546787024920),(1333,128655814009006),(1334,1026926273861517332),(1335,562985690770808864),(1336,896317493198864519),(1337,828761847171096613),(1338,1144046262788087982),(1339,8117414164280978440340),(1340,88515048620080),(1341,70124486763719268796407943),(1342,77380144839928223479824544),(1343,9445818456959042052256),(1344,9445818456959042035872),(1345,1153045214363582624),(1346,68727060865084),(1347,1071983720074371111),(1348,140754603163759),(1349,4612194982366663966756),(1350,70126220951332925597876358),(1351,7969822190145161576581),(1352,846777897163456665),(1353,4169432575156343152648),(1354,1080969466973855761),(1355,77378373754333815083688096),(1356,1144032513120985220),(1357,76473450475217251330351264),(1358,633896029395852146904256479377),(1359,1126004373065261234),(1360,9408708773487305965734),(1361,123709488275606),(1362,846777897163235461),(1363,846777897162416149),(1364,1148555359034024119),(1365,15435898921),(1366,819750800968704151),(1367,9002857885867424759941),(1368,9445872513900143747260),(1369,1044962122310688903),(1370,968391031027835033),(1371,72544330876519807509135526),(1372,73753035317191151377784965),(1373,1022420481855627428),(1374,887266306565939208),(1375,139649251876965),(1376,1085494519158849702),(1377,3837283095438514528273),(1378,508966136420106257),(1379,77380513590157164810723488),(1380,8523224525002509566087),(1381,855780147206471825),(1382,8449437547608159715461),(1383,1076461478293684399),(1384,633902378470221580884275290293),(1385,828762948898250902),(1386,140204511314031),(1387,1080943079768596521),(1388,9003029036947452944562),(1389,828762948495474838),(1390,77378373727311667563593878),(1391,77077654905422054855901334),(1392,72846082459336082153635976),(1393,8117414159882596286597),(1394,604172774547398091968487817364),(1395,140200014946457),(1396,1071971074416623761),(1397,9445881521099331387598),(1398,9445881522748598829262),(1399,6494006103054195196039),(1400,1139534415213011092),(1401,140202833617080),(1402,1139539361538744494),(1403,1144052860663341242),(1404,139653278244933),(1405,1153061708312854707),(1406,1071984270167023814),(1407,73753035317191152250495140),(1408,1040450275608019076),(1409,8855301925678172479529),(1410,1153061708514181292),(1411,16106987561),(1412,508960088569397265),(1413,131406002446470),(1414,9261364533069014925476),(1415,1153061708044288172),(1416,1135032458745126981),(1417,125355601207437),(1418,120410953269398),(1419,17047519337),(1420,16107995241),(1421,15302312041),(1422,1080989269122424916),(1423,63777626210742464689619076),(1424,9445818456959310561487),(1425,959382732328190084),(1426,104463873523854),(1427,125356406022196),(1428,138553766936681),(1429,1148550409084076093),(1430,9408924972110828724393),(1431,9408924972111030050985),(1432,4169432557562009690129),(1433,77378373727311667630825632),(1434,68725584339012),(1435,1148536114828992693),(1436,4361173682034490242070852326752391),(1437,4169401060404647960601),(1438,7047444454062500708488),(1439,8117490733720645304465),(1440,4169432588350818648072),(1441,9445881522748665798861),(1442,508960090381459488),(1443,140754603188414),(1444,328785314934104086),(1445,508942496047636512),(1446,752191854459879465),(1447,65289927187903518518485139),(1448,77380587633871627382005948),(1449,8892267488468502978700),(1450,66498890031626629103747220),(1451,1053948428160475281),(1452,118210453495989),(1453,16912310332),(1454,68009936535594184767242373),(1455,508960089911697440),(1456,12645591728132),(1457,6493974569610130817159),(1458,1144046262788169902),(1459,9408924973757076218001),(1460,869299193969549462),(1461,3837359659931050475552),(1462,62129588469808),(1463,130306356584580),(1464,968371786755506323),(1465,14429888659),(1466,869296994879152144),(1467,68916889244808477129744544),(1468,9002970478057132277924),(1469,130307430326404),(1470,53332421550148),(1471,9002880406064719110308),(1472,9408884439712303276198),(1473,140754603188407),(1474,17114833089),(1475,9002857884217955745829),(1476,277331515718200808123054522372),(1477,9003002018100078477460),(1478,9445602261634725052576),(1479,7674638256168252801157),(1480,37480611545690228369506380),(1481,10805051408),(1482,896273505820680260),(1483,117650495840265),(1484,77077913394052657503928489),(1485,1139548160517644476),(1486,7895674864299965448217),(1487,1148555359436652719),(1488,8265109735504090431638),(1489,88255422209536210590040068),(1490,140204712665278),(1491,1067415241476603984),(1492,68726725025845),(1493,9371914363979785453700),(1494,6494033124651959386247),(1495,131407076188294),(1496,981902380739747991),(1497,8080394564897625735302),(1498,9445872513900143747292),(1499,8265109735503285125270),(1500,864753257372328000),(1501,591805162509604251737825411222),(1502,62129588469840),(1503,131947905556497),(1504,4169450606599095320655),(1505,140204713058487),(1506,1153061705292939440),(1507,465518653411004255550139629704),(1508,563009882509778964),(1509,348491185430730741382270250912280632098960),(1510,9335178535360133865660),(1511,855786745887121574),(1512,1153054010859167904),(1513,869295344739205270),(1514,1139516820879220900),(1515,3837377677628094857224),(1516,277330607695589446404865884176),(1517,9002880406064719110292),(1518,3099287203109908037636),(1519,140204713058542),(1520,140204713058535),(1521,77380661380308928101482672),(1522,1153061709319905511),(1523,3837251552646923583513),(1524,123709488251033),(1525,563012082606809141),(1526,972895731106373785),(1527,118211594469559),(1528,131404995559591),(1529,140204713058494),(1530,1148557009173881022),(1531,9298127387684947132540),(1532,508960090515644448),(1533,140204713033918),(1534,7010550965915685666961),(1535,508960090381033489),(1536,8389484636),(1537,50780529785106249844572200),(1538,20605184100368234123130370946324545540),(1539,968378385771675814),(1540,68725651284027),(1541,1139534415213011140),(1542,972878684850626695),(1543,1076422440597127248),(1544,9445872510600199241907),(1545,77380587498732848476881044),(1546,141295566585920),(1547,9408911452513974599830),(1548,477433793545355340),(1549,7969822190145161560199),(1550,9408879915220948369577),(1551,3837283095438514528281),(1552,1153061708514517182),(1553,7674638263316085088392),(1554,5132068673496624411560253630898357),(1555,9003002020299101733012),(1556,121502813560905),(1557,9335137992514435580052),(1558,37886811428492233440982372511692529737),(1559,73753367372096930460377261),(1560,1080956276592681000),(1561,756688860038086696),(1562,9003074085041173471396),(1563,6789122479188201316485),(1564,450660955346235410771977764998),(1565,824251100920053800),(1566,972895731307823254),(1567,815243901531111464),(1568,1013394588621217934),(1569,69520245219352135872135336),(1570,855785096552300583),(1571,454907547729051716),(1572,140204712829121),(1573,5192928284428424143503154749046957),(1574,1319612970976264268),(1575,70729281746455554384396433),(1576,9003024538847128756372),(1577,4169432575156343218193),(1578,9445872506202488479932),(1579,1031425481885761669),(1580,52232909922324),(1581,9003002018649834406021),(1582,8634089656273022886021),(1583,140204712927415),(1584,1153061708514181295),(1585,9445881488109619904662),(1586,1013430876934635665),(1587,1022438075987951764),(1588,9335137992517052792977),(1589,1153061709118578919),(1590,1153061708514320574),(1591,328801260268757000),(1592,139104060448961),(1593,7969862735735947444372),(1594,9408879933364501004454),(1595,8449478083853298245780),(1596,7859069662060277170216),(1597,9335065929974743187604),(1598,9002984002601856114836),(1599,1040450275608510671),(1600,8781690634858912858247),(1601,1153045214430625985),(1602,8302007727800557535380),(1603,118761685926023),(1604,972895730904801415),(1605,118211594469511),(1606,76473561187228334476247204),(1607,140752589652184),(1608,328780366661992465),(1609,968389382498336903),(1610,139102651064473),(1611,932349587208978567),(1612,138003206561927),(1613,184665178586120209),(1614,968373436022988947),(1615,9003002018649833898131),(1616,77380144857966262831538351),(1617,2535563674272304291895293711007748),(1618,9003056070092773687460),(1619,1153061706366836926),(1620,7969961829224487731332),(1621,71939646596753318401589398),(1622,123709555343565),(1623,4169459613796873404433),(1624,4169459613796873543697),(1625,1135039063399170237),(1626,120411020517511),(1627,4169459613797343305769),(1628,1071983720276615337),(1629,8892253978219376681096),(1630,1026938374059368485),(1631,128108541542441),(1632,77380661380308926557970608),(1633,8486475169637500305542),(1634,824256599484973119),(1635,120411020517526),(1636,1148557008301465783),(1637,70126220762173494038659208),(1638,8302007711854148894868),(1639,1148518522240155798),(1640,1148533915738488982),(1641,9335137994716412084412),(1642,1148557009375502556),(1643,140204713033911),(1644,9408708773487305867414),(1645,9335065929974743187652),(1646,1148557009039925461),(1647,1153045214430625945),(1648,8523224525002509721750),(1649,7859141737249454194841),(1650,68010047315137820840108168),(1651,8449437548707872800916),(1652,8301863579623441465480),(1653,3910970977696532979718),(1654,810740302977540228),(1655,1031424932129874068),(1656,9408911438769072423062),(1657,4612122903329531928601),(1658,9408924972660920205478),(1659,604186074354943536044875022504),(1660,1040457421293019305),(1661,1134986279256858705),(1662,959366236768223379),(1663,131956831232073),(1664,77380661434355422365933740),(1665,8892402627796626940069),(1666,633901773896676369865131942062),(1667,76473413523137769741950997),(1668,554661822953447983371139596436),(1669,8560068465856640852101),(1670,1013428126947401881),(1671,73752924623204367514050724),(1672,131957436235919),(1673,72846562344937562689806512),(1674,138003206561942),(1675,30225359338369546704797702),(1676,4169459613798484222000),(1677,32039854985043494433767428),(1678,1139532215585275928),(1679,118761685704851),(1680,77078356138430072930943165),(1681,55617340012327121138876448),(1682,1067474069577007252),(1683,6789226065828122886280),(1684,9445602264933595480217),(1685,824258249356419222),(1686,7969961801733610045575),(1687,9261364524271848161428),(1688,12684009508),(1689,7933050317332106633369),(1690,972895731307700377),(1691,7674633757517434462344),(1692,1126004373065261239),(1693,7969961827022176043140),(1694,436884902009765913),(1695,68725986992188),(1696,9445800424966601416864),(1697,8707908163811694452869),(1698,3984951630217771196469),(1699,8560329705974398263431),(1700,77380144839928223144083609),(1701,8449433044008532385925),(1702,9408965508356302626988),(1703,1067476821242126496),(1704,8117526774614708363397),(1705,1153060608667295932),(1706,1071983720075411495),(1707,68725986992148),(1708,968389378673025159),(1709,8892402627248280846502),(1710,3837377660034230853640),(1711,1071984270166999175),(1712,127008023134343),(1713,71939609680763667063554182),(1714,7932928714643804045465),(1715,436899746758729745),(1716,382835107062530056),(1717,1013416031782355086),(1718,65289927187904618030112904),(1719,1153045213960863904),(1720,7342313103625336520777),(1721,896315841649459334),(1722,9335065929974877429893),(1723,7969961814929762992278),(1724,14647097629632178044934),(1725,855785096552554662),(1726,7932928701997742456968),(1727,968378385838825638),(1728,1103486374659940518),(1729,118761685827767),(1730,87970997756046),(1731,436884902143983641),(1732,68726725238869),(1733,7932955736791659626649),(1734,3837251556495415607321),(1735,126457663250599),(1736,563003285440045109),(1737,90713736257556),(1738,968380035106267302),(1739,8523409190731656921241),(1740,126457663250575),(1741,3837283095438648614929),(1742,810742502202318997),(1743,563005485268770889),(1744,77681601346928800324288652),(1745,3099363781346339233798),(1746,563005483121025065),(1747,8302025743299115614368),(1748,1013428127954239648),(1749,563005484866117705),(1750,1643872141999194156),(1751,262462935513112367475948830724),(1752,508942496182009897),(1753,140204511707329),(1754,68726724976693),(1755,855784546662424726),(1756,117661570228375),(1757,468426593351049284),(1758,123709488275639),(1759,7600914334117495226512),(1760,134705275658393),(1761,1013428677709955220),(1762,9335065917328815685792),(1763,508963938873499696),(1764,140204712927422),(1765,77077507516117049700319382),(1766,1148550411634614455),(1767,1148557009375518903),(1768,10847153912244867235846),(1769,1013431426019229760),(1770,626466576952146184164456439976),(1771,864790645398749248),(1772,1135006623040979068),(1773,8854932610720404930640),(1774,9445602264933595349041),(1775,4169432570756484874248),(1776,77078245228215523519299664),(1777,4169450606598088564753),(1778,6789226076824916901940),(1779,436899746759057433),(1780,140199880499272),(1781,139100503318681),(1782,1148541062429745248),(1783,5922721126019523290836145675747332),(1784,68726725025851),(1785,9408708772936409096342),(1786,508965588744806441),(1787,1148549858522767472),(1788,106113073643544)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755658,get4 s2755658 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755658 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37ee1a183b30665 0x37f6475862f10ad 0x9b26ffc22b0b99 0x17f419983a9075e) (w 0x5c00e823c9c03 0x29c03c805c9c07 0x381e36b89489c0b 0x1952395c72b1ba1)) (q (w 0x3042704c487091e 0x24a24e2c9c50d06 0x29c02e4929880a 0x17a431a8afc9823) (w 0x34062fe8d009c17 0x1ce24b0c5fd12c1 0xce2706c2c3057a 0xdc41864e0f92c2))) (q (q (w 0x1a0c35b85bc9c23 0x23a40e78d488d6f 0x35262fe87eb10b2 0x364a709c3490635) (w 0x12743694d9386d6 0xbc6764e158352 0x2e9270bc5bd19db 0x18d43664ba58766)) (q (w 0x165c31a8d5a9c33 0x244648888269ab7 0x104620887650e4d 0x21c23b2cded0fb9) (w 0x23726f6c7d315ce 0x19044ae4e1b9ab6 0x387e2f485b49c3b 0x20fc41b8d5b1075)))) (q (q (q (w 0x386c46a4e21906a 0x196a70dc8cb11c6 0x8546ad4e238592 0x387e2cb8e1e9c4b) (w 0x9b21d6c5fd0759 0x17f4484426d8bfa 0x1ed62fe87b49213 0x265a4ecc5fd13b1)) (q (w 0x17f44de49978bfa 0xe262fe8388937b 0x261a4fac5fd13e9 0x17f44f949878bfa) (w 0x29ae2fe8a6a93e7 0x246253ec5fd14f9 0x17f44a749198bfa 0x2bd62fe8af4929f))) (q (q (w 0x2c3a4c4c5fd1311 0x17f45684b0f8bfa 0x2b7e2fe8ade95a3 0x324eac5fd13a9) (w 0x17f4133400d8bfa 0x2a762fe8a9c84cf 0x2d5a4a5c5fd1295 0x17f40084b578bfa)) (q (w 0x4e2fe80128023 0xb4a1d3c5fd074d 0x17f42b942d38bfa 0x1d462fe87508ae7) (w 0x1e2a3f9c5fd0fe5 0x17f43fc478b8bfa 0x1c362fe870c8ff3 0xf6a54dc5fd1535))))) (q (q (q (q (w 0x17f44d543db8bfa 0x26ce2fe89b29357 0x1d52627c5fd189d 0x17f43fe47558bfa) (w 0x20062fe88008ffb 0x3412612c5fd1849 0x17f44964d058bfa 0x2d9e2fe8b66925b)) (q (w 0x31722b6c5fd0ad9 0x17f41454c5d8bfa 0x1d362fe874c8517 0x276a6a6c5fd1a99) (w 0x17f469049db8bfa 0x17f62fe89a29a43 0x7d24d1cc0111bd 0x1a2c47c4e2784f2))) (q (q (w 0x37b66f6884091f3 0x231a622cc450471 0x20aa3b2c8330eca 0x4e419b4e29801a) (w 0x168c53986a89c57 0x117c4314a738c06 0x223a22fc7dd1066 0x4c4084e2d880a)) (q (w 0x4c3d14e2f801a 0x38ce3188cb69c63 0x3400980111085 0x38de1e283309c6b) (w 0x38e636f86dd1185 0x38a271dc5ed19e9 0x38f60098e298022 0xfbc1fa82e10759)))) (q (q (q (w 0x7ec30c85b69c7f 0x7ec30c85b89c83 0xf142fe4e438bde 0x391633c86ce8bfb) (w 0x391e09483c51242 0x3926484892d07d5 0x392e00680130f19 0x39361d6892d07e5)) (q (w 0xfd41f783a91259 0x2bd44968b329c9f 0x9b21c1ce4f0706 0x3d43e84b33878e) (w 0xe2728c8271c9f 0xdd43544e53812a 0x32962f58ca49cab 0x38c600680111c61))) (q (q (w 0x395e1b683730e79 0x318a72ccd110351 0x3d441d4c63878e 0x26c3154e5b8fce) (w 0x39760c886c10132 0x195a72fc3c7173d 0x318c5874e61853a 0x204404f8e2e9cc7)) (q (w 0x399e1b783d49ccb 0x38fc1c083911c99 0xb5c06543818dbe 0x6440cc83891c7f) (w 0x32a726c0950312 0x5941364e69815a 0x6440c580991cd7 0x6fc1c04e6d8712)))))) (q (q (q (q (q (w 0x1a2c0ff82628703 0xf041dd826c84c7 0x39c667c88da9cdf 0x39ce1a081d70705) (w 0x20f273acdf90fa5 0x2c402e4dfd9bfa 0x58c145421d843a 0x40408987d48517)) (q (w 0x24c615c89309cef 0x239a73cc3051055 0x338273dc6d70db6 0xb943314e7d860a) (w 0x38c273fc5ed0c6a 0x392a740c4bf098a 0x447174e4b8022 0xea61d4826c9c5f))) (q (q (w 0x33826a2cd450d45 0x88c1984ce185fa 0x39260b28e489d07 0xbb40524e858316) (w 0x3a140c383eb08fe 0x9b2052ce491212 0x1b947394e4986d2 0xa2e090828a9ce7)) (q (w 0x1c0a1d4c3af0751 0xc8a1d7c0ed01e6 0x1bac2c8470393ea 0x3a1e25e85909d0b) (w 0x27241364e898dc2 0x2bd45e54e8b9cde 0x1196232843c9797 0x7940ff87611195)))) (q (q (q (w 0x33360948ccc9d1b 0x69a747ca750b95 0x7ec5084e919a22 0x23cc4a080a49d27) (w 0x18e42e540a5871a 0x9b44dc88a29283 0x3a560da89e69147 0x2eb274bc3ff09cd)) (q (w 0x1b845da4bad80f6 0x2a461cd8a909d33 0x6a274dc62304d9 0x11dc20e4e9d854a) (w 0x3a8636b8a1a9d3f 0x3a8e2dd8b6f0b6d 0x3a9608489f50635 0x16ec2db803516dd))) (q (q (w 0x2eb61718bac96df 0x4a090c1211055 0x195a753c54d0aba 0xc8a245c65b0916) (w 0x19143694ea9872e 0x3ab615983889d57 0x323a757c1af1921 0x1d645874eb18abe)) (q (w 0x2c3e31f895c8eb3 0x2aee63b8abb16dd 0x31de2a68ea71c51 0x52c714c06d0f5d) (w 0x173a759c1ad03aa 0x18fc2164eb58c62 0x6a468886d29d6f 0x7ec57f824c9d73))))) (q (q (q (q (w 0x3aee53883f895ff 0x1962665c5eb1995 0x3afe2508ebd8572 0x184266cc34119b1) (w 0xefc4e44dad9b5a 0x25e60d789789393 0x1652760c3c10671 0x48c19a4ec38986)) (q (w 0x3b1e0b381889d8b 0x196275ac4211d69 0xdcc0f94ec9896e 0x9b2765c30f0622) (w 0xb5c1364ecd815a 0x128421e4ecf85c6 0xc0c4a0826c9da3 0x3b4e73783390cfa))) (q (q (w 0x151276ac4b30885 0x156c7174545895a 0xe2435e4ed78a96 0x3b6e152894a9db3) (w 0x3b76321849d0791 0xeb276fc4b31585 0xe54486415d82ba 0x3b8e03789dc9dc3)) (q (w 0x326a4e5c1b11395 0x1cb47064ee58362 0xcda396cdd1047a 0x2c4c4fd4dd1855e) (w 0x78430e896093f7 0x3b9e142820a9c1b 0x3232774c0570b99 0x2c1c4094c8d8d06)))) (q (q (q (w 0x2afe55f88d29dd7 0x172a5fac64117e9 0x4a456e4eed8c82 0x3a3c2e64eef8386) (w 0xe4c1d68bf49d1f 0x1d143c54bf595ea 0xd1c0ff8aba8e8b 0x3bc630e8e7e9577)) (q (w 0x3bb613689db1dd9 0x1af2779c5db10b9 0x18dc3b44ef58aa6 0x18741364ef78c6a) (w 0x297616f8a5c9df3 0x340269ccd3904d9 0x3bee1c4839d0c7a 0x3bf667b827f0b6d))) (q (q (w 0x2cca75ac2151d69 0x111c1364b33877e 0x6a277fc6750d26 0x4a40ac4f019cde) (w 0x30d62f48c349e07 0x3c1668086410711 0x3c12783c6411a01 0xa9c17a4f05873a)) (q (w 0x1ed2153c0d5019a 0x4a40af4f099cde 0x1ac0d7814c9e17 0x3a6e3498e9a9e1b) (w 0x1b043118e6f1a71 0x18842b386b89a73 0x3c4623988829e1f 0xe2435e8e9b0d7d))))))) (q (q (q (q (q (q (w 0x3c4678886b89d37 0xe2413686270d7d 0x3b061148ec09e27 0x16f278acc5d0e35) (w 0x190403a4f17850a 0x1ad41ce8cf69e33 0x4a472c8a268d6b 0x26c2414e59878a)) (q (w 0x3c760f3830c9e37 0x1382506c1071419 0xda4072c0e50a5e 0x358a1b4c3031332) (w 0xad605a80b1056a 0x352a297c5171a69 0x14546ba4d3585fa 0x338619e8ce09a97))) (q (q (w 0x95253dc34514f5 0x1b7c48e42558dae 0x169e37085a69ac7 0x36a26bac5e31be9) (w 0x1a0c7874da9837e 0x228e4fa88a29beb 0x3bea1c1c3410705 0x1a0c74d4efb8daa)) (q (w 0x2961a380a49d37 0x2aea76ec63f1db9 0xab415a4abb8d16 0x30963418c24856b) (w 0x34e2192c3b90649 0xe6c49f4d398d06 0x245bd493f8d0e 0x19fc28185b30ff6)))) (q (q (q (w 0x159418f86790d82 0xe6c08b831b0d0e 0xf6e1a183da8ff7 0x365a5bdc1bb1759) (w 0x3ec1454bad8a32 0x2960de80a48517 0x34e2192c6dd0649 0x17545394d398712)) (q (w 0x365e0dd8e4c94e7 0x39365a38e1d1a09 0x1fda787c40509d5 0x3be23fbc39b0abe) (w 0x3be635e86bf0d26 0x3b5c66a4f1f8712 0x1b40a64ed784aa 0xce2791c1af1e43))) (q (q (w 0x2b2c7454f258cf2 0x2d444934acb9cde 0x1e863d0863296a3 0x2a6a793c1670349) (w 0xf1c7554f298686 0x3cae03f81589d57 0x16424c2c9851825 0x157c4c24c13897e)) (q (w 0x27ec5e649858736 0x157c34389450322 0x26164c286e10736 0x204a1e4ce9d0791) (w 0x176c40d49fb90f2 0x3baa4fdc87913f6 0x1072618cb071862 0x179c4444e9d88de))))) (q (q (q (q (w 0x3cb633e83329dd7 0x165c61a828519ed 0x78477889609e5f 0x176c4464ef18daa) (w 0x17f61a285fc9e63 0x1af2799cf311191 0x3bb279ac6750cde 0xcc479bc67d0606)) (q (w 0x211279cc22312c2 0x20b279dc8550bc2 0x345a79ec83b0bc2 0x48212cc25906da) (w 0x33fc4464121824e 0x202c2ef883499ff 0x3cfe099882a9a2f 0x220a01fc03f0431))) (q (q (w 0x12fc2c642198d22 0x3d065fa890c9107 0x252a7a1c03309f9 0x23f24a5c3f105b6) (w 0x2206342868f1102 0xe5478f82dd07e1 0x3d16114826c91fb 0x3d1e04a81150321)) (q (w 0x59c0cc8c5d0199 0x3d2e05781a89e93 0x3d362a5855b0f39 0x1a1431084150b79) (w 0xfbc76d83f49e9f 0xa96152826c87eb 0x3b6e2cb82011441 0xff61fe83f910f9)))) (q (q (q (w 0x21f604a81bf1e91 0x393272bce57061d 0xce2726c68f0dae 0x20aa7a4c9610606) (w 0x40c5174f518206 0x3d4e25f879c945f 0x3b6634285651db1 0x31a27aac5e10ca9)) (q (w 0xb1c11e4c698392 0x4400983f69eaf 0x140a7acc41b082a 0x343a8801307f6) (w 0x8a478f47518022 0x3d6e0d983d49e3f 0x1caa1fac1d707e9 0x6b40a5472b8dee))) (q (q (w 0x23dc1d4894a9ebb 0x34bc1ca81911a4a 0x1b940eb8c710d7a 0x23de0748565072a) (w 0x159434884d713f9 0xe5437283f49ebf 0x28c448443f58aae 0x307a1efc1d307be)) (q (w 0x15947264f618bca 0x22047838ed89c9b 0x4a440c68f0aca 0x3bec4a94ed989be) (w 0x3d8e3188a269e0f 0x3d96018802b0199 0x3c0a736c1bb1cd9 0xb343d64f038056)))))) (q (q (q (q (q (w 0x48c73e4f678592 0x127402e4e7d868a 0x3327b4c4290ba2 0x155c2c74f6b814e) (w 0x3db60e286e10a36 0x336a7b7c3a90f69 0x1a0c61a4cdb883e 0x3dce094891e9ee3)) (q (w 0x3cbe30a85e91e5d 0xf927bac67f0661 0xeb46904f7781d2 0x135c34043ad8726) (w 0x3de614a8bd89a43 0x140a7bdc06d1da9 0x3be26cec5bd1b3a 0xedc3684af595ea))) (q (q (w 0x1a1462d8cda9df3 0x191477c4cdb8aae 0x3df62f58eec9df3 0x336a6eac33b1ba9) (w 0x315435e861b0cee 0x3dfe2ab8685072a 0x3c441f0c3e10b29 0xf844db45958d7a)) (q (w 0x19dc66d84fb0eba 0x155c3428f7f0b2a 0x165606787ac87c3 0x3ca23aec01107f5) (w 0x3a40a449b783ba 0x3c460378f5699b7 0x3bba16fc2df04d9 0xee46944eef8686)))) (q (q (q (w 0xa0417a4d298506 0x2efe5df87c49e53 0x8a7abc22b0661 0x1e40ab4f7f8542) (w 0x2e061148b809f03 0x3e0e2b289451735 0x2372033c0671451 0x37dc41d4a299aea)) (q (w 0x16e42cb85f29aeb 0xffc30081e50b7a 0x1bc561865b047a 0x2bc5924ac38596) (w 0x3e1619f89969bef 0x3e1e47181e111a9 0xb426f4cde91059 0x39c442c427184e2))) (q (q (w 0x17dc2fc8dda9ce3 0x10f400d84129bb7 0x2440c84f898886 0x23a42f088968123) (w 0x3bce77988649f17 0x36727c6c13907f5 0x7242c84d9d9e2e 0x3e3e26b89fe9e2f)) (q (w 0x1faa64dc1ad1935 0x4e419c49399272 0x3e4e08a85029f23 0x1102204c0690811) (w 0x16c2164f95803e 0x3e427cbc5c90b96 0xcf46bd4f998456 0x106c2de4d7b8446))))) (q (q (q (q (w 0x6d43cf4f9b8412 0x388c2cf823c8f3f 0x3e7625882c91682 0x171c324c4990c91) (w 0x19dc7928513055e 0x15a27cfc6cf0da2 0x11c42bf8fa18a5a 0x3e8e06a8191030e)) (q (w 0x111c2e4826904d9 0x1b3433a86950d2e 0xecc36e86350e1a 0x23742f0888e8e1b) (w 0x3e9e2e9870d1f4b 0x2e941f8836b16b5 0x22fc3e186df03be 0x223c1d984b1096a))) (q (q (w 0x23745b68ddb0572 0x214447188d51f4e 0x1c71282388f87 0x223c3f181e500e2) (w 0x1a3408b881f15ca 0x20e44508d7b0486 0x2ea41b585350a7e 0x3e1c46f8b5b1346)) (q (w 0x235447188b10bee 0x179c44749a390d2 0x2d6e7d28b2f103e 0xffc20286131141) (w 0xc9c3994e2584be 0x14d471288cb1c36 0x2ea4600888f1072 0x257436888df12c2)))) (q (q (q (w 0x17dc32786350db6 0x92a712c8e311aa 0x2d1a746ce8d067a 0x237c36b8e9312c2) (w 0x17ac74688391752 0x3a3611185f70b2e 0x268a712ce251451 0x389445f8a29078a)) (q (w 0x3384434881f1347 0x22c447188d50c5e 0x238c4d188689453 0x7ac3b049a39162) (w 0x1f0c38685e91196 0x214447188d51346 0x23742588dda8ec3 0x38960d987089347))) (q (q (w 0x2d6c514c13d1451 0x22c447188d51196 0xae474688be9f0f 0x21a45de8b6d0962) (w 0x2cb470d87c3111e 0x20e43b0881f0446 0x232c2cb8b5b1f0e 0x232e42888e311aa)) (q (w 0x237c6058e2d1141 0x97c1ff85f71752 0x1f0c2f6870c84bf 0x1f0e46a885111c6) (w 0x23746ed84b1111d 0x2ea446f8ef116b7 0x1f0c434825f117e 0x238c2fb8761103e)))))))) (q (q (q (q (q (q (q (w 0x235446588511162 0x232c2ed888e84bf 0x97c51488388ec3 0x97e45888510ec2) (w 0x2b323b0c67f0ee9 0x1b5c68247c38232 0x135428a850a9197 0x20e45d4886891ab)) (q (w 0x2db60da8a4a9453 0x320a57ec63715f9 0x19c42854bbd8dce 0x386e21785129bb7) (w 0x3462716c4d50a45 0x4c419c4e8d8bca 0x3e1e23586109de3 0x3e9630185d90cad))) (q (q (w 0x172c2e4805b0459 0x2a5e1558a969f4f 0x323a576c6d715d9 0x321c2174fa98a96) (w 0x52c44584429f57 0x6fc4c88a169f5b 0x22627afcf5f0a96 0x3ea47af851b0a32)) (q (w 0x4a41e08f269ebf 0x6943388d049f5f 0x3ebc0b386910a66 0x3ebe2a581c50252) (w 0xe2435e867113f9 0x13aa7d8c54b0d22 0x35ac1aa4fb3939a 0xce4199821b055a)))) (q (q (q (w 0x4f428f4d6b8782 0x1a444a44fb589c6 0x35ac33f89fc9f6f 0x3ebc7d88fb51f6e) (w 0x1a442a58fa91ebe 0x3d7e02d83389ad7 0x1afa7d7c40510e5 0x35aa7d8c61d0726)) (q (w 0x1bec1984d6b8dca 0xea41f6874505ee 0xbf41c786e5040a 0x1bee19d87fd17aa) (w 0x1d16372833b0fee 0x1ee403585dd0f4d 0x227440a81eb0fb2 0x1a1449b8899027a))) (q (q (w 0xea23d3c7fd0ce6 0xcdc33c83dd0e96 0x229410a8a9b066a 0x177409e8b310472) (w 0x2274417806b03d6 0x22643ec87b9102a 0x1e9c3fe87450dca 0xf821eec7a707ea)) (q (w 0x23da1f0c6e50a2a 0x22b41f283f58d0a 0xf861f08831102e 0x25142408e890f39) (w 0xe5463881d70322 0x1d2e44e83e501d2 0x1c451582950479 0x157c3a5429583d6))))) (q (q (q (q (w 0xf741f08815105e 0x1ee21eecd6b0e8a 0x229425084bf1586 0x179c3418e890b22) (w 0x188463843e1902a 0x157c0eb83e10f3a 0xf746b586e5110a 0x235468f8ca887c3)) (q (w 0x1d2e26a85151a96 0x128425f8ac30f75 0x6b47448591116a 0x221c2f38071029a) (w 0xfd440b85570d06 0xfd6372874b0fb6 0x315433a86771b39 0x3d6412d86210d72))) (q (q (w 0xf842ab874b07ea 0x1b943a283dd0d06 0x20c21eece731ad6 0xf8607480f50e8e) (w 0x1ff41338c9b0f75 0x205c372833b0df6 0xf743ed83e11ce6 0x16dc1438cf684cf)) (q (w 0x205c5cb814c87eb 0xf743ed83e11ce6 0x47403581488df7 0xe544a589c50f76) (w 0x1a0c31183a90abe 0x20c440b83e5115a 0x99c63886fb035a 0xf7473987db07c2)))) (q (q (q (w 0x18c455b406b8dca 0x3c3c40d42678842 0x332446943e19026 0x1bec1f28fb28df7) (w 0x157c6ea83dd07c2 0x3d471e43e19ce6 0x251c2408e890fca 0x75c1f080e90322)) (q (w 0x157c6ea839518e2 0x39cc1ee8d6b0dca 0xea409e89c487bb 0x31c431181d700d6) (w 0x1742035c6e5072a 0x204a1f0c5971e8a 0xf7237dca0f100e 0x2f2a035c55f00d6))) (q (q (w 0x26dc1c187fd1dde 0x1ac0ee83430dca 0x19ec2e8406b8abe 0x19ec28543838a16) (w 0x124c008842e87bb 0x7742af858e8e8b 0x302a372c6e50a32 0x1e74008801307ee)) (q (w 0x3e3a3a3c4c518ba 0x141c218474b8aa2 0x18fc21285c88863 0x52c00b81468f3b) (w 0xce41208332802f 0x1bba3d3ce6f027a 0x1f9635f86c10d1e 0x1fde705805b1ab5)))))) (q (q (q (q (q (w 0x31423fec3791e39 0x39a47bc68d022e 0x24de26e8305026e 0x142a4a5c67f0a15) (w 0x19aa4dbc3f907f6 0x27162f68b990dda 0xfba515c4b51585 0x6bc5254a9b94d6)) (q (w 0x2cc61ba830e9497 0x93c53d808307f9 0xff673e83450446 0x20b44058d17183d) (w 0xf4a5cbc82f139a 0x18547b84b9986ea 0x2f5628c85929797 0x1192628c4c51959))) (q (q (w 0xd9c2b5446588d2 0x11a61648fa486cf 0x2ac22b5c6210b79 0x251262ac68f0daa) (w 0x159c12e86c10c42 0x126c24e8c169937 0x3bc6bc4c178352 0x332621788d49953)) (q (w 0x2f5268bc493085d 0x2fec3784bd58dbe 0x24ea6b5c6d117f7 0x2af45c54bc19782) (w 0x1a820a2c0e9028a 0x1bc436646098c12 0x35e6238858e957b 0x107423d846f01a9)))) (q (q (q (w 0x39ce2a4858e9bab 0x16f2664c4591991 0x4f4667498d931a 0x23de2ac88f69cfb) (w 0x320a5b2cb651d09 0x13545f44c838dbe 0x4f41d883389d0b 0x3c7609e8aca9ddf)) (q (w 0x14647a2c12b0a21 0x144c09e88109ee3 0x18227c7c3fb07f2 0x12941b346098a86) (w 0x3cc37f44ad895a 0x1c46b446ff81da 0x3ede04c81869f6b 0x34942de828514ed))) (q (q (w 0x172411185f494ef 0x146c6e14fb98ba2 0x3ef67c7825a9f77 0x3efe22e845708a6) (w 0x4a489c1dd1225 0x165c21286810a62 0x52c6d1814c9f83 0x16ec2f48cb29b47)) (q (w 0x8247cd833b15ca 0x33bc17e8acd0836 0x13641b24cef8b2e 0x1a546904fc399fa) (w 0x309e3468c269a43 0x2a827e2c6d71f51 0xbf419d862f00ae 0x3f408687f49f8f))))) (q (q (q (q (w 0x48c09687f49f93 0x33a60848ce89f97 0x3f3603f80790fe9 0x3f3e03e80830fe9) (w 0x3f4625f84c50ed1 0x15f27e9c53f11d5 0x2bf27eac4ab0a82 0x287c3e44afd884a)) (q (w 0x29365268500943f 0x14d42b289cf11d5 0x3d0e01b8f429faf 0x125e06a84970195) (w 0x185c2da4fd983a6 0x3f7616d8a6a9fb7 0x1e927efc2c91731 0x9b27f0c1350276))) (q (q (w 0x2092700ce010606 0x236c2f385971a8e 0x1e927f1c8970ba6 0x179c7f188250402) (w 0x40c3d24fe3912e 0x3f9e08b88a89fcb 0x7940748311107d 0x2c0446d4fe79fce)) (q (w 0x145c28080371532 0x3f9c454868909aa 0x14ac57e8f589fd3 0x3f8c58080e10d02) (w 0x1a2426a88db1f16 0x3f827f5c5ab006e 0x3f9c26a8501006e 0x1bb27f6c8a90d12)))) (q (q (q (w 0x193c33286610c1e 0x1bb624c85108c1f 0x1d327f7c7530879 0x23a430786ed0aa2) (w 0x15947f784a10962 0x1fac44b856f0896 0x16cc1ff8c7d1fd2 0x13fc7f68a4d1fd6)) (q (w 0x1a247f384d50a02 0x156446345b39152 0x1a2426a84ff0b66 0x346a2d9cfe71152) (w 0x128c255852501ae 0x1d343d2806300d2 0x10942158441087a 0xffc47185130842))) (q (q (w 0x231c20a88db006e 0x3fa43f585b30a2a 0x183e45484d5112e 0x276c77b830712f9) (w 0x39a526cac10b92 0x39e26f816b0cf2 0x7ec52684250e9a 0x3e2c7f185e7104a)) (q (w 0x1054278860f11b6 0x225c34484d50b56 0x5ae45485b31fce 0x180430a86a111d5) (w 0x3f9c3448b8b0a6a 0x52a2d5c8a902d6 0x236a307c063008a 0x5ac34485ab1c3e))))))) (q (q (q (q (q (q (w 0xf7c0d445ab9152 0x1d5428980af0926 0x158c2a886e90ed2 0x2ffc0d687c90aca) (w 0x12c459d88710afa 0x2e2c29a85ab11d2 0x3f9c34484d502d6 0x231c7f487eb112e)) (q (w 0x5ae45485b30a2a 0x1da405783a50351 0x1f2443885630aa2 0x1fac0d681b10366) (w 0x16cc28a88c71fd2 0x1a240b585b11716 0x3eb21efcfe71152 0x209425885ab80e2))) (q (q (w 0x174c2f485eb11d2 0x5ac1ef88db0e9b 0x3fa43f5889709aa 0x22a42d98515118e) (w 0xf7e09b8baa82d7 0x16cc0b585071ce1 0x2a367748a8c949b 0x1ba410483510ea9)) (q (w 0x1f2443885651fc2 0x1d345c581b10366 0x135454685b10bd2 0x165c46387eb0d12) (w 0x141c46d8a4d027a 0x3fa42d9851502d6 0x5ae45488971fce 0x158c2a88fd90019)))) (q (q (q (w 0x158c2a8800c8b63 0x1d360d68bc68b67 0x29360d884b31f59 0x52a5d5c07109aa) (w 0x1c45d587c90e9a 0x15647a1474d912e 0x1f225d5c5151fc2 0x1fac3b489cb1fb2)) (q (w 0x21c409885630aa2 0x474352837510b2 0x159447549cb8a6a 0x83413f89cb178f) (w 0x231c5898825107e 0x1faa4e5c0291756 0x2ad655a8d1b800e 0x3d0c28b874d0fd5))) (q (q (w 0x8344e5827f050a 0xa401b8033156a 0x209408e8abf1626 0x8423a6cbab118e) (w 0x231c3a68a991a36 0x1cd23a6c8251756 0x1c49c87eb0a2e 0x135410883090d1a)) (q (w 0x846454816b104a 0x24e626a85170a19 0x126c3b481930a65 0x120c3e480cf01aa) (w 0x108435684a10966 0x135433684f30a26 0x6c44f34193912e 0xa54301837117b2))))) (q (q (q (q (w 0x3f5c2d186a51b1a 0x2e2c5e3853511c6 0x1fac52488970326 0x9bc13f82891272) (w 0xcc55a883f041a 0x7941088029006e 0x2afc589882511a6 0xce454816b0e9a)) (q (w 0x1d340198aa3118d 0x2922019c8a902d6 0x287a0c9c0371fc2 0x338410982850896) (w 0x216401b83ff11b6 0x107c463847b1fc2 0x13c43f58897162e 0xdc0c985170a2a))) (q (q (w 0x143c2158fe48327 0x13dc01b84d511b6 0x22a40b580330326 0x140a0b5c0371fc2) (w 0xdd447585650d0a 0x21c4188830d01d2 0x794670883f17a6 0x216446d822309aa)) (q (w 0x3eb20c9c859027a 0x64a106c4350866 0xce454803302d6 0x5ae13e827507b1) (w 0x36320c9c5970b99 0x122425c42118bce 0x22e2109c57d0af2 0x6e414540338066)))) (q (q (q (w 0x6241ae819084eb 0x1fac08588a884fb 0xd7623184128517 0x13fa21ac4a50a89) (w 0x42c7dd44638aa2 0x13fc0158b228973 0x156425c8c1b02c2 0x1b6c5f1450f83a2)) (q (w 0x14fc119857c8a8b 0x1da620a8c848e9b 0x24e626284bf1c79 0x5624e5c67f17d1) (w 0x298c36649e7820e 0x4bc092882a943f 0x2ad62a98e3c94c7 0x26da55fc3af1e45))) (q (q (w 0x2c4e580813b026a 0x108a591c4b1196d 0x17944fc8b4100ca 0x130c71e4bab8962) (w 0xb1c11d4bc7897a 0x4fc09b882a97a7 0x164c0ef87ae97b3 0x36625f1c4a1096a)) (q (w 0x29ac1f84c858936 0x366665385929a37 0x29aa738c1671c79 0x26f40de8a7d05ba) (w 0x1794161865a937b 0x2e347ee8a9c8587 0x3fc643882a94fb 0x1a2428b8501021e)))))) (q (q (q (q (q (w 0x36c2864a9d89aa 0x2c040708680971b 0x13545c684ff0a56 0x387a070c5970d12) (w 0x3ba67ac8b8d8c2e 0x3d6277bc5511c79 0x135427b84f101ce 0x20fc4f68eec81cf)) (q (w 0x3b6c4158e4109e3 0x1a24405883b1a8e 0x2c9c2f385e10b2e 0x174c26a882d106e) (w 0x27b600580e089ef 0x316a7a1c4d5190d 0x27b47a1882b0aa2 0x13ea4f6c68909aa))) (q (q (w 0x38f47ac8f438ac6 0x31fc34484d513da 0x1e3c62749ed89aa 0x1ba4385863f0772) (w 0x158c2b28e3d107a 0x5143aa85350aa2 0x47409e814906a2 0x8340d988290962)) (q (w 0x202c4ef80711682 0x20ec27b882d09aa 0x145c3e785151066 0x1ebc2108513028b) (w 0x13544058ac313be 0x145c3e7868909ee 0x1454419882d0962 0x38f2106c83b13da)))) (q (q (q (w 0x3e24183846112fa 0x1bcc2e5875f13b6 0x3d5403480630c62 0x166c27b84e30886) (w 0x108406b883b0962 0x16d43008ca503f6 0x1354289842501ce 0x1f3c28a8833026a)) (q (w 0x3b6c415882d0a2e 0x1a242cb89ed1a8e 0x13c2073c20d0bd6 0x351c76d882b09aa) (w 0x39c34485e91c82 0x3d64280420d8b2e 0x135428b80ff01c2 0x27a422040e18d12))) (q (q (w 0x20b421080710472 0x20fc7108e0b042a 0x17a432785970b36 0x1a24073820d1016) (w 0x238422e420d89ee 0x106c7ac8a6301c2 0x1f3c54e851709aa 0x39c2f48afd041a)) (q (w 0x299465a842e81c3 0x1a403186f881cf 0x20c2379cfad09e3 0x4846c2470b8a32) (w 0x1fc06480791056 0x145c28540c7818e 0x335c41340c989aa 0x11c455a8495107e))))) (q (q (q (q (w 0x4f40de81a48243 0x179c597880a8eab 0x20b42658837164e 0x1164413883f08e2) (w 0x1d7e09084710ad2 0x276e70587f70859 0x20ec4f4c54d178d 0x1d7e3af882d0bc2)) (q (w 0x1d7e3af84f71061 0xbb404a80811fb1 0x2cec0a284571052 0x144c279813b026a) (w 0x11642b484d50a16 0x20cc265878105f2 0x20ec09084710a6a 0x31fc63b4145905a))) (q (q (w 0x52c0d7882889e7 0x4f45568351152e 0x1b441a85eb023a 0x27041c185c90a22) (w 0x20bc24a84930f5e 0x136c26a8e3d1272 0x15fc2c284f30cf6 0x11c429a81450b06)) (q (w 0x516418882d0f9e 0x38f42948be91061 0x17421c1c14508e2 0x8542cf88350b2e) (w 0x8ec11e8a930cb6 0x20ec40582cb00de 0x165c2f585c889e7 0x124c24a8a23106a)))) (q (q (q (w 0x124c25f87af09e6 0x14d42508383092a 0x48441e883b0ebe 0x3244184383905a) (w 0x132c3c084590ad2 0x51409084710706 0x20a21c1c9e9028b 0x1b7463544f39bce)) (q (w 0x1f3c279883f0a53 0x30e2279ccc70256 0x10144e68e211c86 0x10ac062843d07fe) (w 0x2c540d1826d0842 0x4ac3c78a271cbe 0x31c416852d0c9e 0x20bc2798523039a))) (q (q (w 0x128429a875f1066 0x20fc31a8459099a 0x11c41c185690a56 0x1f3a062c1450242) (w 0x130406487af1ace 0x20cc29a84a10926 0x3bdc0a280c50706 0x3164188471018a)) (q (w 0x68a063ce910da5 0x16fc28540c9814e 0x31606288368243 0x48624a84930241) (w 0x516360865d0d79 0x16da1c1c1351055 0x5745a344f3969a 0xcb428945858db2))))))))) (q (q (q (q (q (q (q (q (w 0x18ec5ef432d8cfe 0x1af62f48afc8cbb 0x162a3afc0791ed5 0x6ec78e4781978e) (w 0x27a60408b8e9273 0x351a4f6c221104d 0x209a54bc5970bd6 0x20c4097883f19b2)) (q (w 0x3142c749ed93da 0x27b42904a9d8b26 0x1b7432649ed8ade 0x20fa326c6650cd6) (w 0x27b4413813f19b2 0xec6d1844a93db 0x138c4168aad80da 0x1540288512956b))) (q (q (w 0x4ec1dc873080a3 0x1cc60d681b10f5e 0x32c0d480991211 0xc1409b83349587) (w 0x2cbe36f8a9c95fb 0x3d4248bc10b122d 0x155471e4b4d822a 0xe0e09d8382971f)) (q (w 0x3daa0b7c16f16e1 0x15444fe4b71809e 0x87473581a293fb 0x6ec09d80a716f6) (w 0x2f1e2a88ec6843b 0x39c261cc1b11921 0x31de0d481a5015e 0x6440ce80c501a1)))) (q (q (q (w 0x2d5c04c8391030e 0x20a463b83ab1212 0x2e2a648c1ad0366 0x12be1ff8439095e) (w 0x278266bc0a701a1 0xb6e16d8b5714d6 0xe444f0c939104d 0x2cba66ccb4d0322)) (q (w 0x3362597c83f0a2a 0x2cbc419883f0e62 0x336648087cf035a 0x26c04a83831921) (w 0x20cc3988b4d19b2 0x24043e781ad165e 0x20cc0d887af107e 0x24043e781ad165e))) (q (q (w 0x1f3c6cd882c8e63 0x32463d784a10842 0x3242575c69515d5 0x235454e858b03be) (w 0x20fc48085150dbe 0xee46f04c9189ee 0x1b7441d84b10c06 0x1214379877299b3)) (q (w 0x20e406b84df1c7a 0x13dc48087cf09aa 0x121471e46f3905a 0x20e43a58bf90ee2) (w 0x106c5c54d47907e 0x336441a4d678d12 0x12c4379882b1ace 0x13dc48e86dd1076))))) (q (q (q (q (w 0x20fc624883d0e62 0x2d344168c911066 0x20ec36e8c6c8de7 0x20cc39883b91a8e) (w 0x1a5471e882d1922 0x202a379c6f3107e 0x47402b89ed1692 0x34a48ec9010f9e)) (q (w 0x1ebc25081d316ae 0x1c455a816d1f5a 0x38f440586950a66 0x154213804f13da) (w 0x321c48e851300b6 0x1cc427b84d50de6 0x20cc41f89010f9e 0x26520b6c82d1922))) (q (q (w 0x3eb43d784a103a6 0x27b44058071156a 0x144c02d8055009e 0x13dc26a8c87123a) (w 0x14a2379c9010f9e 0x271c41d84af0cda 0x13dc41f89df0d5a 0x20d464888330e62)) (q (w 0x12be48087cf041a 0x1b742b9861f1cfd 0x9cc24882ce923b 0x196c32a806d0532) (w 0x12c43018bf90886 0x12bc405891d1076 0x13dc1e5883f1072 0x20d464888330e62)))) (q (q (q (w 0x83648087cf041a 0x10ba167c6dd1841 0x11444168421041a 0x12be17c8482841b) (w 0x1bcc1068bef104d 0x1cc426a882d02da 0x20cc41f8c49107a 0x20f42a085391922)) (q (w 0x20fc64888331892 0x1b545a1416d8a6a 0x34141598982841b 0x1e12379c68f0d9e) (w 0x1b0430086550922 0x20e41d08f5b06d6 0x12c434784610a6a 0x20f44168bf90a4e))) (q (q (w 0x6ec0bc81a4923b 0x2e2c0748147023a 0x1f9460c8dbb07fe 0x1b4c31886550c02) (w 0x257c5fc87af123a 0x138c41c856f0962 0x1a1423088290a6a 0x20fc106883b0d1e)) (q (w 0x1f3c41e882d02da 0x20cc0d984f71202 0x20f434286f30dae 0x14d441f89010f9e) (w 0x32a48ec16d1052 0x20d40708d110376 0x18c476786550c06 0x17c36786d10d2e)))))) (q (q (q (q (q (w 0x1ebc04d80711016 0x20ec2588fad00da 0x20a40d984f709aa 0x1f3c416883f02da) (w 0x2f024cac91d1202 0x399c162869f057e 0x26541d08f5b07ae 0x14e441684b117f2)) (q (w 0x20e441986f10366 0x247441d869d08c2 0x1f3c0b684f71052 0x36c7c742c59202) (w 0x321c4cacc5b09fe 0x27b626a85150a1a 0x1e02162c535058a 0x14d441f85150db6))) (q (q (w 0x26c02a80ce8f03 0x1ebc1788513098e 0x3c8c405811d00be 0x2d343848147029a) (w 0x20cc41681b301d2 0x1f3c26a84550f02 0x2ad60b688291202 0x271c06782f11015)) (q (w 0x322c210804f00aa 0x1f3c22587af09aa 0x11025a1c4f71202 0x222e278814b1116) (w 0x1dcc5a1882b01ae 0x11ec2378b6b106a 0x2e2c1ff8415082e 0x6cc29c882d156a)))) (q (q (q (w 0x20e416287811066 0x24043e784f709aa 0x247429a845508c2 0x172a162c16d1052) (w 0x197c1b0826d0556 0x2ad6241818f0c3e 0x1ebc4e289a91015 0xae455a809b0902)) (q (w 0xe847ad83d706d6 0x10bc31a8c6b0b32 0x1354286851309ea 0x19b434e8451107e) (w 0x24745a682c50cde 0x1e0441981b30a6a 0x20a448087cf08aa 0xbc450149c582da))) (q (q (w 0x1ebc405805f0136 0x47461c8b490296 0x20cc0d9882d138a 0x24043e784550f02) (w 0x3eb24e2c16d1052 0x271425084c71c52 0x13543c088330366 0x24043e7882d08aa)) (q (w 0x271627b816d1052 0x131432a86f11511 0x303c3654a038942 0x20ec41986f10962) (w 0x2a2428a8c649513 0x180c3f687af1406 0x20fc41689c51076 0x247429a869d09ee))))) (q (q (q (q (w 0x20d4336816d1052 0x2a224e2c2c50d12 0x280e34e883b0c06 0x202c1788051019d) (w 0x2d0c6d1805f00e2 0x1ebc04d8a03098e 0x145441981b3155a 0x20b44e2803b190e)) (q (w 0xb143368689106a 0x20fc26a84e3123a 0x1f3c0b684f71052 0x1d2c71e40519202) (w 0x14441f82c5884e 0x9f248ec4d51916 0x25401c81f90376 0x18c5ee80d71056))) (q (q (w 0x52c3d7880b00be 0x51c61c8b49002e 0x20a441981b3023a 0x209a00bc7cf105a) (w 0x1d2c71e8499144e 0x13e427a80170a26 0x14441f84d509c6 0x1a7429a890102da)) (q (w 0x6ec4f44017923a 0x10f440584a105e2 0x38f227ac421138e 0xbc43a581bb03da) (w 0x144c08e8b491016 0xc422587af09ea 0x5c5c583ff083e 0x6cc028883f09aa)))) (q (q (q (w 0x1f3c416816d1052 0x166c29a84f71202 0x5e419891d169a 0x1ebc260850715d1) (w 0x202a27cc7cf0896 0x126c4e380cf1d9e 0x130427c85130842 0x18ec225802b0f5e)) (q (w 0x38f41ff841f0062 0x19b434a86971716 0x14441f84d5002e 0x13dc48087cf105a) (w 0x24745a6859b0a6a 0x13d43d740179066 0x142c1ff841f0896 0x24745a6801709fa))) (q (q (w 0x20b4419805109aa 0x14d427b89010f9e 0x1b5437940178b36 0x222c3b9441f8d0a) (w 0x20ac1ff80d716d6 0x20e45a68d671716 0x5b441481b309aa 0x13dc48087cf105a)) (q (w 0x144a27ac6890a6a 0x20d427a813b058a 0x20cc2a08539002e 0x107c41e805109aa) (w 0x332200bc83f0a6a 0x1b6c643869518d6 0x135400b85150f02 0x1d2c41f4017907e))))))) (q (q (q (q (q (q (w 0x13d609d8c92858b 0x365c41e44f989aa 0x3e3c6b388351406 0x4740a38bdd01ae) (w 0x18c034805f09c6 0x1c4405806d0f5e 0x5c41d84b11f5a 0x20a40d984f709aa)) (q (w 0x13e45a6883f02da 0x1441628e3d1066 0x24043e78535105a 0x1e1434e86f080d3) (w 0x108424c84650d96 0x2fe429380690a26 0x138c41c88330366 0x20b427b883f09aa))) (q (q (w 0x5c41d89010f9e 0x38f4242816d1052 0x3aca034c051058a 0x143446a8a4f023a) (w 0xb1471e80690a2a 0x1f3c416805109aa 0x2fe2034c5351202 0x150429c81b30ee2)) (q (w 0x38f441e8833090a 0x19b434a868f13da 0x20b400b883b00d2 0x14d4414883f1072) (w 0x14448087cf02da 0x1462a48b8e802f 0x32c2034c2b30c95 0x17ac74940d78bae)))) (q (q (q (w 0x11ec20e42c58b2e 0x4ac48540318062 0xd6c14082a489ef 0x68227cc249054b) (w 0x6860dd8b570756 0x173c2e885970be9 0x194c210823b042a 0x17941188c1f0882)) (q (w 0x18c46aa43ab80e2 0x17961648cb70476 0x522329ce170905 0x28ac3f346fb8df6) (w 0xd723c0c7cd0bce 0x9e42cf8f870f32 0x1dfc21647998042 0xc7c19587048eff))) (q (q (w 0xacc19c488b85fa 0x247611480751217 0x3c2cb8b0b0b99 0xc9c18f49c589ba) (w 0x3a8a4e3c2fd06b6 0x165c1b488f1062a 0x136433b800b0d16 0x172a071c0e309ba)) (q (w 0x37c07189c7138a 0x10b2071c68b0b2e 0x172c19c8499026e 0x1a041b1800f0b9a) (w 0x1a2c2cb82fd01c6 0x271618b8b6e86d3 0x222c08280db11e2 0xd941af836306d2))))) (q (q (q (q (w 0xbf42cb80e30d02 0x40419140e38d16 0x9b410285b7051a 0x1a2c17e85970452) (w 0x1864034436581c6 0x9b418b86c90b6e 0x247419c83350d02 0x1a2c17e80db01be)) (q (w 0x172c2e6849901c6 0xc8a06fc59706ca 0x1a2c10285b7051a 0x9b4099891c851b) (w 0x165c07180df051a 0x138456c40df85fa 0x186422c832304da 0x8242db842d16de))) (q (q (w 0x16d2071c68b0012 0x185477f81451d3e 0x10a448e864b1312 0x8ac2e685cb00b2) (w 0x165c3bc868b05fa 0x17320a2c0df0fea 0x8a403a8643085a 0x8245b783231312)) (q (w 0xbf42cb81450012 0xe1c13641458d16 0x106414683230c5a 0x38c2dd85b716de) (w 0x1d411583f90412 0xbf42cb85cb0b92 0x3922071c0df0d16 0x19044b080e51312)))) (q (q (q (w 0x1de40a288cd0d1e 0x38c34582fd0b2e 0x16dc104841c81cb 0x138422a862d130e) (w 0xbf42cb89b90d02 0x18d407280df0d16 0x2dbc14640e581c6 0x1a2c17e8597040a)) (q (w 0x51407288b8828b 0x24746dc85cc81cb 0x165c07282290c86 0x30ba071c0e305fa) (w 0x3f6c00840e58d16 0xd8c34084d71eb2 0x171c21680590672 0x394136868b05fa))) (q (q (w 0x18dc0718597088e 0xcfc5f387d486cb 0x1e341fd85e713b2 0x165c0f282090f2a) (w 0xda611582150d16 0x1de62dd8a2107ed 0x33e41b4832b0fe5 0xd942e6822b0ef2)) (q (w 0x39434582fd01be 0xd960718597088e 0x8ac1fc82090ef1 0x1a2c2cb85cb0b92) (w 0x3efa1b4c0e301be 0x1a2c3bc84478412 0xa3427785ba8ef3 0x1b244b08681040a)))))) (q (q (q (q (q (w 0x16448e833914ea 0x165c3bc822b0b9a 0x38c06f868b05fa 0x38e1b4836506d2) (w 0xa362cb80df0ef1 0x37fa1b2c07118dd 0x18dc31643698856 0xc8c2db800d070e)) (q (w 0xfdc01a844d0832 0x3e3a277c68b0b2e 0x25f427785bb0412 0x1724114814504da) (w 0x37c34582fd0b9a 0x165c0718369051a 0x2504358862c89df 0x136c13686810452))) (q (q (w 0x1064191800d12fa 0x8242dd85b716de 0x1a2c17e814507f2 0x165c1b4828d01be) (w 0x37e07184ef084a 0x189431089610d35 0x39ba071c45506c6 0x24da0a2c5bd040a)) (q (w 0x136c4d2428d862e 0x3420c856a862f 0x1faa277c68b0412 0xffc44b882506ca) (w 0xce44668621028a 0x4dc26e8013067e 0xc5c2778f8f15fa 0x17ac34582fd0b2e)))) (q (q (q (w 0x10ac06f85c50842 0x8147544145884a 0x5a434d89610ad7 0x40438283390d02) (w 0xbf42cb813709ba 0x39bc60341698d16 0x44c316c323072e 0xbf40b483f90412)) (q (w 0x10ac06f85c50d16 0x1ea20b4c14508aa 0x16f2358c7d70f02 0x2abc01a87059966) (w 0x2bf475d8209159a 0x17a434582fd0b2e 0x39ba3c0c0df0b8a 0xd43164795872e))) (q (q (w 0xbf42cb82090b7a 0x18b606f85c50d16 0x13747e0828d0b79 0x165c3168f8f083a) (w 0x1e04215868b05fa 0x1642146c14502d2 0x18b6250843913e2 0x32cc19181011ae5)) (q (w 0xbf40b4828d0b5e 0x10ac06f85e90d16 0x2bf47c74145828a 0xcfc7628eba82d3) (w 0x1a6a146c2fd1a6a 0xbf4502896112b6 0x36c6b945af86c6 0x11645d886810b5e))))) (q (q (q (q (w 0xcc45388335085a 0x171434582fd0b2e 0x3322d7c14501be 0x1bc4018802b0392) (w 0xadc36885bd011e 0xe6c4fa869b1966 0x824089832306be 0x1164228868b07f2)) (q (w 0x16421684930936 0xc541cd87048937 0x2e743ed47058d16 0x21841648781902e) (w 0x222e2f585d3102e 0x79448ec7050645 0x2c06d841d1116 0x11645d886810936))) (q (q (w 0xca402c842d08a2 0x17ac34582fd0b2e 0x17a42e2828d0b82 0x16bc19d814501be) (w 0x1a2c080891c8937 0x3c2168451083a 0xa3c067400b8016 0x1ab473784a10506)) (q (w 0x21844438f230f76 0xce421088170fb6 0x15402780e90936 0xcec005811307f2) (w 0x171414681450b5e 0x165c17e85d30bd6 0x221a005c0df0bd2 0xffc40b87db06ca)))) (q (q (q (w 0x1084345800b0b7a 0x17ac2e2828d028a 0xc8a005c59701be 0xce4345800b0f2a) (w 0xbf406f85c50936 0x2c0f2888a8017 0x171414685af0676 0x51445a814501be)) (q (w 0xfe2005c0df0bd2 0x39bc19c80590266 0x51617e8209040a 0x4cc1fc841b0e09) (w 0xce402c842d08a2 0xbf42cb83c10662 0x37c2f485c50016 0x5145bc428d93ea))) (q (q (w 0x37c2e2868b05fa 0x16f2146c28d0016 0x11f40064145828a 0x1a2c6b38f9b0a56) (w 0x105407181448937 0x4dc67e83391f82 0x28b4340849b07f2 0xa34215842509aa)) (q (w 0xbf42cb85c50016 0x144a005c0df0d16 0x38e26a800b026e 0xc8c357847d1965) (w 0x1a2c6b382091f36 0xa3609f8512828b 0x3e3a0a2c1190289 0x1a04146814501c6)))))))) (q (q (q (q (q (q (q (w 0x1a2c17e859709aa 0x38e00580df0bd2 0x1a2c10283990645 0xf84114890a828b) (w 0xa3600582fd04da 0x41417e8fc30ad6 0x52a082c5970d16 0x2b3c1f0449b941e)) (q (w 0x28141bf89f30a57 0x1a2c17e833b17b6 0x14ac13645af8016 0x4cc08246af86be) (w 0x1c1634b8a60820b 0x15ae34582fd0ad5 0x140c677813907ed 0xa3434d8af708aa))) (q (q (w 0x165c17e8681020a 0x4e422b43f78d16 0x192c19183390412 0xfdc135835f06c6) (w 0x37c2f485d10e0a 0xbf434081050016 0xc8a1b1c68b0b2e 0x8ac1f0835f088e)) (q (w 0x37c2b583630b86 0xbf434081050016 0xd8e19f868b0b2e 0x3d6412d85610a05) (w 0x5141f0826d0c86 0x2c1b186910d26 0x165c17e868101c6 0x1abc18f43638d16)))) (q (q (q (w 0x165c3408363140a 0xd8e005868b05fa 0x13f429081bf1add 0x1bac659856308e6) (w 0x13bc7a7875c87ef 0x1a2c18a85bd07ee 0x1b021fbc4d71eb2 0x8247c644478ac2)) (q (w 0x190c19f83f70646 0xa341368641159e 0x1a2c17e859707c2 0x38c00580df0bd2) (w 0x22d21f0c363020a 0x343a1fbc8171bbe 0x3e622b5c68b040a 0x1744349c64b12c2))) (q (q (w 0x37c2f482fd0456 0xf8413584510016 0x16bc2cb84150ad6 0x8241c283228d37) (w 0xd8c1f0869b07f6 0x41434582fd0b5e 0xd8e2cb84150ad6 0x1a4e17e826b0d25)) (q (w 0x174434981390519 0xd8c08c84530456 0x41400580df0bd2 0x165c20a856b08a2) (w 0x1a4e4b0806886c7 0xea44f9820516fd 0x3484034469b8d16 0x18fc45c46af8022))))) (q (q (q (q (w 0x17a434582fd0d5e 0x165c11585d106c6 0x3e6406f80e30016 0x4b456440e385fa) (w 0x188c1c383e08d5f 0x3e6c67785af0646 0x3efc08c8d350412 0xbf42cb836301c6)) (q (w 0x1a6a071c1050d16 0xbf419d8f57159e 0x2c2cb822b0ba2 0x23c4569869a820b) (w 0xe2c29543638676 0x3efc557837f13e6 0x16bc082836301b6 0x2c34582fd0676))) (q (q (w 0xd8e0898fbe820b 0xdfe17e813d1592 0x3efc1c3c13f1591 0xdfe17e837f159a) (w 0x17a417e8ccf11d1 0x79438143e181be 0xbf410a82290472 0xca41f0452b80e2)) (q (w 0x1a2c17e852b180e 0xcfc3f385d3116a 0x17a444985eb1042 0x14d45b243e181be) (w 0x8ac27485d1199e 0x230c76081131f7e 0x4f40a681ad0366 0x1f9c03883e101d2)))) (q (q (q (w 0xbf42cb837f067e 0x41443688b50016 0x229444985eb1042 0xdfe06f85e901c6) (w 0x4dc1f0c4dd0a25 0x17a445a837f0a57 0x27d21bfc00b01be 0xc8c2e883390566)) (q (w 0x1e044dd81e5042a 0xb2417e83e10fb6 0x48c4cb45af8266 0x1a2c2cb85af067e) (w 0x2c06f85eb0ba6 0x1abc7df45af86fe 0x1a6e17e8d35067e 0x7947df813f0f01))) (q (q (w 0x1a2c17e8321159a 0x1eec1cb82a68d5f 0xac5a581ad027a 0xc8c2de836b0062) (w 0x18047cc8fbf0412 0x18c465b86570942 0x1abc19583290ba2 0x38c00582fd0b2e)) (q (w 0x1a2c51582c9020a 0x17ac1bf85e90ba6 0xa9e2d7869b01be 0x3da42e886930671) (w 0x8dc7df805f042a 0x7941048205047a 0x17a42e982fd0b2e 0xa32349c00b01be)))))) (q (q (q (q (q (w 0xc8c1c2c385072e 0x16bc15386938d26 0xdfc164868b05fa 0x1a2c17e8692854f) (w 0x1a4e1b58b4a8b5f 0x221c164813d0b5d 0x2c15388870a56 0x2c29542a786fe)) (q (w 0x170c115839e8b5f 0xbf414689610672 0x2094357c0df0bd6 0xbf41c28323040a) (w 0x4f406f85eb0d16 0x37c2f582a7102e 0x85466788a8854f 0xb2444287d91376))) (q (q (w 0xf4c5e48dd88e07 0xce431883a10cae 0xbf44dd82150ba2 0x2f241e947058592) (w 0xce431883a10cae 0x1fa473b822b0ba2 0xb2407482fd0e0a 0x8ac66788968e0b)) (q (w 0x1c1408081131f7e 0x1a6a381c2fd0e06 0x284c2b5470581fa 0x2c54357863f1c96) (w 0x30fc11585d1104a 0x165c3818815102e 0xdfc071800b0ba6 0x1c1407480df0bd6)))) (q (q (q (w 0x4f440b46af854e 0x1c409e88868e07 0x39da3aec11d0292 0x3a43ae87db027e) (w 0xa9c38286af0e06 0x2182153c0df0bd6 0x1cb2357c105027a 0x3efc146803b06ae)) (q (w 0x174c0f28209040a 0xbf42d7832301be 0x1c443088690d16 0x17ac407885d070a) (w 0x4141bf86af01be 0x4041b1428d854e 0xa346eb822b06af 0xa3615386af020a))) (q (q (w 0xd8e19f8705132d 0xa9c357828d0fa6 0x2e1a146c1050d16 0x221c16482110736) (w 0x1d74153c0e9116a 0x205c3ed868b05fa 0x1a6c09e838590c2 0x41406f85eb0bd2)) (q (w 0x48c1c245af851a 0x17ac2f485af026e 0xe16146810501be 0x22ac250855f0b19) (w 0x1c40d681b30bca 0xa9c45a88870e12 0x218417e851f0fb6 0x1a2c1b142a7902e))))) (q (q (q (q (w 0xf841534363870a 0x38c082838506c6 0x174c2f485eb0016 0x165c345828d01be) (w 0x174403483388b5f 0xc5c2778fbf0456 0x4141c28363054e 0x17a42f5800b01c6)) (q (w 0x1a2c14680df0ba6 0x1a62d7859705fa 0xc5e35d85810d81 0x262418b86231cdd) (w 0xbf42e186430672 0x1a428885130cee 0xa341c28363054e 0x1a2c2f480e3020a))) (q (q (w 0x17ac2e9800b0b2e 0x2b5c58145c381be 0x1abe403823b0d37 0x33e05784bf019d) (w 0x203c3e68f230f59 0x9c06786af1026 0xc8c17a80e9005a 0x3efc18b82090c46)) (q (w 0x854114822b1312 0x144433b85c30ba2 0xe141b182a70a26 0x17ac00580e3020a) (w 0xa3406f85d30bd2 0x16bc2cb82fd0d16 0xd5c191402d80d2 0x8ac4c48fbf0412)))) (q (q (q (w 0x148c37685d10452 0xd8c1538069005a 0x2c0718105070a 0x37c2e985e90bd6) (w 0x165c17e868b051a 0x381c291402d8b5e 0xa9c016868f0a22 0x414146838506c6)) (q (w 0x17a42f5800b01c6 0x165c34580df0ba6 0x11dc77386b68017 0x1a0c36386f30d76) (w 0x111a016c6210d1e 0x10ac2708f4f1dce 0x2584162802d0ba2 0x2c2cb88cd0672))) (q (q (w 0x188434786830456 0xc5c223851c805b 0x147423b88ca80d3 0x1a47738f4f0b7a) (w 0x165c1e18961058a 0x188434786830016 0x1704750851c819f 0x1a0c2cb85b71e9e)) (q (w 0x1a3c03440df8c42 0x3b9c1428f7c81c7 0x10ac06780df01c6 0x1884341800b0b2e) (w 0x1a3c2898068819f 0xc0c0678a61073a 0x8ac2cb802d0cfe 0xb600886210d06))))))) (q (q (q (q (w 0x4fc28f8cdd0a41 0x44310802d025a 0x333c1e28e44805b 0x1a62aa84830b0e) (w 0x8ac034840b0a41 0x1a242cb85bd19da 0xfaa034ccf90016 0xce2067c3430766)) (q (w 0x4206fc6810d92 0x381417c40e38ac6 0x1a428d80e30906 0x1a247ac85bd19da) (w 0x165c67c80110016 0x1a67df81390456 0x19fc1a185130a3d 0x38e1d98339066e))) (q (q (w 0x147c1aa896d0a25 0x22dc7ef8860820b 0x20c4146c8b5102e 0xcdc4b683a10a26) (w 0x1eea153c22b01c6 0x22d44308cb11822 0xb162b78d0d1236 0x273c29f8c110f79)) (q (w 0x3bc4a642f59962 0x14fc48784e9003e 0x34fc461401f9236 0xec1ba801f05ea) (w 0x2c8c462401f88c2 0xbd64738823112a 0x20b44058b231065 0x7e17a801f1076)))) (q (q (q (w 0x37543388ee70b79 0x1ecc289809b1f46 0x218c74682b9152a 0x7c407886d10ba) (w 0x5540a882c50a3a 0x174c2cd82a702a6 0x38c08285d10c62 0x8ac67c85970b9a)) (q (w 0x1ee200fc00b1f7e 0x229442f8cb11c0a 0x38c082801f110a 0x44005813900d2) (w 0x17342e98cf9005a 0x8ac2cb85d10c62 0xc0c7cc401f9f7e 0x7c312826d12c2))) (q (w 0x8ac2cb85d10c82 0x16d200fcfbf0022 0x9b428f86251eb2 0x19cc18185c10c82) (w 0x1b7c79283390d9a 0x34c5970766 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1842018980395655174),(2,138554573168781),(3,1026920227352682521),(5,127008962437301),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,657604719426961424),(11,968391029953372212),(15,347127895785034441084821769665597970464900),(17,477416199010238508),(18,66498889919009148279898245),(22,347130055780527591573115238343822105698436),(24,14228693133),(25,17047003220),(31,161631296610313),(33,631424986680888422989613564071),(40,8302030245798761365556),(51,238713322386694149),(52,1563318327325108350971122071189266749623037841984296517782),(53,139103321989303),(58,8781695141208258961583),(70,92369178460297),(71,1080969475564830864),(72,990895282853150733),(73,3099287204209620992004),(82,106115020169364),(93,1148550409084133557),(94,563000535318634528),(97,140203706310846),(98,121510062096436),(99,77078245453459831821435034),(100,720660612842135687),(103,77076142290422408846508185),(107,4169459612147606102033),(110,87970930647182),(111,5172618635912003819832648765063318),(112,8523427204580276338740),(114,8892375604550803300525),(115,1035948325315731662),(144,9445881502405955821775),(162,9335083925129450070164),(174,1148557008569901247),(180,7932928714642998476932),(181,59927746158624),(182,7933059324530689548340),(183,968376736168444051),(193,9408979022453853921468),(201,1044962122512515238),(208,869292044929081486),(240,1148557009375518910),(241,116561924366501),(244,3837377666631099293704),(246,8892262985418631422092),(247,55528894136325),(248,10773132750418941878276),(249,10773348923201055662084),(250,10773348927599370608644),(262,1148557009375371469),(264,328789163828871193),(265,831929559901807477600748306448),(268,633901773675297423283573186764),(270,7932991757339790999687),(281,68725181653069),(289,990910129817165977),(290,1071984270166614182),(298,1148557009375469775),(299,139104395829441),(300,30225543832836829366861830),(301,119861130412236),(302,9408979022454189686972),(303,107),(304,37782769240639187515318308),(305,1031427681043259561),(307,72544146377521985036869703),(308,633898146676441616215547707565),(310,12483674284),(312,752701396022308423322078347280),(313,68726255132717),(314,14765203603),(318,623988277804270929959900577932),(325,139647976636440),(326,76171182036752903239614517),(330,31435797881075160882421785),(338,12819341489),(340,1144046262788145329),(344,118761685328007),(346,1040455773099253903),(353,4169450593403479105577),(359,1148550411634352318),(361,140204713058485),(365,8117436684477802881164),(367,1085469776657350801),(377,9445818439365111021713),(380,131956429430928),(381,77380661335251488196714671),(396,14905446628855839596585),(397,846777897163456660),(402,17114734785),(406,968382783818195111),(421,101715093651496),(422,106115288473640),(427,12147925126),(430,11953940565911451246596),(434,328801260268757017),(435,3911142141423495266380),(436,8560329705974398378119),(445,563003286044188704),(447,9298199470569900384368),(448,1148541612991119529),(449,968372886065676340),(451,8523364137141049639047),(452,16980091054),(463,9408911437118798356614),(465,21341143103),(466,1581247),(467,1148557009375125685),(468,106115691372716),(469,4868367634154736289603380865998873),(470,1148557009375207613),(471,1842018978516606982),(484,76773873915005706760798350),(493,9408978994412750373017),(494,124809067028678),(495,1144032515134251140),(496,118210788769939),(498,55528894308372),(506,604186074354943536044874989709),(507,72543445140003214535737352),(508,109411205955716),(509,116008275722372),(510,8560329682331811217561),(513,3837377684225433083936),(516,3837377671030823395333),(517,118211795796118),(518,563003285440167968),(519,1026940575633997924),(520,10810242428942808555524),(526,116561924366468),(527,1148557009375428821),(534,117661570228358),(535,126457663250566),(536,1035947224662728838),(538,307043285808320561773151920201),(548,117110941868213),(549,3837359656632179695633),(550,108312969494662),(551,1837526928123871308),(553,112709740839044),(555,113809252466820),(557,77078319244940828349309135),(558,120406322233476),(559,564568365877355874538238672920),(561,9002997515050207035540),(562,468425493705203782),(564,4612194985665198825513),(581,508966138500735024),(587,7637744768020833730696),(589,6198754567247072796694),(595,1148557009375109293),(596,752158315127275528),(598,34156065546254697680740425),(599,594282553745472044725884289164),(604,123709353918617),(605,277330608876325199904686833680),(616,126459138875433),(617,15053020599040051159118),(623,137453719216275),(624,981902380739747986),(631,76473007717344430653874309),(632,1787969185918369801),(633,4949492321115697447272464794386473),(634,118211594543239),(635,7969961819877632319624),(636,57733181584613656612864136),(638,990910679573102740),(642,9261364524272049627284),(647,73752777004220178804973716),(660,1148555360108077249),(661,118210789040275),(663,118211795673241),(674,77077913376038260135559344),(693,8449626711987857039533),(694,9335151509363248971948),(697,140203907358892),(698,10805116944),(699,563003286044188752),(706,140204712960193),(714,515036255277526834930159779856),(716,77078319285472674971123902),(723,9335137996365679403184),(725,532377689335526381674998005785),(726,9334876759545986842757),(728,547233879785268486219259510917),(729,121510330744965),(732,1062977070777794724),(735,140754603065555),(754,4685796227187290363319218031894536),(760,9408924968811891458255),(765,1135037413527748780),(766,9408663730893022765206),(767,9999712309),(771,76169668998371457118838809),(772,68727060734029),(774,68726255427661),(775,328784215422476295),(776,13429734148748914294828),(777,990910129817288885),(788,1135039063399366828),(789,1080994217999302828),(790,633893310308400247778253676564),(791,1148524020133961878),(793,201218077605934),(803,1144046262788341934),(804,1080995317645107374),(805,1144046262788145326),(806,4888645092304779248445423617441966),(809,40546241087151246336802813209816236200),(814,140204713058511),(841,851242456342405152),(845,1080969473349263401),(853,77682819061743790233108658),(854,3837283095438648746009),(856,73753330465064444088156184),(858,5213205739551393018564695593222312),(862,1085494519158989007),(863,1153060608667254972),(865,46733271146521),(882,1139534415212847257),(886,1076479072627450006),(889,1153061709319930076),(890,104464343285907),(891,216055242866692),(892,218254266122244),(893,6198790635076284760084),(894,1751958533056086060),(895,1824004580007124998),(896,382828510462550021),(900,328785314934104084),(901,1013429225250824244),(902,9408924972660920164535),(903,8781690634858913194150),(904,3318037),(905,3350805),(906,981897982156210240),(908,752191854459822088),(909,7674638256168252850309),(910,1153060608666992819),(911,3318049),(913,3219749),(914,3252517),(916,3350821),(917,31433584105133885452500996),(919,3285287),(920,66498853138129135298052129),(921,1031425482020004013),(922,73752887684684622807072900),(923,1751958535203831884),(924,1783483730447679532),(925,436895898468458528),(926,1819512527466643500),(927,1842030525603495980),(929,18610672678221916912980718385530798089),(930,1035947775090065607),(931,626465669999504546960073957460),(932,3350833),(933,17114554581),(934,563003285440143392),(936,604183656060532902276514807956),(937,118761685434439),(938,968380035508920474),(939,9445881514501724758214),(940,140754603090092),(943,7674566194725924208775),(944,1148536116640940215),(945,3252549),(946,123151745187864),(948,8449622214436684669076),(949,3252551),(951,1824016129241759820),(952,477433793344028748),(953,1783483732595425356),(954,1148536114828992690),(955,3187055),(956,70126147164364877029589126),(957,14295687315),(958,4612194982366664065072),(959,9408965495159814340742),(961,3318097),(962,37480611536681379847323724),(964,279807093786803707335433388108),(965,132504104681649),(966,756685010740740136),(967,17114710203),(968,1026900988382969956),(972,4132561611055247695909),(974,9408884439714182652111),(975,436900845800923153),(976,4095654608808867905580),(977,1134987379439861884),(978,139647775719556),(979,7932924208295330545833),(981,1139510773430485092),(986,8523251547150365327510),(993,8449568153646822473861),(997,1040449722765156487),(1002,684627416702812184),(1010,626471413208899039531325980860),(1014,4612194980715517452305),(1015,631425893449098665299034153170),(1016,3726625152843020312601),(1017,959367887847833774),(1018,117657543164036),(1019,1148550411634647175),(1020,9408924951217289207968),(1021,139102516609205),(1022,68723033874473),(1023,66498779337642041847226502),(1024,1148541612991111321),(1025,563012080190726176),(1026,15436415081),(1027,83572547723273),(1028,118210386124864),(1032,100065357119620),(1045,810728206269186100),(1057,126453636186244),(1065,454910296507981865),(1069,1008886589873487968),(1077,9261364504478491115668),(1081,508946894631018513),(1082,3984965149812410720297),(1083,55529364168745),(1084,15301681193),(1085,604183654732200676539210301577),(1086,8301732974134400450693),(1087,77380144857964065217847501),(1088,9445881522747994710199),(1089,8302025743848468381841),(1096,8560329699925943435414),(1105,140199880671404),(1113,1135007168165814357),(1120,1008926177124515936),(1130,123709488275654),(1136,8523368657784918950023),(1138,7969952812678377578646),(1142,382835107532316694),(1143,101167217877125),(1144,855785096552554646),(1145,846777897163497605),(1146,77077323026176458423279776),(1147,123709488275637),(1148,1031430429688086681),(1149,633901773527669425848832401556),(1150,633901773675301922483341869216),(1151,9371810785588281720979),(1152,14430150809),(1153,846776246486589580),(1154,10268893316),(1155,8302007711854148894856),(1156,12953575596),(1158,9408979022452780179644),(1159,68725986992196),(1160,990898033108418612),(1161,9408852908468805836953),(1162,1148541614803321025),(1163,8302007727797067497608),(1164,1153061708514517164),(1165,119307280056392),(1167,1148519072331514006),(1168,1148519072331612310),(1169,101715093749800),(1170,101709120864280),(1171,9445881522748867313852),(1172,77380586962747860722294825),(1173,9408979022453115945148),(1174,106115355779241),(1175,84672664223886),(1176,105015239254048),(1177,42041906573270440252408935167459459104),(1178,9445872508951536042172),(1179,968374535534575763),(1180,118209782317201),(1181,32039854985043497118449708),(1182,9445602264933595545753),(1183,139100570427539),(1184,8892375605650314879142),(1185,9445881489759491457177),(1186,72544293960510362747142292),(1187,633901773527669423098173849748),(1188,1153060609606820021),(1189,118761685827763),(1191,105015844151461),(1192,9445872508950931939516),(1193,1153060609002676412),(1194,945853788350218387),(1195,945856537129287827),(1196,8781695141206178586793),(1198,140204713033953),(1199,626473226744648405331644784657),(1200,140200551833772),(1201,8412399913481976782872),(1202,968380035106267314),(1203,963858841211764800),(1204,88520954478656),(1205,1153060607592603709),(1206,950360688727212182),(1207,1139534415481462938),(1208,9445872500154570506445),(1209,1148557008301629628),(1210,1153060608667254963),(1211,563012082607030332),(1212,508942496047505425),(1213,7969822190145161461893),(1215,743151116342337574),(1216,9408924968811890999441),(1217,140754603188462),(1218,76472970819332340091977876),(1220,139100905971886),(1221,9002970490152766119957),(1222,73752924623199417563848764),(1223,140203706007731),(1224,16980336855),(1225,9335097462319832735908),(1226,604181238061306209629874872454),(1227,9002839870919159234708),(1228,9224471039422762541239),(1229,9003029041897000100023),(1230,9003074085041039228997),(1231,3837377660034230853670),(1232,4169419059958408093734),(1233,1080922741421121609),(1235,11073396756),(1236,436884902143926289),(1237,9445818439364708327584),(1238,1026926273861558336),(1239,1080989267109322861),(1240,508960090381426720),(1241,9445881484811622039724),(1242,9445818464106941382829),(1243,972895726811005060),(1244,140204578291884),(1245,4169292949822187552793),(1246,140753663172792),(1247,83015275585544),(1248,55531511914569),(1249,15905824860),(1250,604184865318429938478315118741),(1252,140200283209878),(1253,123709487997081),(1254,1026919676791791668),(1255,68725651284021),(1256,8892402627796626964589),(1257,125356540076101),(1258,9408668240540568223894),(1259,9002857885867559002276),(1261,9408924972111030304974),(1262,4169401049959085973512),(1263,4169401049959085973529),(1264,968372887475068980),(1265,121510263562405),(1266,8855193813449733382184),(1267,7969714099905612546181),(1269,7084360464604760604712),(1271,4169432588350818664516),(1274,12685058222),(1275,140750374273088),(1276,4169419070955336572998),(1277,15302197353),(1278,137453652058322),(1279,140202498285778),(1280,73753035317191154129543332),(1282,9002839869819446468756),(1283,46732801245209),(1284,8707709976289488437393),(1285,79172421296209),(1286,8117414157133347430533),(1287,756683907134595081),(1288,9335097462319832473764),(1289,13221142548),(1290,4949472500775113761823840770670740),(1291,77379554481079016473493656),(1292,4949482415780776796520441406890021),(1293,1153061709319880894),(1294,117660697501712),(1295,42540468498608801422045945225526116496),(1296,8560320698775009263749),(1297,68727060865116),(1298,990898033511268492),(1299,140204511707319),(1300,864790092891127915),(1301,4949502223727066353885304951480337),(1302,959376134184804486),(1303,990909028627644563),(1304,7674638263316085088398),(1305,72845455256526777146785932),(1306,1031445275444158597),(1307,9003002017000365522965),(1308,3726571094801937383449),(1309,3837359658831538552840),(1310,113260906021007),(1311,1040437078246555688),(1312,594278926303732231058777817224),(1313,594278926303732227210487120008),(1314,1139529467276443801),(1315,9999974485),(1316,118761685950614),(1317,292766963879583761),(1318,532377689335602942867589439496),(1319,8302025743848468701344),(1320,9002984003701568995476),(1321,9445818464106941358256),(1322,3837251556495415623705),(1323,138550613057660),(1324,4169432575156477370376),(1325,1148531716178313370),(1326,8892267488468502978696),(1327,8117414164280642797713),(1328,77077544414117043620905126),(1329,7932910683750807928884),(1330,120411020517574),(1331,1153061709118185655),(1332,138546787024920),(1333,12953559214),(1334,1026926273861517332),(1335,562985690770808864),(1336,896317493198864519),(1337,55617266090229096805867612),(1339,604183958513357732669514055828),(1340,88515048620080),(1341,8560113501852780404871),(1342,9445602261634724921489),(1343,9445818456959042052256),(1344,9445818456959042035872),(1345,1153045214363582624),(1346,68727060865084),(1347,1071983720074371111),(1349,4612194982366663966756),(1350,70126220951332925597876375),(1351,7969822190145161576581),(1352,1139511872942538905),(1353,4169432575156343152648),(1355,1040457422433755271),(1356,1144032513120985220),(1357,9445602264933327028384),(1358,9445746394414785495092),(1359,1126004373065261234),(1360,9408708773487305965734),(1361,123709488275606),(1362,846777897163235461),(1363,846777897162416149),(1364,1148555359034024119),(1365,15435898921),(1367,9002857885867424759941),(1368,9445872513900143747260),(1369,1044962122310688903),(1371,72544330876519807509135526),(1372,73753035317191151377784965),(1373,70126147101303487600173225),(1374,631425591586632693458822234302),(1375,123615801330886872341291014),(1376,1085494519158849702),(1377,58337164770978216925053064),(1378,508966136420106257),(1379,77380513590157164810723488),(1381,824253300547436689),(1383,1076461478293684399),(1384,77380661434328480975610037),(1385,828762948898250902),(1386,140204511314031),(1389,828762948495474838),(1390,77378373727311667563593878),(1391,9408668240540769550486),(1392,72846082459336082153635976),(1393,8117414159882596286597),(1394,604172774547398091968487817364),(1395,140200014946457),(1397,9445881515601102069966),(1398,9408979020254428274894),(1399,6494006103054195196039),(1400,1139534415213011092),(1401,140202833617080),(1402,77380587606848379209392302),(1404,139653278244933),(1405,1153061708312854707),(1406,968375087236694163),(1407,604184865318429917036764512392),(1408,1040450275608019076),(1410,1153061708514181292),(1411,16106987561),(1412,508960088569397265),(1414,9261364533069014925476),(1415,1148557008704381135),(1416,1135032458745126981),(1417,127008090284164),(1418,120410953269398),(1419,17047519337),(1420,16107995241),(1421,15302312041),(1422,1080989269122424916),(1423,63777626210742464689619076),(1424,9445818456959310561487),(1426,104463873523854),(1427,125356406022196),(1428,138553766936681),(1429,1148550409084076093),(1430,9408924972110828724393),(1431,68010010412647421767319604),(1432,68723839246356),(1433,17114325164),(1434,68725584339012),(1435,1148536114828992693),(1436,4361173682034490242070852326752391),(1437,4169401060404647960601),(1438,7047444454062500708488),(1439,8117490733720645304465),(1440,4169432588350818648072),(1442,508960090381459488),(1443,140754603188414),(1444,328785314934104086),(1445,508942496047636512),(1446,959365686676734004),(1447,65289927187903518518485139),(1448,77380661434362020106969276),(1449,8892267488468502978700),(1450,66498890031626629103747220),(1451,106115355779217),(1452,118210453495989),(1453,131948576833633),(1454,68009936535594184767242373),(1455,508960089911697440),(1456,12645591728132),(1457,6493974569610130817159),(1459,1148550408278778001),(1460,869299193969549462),(1461,3837359659931050475552),(1462,436884902009708561),(1463,73753035317191154599231637),(1464,7674741838959682355335),(1465,14429888659),(1466,869296994879152144),(1467,68916889244808477129744544),(1469,95119098388615),(1470,53332421550148),(1472,9408884439712303341743),(1473,140754603188407),(1474,17114833089),(1476,277331515718200808123054522372),(1477,9003002018100078477460),(1478,9003096602489420095684),(1480,37480611545690228369506380),(1481,10805051408),(1482,896273505820680260),(1483,68916593948261413080694809),(1484,562985691710398512),(1485,1139548160517644476),(1487,1148555359436652719),(1488,8265109735504090431638),(1489,88255422209536210590040068),(1490,140204712665271),(1491,1067415241476603984),(1492,68726725025845),(1493,6612345335768279050617471615139881),(1494,1040455223410622617),(1495,131407076188294),(1497,8080394564897625735302),(1498,9445872513900143747292),(1499,8265109735503285125270),(1500,864753257372328000),(1501,591805162509604251737825411222),(1502,1085491220020068545),(1503,1080943082923106385),(1505,140204713058487),(1506,1153061705292939440),(1507,986405427121127564),(1509,1139543212379906212),(1510,9335178535360133865660),(1511,855786745887121574),(1512,1153054010859167904),(1513,3837215523849904463880),(1514,77077323003654061233012889),(1515,3837377677628094857224),(1516,7932924209393097015348),(1519,140204713058542),(1520,140204713058535),(1521,5192853996841621562766689026252852),(1522,1153061709319905511),(1524,123709488251033),(1525,563012082606809141),(1526,972895731106373785),(1527,118211594469559),(1528,131404995559591),(1529,140204713058494),(1530,1148557008704118973),(1531,9298127387684947132540),(1532,508960090515644448),(1533,77682892830712283832778942),(1534,7010550965915685666961),(1535,508960090381033489),(1536,8389484636),(1537,50780529785106249844572200),(1538,20605184100368234123130370946324545540),(1539,968378385771675814),(1540,68725651284027),(1541,1139534415213011140),(1542,972878684850626695),(1543,1076422440597127248),(1544,7305658333200229924999),(1545,9445746396615620690065),(1546,141295566585920),(1547,9408807865323961450646),(1549,7969822190145161560199),(1550,9408879915220948369577),(1551,3837283095438514528281),(1553,7674638263316085088392),(1554,76473782494107423842164917),(1555,8117553797861740028052),(1556,121502813560905),(1557,9335137992514435580052),(1558,37886811428492233440982372511692529737),(1560,16107503721),(1561,756688860038086696),(1562,9003096605238333579428),(1563,6789122479188201316485),(1564,436889297707253777),(1565,824251100920053800),(1566,972895731307823254),(1568,1013394588621217934),(1569,69520245219352135872135336),(1570,470472832268330705502861557768),(1571,454907547729051716),(1572,140204712829121),(1573,5192928284428424143503154749046957),(1574,1319612970976264268),(1575,7121298999747664085137),(1576,123709555318929),(1577,4169432575156343218193),(1578,1148557009375502524),(1579,1031425481885761669),(1580,52232909922324),(1581,9003002018649834406021),(1582,1013429776952729733),(1583,140204712927415),(1584,1153061708514181295),(1585,1153061704084750486),(1586,1013430876934635665),(1587,1022438075987951764),(1588,1139543211977179281),(1589,1153061709118578919),(1590,1153061708514320574),(1592,139104060448961),(1593,7969862735735947444372),(1594,9408879933364501004454),(1595,61662227373830001464057908),(1596,7859069662060277170216),(1597,9335065929974743187604),(1598,9002984002601856114836),(1599,1040450275608510671),(1600,8781690634858912858247),(1601,1148541614803255489),(1602,15436669071),(1603,118761685926023),(1604,972895730904801415),(1606,9335137996365948010660),(1607,140752589652184),(1610,139102651064473),(1611,932349587208978567),(1612,138003206561927),(1613,631425893818105593370267353236),(1614,968373436022988947),(1615,9003002018649833898131),(1616,77380144857966262831538351),(1617,2535563674272304291895293711007748),(1618,9003051565391419875492),(1619,1153061706366836926),(1620,1787975784867209222),(1621,71939646596753318401589398),(1622,123709555343565),(1623,4169459613796873404433),(1624,4169459613796873543697),(1625,1135039063399170237),(1626,120411020517511),(1627,4169459613797343305769),(1628,1071983720276615337),(1629,8892253978219376681096),(1630,1026938374059368485),(1631,128108541542441),(1632,77380661380308926557970608),(1633,8486475169637500305542),(1634,824256599484973119),(1635,120411020517526),(1637,69823915520293541906776200),(1638,8302007711856162185364),(1639,1148518522240155798),(1640,1148533915738488982),(1641,9335137994716412084412),(1642,1148557009375502556),(1643,7674638256168252833927),(1645,81915294171144),(1647,1153045214430625945),(1648,1040432131384615062),(1649,7859141737249454194841),(1650,68010047315137820840108168),(1651,8449437548707872800916),(1652,8301863595016805597320),(1653,3910970977696532979718),(1654,98967322140813),(1656,9408911438769072423062),(1657,4612122903329531928601),(1658,9408924972660920205478),(1659,604186074354943536044875022504),(1660,1040457421293019305),(1661,1134986279256858705),(1663,16108011625),(1664,9445881522748464226476),(1665,8892402627796626940069),(1667,76473413523137769741950997),(1668,554661822953447983371139596436),(1669,8560068465856640852101),(1670,1013428126947401881),(1672,131957436235919),(1673,72846562344937562689806512),(1674,138003206561942),(1675,126457864577158),(1676,4169459613798484222000),(1677,9445602264932790157472),(1678,1139532215585275928),(1679,118761685704851),(1681,55617340012327121138876448),(1682,1067474069577007252),(1683,6789226065828122886280),(1684,77380661362273086229291161),(1685,824258249356419222),(1686,7969961801733610045575),(1687,9261364524271848161428),(1688,12684009508),(1689,7933050317332106633369),(1690,1031424932129742981),(1691,7674633757517434462344),(1692,9335178527112722571438),(1693,7969961827022176043140),(1694,436884902009765913),(1695,68725986992188),(1696,9445800424966601416864),(1697,8707908163811694452869),(1698,4612172462718185971765),(1700,1153061155536502808),(1701,1139534415213011077),(1702,1148555359906357420),(1703,1067476821242126496),(1704,8117526774614708363397),(1705,1153060608667295932),(1707,68725986992148),(1708,968389378673025159),(1709,1148550411634647206),(1710,3837377660034230853640),(1711,1071984270166999175),(1712,127008023134343),(1713,140204511600833),(1714,7932928714643804045465),(1715,8449599695888791535749),(1716,382835107062530056),(1717,9408920472359357907134),(1718,65289927187904618030112904),(1719,1153045213960863904),(1720,7342313103625336520777),(1722,1148549856643383348),(1723,7969961814929762992278),(1724,9445746394416732020896),(1725,1040435979809628329),(1726,7932928701997742456968),(1727,968378385838825638),(1728,1103486374659940518),(1729,118761685827767),(1731,436884902143983641),(1732,68726725238869),(1733,7932955736791659626649),(1734,3837251556495415607321),(1735,126457663250599),(1736,563003285440045109),(1737,103914922221588),(1738,968380035106267302),(1740,77380661308242536359772320),(1742,332154806985943009991273135773550443397288),(1743,563005485268770889),(1744,77681601346928800324288652),(1746,563005483121025065),(1747,8302025743299115614368),(1748,123709488275664),(1749,563005484866117705),(1750,277331515939669825596911108140),(1751,262462935513112367475948830724),(1752,508942496182009897),(1753,140204511707329),(1754,68726724976693),(1755,855784546662424726),(1757,468426593351049284),(1758,123709488275639),(1759,7600914334117495226512),(1760,134705275658393),(1761,1013428677709955220),(1762,9335065917328815685792),(1763,508963938873499696),(1764,140204712927422),(1765,77077507516117049700319382),(1766,1148550411634614455),(1767,1148557009375518903),(1768,8818399452329718177942),(1769,1013431426019229760),(1772,1135006623040979068),(1773,134704671678662),(1774,9445602264933595349041),(1777,4169450606598088564753),(1778,6789226076824916901940),(1780,140198000787508),(1781,139100503318681),(1782,105565263495192),(1783,5922721126019523290836145675747332),(1784,68726725025851),(1785,9408708772936409096342),(1786,1153060609606852813),(1787,932349586739216529),(1788,106113073643544),(1789,9408708772937214402710),(1790,1135013219036790836),(1792,7121271975400315388054),(1793,468400752277233669),(1796,508966138500735047),(1797,1148550411634647238),(1798,9408979020804653899959),(1799,9408663734191759081622),(1800,68723436593188),(1801,7121289988698641997972),(1802,9408965491310919418006),(1804,9445881521099398504638),(1805,8486470663288824971398),(1806,1148557008704381103),(1807,9003096605238333579460),(1808,810739199908806708),(1809,4169450606598088564777),(1810,3578997148809330630676),(1811,10773389486384832880644),(1813,855785096552431751),(1814,1008925627972739224),(1815,119860593524918),(1816,1135026966690889852),(1817,8818052631171032424489),(1818,126458468614348),(1819,1148519072331612326),(1820,1157565304919687264),(1821,9408924972108949561510),(1822,981897982156111924),(1823,52896740328292604724740232),(1827,1153061704688918681),(1829,981897982156013608),(1830,9408979022453518639317),(1831,819738700769828885),(1832,819754098429173781),(1833,7231862348606625349765),(1834,563009333223759925),(1835,14905446628855504027668),(1836,77078245453459831351672985),(1837,8855247886883912065045),(1838,42041906573286160531337529889851080849),(1839,140204511649967),(1840,4169450606595940933671),(1841,1153061703883423894),(1842,8043708257725960003718),(1844,6494042131851214160008),(1846,1139531663681945745),(1847,12819292332),(1849,9445746396066469290144),(1850,83571205734424),(1851,815235105438089240),(1852,6752319077325906935860),(1853,1157565307067269232),(1854,1148536114761842854),(1856,9298172442926566744188),(1857,8523251547150365376681),(1858,123709488275609),(1859,9445818456959310487712),(1860,9335137992517053178016),(1861,824254400864452758),(1862,4169459609948582707241),(1863,76775645027646455489609894),(1866,436899746289295377),(1867,13221199957),(1868,9335178533710396661980),(1869,1153060608197492910),(1870,116562259910788),(1874,828761848916770969),(1875,123709890871443),(1877,140204511453359),(1878,139104261497021),(1879,328798508603850769),(1880,140754468741336),(1882,1044962114592628775),(1883,9408915964910768808070),(1884,77078245453459831821435030),(1885,7342632904285098229892),(1886,797199263834374224),(1887,941349636483694696),(1888,1040432131183337622),(1889,77380144799410672119685280),(1892,4169459613798484017169),(1893,88255274473445787185610756),(1894,102266125295759),(1896,941309501624598596),(1897,72846340961463739788607638),(1898,3837359656632313847816),(1899,9408979020804116979894),(1900,1126020866947776659),(1902,72241841050086835198623894),(1903,3837359656632179826705),(1904,1148557009576755393),(1905,4169401049959085973521),(1906,436871705521192977),(1907,851279296895164548),(1908,604187585475324561788092661965),(1909,123152349528105),(1910,77077581330138582339649705),(1911,968380035039117478),(1912,7932955736241568268441),(1913,125357211328576),(1914,9445872513900344991932),(1915,8154420260563641073716),(1916,1153061706232504495),(1917,1148557009375174839),(1918,604186074354943536044875063464),(1920,824253300547436686),(1921,65289263100601720005361797),(1922,9445881522747994513591),(1923,9445881522748665733303),(1924,1040432681274671254),(1925,7969822202790015082632),(1926,292756517445337105),(1927,55531042054164),(1928,3837251565841264443409),(1929,9445872497405053059246),(1930,68010120926460533521105029),(1931,1153045214430625937),(1932,9408884439714383716527),(1933,8707854109071898083473),(1935,633901773675301928532467703975),(1936,328780366661976081),(1937,328798508603834385),(1938,1130507972356915350),(1939,120409275236502),(1940,8855301950424768430248),(1941,65287897906426778783719557),(1942,1022421581367271574),(1943,626471413245770012427306827944),(1944,15435898981),(1945,15436906601),(1946,1153060608063275196),(1947,77077581330114942369890473),(1948,77077581330115492394139817),(1949,16107618409),(1950,131953475788852),(1951,6752319061932744146996),(1952,9408979022453518598337),(1953,9002984002601856114884),(1954,118761685827737),(1955,8117526762517664243845),(1956,9408681751339047633046),(1957,932349587208978577),(1958,9335065932723455115348),(1961,68010121088617062100770900),(1964,1031444175731146949),(1965,436884902144081945),(1966,88512363937800),(1967,7342659925882862485639),(1968,4169324488765286457369),(1969,140204511256687),(1970,7674732831760427630725),(1971,756683909819277361),(1974,1139543211977121945),(1975,8523265057949247438998),(1976,123709488152729),(1977,1148519072331514009),(1978,950363987329343654),(1979,81920394698793),(1980,277330607695589446404731625488),(1981,3837359656632313913361),(1983,499957836982730796),(1984,55616491349509745386070151),(1985,626473226597592426628607377556),(1986,9002835366218141188244),(1987,13429734148748914237484),(1989,17047617641),(1991,118207298977924),(1992,855784546461073543),(1993,9003002017000365523077),(1994,3837251568588701106181),(1995,8781695141208057888974),(1996,1040435979809603719),(1998,279805884676485114675465625608),(1999,77380661375795979873607830),(2000,9298167940976408625307),(2002,4612194985665198686249),(2003,71939646596776408078729384),(2004,1153060607929049304),(2005,8486475169637500305607),(2006,532377689335526381674393968648),(2007,4169419070954866548753),(2008,9445872508950931841197),(2009,1026919676791652372),(2010,3136275284443231625238),(2011,6936754982421592703121),(2012,72544330867513709645316279),(2014,8043708269820587851908),(2015,9798992004),(2018,1148557008301678808),(2019,1148524020133961863),(2020,963869836328476806),(2021,963870935840120964),(2022,963854442695893129),(2023,963863239258685577),(2024,1144038015041675409),(2025,1144052850327527509),(2026,563003284903239712),(2031,4612194960923569856553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755658 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c640fd8f4904d9 0x247a071c5eb194a 0x1a247ac80e306aa 0x164034800b0a3e) (w 0x7c11580110856 0x7c21585211f7e 0x290c25740699f7e 0x82c13f86250ac6)) (q (w 0x13c008800b19da 0x3d647df801f00aa 0x2af2082c0690a36 0x25843da8f250686) (w 0x16f42dd86250b82 0x1a247ac851b020a 0xb4008822b0b2e 0x1a47df801f00b2))) (q (q (w 0x3a7423b8cde820b 0x258436386250b6a 0x16453883370ce6 0x8ac2e5842b0a3a) (w 0x3b9c0c842a78b2e 0x16d42db83f508ee 0x19cc181826d0c4a 0x1c2a162c00b0b2e)) (q (w 0xce41d0828d851a 0xd0c0a98151058a 0x8ac0058f19054e 0x147402c802d0022) (w 0x7c034842b020a 0xa3428e42a79f7e 0x33c41d083b30016 0x8ac08282a70b82)))) (q (q (q (w 0x1a402c842b005a 0x29ea016cfbf003e 0xb42f585fd03f6 0x3efc00f805900d2) (w 0x1541e28b24803f 0xd52016cfbf00b2 0x164115891f0016 0x34a034c02d1f7e)) (q (w 0x2d5c0e380cb08ea 0x11ec23a8652820b 0xada146c47f0902 0xa9e32086cd07ce) (w 0xf9c77e85c10d99 0x6f41f842c58b2e 0x1b342e085b71dce 0x3c9419b82c50b2e))) (q (q (w 0xecc19c86730016 0xb167df80590456 0x46c16283e91b41 0x165c0058673051a) (w 0xcdc153826d0c4a 0xce418180551e4a 0x3efc02c822b0766 0x1ac407a88988237)) (q (w 0x16f40f288310622 0x189408d859708ee 0xc0c08282a704da 0x3c9419c83370ce6) (w 0x8ac00580690766 0x164027842b0022 0x1a60168fbf00aa 0xd52082c67f1e85))))) (q (q (q (q (w 0x41419c8ebb0766 0x2c03486891eb2 0x16400f80110456 0x38a00fc02d1f7e) (w 0x3bb2016c6891eb2 0x11e418185b703f6 0x17ac2cb80e301be 0x19cc66740699972)) (q (w 0x7c01684e100d2 0x44115842b00b2 0x10a463a401f9f7e 0xbf41aa402d8456) (w 0x392a034c339066e 0x253a06fc5490aaa 0x119c49d40e38606 0xf641ea86a9052e))) (q (q (w 0x2f2a08dc0bd1812 0xa3630a8e1f13c6 0x3efa153c1271f01 0x1a2c104831f0602) (w 0x132478b42c58636 0xc5e0ea898085eb 0x18c39386ff1e1d 0x1a0c36b86f286c7)) (q (w 0x17921f3c55f070b 0x2e5c21088370b2e 0xfa603882310886 0x193c31883ab106d) (w 0x1ce410b86fe8757 0x20f429d8c0909d2 0x1c9c39286830e6e 0x9e471385bd0e42)))) (q (q (q (w 0x20d40f288390c02 0x1c843bb8632842f 0x9bc4f0427983ea 0x85c32b829d04f2) (w 0x295441888370b2e 0x2f5c41a82c91b1a 0x1104203840107fe 0x110c25a87af094a)) (q (w 0xeaa10bc0710bc2 0x9e632b865b0866 0x13aa1d5c65107d1 0x10cc211876d075e) (w 0x9e41d58659094a 0xb2452a82170092 0x85e3e785e109c6 0x3d3213cc165034d))) (q (q (w 0x1b7c77c43ab8aae 0xfd602c843087d3 0x2d32200c1311f95 0xc1c0b74429822e) (w 0x10c60e68a0c82df 0x31a2219c1c91e95 0x7745ea44478abe 0x11fe34a8a6688cf)) (q (w 0x27f2257c51b122d 0x159c78944e189ae 0x170e3418f2e8b5f 0x2bd22f2c6851c99) (w 0x176c5eb46338dc6 0x194e25f87468ca3 0x2b2a354c3b10ea9 0x1acc35a46af8376)))))) (q (q (q (q (q (w 0x1ace3478c9a8d63 0xc4216dc1d305b5 0x1b8c47e431181d6 0x1ade0a086fa8d6b) (w 0x3672364c0351e05 0x177c7ce46fb8d12 0x1c1607a84ea8e07 0x28aa08dcc010235)) (q (w 0x1394352472d8462 0xa140c8474786ea 0x9f23aacced04fa 0x28a2002c0051a4a) (w 0xa8c7d3475d8bee 0x31aa3bbc6650b96 0x2ef23c0c6db0d2a 0x258458247958a9a))) (q (q (w 0x232e4b08bce9117 0x19d44dc82a30b95 0x22542f088e6919b 0x242e0068fbe91fb) (w 0x1a9248bc16702c6 0x12ac39d491d8a4e 0x64414280388e77 0xa16238846f04fa)) (q (w 0x253600781371c35 0x256e2af839b0321 0x227c44689c11191 0x19c43458513084a) (w 0x384a4bec2fd0646 0x40c64f4981821a 0x7fc74e8776930f 0x387c61a85970412)))) (q (q (q (w 0x164a4d2c68b0bd2 0x13c69d49c79af2 0x14640e28a8f02be 0x38d24ecc12b1ee2) (w 0x194c6d349e1898a 0x22bc44f855f03aa 0x22ba329c8af1322 0x12fc4f049e39322)) (q (w 0x157c4f1858d13c3 0x2bb446d49e383aa 0x191a4f4c44708a2 0x109c0d4849f0566) (w 0x2544ad42b38276 0x7545b98fbf06ae 0x47415281a88c8f 0x17c0138d690322))) (q (q (w 0x27b604a871b019a 0x210c09a81631881 0xacc323883713da 0x111c2c886d7015e) (w 0x157c4f089e91c6a 0x278c28c87e103aa 0x194c4578991115e 0x111e36b88da8567)) (q (w 0xdac4bc46539d62 0x11cc26186bf11ae 0x161c15987c10abe 0x22bc32985190fc2) (w 0x12544ae88da9087 0x2322421c8431c6a 0x314c1da84051d36 0x33fc56282b91b8a))))) (q (q (q (q (w 0x11cc71a8e8911ae 0x210c4338c710c02 0xacc3e0855f0b0e 0x1f8428a889f111a) (w 0x22bc4c886530a32 0x194e07a8f228567 0x111c2af82b30b21 0xe245cd42b3837e)) (q (w 0x61c15281a6888f 0x110206ec0dd02c6 0x3c9a1aec44306ba 0x4842c948438372) (w 0x278e7d58dda93c3 0x35724f4c0f51e1d 0x19044dc49ed8bbe 0x59c2a6853293e3))) (q (q (w 0x19f43bf8a608a67 0x73c4d549f38cf2 0x59c06349ab8686 0x2b1c17b40c78d2a) (w 0xfcc1f78281143e 0x1a5436742f78766 0x144c5f78a8c93fb 0x12345c84a0389b6)) (q (w 0x43407e8eba941b 0x7041534a1f85fa 0x21ae336886a854f 0x28a628c82b102bd) (w 0x1432515c2fd0669 0x299e28c812509ba 0x12ea1c9c3931895 0x147a29dc53b0a86)))) (q (q (q (w 0x30b253ac4e30282 0x212253dc38d0b36 0x22ac0eb8a7b0676 0x3a42cd8231000e) (w 0x29ee43080f51062 0x3c340a58047075d 0x121c22784bb035e 0xd943068dab0fe2)) (q (w 0x2a1425dc071080a 0x214c41880071162 0x3e9425d4a898b36 0xc6439c8a55053a) (w 0x1bfc37c8a8906de 0x214c41880071162 0x177c03881e90b36 0xfda0f4c0f301da))) (q (q (w 0x12ec1b2864f0092 0x10142ef82311162 0x214c418800700e2 0x7a678781e90b36) (w 0x3c3c07481bf1309 0x22ac11881e9116e 0x166c4298831000e 0x22e21fbca7b03d3)) (q (w 0x75c3f884a111ea 0x22ac20284ed0a6a 0x214c418859b000e 0xfdc0f4886114ea) (w 0xfde00588ae83d3 0x20fc25dcbf10da5 0xf1433c8231065a 0x5041aa883f1bca))))))) (q (q (q (q (q (q (w 0x247c276c3cb0462 0xf2c118814106aa 0x1be6413883f023a 0x17ea39cc2c114dd) (w 0x1c6a147c28f0902 0x2bc1c1827916ae 0x1ebc1dc8e3d18ee 0x6c406285630aa2)) (q (w 0x24043e781ad0e62 0xee416740c5907e 0x20ec192883e8707 0x20b40b680c51362) (w 0x5b656a8658818b 0x20fa240c6db1539 0x307c3e781d907b6 0x12c4062882f080a))) (q (q (w 0x20b42ec806b1066 0x2eaa398c83d1062 0x2df424787730ed6 0x2404417840513f2) (w 0x32dc03886050f9e 0x20e425887031c46 0x123e418882d0bb2 0x3eca381cd0d1061)) (q (w 0x194402f815901d2 0x4c40ed87030842 0x20b42cd82170e16 0x20a424788331062) (w 0x1fbc41f47038e62 0x1c0c41784d50a2a 0x1cc4414848f1066 0x20f4418864f0b36)))) (q (q (q (w 0x17640d78fac891f 0x123c3d7806f096a 0x20c448087cf09aa 0x3144194703905a) (w 0x20c4381882900d6 0x3ebc4174703907a 0x20b424787af0e06 0xffc1b2448f904e)) (q (w 0x20b421084fd0e07 0x156464388d50852 0x24043e784d50a2a 0x20cc59d882c8e63) (w 0x240400b87cf0e62 0x2c0200bc82f1062 0x20cc218870b14c6 0x21cc29a853f0f5e))) (q (q (w 0x10144e0821706d6 0x20b42478831150a 0x103200bc837002e 0x27342d047318366) (w 0x17642cd848f0c06 0x3145518832891f 0x1c40a5811d1062 0x20bc00b8829105a)) (q (w 0x2cbc41945d9891e 0x17640d68831018a 0x20a43e7848f105e 0x24044184017802e) (w 0x5e00b848f105e 0x1434240811d1eb9 0x120626a8515107e 0x310a247c41709f9))))) (q (q (q (q (w 0xbac16f45d9959e 0x1dae33686ca85bf 0xdea3f7c67113c5 0xf2452148738366) (w 0x114422c85688793 0x113c3088d8891eb 0x1a2461a479b8f36 0x1ab62f386ac93c7)) (q (w 0x2e52519c0991465 0x27442d04a438962 0x34324e8cc470942 0x13242c64a63884a) (w 0x17ac0fd83fc94df 0x88c48f883e94eb 0x21c0158d4294f7 0x92c66582e30506))) (q (q (w 0x16479c81fb14ea 0x21e1118cf90bd6 0x29d61708eaf1051 0x14d40288bff1065) (w 0x20bc7dc85030c7e 0x111422189cd0842 0x20ec25a8b27107e 0x360453d8087105a)) (q (w 0x19fc33e82230766 0x3abc414883f183a 0x1ebc53a824b0bda 0x20401580270f9e) (w 0x474111805f0106 0x20c2028c82d14f6 0x1ebc53a87cf0262 0x474111824905c6)))) (q (q (q (w 0x14479f408794f6 0x29ec41680870096 0x2bf409f8f8e80a3 0x88c02881f91062) (w 0x2e7c136405194f6 0x258474186790606 0x301a028c83f00a2 0x88c41f89611e6e)) (q (w 0xa841ac8022810f 0x6bc06b897907ae 0x9bc68587af059a 0x1f3c1118839010e) (w 0xd0441482310696 0x8a043c82d00a2 0xf5c150835904f6 0x6bc06b89790182))) (q (q (w 0x35e25a806d059a 0x144a13dc3c519e1 0x333c13d867f0b82 0x20ec043883f0446) (w 0x108a043c13d106a 0x1104222876d090e 0x333a0a1c143075e 0x21c5ec87cb1cf2)) (q (w 0x20e441d80d70f5e 0xd2c3e78223107e 0x1441a088290462 0x3bda043c835105a) (w 0x20bc2148c670ac6 0xb944e883ff139a 0x1b4c41a882d12c2 0x19d4210842b084a)))))) (q (q (q (q (q (w 0x2cb431a8e3b0bda 0x21e111883f010e 0x2f6441583050671 0x93479b87a681af) (w 0x35c1008d0b0102 0x32c43d78a970bd6 0x18c402883411052 0x21c2cd8e211972)) (q (w 0xf144168223107e 0x356c5934051907e 0x14441840879e7a 0x14641f8223010e) (w 0x2662043c6df08fd 0x2d2206bc26d1372 0x31441481b30df2 0x1f3c03884811066))) (q (q (w 0x5c41d882d1202 0x5e40580e1106a 0x1b7c7cf850717c5 0x10844ef86ad1066) (w 0x20ec10b88290f9e 0x20c400b882f105a 0x386028880b107e 0x1b7c13dc13d1f3d)) (q (w 0x20b441d82171052 0x20fc4188017105e 0x360a1d7c0511016 0x5c07083af0a46) (w 0x1b4a070c0511062 0x19e41d7c5130b8e 0x108e6fd8d331be6 0x384214c131107e)))) (q (q (q (w 0x2fec7cf44819062 0x15bc2588cb70c62 0x20ec41f882d0bce 0x20a441880e10262) (w 0x1206028880b0902 0x19fc36985c71de1 0x1c2c686850d0cee 0x38409884811066)) (q (w 0xe2070c831107e 0x64414284771a06 0x5444dc8e3d0142 0x148c212815302aa) (w 0x144c19982290b8a 0x19e433b8f250a1a 0x14fc352836b0d2a 0x20bc36886db1066))) (q (q (w 0x1b4c0288831002e 0x78441e82cf0c6a 0x20c409e883f01c2 0x20ac0b18936802f) (w 0x148c199822b02a2 0x1b4c36d86791e4a 0x20fc31a8b010da2 0x138c418801717b2)) (q (w 0x1b4c3188e8c8143 0x15bc378868f105a 0x38641d88290592 0x20cc38582171059) (w 0x20fc5808f9f01c2 0x202c418801717b2 0x28441d882900a2 0x546214883081c3))))) (q (q (q (q (w 0x2c047cf86df0a45 0x138c05080e102a2 0x20c400b8bd9107e 0x20a427680688143) (w 0x2a8c3e78833018a 0x2f64050882f1202 0x1444058831002e 0x3caa00bc83f078a)) (q (w 0x19cc3604051820e 0x5e00b88368143 0x370a062c11b0af9 0x19e425d40e181d2) (w 0x37ec6f9851302a3 0x5561d981311a66 0x1b7c1c08a7d05ed 0xa1630582c2842f))) (q (q (w 0xd42161cc2304d9 0xfc41f78697125a 0x279a1c0c3b91ac6 0x4ac589834f0106) (w 0x11645754429975a 0x5e00b88268903 0x12ee0c38165189d 0x13b669a840111e1)) (q (w 0x1fe21fbc3f71091 0xa9433345c18692 0x96c31d84bd0da2 0x1854558854b0ab6) (w 0x5a305c68f1d32 0xe3c00b45c18b82 0x1be60f48898871f 0x263a385c42b14c1)))) (q (q (q (w 0x17a4072476d892a 0x1b844b840e58b2e 0x1ebe3388f848f4f 0x25e4060836b0121) (w 0x6bc036814d01d2 0xb6c7344091859a 0xd7c13640c194d6 0x1f3e737884c85b7)) (q (w 0x6ec0be8bfd14d5 0xc1c0c28a9e82fb 0x9b43c8869909be 0x2bc05680a7081e) (w 0x61604a809b0132 0x58c3c8813b1159 0x6ec0c281a70352 0x61604c87cf012a))) (q (q (w 0x15da183c3b514d5 0x25f41a943b58962 0xc6c025853509bf 0x253c4e78017115a) (w 0xa940bd816510ca 0x1ec0d481a30342 0x14d4271875f0096 0x2bc25f80d1019a)) (q (w 0x6fc2a6855d081e 0xb9c48482788aef 0xd4c552469996ae 0x69c2198181027a) (w 0x1e44040807f0d32 0x12fc06680d101ba 0x157420780af037e 0x137a3e7c1850a9a)))))))) (q (q (q (q (q (q (q (w 0xa940c38aa50336 0x22b44e780170f9e 0x1fc01380290102 0x234429a84e30f22) (w 0x219406e80cd0abe 0x61425f80d10d32 0x15742a6840f015e 0x23440c28577037e)) (q (w 0x3760d787bf0abe 0x3efa0c2c22d156d 0x3fc7df440f91c2 0x135463d8d4b01ff) (w 0x15de2aa848e89bf 0x338a3c8c12f11c1 0x3efa3e7c2fd067e 0x163a3fcc1150206))) (q (q (w 0x209e0eb880b8ab2 0x20a62cf846b1711 0x5a415cadd1535 0xcec515482d8676) (w 0x4fc09b8fbe905f 0x17ee23e85fa9063 0x20ce026804b066d 0x5a05dc0bb002d)) (q (w 0x17b41fe483596b2 0x1126224801687fb 0x355a179c39505e5 0x80c4c0483781ea) (w 0x239c6c888a49073 0x125624a84ca9077 0x3efa41ec4190019 0x13aa41fcf47145e)))) (q (q (q (w 0x168a496ce5113a6 0x11d424a45a383d6 0x238609d88e088eb 0x217249bc1d7042d) (w 0x25c6432885f10a6 0x25b2207c831081d 0x103e2078fbf0456 0x5a1c9c3b30725)) (q (w 0x2fac45b4007800e 0x1fc7df497d90c2 0x263e1d88e2a9303 0x26664568853110d) (w 0x27362ae854d0019 0x1caa4e7c9f50321 0x10942e7472b8c1e 0x364400349d18c6e))) (q (q (w 0x29d608b899693cf 0x24ea53dc1bf034d 0x3e840c342338466 0x14403c83fa9513) (w 0x16cc247405182b2 0x6540c7448f801a 0x63e2b180a30322 0x3efa0cac6031a89)) (q (w 0x18fc3684a95825e 0x440098fbc952f 0x2a762ad8a9b801a 0x2c0254aca951601) (w 0x118a54aca95024a 0x7043af446389ae 0x204c20288148ebf 0x2ac65c8857a955b))))) (q (q (q (q (w 0x2ad605683c7034d 0x2ade45189f51f6d 0x4060808163156a 0x1a540b38e5f156d) (w 0x61c04c88a2956f 0x3a9c1fc4187956a 0x341fd4abd939a 0x1744155822c958f)) (q (w 0x242a564c63f0d9a 0x1574753854d0022 0x1be637c88ac9217 0x1442565c4c518c9) (w 0x2542674a8d951a 0x133e00489170312 0x2a9a1eec3dd1519 0x2a147878a8b06d6))) (q (q (w 0x260a48bc5d7080a 0x4456349838c7e 0x154c2b38a9a9517 0x153c2b08a9a951b) (w 0x1642553cf410ac3 0x77c2c74ac7898a 0x2b3e0e88592959b 0x1ec256ac559130d)) (q (w 0x64256bc85512f2 0x2b40578f291216 0xd40158f6501aa 0x3b5201ac0950376) (w 0x5a56cc7ad141e 0x283c2224add871a 0x153c22a821895d3 0x11564bb881a8433)))) (q (q (q (w 0x199a4bbc12b18e5 0x4d437a49c39386 0x2bae0de86f58772 0x206c3698603181d) (w 0x105c5c58d670cda 0x14d429f8815022a 0x359c1b5845495db 0x11562b181151e8e)) (q (w 0x1e3257ace2d0a21 0x30c4725805515da 0x2fbc60b81a91042 0x4f437a83250e96) (w 0x14fc40a84d50766 0x1bd60de8ba51046 0x174c618870d1009 0xc944f286f495db))) (q (q (w 0x1bd6409880d102e 0x1e3422a88371029 0x392c5ff87ad014e 0x3c9c41080170f9a) (w 0x2bac0d48c1702aa 0x6f409e832516b2 0x55637a880d0766 0x5560aa8b851045)) (q (w 0x205a22acaaf002d 0x2bbc41f415582aa 0x140237ac5630136 0x2092280c66d0cee) (w 0x3c5461d415582aa 0xe4453586af015a 0x11fc0eb8b5707e2 0x1b7c1d986cf0d2e)))))) (q (q (q (q (q (w 0xe4641281551032 0x242c24c8bef102d 0x1bec28f49e58b22 0xae45f7881b07e2) (w 0x195432c84210c06 0x204c5768a0f0886 0x392c647846f08e6 0x27942508ca71216)) (q (w 0x19dc36886310722 0x11fc40086cf0cea 0xf2c49283b30dbe 0x193c41282170676) (w 0x2064035882303ae 0xe341a8421782aa 0x242a19dc3f107e6 0x1b7c2c98915194e))) (q (q (w 0xcea1c6c3b903ae 0x193c28c8c311d7a 0x1b44318881703ae 0x20641c686df0772) (w 0xcee412821702aa 0x19b433c827f0645 0x2f141c0826d02f6 0x9e40d38f711ac6)) (q (w 0x127424c881714d6 0x12842c8890b07d2 0x85c1dc86d10676 0x55440c86df03ae) (w 0x19b46974155904a 0x20841928824842f 0x2644725415582aa 0x201435e89fa8677)))) (q (q (q (w 0x34c38d808a8703 0x32c0278d168723 0xfa664280991462 0x139c787853f1809) (w 0x10f403184a30956 0x1014204865116fa 0x3d1c517878c8813 0x113c3a48270893b)) (q (w 0x27d441180170a72 0x128c1c880ad0712 0x207c5fc857b0942 0xae41b581bb0172) (w 0x28dc18740b9852e 0x2b41c485990cda 0x1d2c725809b0196 0x17c3098017104a))) (q (q (w 0x15c421e844307fe 0x3d6c15c83a10172 0x6ec24e836b07b2 0x2b640d981410ade) (w 0x203c21084650a6a 0x1354215842502aa 0x2dcc277878c8173 0x364c3f242719322)) (q (w 0x1a0c2cb8b8d0b7a 0x5c07a8a130c42 0x26442cb8e4b04e2 0x102429f881b1046) (w 0x109421580b9102a 0x108429a856f103e 0x1d4205cc81702aa 0x9c66b38417178e))))) (q (q (q (q (w 0x1e342d980951aa2 0x10942158b7309aa 0x20543468117102e 0x5c2108ad90376) (w 0x2d4c4fa8ae48723 0x1a2c04a82090226 0x148c40b881b1626 0x5c1c884e30812)) (q (w 0x20840a0856f103e 0x2e42be84a11676 0x203c56c81bb0366 0x13a21c8c42102aa) (w 0x9c45c5440981ea 0x9c60dd85b3012a 0x5bc52e82df0585 0x5be0dd878d0116))) (q (q (w 0xdac411891d0235 0x16cc1388f470d0a 0x1284212842b02de 0x45463c411b8376) (w 0x205c215811b02df 0x5041c88409102a 0x20842bc842115b2 0x2e42be84a31676)) (q (w 0x20740aa880f0366 0x46e47b80168173 0x300a161c117002d 0x56c0b08c1b024a) (w 0x392c2ad8ec28723 0x130c3d3446594fe 0x18f465086cc893b 0x15c66268ba289df)))) (q (q (q (w 0x6a2084c109002d 0x3caa0b8c1ab02e2 0x116407345b38382 0xc0618080168df7) (w 0x273a3a4c5390af1 0x19b45864117822e 0x1e9e3448ee88ea3 0x23de28d810f0aed)) (q (w 0x3ec248ac3c513f9 0xd2400b49cf8dc6 0x5ae0b58ba88693 0x2aea4f2c4c51ea5) (w 0x1b7c0904a378bd6 0xe5c00b412188ce 0x80e1018016872f 0x5a0fbc1f7002d))) (q (q (w 0xc8400b431d863a 0x23be47780168643 0x5a478c8f1002d 0xe2c00b431f863e) (w 0x44608880168717 0x5a191c323002d 0x240c00b431b8636 0x23ce47980169207)) (q (w 0x5a089c113002d 0x43400b40fd81fa 0x46608c8016821b 0x5a343c687002d) (w 0x1a2c00b468d8d1a 0xd1e1a380168d17 0x5a0fec1fd002d 0xcfc00b433d867a))))))) (q (q (q (q (q (q (w 0xbf617e8016867f 0x5a17fc2ff002d 0x81400b41ff83fe 0x8261048016840b) (w 0xd421aac30906a9 0xc241a743518612 0x82e184820a869f 0x5a18ac315002d)) (q (w 0xe6400b439b8736 0x275e4eb80168733 0x5a4f5c30913d5 0x27d400b4997932e) (w 0x18be317801693eb 0x5a552caa5002d 0x281400b4aaf95ce 0x26264c48016940b))) (q (q (w 0x5a55dcad1002d 0x2b4c00b4ad195be 0x2b665b9801695a7 0x5a2d6c5ad002d) (w 0x2da400b487b90f6 0xe9e1d3801695bf 0x5a253c4a7002d 0x184c00b42d385a6)) (q (w 0x2b9657280168c27 0x5a573cb77002d 0x252400b47f38fe6 0x285650a80169293) (w 0x5a576cb37002d 0x327400b47338e66 0x2bde62b801695df 0x5a3ffc7ff002d)))) (q (q (q (w 0x339c00b4b01984a 0x90e12180169607 0x5a585cb67002d 0x28b400b4b0d969e) (w 0x2c8e6a88016945b 0x5a593cd2b002d 0x36dc00b47ab8f56 0x2cbe6f58016965b)) (q (w 0x5a59bcc2b002d 0x29cc00b4b439bb2 0x2d366f6801694e7 0x5a47cc8f9002d) (w 0x338400b4b4f9cee 0x228e451801696a7 0x5a5acc3091cb5 0x29400b426384c6))) (q (q (w 0x2d967528016814b 0x5a548ca91002d 0x261400b47fb8ff6 0x2d9e1848cf6930b) (w 0x170a49fc93f002d 0x35ec00b45c38612 0x1ac618486b096d3 0x5a5b9ce13002d)) (q (w 0xc2413e4b7799d2 0x2de67e3801684fb 0x5a5bfcc27002d 0xc243aa437f86fe) (w 0x1d76184875c8eab 0x5a3bcc779002d 0x51400b456b8ad6 0xd5e1ab8016828b))))) (q (q (q (q (w 0x5a162c2c5002d 0x2c00b47c38f86 0x1618480048017 0x5a4d2c9a5002d) (w 0x28ac00b495b92b6 0x295e52b80169457 0x5a435c86b002d 0x287c00b46478c8e)) (q (w 0x13b62768016943f 0x5a3e7c7cf002d 0x3f2400b43f787ee 0x10a61848428970f) (w 0x5a184c3091259 0x1ebc00b492d94ea 0x20e641c80168f5f 0x5a072c0e5002d))) (q (q (w 0x40400b482f905e 0x29d655b80168203 0x5a0c3c187002d 0x245c00b49c5938a) (w 0x45e08b8016922f 0x13aa00bca37002d 0x146437d401b8036 0x178c165823c946f)) (q (w 0x2e2607b830e956f 0x50428f838d1171 0xe3440087da871b 0x99c2dc438d9092) (w 0x1964221866f042a 0x8ec1ff81e50c02 0x2adc56284b50e5a 0x193c165806f1526)))) (q (q (q (w 0x110a133c2310bc2 0x394a400c23b150e 0xe3445c4a87820e 0x79e0f38312871b) (w 0x2a4e09c81330fe9 0x11fc7438bd104b5 0x1b9c0eb838d0ab2 0x2a6a55bc8b51172)) (q (w 0x16e25c7c5510ac6 0x2e4630b866b08de 0x2e561d986df1b31 0x2b3420085fd05ed) (w 0xa0454d855511ee 0x2e541f783f308fe 0x146c1a183b30dbe 0xe3455b864f1172))) (q (q (w 0xbde1e589671156 0x19d433d80430b9d 0x10943ce863f12b2 0x1a5c17f86808087) (w 0x11fe0f2831a87e7 0x173e4fa8a5f1145 0x26da287c51b0a1d 0x352c63d80db190e)) (q (w 0x36e28a8aa309aa 0x61e0c38ab513e9 0x2f422fec33f11e1 0x58c7df48f7837e) (w 0x17060ec85c092b3 0x215a4b3c6950d95 0x229c46288b71b7a 0x301c4e58068936f)))))) (q (q (q (q (q (w 0x2ade00580069397 0x2c4c08a89ff091d 0x145426a8c7f0ab2 0x14ca566c87113ff) (w 0x374c2e74b9589b6 0x6b43d984211702 0x52c629865101d2 0x1784566885f0292)) (q (w 0x3c3a5c0c04300e2 0xd945c080470286 0x21944b889ad0bea 0x17844388acd10be) (w 0x50e118886d10ba 0x20f44ea86250b69 0x1c0c50c4b818e2a 0x21c43ba8673140e))) (q (q (w 0xd54566885f10ba 0x165c11881410016 0x2e041fd4a198286 0x2c54338867f09ba) (w 0xda450c84210a26 0xd542cb813d10e2 0x8c40a081430016 0x21c43b085129433)) (q (w 0x50c0058355027a 0x247a3b0c2310282 0x4f443887610b8a 0x5040a1800b06aa) (w 0x10c50c41438462 0x2bfa0a1c8710286 0x3cdc1fc81fb1572 0x1d862cb8673060a)))) (q (q (q (w 0xffc3168ba70b71 0x1b1c0fd8dd309d6 0x18c43b083391c1e 0x2d4c07a85e11972) (w 0x10c448842b14da 0x2b3442f8b5301ea 0x18b42f58a6c8c5b 0x203c51f8b5301ea)) (q (w 0x21c442e813d0286 0x50e4368acd10be 0x1eba214c5190851 0xe4a316cbed0262) (w 0x11c448943938db2 0x9844e0446788ce 0x4ac2894261880a 0x41c07d84528ec3))) (q (q (w 0x179c39688b488a7 0x3e0c33b8ae69123 0x244e1cd82c30aca 0x1a945d4846d0c21) (w 0xe34455461186ea 0x18ba50cc4e30a7e 0xb741f6462f8802 0x12cc3dd42dd8dba)) (q (w 0x2ae60d681d90afa 0xdac1ba8d53116d 0x2bfe26c8734959b 0x286e50d82a50cc5) (w 0x2c561cd8109063d 0x346a530c2ff14c1 0x2e0636e83b9037a 0xc0c34b8a6b153d))))) (q (q (q (q (w 0x31841d98b810f16 0x21841d988b50dba 0x135c5454a9f9092 0x2d413644d789b2) (w 0x136631d849f0f1e 0x2b7a5c0c0591ebd 0x2c40e4adf9062 0xe043d38e4a972f)) (q (w 0x26523d3c80513f6 0x1a2406f8cc7196a 0x30c44fd83810f4e 0x29ba1c0c51509aa) (w 0x1ade0a386b7035a 0x20924cac7811049 0x130c28a858b0db6 0x37c4ca8a6f9c96))) (q (q (w 0x265628a84d518fe 0x29ba5cec4bd1b51 0x13fa537cb9d01be 0x152435b80e90fde) (w 0x4744ca8a6f08b2 0x3a143e6851509aa 0x321c0b746b79546 0x2d520b7c51509aa)) (q (w 0x1eb4407836b03be 0x206c6298beb150a 0x208c346868907fe 0x5bc63d84ff09fa) (w 0xe0428a84d501be 0x20844098e850f9a 0x31fc40e40df8d6e 0x37e26a851501be)))) (q (q (q (w 0x205a0b7c6db18d9 0x81445140df81be 0xc8a0efc9f50646 0x1ade1cb83818406) (w 0x7b24cac2050645 0x1e32537cb0b012a 0x66c1a78c37054e 0x58c0aa81b9078a)) (q (w 0x2d563d38c308337 0x1a25cec901102d 0x4f43ba8bef02a2 0xd5467983a1101a) (w 0x5544078b9d0f9a 0x135406f8819104a 0x4c44964069902e 0x205c406868d067e))) (q (q (w 0xd244bb415180d2 0x2e762b18b3e925b 0x12cc24f80af0f59 0x18ec05c857d0942) (w 0x6cc59d88210f4e 0x205c40980df1032 0x4ec64b47a79c96 0x184c143844d1666)) (q (w 0x20943d385350322 0x5443e6868d15ca 0x2b641618155101e 0x2e7e725881700d2) (w 0x1bc426c84c10935 0x1b4427f811d0a0e 0x191440985350352 0x1a3426a87a71666))))))))) (q (q (q (q (q (q (q (q (w 0x37c40c880f0366 0x392c05a88170586 0x2e7c1cb89f5104a 0x1f340aa80690d3a) (w 0x112c3d6449b82a2 0xf6405882b901a2 0x27ec3c6811706d6 0x105c23d846f15ce)) (q (w 0x184c40983ff082a 0x6cc26a849b0ac6 0x5443e68155101e 0x1a456c80df1032) (w 0x2d5422540b1902e 0x2064309881307fe 0x204a23dc81701be 0x11ec29a857d0966))) (q (q (w 0x1a405881bb0f5a 0x1f340aa880f0366 0x2c606f881902a2 0x174c40284211405) (w 0x283c22584b3087e 0x37c40c88170f5a 0x4ec064443f9026 0x10fc0dd82710f1a)) (q (w 0x2dfc27083ff0cea 0x2c422c855102ce 0x1f34346881715b2 0x1a603482c302a2) (w 0x20c46b384031035 0xffc6dd8785101a 0x4740a380e90a06 0x2cec05c85270a26)))) (q (q (q (w 0x208461881b317f2 0x207c624841f101e 0x204c34284d509c6 0x1f342b280df1032) (w 0x205c0348823192a 0x12f45de4069904a 0x24625a80908163 0x2e52064c3750d85)) (q (w 0x32400540df8d2a 0x554411880f101a 0x1a440a87cd070a 0x10fe6ee865a82a3) (w 0x207423dc1511049 0x25408981908937 0x144409e880c89b3 0x126c40c85230172))) (q (q (w 0x1a44098c31102e 0x335441240b98f9a 0x21cc40a449b8172 0x55440744e180d2) (w 0x392a270c4e10aa3 0x18d43c086db10fe 0x1e9e40b86bd0bd2 0x208c2708819104a)) (q (w 0x20743e680b90936 0x20346c8837e8173 0x1e9c40788231032 0x193c412815519aa) (w 0xdfe0348815103a 0x4c46638acb1c95 0x126e0ed85191106 0x20841da8819101a))))) (q (q (q (q (w 0x205c05c88151026 0x272a270c06906fe 0x4c45cc83a11b7e 0x744406800b14c6) (w 0x2e41e584e11ece 0x20841da8819102e 0x2054409881d06fe 0xf8c01244e180d2)) (q (w 0x2eb40958a950b1e 0x138440781dd0f4f 0x2e41da88190a32 0x204c1bf8821102e) (w 0x138640e8069102a 0x138441183851049 0x1f941ce86ae90e7 0x21fc31186ae90ff))) (q (q (w 0x21cc40c879f0f5a 0x208c3418813101e 0x2e4406813109c2 0x2e60aa837f102e) (w 0x1954300899d121d 0x18d44108c310962 0x165c6c8868b104a 0x1a440a88231026)) (q (w 0x3644005437f8c62 0x203c03488151046 0x208461889ee89c3 0x18042da89a507fe) (w 0x13846c8868b0d42 0x203c1bf85c90842 0x208c29f88130b2e 0x13860aa8069102a)))) (q (q (q (w 0x18043f286b11311 0x208461884b10caa 0x209431a86410de6 0x204c2cb863102aa) (w 0x21ce27086830ade 0x2c31186b10fc9 0x35ac1558fa704da 0x55466a86f3073e)) (q (w 0x172c6af8683104a 0x15bc27088730b2e 0x9b44cd8e4a873f 0x13862cb86230c42) (w 0xd9c24884a50ca9 0x13844118d890c12 0x2084618880d00ea 0x205440980b9103e))) (q (q (w 0x1724212839f00d2 0x9b21b3c6010b2e 0x1d62cb80751336 0x29ea252c6790a65) (w 0xab425286810a62 0x136c03a822d0556 0xd9c30c86171c96 0x10946af839f1032)) (q (w 0x1d62cb85cb0b92 0x110425a805f0b29 0xab44108c31087a 0x204c11687770546) (w 0x172421085cb1abe 0x146438287cc86cf 0x3a741b3800b1a3e 0xffc0188037089a)))))) (q (q (q (q (q (w 0x205403a85b50b6e 0x357c1cf881900d2 0x14645f640378b2e 0xe7c40c847b00eb) (w 0xde40680370ce2 0x19c44128be902a1 0x16da1b3c39f1032 0x2a5408380050eaa)) (q (w 0x18d40a8851903a2 0x20642cb882502aa 0x1a741b38037073e 0x11ee2e18cd2889b) (w 0x129607a8a130b69 0x129430084ad0ca9 0x204c40f80f518b2 0x2d9a252c069102a))) (q (q (w 0x128413286550c02 0x76c441858d0c96 0x1b944078cb10f5a 0x30c425287cd0a32) (w 0x208c1c2847b1042 0x204c2cb80b9089a 0xdc318839f1032 0xffc76840b986ce)) (q (w 0x8240ed85bb0b1a 0xf7454a87ad0842 0x208461885191962 0x55431a8151101e) (w 0xd9c05c800b104a 0xe7c40c80370c62 0x163201bc8130b2e 0x76c54a8a6518ba)))) (q (q (q (w 0x35aa05cc1510a32 0xd9e2b78b090742 0x76c2158c330721 0x2e60a880b90a32) (w 0x54603c812f02ad 0x1cc43788e470f99 0x203c03488150d3a 0xe1641088190962)) (q (w 0x1a3c1c8ce5f1a71 0x2e41c2839f9046 0x209401b85e91026 0xd5205cc80d02aa) (w 0x2c0aa80b90936 0xf147cf4385901a 0xe141cf869d0de2 0x17a405c83550262))) (q (q (w 0x20940aa880d0016 0x19dc51340b9806e 0x18c41b3881900ea 0x1eb43298cb10f9a) (w 0x203c406800b0172 0x17a4410882502aa 0x205440980370ba6 0x14f43b8403780d2)) (q (w 0x205c01b881c8173 0xd9e1048322806f 0x17440c282ad093d 0x10943ce863f14c6) (w 0x1b6c2c1881d0b2e 0x1464644882513c2 0x153472581d1102e 0x2c4a0c2c0370aba))))) (q (q (q (q (w 0x20921c2c94b15ee 0x44c104886b1592 0xe7e00585970012 0x4ec0598edd093d) (w 0x16042bf839f0f1a 0xd4c0df8ad9070a 0x208c4f584250016 0x205c1e585350abe)) (q (w 0xdc2ae854d1c96 0x1a45238814870b 0x6141c2881c873f 0x364440741858aa2) (w 0x2064034881502aa 0x2e5c4064385830a 0x8144828e6287bb 0x387c2de86f10412))) (q (q (w 0x1a9c41283ff0c02 0x7341e5868b121e 0x20544098e950f5a 0xdc34e88190a6a) (w 0x165c3e68069030a 0x29c1e4444d870a 0x8143c68e6300f2 0x4ac30085bd0412)) (q (w 0x15f41e8865b15b2 0x30c437884b1102e 0xf2c34588f51042 0x204c74a87ad039a) (w 0xdc34e88190a6a 0x165c3e68069030a 0xf2622683850016 0x357c2968aef0f19)))) (q (q (q (w 0xdfc2b482091f2e 0xf242f48b8d0b76 0xdc34e88f51032 0x1a2c3e6818500d2) (w 0x2a221bfc597070a 0xdac1bf803108ee 0x1eb40e68109089a 0x14d440983851d2a)) (q (w 0x61401b869d1032 0x154440e87cd00d2 0xa4c17e81de86ff 0x30243cd873f101a) (w 0x128c25580bd073e 0x6cc59d868b0afa 0x20940aa880f13d6 0x14d42cd881f06fe))) (q (q (w 0x204c0c28819006e 0x66a0efc069102a 0x4ac0d4892f02f6 0x1eb40d687cd015e) (w 0x14d474a857d1676 0x20842588155101e 0x154c2b38e4b0cba 0x61440c803707ba)) (q (w 0x77c40b88231026 0x3a41914037904a 0x66e2108650830b 0x1b020efc4b10869) (w 0x20541cd86871852 0xdc40d881300d2 0x36ec3cf807286ff 0x32a437b87730e0e))))))) (q (q (q (q (q (q (w 0x2df478780f501de 0x1afa039c6050bae 0x1b5c4ae8dc91d5a 0x10403943858abe) (w 0x1ce2eb84b1087a 0x1cc07bc0f703dd 0xdfc1c288191682 0x180430188230d1e)) (q (w 0x1a440a8aad103e 0xdc40d88130bae 0x16840aa880f104a 0x204c2eb8069155a) (w 0x1d620aac0371036 0x55441086d5073a 0x7bc4a9833a83df 0x55441086d50cba))) (q (q (w 0x7bc487882283df 0x205401b881b155a 0x11920f7c82500d2 0x1f340e885191f52) (w 0x205423689c08677 0xdc40d80691026 0x206c0348aad0b42 0xdc4fd437f806e)) (q (w 0x392a1bfc37f073f 0x19421e4ca7f1502 0x5821eec445090e 0x1f340e885190696) (w 0x745568ba306c6 0x3c3c07481ef1032 0x20541cf80371036 0x10d602f881300d2)))) (q (q (q (w 0x2cd421a83dd0ae1 0x79400e8b371046 0x5544108aad103e 0x3a41bf81ef1032) (w 0xe7c01b881b1e1e 0xdfe4098069102a 0x10d6370839b0d7d 0x1a4556837f0b49)) (q (w 0xdfe1cf80371036 0x146441286db0b1d 0x139c3e6853503a2 0x2ab440a83750d86) (w 0x208401b881b00d2 0xdfc0f7881902aa 0x1b84382833a888b 0x20541bf84451046))) (q (q (w 0xdc40d8069155a 0x7bc40c81551042 0x1b9c54183c88677 0x20640eb81551042) (w 0x1b9c5e8437f83de 0x203c0eb81551042 0xf260f788190676 0x1e5417a84a115d1)) (q (w 0x2ab440980b11c96 0x1b9c01b881b00d2 0x1f341cf81551042 0xcec407837f0a32) (w 0x30a41e481ef1032 0x206c0348813102a 0x2a7201bc817006e 0x14d427440698a96))))) (q (q (q (q (w 0x5562ad89508163 0x7be1a381fd0635 0x144a17ac6211535 0x9c20a7c50b029e) (w 0x13e41984271822a 0x98e13180368677 0x270a1bfc3c50fd5 0x26e40b6439f8a6a)) (q (w 0x111628483388793 0x1732226c8b3108d 0x3462232c5cb1d6e 0x744214446d8c62) (w 0x11de0238b608853 0x5c223dc06b1091 0x12d46f1448780a6 0x12c455c843e8937))) (q (q (w 0x2a7c36c815d110e 0x180423d88ab0796 0x1a1448685350306 0x574694862a82bb) (w 0x24340c1847d0db2 0x178c32783950d0a 0xfba0aec3cb153e 0xd441dc8bff143a)) (q (w 0x14d45d2815d0fb6 0x1b641188685121a 0xf2c54f847b1156 0x1a0c456415d872a) (w 0x22640588ee107ca 0xf6c424418382ba 0x60c07a87db039e 0x38fa0aec15d1132)))) (q (q (q (w 0x182c45c4183815a 0x2cbc42443ef8dc2 0xcd40418400887f 0x32f41a2821b0676) (w 0x25d4186838903ca 0xc362af8acd0d7e 0x22bc01b81e507f9 0xc3430088750b52)) (q (w 0x21242ed86e1087e 0x221c7b68899080a 0x2182186c3ef115a 0x112444c43fd839e) (w 0x22dc0868a731432 0x2a7c42483db0c5e 0x21841a483f7115a 0xf2c1edc8b907fa))) (q (q (w 0xd2428b897687ef 0x4bc47243fd8222 0xfda21fc5170692 0x43449643fd87fa) (w 0x94e1298036894b 0x22ec4e0853508bd 0x5045b981ef0412 0x246c56e810d0796)) (q (w 0xff41fb889b094a 0x7bc28c897683df 0x7be1fb8349021a 0xd240ee8b0d1f7d) (w 0x2b7418d43fd8a32 0x1a1c1c7831e88bf 0xff456c885a894b 0xc7a0f7c3f703de)))))) (q (q (q (q (q (w 0x55a1fec66f0cfa 0x7fc01b44ab8212 0x20bc02684aa83ff 0x70c1a4812f1096) (w 0x28a2255c3f703de 0x7bc09784ab03ba 0x2a920f7c3f70692 0xf82255c34915ba)) (q (w 0x27747df8421024a 0x2242e0885887c3 0x12b41f08854895b 0xdc02f88450956) (w 0x270442643e1906a 0x144a256c8450957 0x211c25688f90cfe 0x1340278a2b089a))) (q (q (w 0xd241f0812f087e 0x7be0f783f70d3a 0x2efa1f0c38b1071 0x70c6be443f9416) (w 0xd240f78109095b 0x356404441ef87ee 0x19fc09584ad154a 0xfdc1a48109162a)) (q (w 0x7bc52b838f0d0e 0x3f418084a4895b 0x2cf413640fd8692 0xf8401783eb0603) (w 0xbfc7df8b57154a 0x42458a8a9102a2 0xfdc1a484ad03b2 0x295c07e838f0d0e)))) (q (q (q (w 0x42405240fd83de 0x4c459340a581fa 0x1cec3b8857881fb 0x2c2c61188a283b3) (w 0x19e418f41ef94ba 0x1f401b43498cda 0xf86085850e80fb 0xda1fbc6190ccd)) (q (w 0x19d4294424f849e 0x24c452944a58f3a 0x19d451344ad8d9a 0xd0c6c544e18c6a) (w 0x1426429803689f3 0x143e098833f15a1 0x22b2090c5190241 0x17842ed88b507de))) (q (q (w 0x262410d833a8a53 0x1a1c2d68455004e 0x9e0fe833d05fa 0xbf4198821b13e9) (w 0x2abc3f0433b867a 0x994053822e8a5b 0x14c61e289390352 0x372a299c3570321)) (q (w 0xcf4490454b85fa 0x22aa2a5c2fd0a96 0xf146678b2d0a62 0x6b417e854b0f7a) (w 0x14c629681b3035e 0xe0645189f50701 0x3efa2a5c13d1155 0xf1419e833b11e6))))) (q (q (q (q (w 0x23dc4fe800c8677 0x147a2a8c6db02de 0x271c2c8846f1646 0xe022adc00d139a) (w 0x19b433b855b0c8a 0xe0608986cf0da2 0x2d415b887d011d 0xa410488a3142a)) (q (w 0x156e08983230406 0x317444183f5093d 0xadc52d808f0302 0x1b142ad89f5016a) (w 0x7a4443408f8cda 0x1a2c44c803701ba 0x80c0c88ae50ab2 0x3aac45189f5013a))) (q (q (w 0xe041e58113011e 0x6b40a08551018e 0x120c3bc8628811f 0x32b428f841718ce) (w 0xe205ac09f0226 0x2d4262846f011a 0xc5404f81130be6 0x273404f8191072e)) (q (w 0xbf4195808f001a 0x31c089833b18be 0x4e40998fbf0aa2 0x6cc298854b027a) (w 0xf140d6852d0282 0x21ec43e87c0801b 0x289c156866d034e 0xcc42ec8c4315ee)))) (q (q (q (w 0xcec7df8113001a 0xbf41e281390266 0x6bc0d985310a96 0x397a006c1ad0a5a) (w 0x1be42ac8117042e 0x25462e8035110e 0x1f6c0d787bb14ea 0x2da47df803706ae)) (q (w 0x3e6409e81331b9a 0xf2c17e8129078a 0xd6006800b035a 0xd409e81b31155) (w 0xd6557813d0fb6 0xc8c4e6866d1c29 0x3efc04e82030322 0x3a2c4fa835702c6))) (q (q (w 0xf147cc8ec1034a 0xd40d6808d85fa 0x19b42cc408f801a 0x1f54101809d8646) (w 0x2642e789031a3a 0x2d3c0da87a91e96 0x228c0d683cb0fba 0x159c04e40b593ea)) (q (w 0x216c08984d90406 0x3d2c04c88c11206 0x2d40d781b30f7a 0x3b0479388a313ea) (w 0xbf404783c51f32 0x3401a81ad0796 0x39bc6224035955e 0x1a2c5818a0503ca)))))))) (q (q (q (q (q (q (q (w 0x1c645b2408f85fa 0xbf44fd8b27066a 0x27601b805f067e 0x2740058805011d) (w 0x2ddc02f8109006e 0x2ddc7e7833f0252 0x255c19f8ccd0a32 0x23e09481090f5e)) (q (w 0x27617e804d0669 0x55c0148b2716c9 0x4a419f81ad021a 0x2744ab885a816b) (w 0xcfc08481570f5e 0x2d4094808f035a 0x1e44aa87a4811f 0xcfc3d7815705fa))) (q (q (w 0x2744ab8014818f 0x4240ab87af018e 0xd40d6808f036a 0x5605a8129067e) (w 0x8e2047c0351171 0x253c1438b39100e 0x275c01b89fb03ca 0x2fbc3388b1f07f6)) (q (w 0x27d447787331d76 0x2b4c10a8e6f0776 0x4f456c8a2b11e2 0x540d682fd011e) (w 0x1ea40d987bc813b 0x6bc0da87dc816b 0x19d42f989c4818f 0x1a1c19e8c691602)))) (q (q (q (w 0xbf473781451b7a 0x157c30e843481bb 0x5401a87ea822f 0x2cc213849e83d3) (w 0x2a6c1ab84a10c62 0x189c6928e230cae 0x2ce4c882c90c02 0x3f44323809916e1)) (q (w 0x19dc5f789910f92 0xd40f481af035a 0x80c0598bcc8407 0xcf401b81ad0bc6) (w 0x2742af839b0d0e 0xb0c0a289128167 0xd405988b88407 0x37600580dc8167))) (q (q (w 0x3a406e8f0f119d 0x22943e28e6d1126 0x6bc04e80b3116a 0x80c132855f03d2) (w 0x2ce17e81ad022e 0xd5c09c84870671 0x284206ec2fd130a 0x2c10286750be6)) (q (w 0x45c05980dd1a72 0x27419e81ad04ca 0x3e6415940b38abe 0x256206ec2fd1cde) (w 0x256c572818b005e 0x157c1cd868706ae 0x6b41e580b301ba 0x2ce04e833d002a))))) (q (q (q (q (w 0x44c49c80990311 0x15340b3845d1766 0x136206ecad9027a 0x7b4053808b139a) (w 0xbac1cb8a3301aa 0x1f2449c80990992 0xcf400a8035035a 0x45e0f481af013a)) (q (w 0x62e0d383290345 0x35ba047c117011d 0xd405986eb035a 0x62a08bc08f0796) (w 0x2a6c7df8167014e 0x304c08b84c5099e 0x6b42ac82c30ef6 0x2cc04e808f0dd6))) (q (q (w 0x37208bc3cb006a 0x59c50b818b014e 0x69e5638a9a81bb 0x26da06ec90b01ba) (w 0x109446d41ed9622 0x9fc572867117de 0x5ec28f80d11272 0x62c2c9818102fe)) (q (w 0x3740578c13097e 0x1bac19e8015035a 0xf2c059808f006a 0xd43e48117013a) (w 0x231a00ac1e9035e 0x7a40d98015006a 0x85452a8888802b 0x9c4188b52806b)))) (q (q (q (w 0x1742013cab7006e 0x18dc21285130656 0x2763708154811f 0xd9a059c68f16a1) (w 0x10844a58b130226 0x5c01b80710886 0x2134204868b15ba 0x178442484b11b3e)) (q (w 0x113459d8841108e 0x2e1442c40178d3a 0x213c00b88571082 0x18043c440179676) (w 0x21043f281b317f2 0x214448886870736 0x1784258856f0c9e 0x2104711803681a3))) (q (q (w 0x16f47a08ca50c02 0x7942cb868307fe 0x3d4503830909d6 0x12c442c884f01a2) (w 0x14dc22681410bc2 0x5c29a853f0a7a 0x211c2b781410a46 0x1dbc0018e56802f)) (q (w 0x10f40208e0909a6 0xa6429b853d1682 0xe258865b0caa 0x1e405381a11585) (w 0x7341ca84311022 0x1a0c3f2404184ea 0x9b442682df0506 0x59459e85090196)))))) (q (q (q (q (q (w 0x6a40bb851902f2 0x29c0a88c0d125e 0xd3c61b881100f2 0x9d40e68c95108e) (w 0x1060958041108a 0x38bc15584271821 0x2b404d8079164a 0x136473681911022)) (q (w 0x9d4020839b0212 0x1060958991039a 0x2dec0b281770601 0x2124020892f0352) (w 0x29c03c8127039a 0x34dc04d874481a3 0x1043e5821d0306 0x39b403c81cd1322))) (q (q (w 0x39b203cc84901a2 0x21408380950306 0x212413a80411022 0x38ba020c1cd00f2) (w 0x10403cc5670aa6 0x14ec55f844e81a3 0x162a06ec4e7166a 0x24743a441178db6)) (q (w 0x3a42b28502824f 0x10e42bd41558d0a 0x4e0098a8a82ef 0x2a4a0bfc0a51bf1) (w 0x31c05a4183827a 0x31e0e68c36816b 0x123a0c5c6db1d0d 0x1a1410c41a1822a)))) (q (q (q (w 0x1fe03f8a86835f 0x119a0f4c6871629 0xedc16e42038a32 0x8762ef82948433) (w 0xa320e9c1d314f9 0x13744a642758d06 0xa0e19f8a1e84ff 0x222a146c33f09d9)) (q (w 0x146c26f42958db6 0xb762fc87a08533 0x412180c5f71b59 0x6ec41f41058ce6) (w 0xca604a85b0862b 0x5f2195c1bd0d31 0x20c4207417d860e 0x3060e380c08677))) (q (q (w 0x2552028c1cd00a1 0x6ec37a436791fe 0x61e0dd81868703 0x286a1dbc1bb0b9d) (w 0x176c1ee43bb8daa 0xfd60dd84ba87bb 0xd2200dc0f30035 0x19e43368a0505b6)) (q (w 0xb6e170803681e7 0xda170c2e3006d 0x7e401b42e385ca 0x7de0fb803683f3) (w 0xda16ac2d5006d 0xbbc01b42e585da 0xbbe2f7803685db 0xda204c5eb006d))))) (q (q (q (q (w 0xd0401b440f8bda 0xd1e1a380368683 0xda178c2f1006d 0xb5c01b42d985b2) (w 0x906120803685af 0xda042c085006d 0x20401b40838106 0x1ee03d80368103)) (q (w 0xda0fec1fd006d 0xcf401b4345868a 0x86e10d8036867b 0xda10fc21f006d) (w 0x88c01b4225844a 0x7ee0fd80368447 0xda100c201006d 0x8fc01b4247848e))) (q (q (w 0x8861108036847f 0xda125c24b006d 0x94401b42498492 0xde126803684a3) (w 0x8ba116c2310459 0x8c4107422f8462 0x82e118820a841f 0x17d2126c23106a5)) (q (w 0x8c404443538462 0x22e118808a8113 0xd421aac23106a9 0x8c41a743518462) (w 0xd3e327872c8463 0x9420c2c1e50309 0x88c2e6442785da 0x10d657d83308863)))) (q (q (q (w 0xc4e352898b0625 0x1a2418981e51319 0x8b6155822c8627 0x27b470880451945) (w 0x1c40f58a39043a 0x8e41398f78843b 0x86c5354273847a 0x4f41d8833707d6)) (q (w 0x1a242de42ab8682 0x122448e80c4887b 0x113e2bc80c58afa 0xda22ec1d515c1) (w 0xbc4233c223081e 0x2ca40c988d8890f 0x8ae11588d8891f 0x3b4c17181fb006d))) (q (q (w 0x179c02c804f0977 0x225459488d9091e 0x12ea115c8fd0456 0x91c0b444d3827a) (w 0x20c0b442478052 0xdac1484169868a 0x16e445380310d86 0x3b4c171861913c6)) (q (w 0x4f412381690fd2 0x172c24c842d09a6 0x123c2f3800b0b2e 0x225447e8b2911b2) (w 0x109e1a084268063 0x172247c3451ac9 0x1e8c26d80130156 0x4e5fb852b0a26))))))) (q (q (w 0x3b2a02ec2e50555 0x305c6df44d38e46 0x136609e8ccf078a 0x25c170808101a9) (w 0x137e346832289b7 0x1b4a018c22b0061 0xe045d086771776 0x8a451e8a6b16ae)) (q (w 0x108c1678f9f0dbe 0x6f460b81a91392 0x181c5f7422b878a 0x38c41158eef0cfe) (w 0x1aa40de8167182e 0x1b7c46284230fd2 0xf1416788e71f3e 0x457))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,153825576576400220684860550888633198452789),(2,623994324093756124719844851765),(3,1026874044844417049),(5,127008962437172),(6,9408875406115842981921),(8,119860593524871),(9,41875043090429019714373155600408281212),(10,100609676443681),(11,7822239204513948442649),(13,46730921975813),(15,42374010715946587046437488984683856004),(17,477416199010238508),(18,66498889919009148279898245),(19,76473081454761880821596185),(22,9408879933364500881543),(24,9298203948879618998377),(25,17047003220),(26,67706007579366993800011801),(27,8560081975006121230376),(31,161631296610313),(32,1139531664218857617),(33,9408884439713444389047),(40,65289779474322297157992593),(46,7932969247039242248232),(51,238713322386694149),(52,139103322218702),(53,139103321989303),(57,10323070848559328824303634325366655970966545440772),(58,1013428127752708249),(60,139103053660342),(61,79723788034088),(62,84121834545192),(63,882795697186939013),(64,79723788017704),(65,84121834528808),(66,84122371432488),(67,1148541614736023735),(68,648593671881523241),(69,684622468900487209),(70,77077544409605195911315508),(71,596756922740532748035433111735),(72,66496823545855086094917649),(73,3099287204209620992004),(78,1139543211977056444),(80,9335178530961013309619),(82,12953264180),(88,14831755284),(89,9445881522748867059900),(90,1008889889078911009),(92,32040113316031070714110030),(93,1148550409084133428),(94,563000535318634528),(96,8117436691073865973896),(97,140203706310846),(98,37782510959200007860224032),(99,828746454143213701),(100,562996687028002841),(103,77076142290422408846508185),(104,1139523967637463185),(107,77078024029469556937703596),(109,139103322169557),(110,11419230527674472797994927428378842659782725410822),(111,140202833830103),(112,1013428677709955093),(113,860288146155643045),(114,1085494519158644788),(115,1035948325315731662),(121,1130504673217904692),(123,55531041890309),(126,968374536943902772),(127,959350843269759108),(128,1148505875775889460),(130,972894631259308211),(132,10268876852),(134,84122639835188),(136,117108257234996),(137,10000310324),(139,9408924968811891458256),(140,117107988668468),(141,123709488275508),(144,9408852905719422787737),(147,563003285842657312),(161,594281042625068489440999505945),(162,9335083923479846879284),(167,968389381894643865),(168,64986551926765506207555719),(170,1139527817807560725),(174,9408979005958292676649),(180,64986515060298955814387752),(181,562985691106353184),(182,77078245228215523250667568),(183,1148550411231813822),(184,104463672189070),(187,3579091728801431027721),(190,869298641998848141),(191,106111194005528),(193,12282159236),(194,9002857882560231677973),(195,1148502577308114996),(197,9408924968811891384480),(199,7859236318339858276500),(201,1044962122512515238),(202,4612194980716322824245),(205,896271856888782856),(208,981903480318443653),(211,77379554481081215094096017),(215,9445872508401713111253),(233,1153027619828457617),(236,262472608174232553299601072160),(239,37480869849646856606982217),(240,1148557009375518910),(241,116561924366501),(243,270245117720600596),(244,1139511872741122100),(246,1135032458745217093),(247,77077913267912831046582324),(248,10773132750418941878276),(249,10773348923201055662084),(250,10773348927599370608644),(251,95118829191208),(252,95118829854760),(253,125905692565544),(254,90718635196456),(255,125905154768936),(256,125905155432488),(257,9408852905719288570009),(258,125905692565556),(260,125905155432500),(261,774709854475821097),(262,1148557009375371469),(263,1026915284114505769),(264,328789163828871193),(265,831929559901807477600748306448),(267,1130524467044843668),(268,9408924951217557668015),(269,100617059360808),(270,20771337619643250378581239380951842820),(271,127005338427432),(272,100616522227752),(273,127005875298344),(274,127004801294376),(277,5172638440534374841756971646812201),(278,860287595594170409),(279,1035923583015108649),(280,864792845494951977),(281,2535563670948754556267826742935596),(287,128104313167912),(288,101716705206312),(289,990910129816936500),(290,1071984270166614182),(291,64986515060305552884154408),(292,6789194543930004275240),(293,8560118009300832780328),(294,864792845495762985),(295,8560118003803140194344),(296,8560118009300832550952),(297,8560118009300698333224),(298,1148557009375469775),(299,139104395829441),(300,30225543832836829366861830),(301,119861130412236),(302,9408979022454189686972),(303,107),(304,37782769240634789804351524),(305,1031427681042202664),(307,1031386441974095889),(308,633898146676441616215547707565),(310,12483674284),(312,9002979499001959817349),(313,170159794802603160596894770792457960554504),(314,9335137995816192155860),(316,104466155307150),(317,9445881515600095199415),(318,623988277804234894565006475317),(319,1035946125621125267),(321,896316941429547060),(322,4612194969170645196841),(325,139647976636440),(326,1031428780554657844),(327,138554371768461),(330,1148550411231617196),(332,9335065929424986906758),(338,12819341489),(339,828746454008995975),(340,1144046262788145329),(341,7932969247040316112936),(344,118761685328007),(345,16980426977),(346,1040455773099253903),(353,14295408692),(354,8449455563653923258420),(359,1148550411634352318),(361,140204713058356),(362,106114751782952),(363,97318524297256),(364,132503030849576),(365,106114751766568),(366,499942443484299308),(367,132503634845841),(368,97318390079528),(369,132503030833192),(370,106114751537192),(374,132504104607784),(375,132506789388328),(376,132503030603816),(377,9445872508949119877265),(378,1139541013222342862),(379,963876435411542112),(380,131956429430928),(381,77380661335251488196714671),(382,12282388532),(383,12550823988),(384,33853944789819433645621292),(387,12953575613),(388,1026920780799844405),(390,9335137992516650082369),(392,29139474259987),(393,567044850160771231534715207733),(394,990909028627521670),(395,1148550411231920273),(396,14905446628855839596585),(397,846777896022474804),(398,9002857885867223318580),(399,9002857885867223187508),(400,9002839868169239298100),(401,9002857882567748780084),(402,17114734785),(404,66801010715975157009154181),(405,106114751537294),(406,968382783818195111),(413,69823436044559764602110084),(414,101717106917416),(415,101717107744820),(416,106115288719400),(418,101717107744808),(419,106115287646248),(420,1130506872912248884),(421,101715093651496),(422,106115288473640),(423,73752924114242076028510225),(424,833265996822650921),(425,131957033566249),(426,864792843481686057),(427,10000318516),(430,802216581217963555740656402436),(433,10810246937490304999433),(434,328801260268757017),(435,628937015646912955181301923987),(436,8560329705974398378119),(445,563003286044188704),(447,105015642619928),(449,140203907670209),(450,140204713017569),(451,8523364137141049639047),(452,16980091054),(453,106115557072948),(454,123709421158593),(455,139101174472756),(456,77078356178960822726000823),(457,77078356151918331220648109),(459,12684992564),(460,139100905906228),(461,16980090932),(463,77380144857958016494207101),(465,21341143103),(466,1581247),(467,1148557009375125556),(468,106115691372716),(469,1139534415615606868),(470,1148557009375207613),(471,631424986422634005957142962326),(474,4612194978517903646793),(475,9408830365177337749556),(477,77078356138432274840223933),(484,631406850432217254000570531888),(493,117658012352564),(494,3726625152293264719880),(495,1144032515134251140),(496,1099002018432221337),(498,55528894308372),(499,140204712960225),(500,8486398587000874860689),(503,1139543212245655766),(505,9408938480159858057268),(506,58337681405931762257895564),(507,77380144857962414540718253),(508,109411205955716),(509,116008275722372),(510,1022420481855356980),(512,100615582834820),(513,3837377684225433083936),(516,128108608659496),(517,118211795796118),(518,563003285440167968),(519,132506789404712),(520,10810242428942808555524),(526,116561924366468),(527,1148557009375428821),(529,631419243434595935922469150870),(531,72846340790326953545629736),(532,69823768085957489353498677),(534,117661570228358),(535,126457663250566),(536,8560329705973257527336),(537,1013423728363749521),(538,77380661366775036320866470),(542,8707894651364685938852),(543,131951059804241),(546,64987548226606215304986790),(547,1139548160517644462),(548,117110941868084),(549,3837359656632179695633),(550,1135023666544517213),(551,4612122918173140287520),(553,112710210723974),(554,9002857885867223064628),(555,113809252466820),(557,77078319244940828349309135),(558,8892344050210917417096),(559,869295894159327284),(561,1098998720098902164),(562,77077581330138584218648710),(563,72846303851798961427906600),(564,4612194985665198825513),(566,8818052631172173340720),(570,1080995317242536077),(571,39034206437380),(573,139103322161345),(575,846777894947946533),(576,1153061708447400155),(579,72846303851792363083071528),(581,508966138500735024),(583,7932924208294592192552),(586,1080995317242536140),(587,7637744768020833730696),(589,4169450606597618802705),(590,1139543211977146573),(594,77077913376038259464462529),(595,1148557009375043636),(596,752158315127275528),(597,1026920776773312585),(598,5192928283521619301012814726438944),(599,1013427024415604872),(604,123709353918617),(605,4888635188482196504399435908841512),(615,594277717488728213050944028805),(616,126459138875433),(617,118780651418715173846941700),(619,117112150016204),(620,9408807852129016610960),(621,7674624745369370665000),(623,7859159749997756579892),(624,1148550411634630839),(631,77380661420846272885686447),(632,1787969185918369801),(633,4949492321115697447272464794386473),(634,118211594543239),(635,7969961819877632319624),(636,7932969250889076621465),(638,990910679573102740),(640,1130522268021588116),(642,9261364524272049627284),(647,9408807852128613900340),(660,1139534415145017417),(662,1148544361098018840),(663,118211795673241),(665,8117414157132474925108),(674,77077913376038260135559344),(688,139103053717710),(693,8449626711987856973876),(694,9335151509363248971948),(697,140203907358892),(698,10805116944),(699,8302007727800557142149),(706,140204712960193),(716,77078319285472674971123902),(721,486445941139087401),(723,9335137996365679403184),(725,532377689335526381674998005785),(727,1153060606586601646),(729,7969682573058819367045),(732,1062977070777794724),(735,140754603065555),(754,1148557008704381141),(760,9408924968811891458255),(765,1135037413527888044),(766,855784544783220788),(767,9999712309),(774,68726255427661),(775,328784215422476295),(776,110016861775407820495560748),(777,990910129817288756),(790,7969961814377993764916),(793,9335151512112028197038),(804,1080995317645107374),(806,4888645092304779248445423617441966),(808,454910296508121096),(809,3136275291041106698257),(814,140204713058511),(835,16980549684),(837,16443547700),(838,16443416628),(841,851242456342405152),(845,1080969473349263401),(852,118210453495962),(853,77682819061743790233108658),(854,360328107062009881),(855,100616857895057),(857,77078356151924928558661780),(858,76473561187221734990266528),(859,9002812843821622140980),(862,1085494519158989007),(863,1153060608667254972),(865,46733271146521),(868,7969880749585170899077),(886,1076479072627450006),(889,1153061709319930076),(893,126458535805143),(894,1751958533056086060),(895,1824004580007124998),(896,382828510462550021),(897,887249263464357913),(898,46733808017433),(900,328785314934104084),(901,631419243840523382536120090759),(902,9408924972660920164535),(903,8781690634858913194150),(904,3318037),(905,3350805),(906,981897982156210240),(909,7674638256168252850309),(910,1153060608666992819),(911,3318049),(914,3252517),(916,3350821),(917,17281444662627844496142567349436874756),(919,3285287),(920,4612122914325856264217),(922,73752887684684622807072900),(923,1751958535203831884),(924,562985690569449504),(925,436895898267099168),(926,1819512527466643500),(927,1842030525603495980),(929,18610672678221916912980718385530798089),(931,4612068862333228064789),(933,17114554581),(934,563003285440143392),(936,1130533264211607716),(937,118761685434439),(939,9445881514501724758214),(940,140754603090092),(942,105561505751093),(943,936832844864520327),(944,118211594469529),(945,3252549),(946,123151745187864),(948,8449622214436684669076),(949,140754603122926),(950,1148532817837670579),(952,477433793344028748),(953,1783483732595425356),(954,1148536114828992690),(957,14295687315),(958,4612194982366664065072),(959,9408965495159814340742),(960,1148550411634614491),(961,3318097),(962,37480611536681379847323724),(965,132504104681649),(967,17114710203),(968,8523368657784918974599),(972,4132561611055247695909),(973,8275532637153536987399143838810156),(974,9408884439714182652111),(975,436900845800923153),(978,139647775719556),(979,571996308344739298056640659609),(981,1139510768799875124),(983,7785350241959946649652),(986,8523251547150365327510),(993,8449568153646620778548),(999,959367336950964276),(1010,626471413208899039531325980860),(1014,4612194980715517452305),(1015,1103508367040241870),(1016,3726625152843020312601),(1017,959367887646474292),(1018,117657543164036),(1019,1148550411634647175),(1020,14295408774),(1021,139102516609076),(1022,68723033874473),(1023,66498779337642041846841396),(1024,4827785482275393497908434744713224),(1025,563012080190726176),(1027,83572547723273),(1028,118210386124864),(1029,1153045214162231456),(1043,1153045214162231489),(1044,33853944663714794848952324),(1045,77378373754333815620501654),(1046,106115288719412),(1048,118209782145156),(1049,855785096552194183),(1050,118210453495860),(1051,563003285439946777),(1053,76171182027701718755057717),(1054,1031444175261311109),(1057,120409275179158),(1065,454910296507981865),(1077,1130504672546816052),(1083,55529364168745),(1084,15301681193),(1086,8301732974134400450693),(1087,42041784868923809233638378988866027665),(1088,9445881522747994710199),(1089,8302025743848468381841),(1093,1153061708514123948),(1096,73753330465089727553150993),(1105,140199410892852),(1125,9408681751889541693606),(1126,77078282337941882249027756),(1130,123709488275654),(1136,1040450275608510599),(1142,382835107532316694),(1143,101166680678452),(1144,855785096552300596),(1147,140753663434957),(1149,633901773527669425848832401556),(1150,138554572243049),(1152,14430150809),(1155,8302007711854148894856),(1156,12953575596),(1157,15101305038),(1159,68725986992196),(1162,140754602909879),(1163,55615199897253658359308340),(1164,1153061708514517164),(1167,1148519072331514006),(1169,101715093749800),(1170,101709120864280),(1171,9445881522748867313852),(1172,77380586962747860722294825),(1173,9408979022453115945148),(1177,42041906573270440252408935167459459104),(1178,9445872508951536042172),(1179,9408920465210451886263),(1180,118209782317201),(1181,32039854985043497118449708),(1182,9445602264933595545753),(1183,139100570148916),(1184,8892375605650314879142),(1185,9445881489759491457177),(1186,72544293960510362747142292),(1187,633901773527669423098173849748),(1188,1153060609606819892),(1191,105015844151461),(1198,140204713033953),(1199,626473226744648405331644784657),(1200,140200551833772),(1201,8412399913481976782872),(1202,968380035106267314),(1203,140754603065563),(1204,88520954478656),(1205,1153060607592603709),(1206,950360688727212182),(1207,1139534415481462938),(1208,8412670166289969750057),(1209,1148557008301629628),(1212,508942496047505425),(1213,7969822190145161461893),(1214,9298122889030571696181),(1215,743151116342337574),(1216,689131017068421254),(1217,1153061709319823567),(1219,1098999269854716051),(1220,139100905914420),(1223,869295895434543239),(1224,16980336855),(1225,9335097462319832735908),(1226,73752924452052736723288116),(1227,9002839870917078843444),(1228,1026938368489332777),(1231,3837377660034230853670),(1232,4169419059958408093734),(1233,1080922741421121609),(1234,596759038729724023150413791284),(1235,11073396756),(1236,436884902143926289),(1237,1153054008711504025),(1238,1026926273861558336),(1239,1080989267109322861),(1240,508960090381426720),(1241,9445881484811622039724),(1242,9445818464106941382829),(1244,140204578291884),(1245,4169292949822187552793),(1246,140753663172792),(1247,83015275585544),(1248,55531511914569),(1249,77380144857950867520725084),(1251,1153045214162165920),(1252,140200283209878),(1255,1139543211641413805),(1256,8892375605649576943782),(1257,125356540076101),(1258,9408668240540568223894),(1259,9002857885867558862900),(1260,1013428127484280985),(1261,9408924972111030304974),(1263,4169401049959085973529),(1265,8892393620049025999012),(1266,8302016734450324480084),(1267,68913383840948187807686681),(1268,454910296507981849),(1271,4169432588350818664516),(1272,1148555909729673388),(1273,5172586441913867753692171475402886),(1274,12685000756),(1275,140750374273088),(1276,4169419070955336572998),(1278,140754602909886),(1279,1148544913673740501),(1280,73753035317191154129543332),(1282,9002839868169843277876),(1283,46732801245209),(1284,8707709976289488437393),(1286,37480611545690228369489991),(1296,8560320698775009263749),(1297,68727060865116),(1298,990898033511268492),(1299,140204511707319),(1301,828762947891413044),(1302,959376132037197876),(1303,990909028627644563),(1304,7674638263316085088398),(1305,8892267487368991350926),(1306,1031445275444158597),(1307,1035951624051941529),(1308,3726571094801937383449),(1309,3837359658831538552840),(1310,113260906021007),(1311,1040437078246555688),(1312,594278926303732231058777817224),(1313,7342313105275409211460),(1314,1139529467276443801),(1316,118761685950614),(1317,292766963879583761),(1318,532377689335602942867589439496),(1319,8302025743848468701344),(1320,9002984003701568995476),(1321,9445818464106941358256),(1322,3837251556495415623705),(1323,138548733771828),(1324,4169432575156477370376),(1327,8117414164280642797713),(1328,631419243840446817494164095028),(1331,123709487784083),(1332,138546787024920),(1333,12953559214),(1334,1026926273861517332),(1335,77077913263409231419187252),(1336,896317493198864519),(1339,604183958513357732669514055828),(1340,88515048620080),(1343,9445818456959042052256),(1346,68727060865084),(1350,16980353230),(1351,7969822190145161576581),(1352,1139511871801598004),(1354,1040450275608043652),(1355,1153061707843231934),(1356,1144032513120985220),(1357,14631420108),(1359,140202094755904),(1360,9408708773487305965734),(1361,123709488275606),(1363,77078356151939223887921345),(1364,1148555359034024119),(1365,15435898921),(1367,140200014716980),(1368,2515281263461018231586559636373536),(1369,1044962122310688903),(1370,1148514122985586833),(1371,8523219974115425591321),(1373,77380661434328480975609908),(1374,1013431426019287174),(1376,1085494519158849702),(1378,508966136420106257),(1382,77379960331966626354667573),(1383,1153045214162190489),(1386,1099002018633785491),(1387,8855256889681965973529),(1388,14429610036),(1389,828762948495474838),(1390,12953559092),(1391,7932969250889076342836),(1393,8117414159882596286597),(1395,68916889244808477129572404),(1397,140202162528403),(1398,1148536114828992564),(1400,1139534415213011092),(1401,140202833617080),(1402,8265109734953529311382),(1404,139653278244933),(1406,968375087236694163),(1407,73752887684684618646315140),(1410,1153061708514181292),(1411,16106987561),(1412,508960088569397265),(1413,1148550408010080308),(1415,1148557008704381135),(1416,1135032458745126981),(1417,127008090284164),(1419,17047519337),(1420,16107995241),(1421,15302312041),(1422,1080989269122424916),(1424,9445818456959310561487),(1429,1148550409084076093),(1432,68723839246356),(1433,17114325164),(1434,68725584339012),(1437,4169401060404647960601),(1439,8117490733720645304465),(1440,4169432588350818648072),(1441,1134998375629815860),(1442,508960090381459488),(1443,140754603188414),(1444,328785314934104086),(1445,508942496047636512),(1446,105557411659800),(1451,106115355779217),(1452,8855121764102300934165),(1453,131948576833633),(1454,68009936535594184767242373),(1455,508960089911697440),(1456,12645591728132),(1457,6493974569610130817159),(1458,828757999954894900),(1461,3837359659931050475552),(1462,436884902009708561),(1463,73753035317191154599231637),(1466,869296994879152144),(1468,1148524020133584948),(1470,53332421550148),(1472,896320791733747847),(1473,140754603188407),(1474,17114833089),(1475,963854442897129524),(1476,46733271146501),(1477,9003002018100078477460),(1478,9003096602489420095684),(1479,14832804046),(1480,77380144830940816575168676),(1481,10805051408),(1484,562985691710398512),(1485,1139548160517644476),(1486,7859236316688711581841),(1490,140204712665271),(1491,1067415241476603984),(1494,1040455223410622617),(1495,131407076188294),(1498,9445872513900143747292),(1499,8265109735503285125270),(1500,864753257372328000),(1505,140204713058487),(1506,1153061705292939440),(1509,1139543212379906212),(1510,9335178535360133865660),(1512,1153054010859167904),(1513,3837215523849904463880),(1519,140204713058542),(1520,140204713058535),(1522,1153061709319905511),(1524,123709488251033),(1525,563012082606809141),(1527,118211594469559),(1529,140204713058494),(1530,1148557008704118973),(1531,9298127387684947132540),(1532,508960090515644448),(1535,508960090381033489),(1536,8389484636),(1539,968378385771675814),(1540,68725651284027),(1541,1139534415213011140),(1544,7305658333200229924999),(1546,141295566585920),(1547,9408807865323961450646),(1551,3837283095438514528281),(1564,436889297707253777),(1566,972895731307823254),(1576,123709555318929),(1577,4169432575156343218193),(1578,1148557009375502524),(1580,52232909922324),(1581,9003002018649834406021),(1583,140204712927415),(1584,1153061708514181295),(1585,1153061704084750486),(1587,1022438075987951764),(1589,1153061709118578919),(1590,1153061708514320574),(1598,9002984002601856114836),(1599,1040450275608510671),(1600,8781690634858912858247),(1601,1148541614803255489),(1602,15436669071),(1603,118761685926023),(1604,972895730904801415),(1606,9335137996365948010660),(1612,138003206561927),(1621,71939646596753318401589398),(1623,4169459613796873404433),(1624,4169459613796873543697),(1625,1135039063399170237),(1627,4169459613797343305769),(1629,8892253978219376681096),(1631,128108541542441),(1632,77380661380308926557970608),(1633,8486475169637500305542),(1634,824256599484973119),(1635,120411020517526),(1639,1148518522240155798),(1640,1148533915738488982),(1642,1148557009375502556),(1643,7674638256168252833927),(1645,81915294171144),(1650,68010047315137820840108168),(1653,3910970977696532979718),(1657,4612122903329531928601),(1658,9408924972660920205478),(1661,1134986279256858705),(1663,16108011625),(1664,9445881522748464226476),(1667,76473413523137769741950997),(1668,554661822953447983371139596436),(1670,1013428126947401881),(1672,131957436235919),(1673,72846562344937562689806512),(1674,138003206561942),(1676,4169459613798484222000),(1677,9445602264932790157472),(1679,118761685704851),(1681,55617340012327121138876448),(1683,6789226065828122886280),(1686,7969961801733610045575),(1688,12684009508),(1689,7933050317332106633369),(1692,9335178527112722571438),(1694,436884902009765913),(1695,68725986992188),(1696,9445800424966601416864),(1697,8707908163811694452869),(1700,1153061155536502808),(1702,1148555359906357420),(1703,1067476821242126496),(1707,68725986992148),(1708,968389378673025159),(1709,1148550411634647206),(1711,1071984270166999175),(1712,127008023134343),(1713,140204511600833),(1715,8449599695888791535749),(1717,9408920472359357907134),(1718,65289927187904618030112904),(1720,7342313103625336520777),(1722,1148549856643383348),(1723,7969961814929762992278),(1727,968378385838825638),(1728,1103486374659940518),(1729,118761685827767),(1731,436884902143983641),(1732,68726725238869),(1735,126457663250599),(1736,563003285440045109),(1738,968380035106267302),(1743,563005485268770889),(1746,563005483121025065),(1748,123709488275664),(1749,563005484866117705),(1751,262462935513112367475948830724),(1752,508942496182009897),(1753,140204511707329),(1754,68726724976693),(1757,468426593351049284),(1758,123709488275639),(1760,134705275658393),(1763,508963938873499696),(1764,140204712927422),(1766,1148550411634614455),(1767,1148557009375518903),(1768,8818399452329718177942),(1780,140198000787508),(1783,5922721126019523290836145675747332),(1784,68726725025851),(1785,9408708772936409096342),(1786,1153060609606852813),(1787,932349586739216529),(1789,9408708772937214402710),(1790,1135013219036790836),(1792,7121271975400315388054),(1793,468400752277233669),(1797,1148550411634647238),(1798,9408979020804653899959),(1800,68723436593188),(1802,9408965491310919418006),(1804,9445881521099398504638),(1806,1148557008704381103),(1807,9003096605238333579460),(1809,4169450606598088564777),(1810,3578997148809330630676),(1816,1135026966690889852),(1817,8818052631171032424489),(1819,1148519072331612326),(1820,1157565304919687264),(1827,1153061704688918681),(1831,819738700769828885),(1834,563009333223759925),(1836,77078245453459831351672985),(1838,42041906573286160531337529889851080849),(1839,140204511649967),(1840,4169450606595940933671),(1842,8043708257725960003718),(1844,6494042131851214160008),(1846,1139531663681945745),(1849,9445746396066469290144),(1850,83571205734424),(1853,1157565307067269232),(1854,1148536114761842854),(1856,9298172442926566744188),(1861,824254400864452758),(1862,4169459609948582707241),(1863,76775645027646455489609894),(1866,436899746289295377),(1867,13221199957),(1882,1044962114592628775),(1884,77078245453459831821435030),(1887,941349636483694696),(1892,4169459613798484017169),(1893,88255274473445787185610756),(1894,102266125295759),(1897,72846340961463739788607638),(1899,9408979020804116979894),(1900,1126020866947776659),(1903,3837359656632179826705),(1905,4169401049959085973521),(1906,436871705521192977),(1909,123152349528105),(1911,968380035039117478),(1912,7932955736241568268441),(1913,125357211328576),(1914,9445872513900344991932),(1917,1148557009375174839),(1920,824253300547436686),(1922,9445881522747994513591),(1923,9445881522748665733303),(1924,1040432681274671254),(1925,7969822202790015082632),(1927,55531042054164),(1928,3837251565841264443409),(1932,9408884439714383716527),(1933,8707854109071898083473),(1935,633901773675301928532467703975),(1936,328780366661976081),(1938,1130507972356915350),(1939,120409275236502),(1942,1022421581367271574),(1944,15435898981),(1945,15436906601),(1946,1153060608063275196),(1949,16107618409),(1952,9408979022453518598337),(1954,118761685827737),(1955,8117526762517664243845),(1957,932349587208978577),(1964,1031444175731146949),(1965,436884902144081945),(1968,4169324488765286457369),(1969,140204511256687),(1975,8523265057949247438998),(1976,123709488152729),(1977,1148519072331514009),(1978,950363987329343654),(1979,81920394698793),(1981,3837359656632313913361),(1983,499957836982730796),(1987,13429734148748914237484),(1989,17047617641),(1992,855784546461073543),(1993,9003002017000365523077),(1994,3837251568588701106181),(1996,1040435979809603719),(1999,77380661375795979873607830),(2004,1153060607929049304),(2006,532377689335526381674393968648),(2010,3136275284443231625238),(2015,9798992004),(2018,1148557008301678808),(2022,963854442695893129),(2025,1144052850327527509),(2026,563003284903239712),(2031,4612194960923569856553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755658 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfe40d484db016d 0x12641aa85870856 0x1d42868bef0b12 0x166436786d301ae) (w 0x19f433f83051cbe 0xce45a18f250ce6 0x7b205bc3c5123e 0xd941aa8ab70016)) (q (w 0x108433c88950666 0x88c1e28bef075e 0x22520f6c7e9016e 0x1b3c73d82c91376) (w 0x1fa40f686770b32 0x2dc1118215078a 0x171c68641ed90de 0x19921c0c5990da6))) (q (q (w 0x1364175861f098e 0x10940a98d6b1c62 0x2fbc19985c70b8a 0x1a544dc80750a1a) (w 0x7b41c086770cf2 0x2de1e280b70452 0x19e433681130d6d 0xf1c3208d6a82a7)) (q (w 0x8a637f84e883db 0xbae34883951de9 0x9b21fcc34707d9 0x1d8216cc2e305b2) (w 0x6a433b84d9990a 0x13b60dc812b1d72 0x3c1a284c53f1ca9 0x105c7c9452b8daa)))) (q (q (q (w 0xd04550453189aa 0x10542dc453b8446 0x1643da454b8c2e 0x10c41d48341085a) (w 0x1536053822e885b 0x154636889f10d9d 0x120c143802f0415 0xb0c22f420b8b7a)) (q (w 0x120e0418b5c88bf 0x154e78588331f7d 0x92a2adcc670879 0x7e412445718402) (w 0x15262a48a9a8b07 0x13da2c4c6030b45 0x7ec2b644f780fa 0x162e34186211326))) (q (q (w 0xda2c8c223091d 0xbc412945958572 0x4b41108df28b43 0x1b7417689428b47) (w 0x80451045a5869a 0x2b7a2d4c4090b2e 0x106c52845ad8766 0x170664281a88b63)) (q (w 0xb6227bc34d09ed 0xd1424782510606 0x4340fe831a8b87 0x5a61118168821b) (w 0xcdc19a80e304a1 0xcdc10d826c81c7 0x9464ea89610606 0x160a2e2c3051bf5))))) (q (q (q (q (w 0x35c7df82db0106 0x19cc33e867f060a 0xd3429d85a30446 0x17261b8830e8b07) (w 0x27ca209c7630825 0x168c111826504d6 0x9ae1d985830a76 0x172a091c1230b89)) (q (w 0x88c65545838446 0x2d8a2d1c40f0c6a 0xb8404c85c580f6 0x38e071824e8b9b) (w 0x93e19882a50495 0xc3a2d0c0810b41 0xe0c45e45cf81d6 0x231c2ecc8630baf))) (q (q (w 0x15c11745db9186 0x1e2c17488cb1c02 0xecc1f6821905da 0x262423884ee80af) (w 0x1a3c30d80b30d72 0x31ac45e40b38d0e 0x259a10cc8c50d1e 0x2cc4c487150c7a)) (q (w 0x15a1f6c3ad0cba 0x102c5db40578682 0x1c53444ef885e 0x18f410d84348bbf) (w 0x103c10f8940886b 0x17b61dc893c8bd7 0x17be3428983154d 0x16d464685a703c5)))) (q (q (q (w 0x2ed41af867505b2 0xbbc3418615126a 0xa0e141862c83c7 0x260c0348dc10de5) (w 0x169e0a1884086bf 0xbbc30c82e30cd5 0x17ce25e8ace8b6b 0x17d617781ff0b71)) (q (w 0x229a2fbcc871985 0x26d446645f990a6 0x233a301c6350a8a 0xb6c136460590a6) (w 0x1b441f886970c82 0x7ec50043f18d9e 0x1a5c54d864104da 0x1b3c4fe86d10cda))) (q (q (w 0xee44fe46078b2e 0x48609082031536 0x189410384190ea1 0x1b4424c85f68407) (w 0x106626a851511aa 0x77424181230aa5 0x18261a083b30a36 0x28b427f8c7d0a91)) (q (w 0x182e4fe8a9a8a93 0x19e46b14625952e 0x75c5e846298a76 0x182e0b7860a8c57) (w 0x18ec33483f7197d 0x16fc28943f7897a 0x18be0eb8d1a8c5b 0x18de261861f0ccd)))))) (q (q (q (q (q (w 0x3efc09f8b810a25 0x187c3268cbf0406 0x9fc33b8679052a 0x2a6c2618aa918c2) (w 0x9fe04383b302de 0x271c7398a7f1535 0x72e28a81cb0c3f 0x187a2a6c0ad0a99)) (q (w 0x18644f1461f8a2a 0x7ec2db464783f6 0x3efa325c6830c46 0x1f603e864d8106) (w 0x213c378868f1cb1 0xc1403e46658372 0x19ae0fb89d68cd3 0x1f42340c1fd0641))) (q (q (w 0x212c4228855002e 0x1a661e28eb88d23 0x227c3f089e91191 0x2e0427746b1911a) (w 0x289c288867f0932 0x1a3c35bc3c50a1a 0x1a44378813d0a46 0x28aa332c8af0cca)) (q (w 0x4fe19e8221027e 0x1a1c19e83990cd5 0x19945c1884e8733 0x1ae65c188488cd7) (w 0x211c362cd9110ad 0xd1472346cd9082 0x19ac33286cd0dcb 0x1b34372884a8d9b)))) (q (q (q (w 0x4ac63146cd8cca 0x21340d681ff16ca 0x11346cf84b10afa 0x1994422884710aa) (w 0x1b343358a570696 0x19ae3668aaf1096 0x1b343358aaf1091 0x9ee1e2827a8cd7)) (q (w 0x199633586910cca 0x19ae45b8d911131 0x2bb2332c665115d 0xe8427646cd867a) (w 0x1bd61708b328dcb 0x1ef237bc1f716c9 0x70431886f99962 0x4ac4618eb90da6))) (q (q (w 0x1d4436546ff9156 0x25424a80cc8e2b 0xd5c7df805f0d66 0x344408e813b0296) (w 0x1a1c34786d31d72 0x12560dd8ad90736 0x142a1e6c3cd1a7d 0x1b4433b8c99175e)) (q (w 0x214129450b8d9e 0x1ec417781ff05e2 0x363c2894719909a 0x1aec38e8671091e) (w 0x2fcc1d083d506d6 0xd1409882510c3a 0x213c32e86d50d1e 0x14fc227448f915e))))) (q (q (q (q (w 0x123c46c844f86ea 0x143c07e86f6891f 0x3a546cf834b0e32 0x73478546bb8a7e) (w 0x1eec28e8849010a 0x14fc6f48e950d76 0x123c1a582d314ae 0x367c38c448f8cca)) (q (w 0x34606887b08a3b 0x1b540da865d1706 0x4c19687748d77 0xfa40428cbb018e) (w 0x4c412882e30f8e 0x1c943cb4013868a 0x364400941f383e6 0x9466c888b68027))) (q (q (w 0x37a2009c6c50026 0x295c1a5852d0a3a 0x6b40da86bb0026 0x4e0a08665091e) (w 0x2a6a247cc6d1535 0x237a28ecc171e4e 0xffc2fa46bb8eba 0x14ac42245f58c02)) (q (w 0x2a6c6fa86b08def 0x1b54347865d0df6 0xf1448a848e8d63 0x1b5435888490a56) (w 0x123e00985230cca 0x1bec358c0b31535 0x123c45786d50cba 0x123e00985230cca)))) (q (q (q (w 0x1c6609e8d150d6d 0x4c29186c50cd6 0x1b3442b466b891e 0x36242fa884c8e47) (w 0x97c3b88dab166a 0x15f42bc84890e9a 0x21122fac6cd0a7e 0x1f422fac5f50d9a)) (q (w 0x17d4396c1b3002a 0xffc48745f58e46 0x98c6d588ac8e47 0x31442481d906d6) (w 0xdec398853f0912 0x221c45b88b10366 0x123c33585f50fb6 0x219c44f80130cca))) (q (q (w 0x231436a82188027 0x4e00988bc818b 0x146442b834519c9 0x23620ecca6700fa) (w 0x1fa10cc0130566 0x3efc29a82011d2e 0x314454d8c891106 0x2e62159c1d10a32)) (q (w 0x21543d882cd0dca 0x17d61a28d6c891f 0x14640e882b3091e 0xace533807d146e) (w 0xacc42a8a851099 0x14641ba81d10bea 0x4c4578a6700fa 0xc22159c8670432))))))) (q (q (q (q (q (q (w 0x23621f3c85707ce 0x4c1f3848f98be 0x3243f045f58566 0x219c15985f50ccb) (w 0x1b5c34789488567 0x19340b045f5916e 0x146408481d11a5a 0xacc0b0ca670696)) (q (w 0x2ac54d464d8026 0x2ae66b80d30136 0x12fe26284bf1535 0x321428944c58156) (w 0x19ae75c81a90cee 0x34c04c80a904d9 0x1204073858719ae 0x2a603d84c508b2))) (q (q (w 0x39e0c3808110f9 0x116656c813b1f7e 0x272433586f50151 0x4fc56b81d50276) (w 0x15fc28840a986ae 0xb841f48a31076e 0x19ac59983c7033a 0x2b5c0ea818708b2)) (q (w 0x2a63f086cd0152 0xcf413189171191 0x2a446b836b109e 0x86415980130c9a) (w 0x227c4468867115e 0x28dc24e8a9a8153 0x215c1f382550a32 0x4c054848f0433)))) (q (q (q (w 0xc3436187da84c7 0x4c0548263116e 0x187403486be84c7 0x2364159c6db0cba) (w 0x4c0548219052a 0x25ba10cc26306d6 0x18f454d826d06c2 0x257432e809d0566)) (q (w 0x222c424409d9b92 0x86445b8acd0c3a 0x4c05486db04c6 0x7444e38a9a8433) (w 0x1b6c28c8a370be6 0xace36187d084c7 0xdd4054801304c6 0x29c421742638432))) (q (q (w 0x1d468685f30cfe 0x184222cc519068a 0x116433241f383e6 0x4c10c80a90db6) (w 0x215a10cc8af04c6 0x182a131c6cd05a6 0x98c05444598db6 0x12f466042198432)) (q (w 0xbbc0ff8b911536 0xe7c0c542638db6 0x37c54d84bd0c76 0xbbe36d81bf11ee) (w 0x2a436d875905c6 0x4e45782190026 0x227a054c0690de5 0x17b2009c8670026))))) (q (q (q (q (w 0x86636c834d072a 0xae416d82d50791 0xee427642d587d6 0x19e435b439f8026) (w 0x1a441a08965027a 0xe7e1cf85230026 0x142a1e4c0130b4a 0x10d453544818772)) (q (w 0x24943e883b300ae 0x120202bc6dd0796 0xe7c36e83c90a46 0x9ec42b439f8026) (w 0xf2636f83a51b92 0xe7c4278341126d 0xeb404e44358026 0x213c1d9862e875b))) (q (q (w 0x15cc13282ed0dbe 0x4e009839f086a 0x25ea1cfc6df04f5 0x4c4574435839e) (w 0x197403c8cd48027 0xb361668ec88903 0x1b12247c1bb0f81 0x3b2a262c6f104f6)) (q (w 0x30544fb44118822 0x8420844ed8c9e 0x8627484eb0a7a 0x34e43f2864505e9) (w 0x1a0c4c8817502e6 0x34440d5868f144e 0x19740344173944e 0x6ae09e8eb882eb)))) (q (q (q (w 0x289c3dc86310599 0x1bc413d42f58376 0x8c0f98e108823 0xf5414b8b3101e2) (w 0xdd40d9816b1a7a 0x22dc62f884881e3 0x210c7a58a9a8a17 0x2bc12d457f8382)) (q (w 0x72406a80d30136 0x7263a082d081a7 0x1dc42488ba70fc9 0x3432168c5350a6e) (w 0x8cc32d42838506 0x922119cd890916 0x215a124c32f054a 0xc2c274432f9aae))) (q (q (w 0x15062a08b448917 0x2d0403980031381 0x212c42689d301ee 0x2114428884110aa) (w 0x15ec168857c8007 0x11cc265407396be 0x26406a84970522 0xb4633d876081ef)) (q (w 0x21744328d9f10dd 0x174c204800288e7 0x1a0c4af80d08b4b 0x1e746c888570d1e) (w 0x1f4479d80030b2e 0xe42088551096 0xb463ce842505a1 0xe00985a50005)))))) (q (q (q (q (q (w 0x212400181410d21 0xd140b480e28007 0x165c1b482230262 0x2a3469c41698812) (w 0x5a46c887e90d1e 0x165c2048f190f3a 0x4c41a2891e8b4b 0x27e42108d828bdb)) (q (w 0x148c3f387df0962 0x88c2d285ed0fae 0x17b43ee45a58026 0x169600982230b4a) (w 0x25b44328d710a25 0x248c258813102d2 0x217443688630fa6 0x4c00182230b4a))) (q (q (w 0x34640f285948b4b 0xb3408f80770622 0x1de00d803d00be 0x1dc41d8a8d0b15) (w 0x2a6c26987070e2e 0x51c08e8cc70036 0x3c642cd80f5029a 0x10242e586310086)) (q (w 0x6cc00985970446 0x35c33f844480ef 0x165c341864b12c2 0x88c20481931e32) (w 0x364447e8076823f 0x231203bc013023e 0x4c08f80770192 0x143203bc1410a46)))) (q (q (q (w 0xb361e28c070cfe 0x50429180130446 0x3d40d98147023a 0x222478788ba888b) (w 0x1de07a8077088a 0x148c03b88090599 0xc11185a50282 0xd147b940778026)) (q (w 0x22b2166c2230fb6 0x1dc41c88dbb080a 0x178429a85370a7a 0x22d43478b3b17f2) (w 0x364445b88871162 0xb3445584458366 0x4c001807710c2 0x19c441e85ba8007))) (q (q (w 0xd7a03bc50d198e 0x4ac03b42cd8dae 0x1f4428c8a950402 0x165c204879d0006) (w 0x16bc54d40778026 0x2c3c70e80df077e 0x2fac3f486d71b92 0x1dc42a84290fbe)) (q (w 0xf9a03bc0030026 0xc03b81410192 0xd7e2d387d280ef 0x1de42480771081) (w 0x14347df858709b5 0x19cc33f830501ae 0xda478c82230672 0xda1dfc5970812))))) (q (q (q (q (w 0x804040858d1d7e 0x7541df88310a0e 0x181c55e8cb10f52 0x1f5c3f3837f0bc2) (w 0xda4021819302d2 0x88c20485cb0c62 0x4f405b40378b2e 0x47c01b80c90087)) (q (w 0xde00180770026 0x19520ecc2cd03b1 0x180429289c103be 0x18c42d783851536) (w 0x25745878e1d077a 0x1f7c3f486d71b92 0x57a0ecc25f03b2 0x1464098834500fa))) (q (q (w 0x2a143ef81d114ce 0x35da0ecc1d906ea 0x77e28c8131068a 0x77c3eb81d90fcd) (w 0x10a0eccb190446 0x76407a8c5f1662 0xc03b8013006e 0x7660a187d2806f)) (q (w 0x88c00181df006e 0x22da01bc01300ee 0x147c3ed8fc50192 0x16400f80e3068a) (w 0x18fc00780091566 0x10240c985cb08ca 0x2600982230b2e 0xcd44a281070801)))) (q (q (q (w 0x1afc339834503a2 0x1c14782892b0fb6 0x22dc36b8b0f00d2 0x244568beb080a) (w 0xdc4308887116a 0x4c00180770446 0x2613a8cd48007 0x88c42b8d911095)) (q (w 0x139a007c0091ab6 0x1a7442589d3089a 0x3e0078012803f 0x249a01bcbdf10ad) (w 0x18d436a8e0d0776 0x88c1228e7c80ef 0x103c31a80370403 0xe162708582806f))) (q (q (w 0x18d40078037003e 0x3e0098003081e 0x4c0018a3f1ab5 0x21bc60a8be4803f) (w 0x7c4328d9f0c9e 0xc007885d10c6 0x2f7c45b400f8026 0x22ac6c880130c6a)) (q (w 0x3c430800f0006 0x1e742618a9a801f 0x1b6c63586750c06 0x19d4365401f8f02) (w 0x103c31a82230b96 0x7c42480378db6 0x4c001840f001e 0x1f4410c88568007)))))))) (q (q (q (q (q (q (q (w 0x215442280170006 0xd041118d7e801f 0x4c00780178766 0x2e94462400f8006) (w 0x3e001800f1096 0x866422853f0955 0xfac16d89b90da5 0x172c10f8a6b069a)) (q (w 0x29ac16a42db839e 0x10241dc82db0c82 0xd340e782190b2e 0x211479d86910962) (w 0x3c001801310aa 0x3e0018013002e 0x4c00780171095 0x2a347a0400f8006))) (q (q (w 0xb6e36c89830d06 0xeee29d867d0861 0x3dd433e839301ad 0x88c29d82fb1b02) (w 0x35e36c83b30682 0x3c0018b85116d 0x102451188ac85f7 0xeec02c84648727)) (q (w 0xd0411183b3066e 0x22d21ddc53b0cfa 0x4c42483bb0726 0x3c455853f0006) (w 0x129454d400f85f6 0xbee31a86dd12ce 0xc0098383001d 0x48636f8120801f)))) (q (q (q (w 0x10243ce83a50c0d 0x2114787884d0b2e 0x48431486df1c9e 0x4c001800f071a) (w 0x8fc3858fbe8007 0x4341fe82ff03ee 0x4240f4893f1522 0xc009834b0736)) (q (w 0x9b43208d5e801f 0xff417f81f71f7e 0x7a449f8a91021a 0x3c1a5839b0212) (w 0x3e001801314ae 0xcc4086c8ef12c1 0xcf41118afd0676 0x7a6348852305fa))) (q (q (w 0x3e0018013001e 0x164211fc2191095 0x32cc18d433b85fa 0x16dc2dd8b6f08f2) (w 0x165c20481ff0d16 0x1a741a5833b047e 0x21746cf8864847f 0xcc40868fbe8677)) (q (w 0xcf41118afd027e 0x8fc0f4410d85fa 0x3e00780030026 0x7fc3458e970b75) (w 0x259c54d41e98b2e 0x2ce32e86d50166 0x112c0fe85a10f8d 0xc45888bf7112a))))) (q (q (q (q (w 0xcf4111800b0b46 0x103c53488c510ae 0x9b417f83208063 0x7fc34585eb16de) (w 0x396207859701ca 0x212c22681e90431 0x7f412789d6847f 0x4fc2e58fbf0cde)) (q (w 0xbf419e822315fa 0x103c0598031047e 0xc009800f0c6a 0x26417080d4801f) (w 0x10240f440318376 0x17ac33a8e5e83d3 0xe644b08330847f 0x212417e833d0446))) (q (q (w 0x3c0018013116e 0x221c4e088ac849f 0x38da0f4c53f03d2 0xbfe17e833d0446) (w 0xc00981e9049d 0x3e00788ab001e 0x4c00182ff1091 0x103c52982fa83d3)) (q (w 0x93e17686dd0c6a 0x215c17dc6d70151 0x2c204868b0f3a 0x4c00780030b2e) (w 0x1a1c58780a88697 0x4ec60840a98dae 0xe4e215822500f6 0x23bc4358e5f1145)))) (q (q (q (w 0x33426d8ecc8733 0x39c04a80811392 0x3a041c983571f7e 0x1f1c0ea80df0202) (w 0x22545888a6918a6 0x2a41a58b1911ce 0x3360098003001e 0x11e420e80df1079)) (q (w 0x1a2c2db85bb0f3a 0x3c2cb840903fe 0x1cda073c0130006 0x7c4390836307ba) (w 0xddc1308f0f003a 0x150c0b087d10d46 0x26bc4268d890d42 0x97c42089d3108a))) (q (q (w 0xc073810d1632 0x3360668013001e 0x7a2073c2ff0025 0x95435840cd819a) (w 0x904072410d8db6 0x3963c08d5b04c6 0x218425681ad0319 0xa3c1b0835b0db6)) (q (w 0x198416c85fb1c32 0x130c52989b50c06 0x434072845b1536 0x103c3c086db003e) (w 0xc00980cd0c6a 0xd1c57940cd801e 0xe001800f019a 0x229c009811f108d)))))) (q (q (q (q (q (w 0x88c2f6400f8006 0x167c18840cd8026 0x1e1c221865509e2 0x151c6dd848d0922) (w 0x2fe429384030f0a 0x3343ec81b31676 0x12c458e889d1142 0xc44d88a5110a)) (q (w 0xc42f800f108e 0x1bc413d8846801f 0x2264001800f0d3a 0x13e4135400f8006) (w 0x2262066c3b30446 0xd041118337027a 0x211c00180130766 0x802007c00f0006))) (q (q (w 0x3c072c40f0c6a 0x226400188470026 0x43662f800f8006 0x1194027805901c5) (w 0x88c2cb84090326 0x76c0428d2680b3 0x1fb459887b901d2 0x4344538059113a)) (q (w 0x33442f888503be 0xc452800f068a 0x136a042c0130446 0x37c1828fbf13ca) (w 0xf1460383931272 0xdd44bc87b903aa 0x229400786290286 0x2143ec80130446)))) (q (q (q (w 0x2264001810d114e 0x21600188470006 0x24643ab82d904d1 0x1e0420786350f1e) (w 0x3c04280cd8db6 0xada007c0e70026 0x87c1e380ad05ae 0x3c42340138c82)) (q (w 0x37446a640038006 0xcb2007c2650786 0xcdc19986d30c92 0x1a3c513884e810b) (w 0x39e1648e8d0c62 0x2154086c1b91cb1 0x39c0868844823f 0x1bfa073c68f023e))) (q (q (w 0x39c4258889078a 0x39e0018aab0d1e 0x39c29187190d21 0x216007808481cf) (w 0x1312073c0e7115d 0x39c128810d8796 0x2e1443340e7917a 0x574430411f81ce)) (q (w 0x636208884082c3 0x64e08f80e710c2 0x28f20edc6790109 0x305c0d48f250a9a) (w 0x33a0efc13d0d32 0xc0c2ff8b5706d6 0x73c1a18dfb1a12 0xb2c25b816c83d3))))) (q (q (q (q (w 0x37ec0f486790f76 0xecc00185e30252 0xd0c0ed8dfa82db 0x77a0f4c3b30262) (w 0x7a43f08bff1726 0x22bc46c83b30a7e 0x47c0738193109e 0x218a073c8d70006)) (q (w 0x1bb4277411f970a 0x19dc33f8b810da6 0x22f20c9c50d0a22 0xf140ef40e781ce) (w 0xce4157822e83d3 0x7a20f8cb810da6 0x4747cf41ff837e 0x224c71c83b31f6a))) (q (q (w 0x4ac0ad420190da 0x90662f80e6843f 0x2d2c1d081ad03bd 0x90446c83751fbe) (w 0x219a0efc00311ae 0x213c07381df073e 0x36c43008acc81cf 0x2d1c31883a10cae)) (q (w 0x77e36b82c912ba 0x22ba120c2ad045d 0x5ec15340e781ce 0x1d840d184dd07f6) (w 0x1040638425015e 0xe8458487b101a2 0x211474686311ad6 0x8c416481b90256)))) (q (q (q (w 0x212c00180e71082 0x1e47bb89468083 0x1b644268983039e 0x39c0208bf505b6) (w 0xf347ef40418006 0x215c4258841089e 0x3efc103807e80f3 0x6a405680a704da)) (q (w 0xe94575812b1392 0x86439182670f62 0x212c03c81cf108a 0x106001804110ae) (w 0x371c11b829d05b9 0xebc19c40799d1a 0x18043f286710ce6 0x1a3c6b586310cae))) (q (q (w 0xe24546807f974a 0xf140dc81ed182e 0xc2f180e70592 0x3460208ba50262) (w 0x2a342bf84531cd9 0x1a6c0e081a9014e 0x7b4318863f0cb2 0x217425883c5144e)) (q (w 0x178c07380d110c6 0x2e9434781310006 0x18fc54640d18082 0x1fe5d28d6b00fe) (w 0x73459f417b878a 0x81e1e580b68383 0x21bc10cc3b30845 0x39c0688131040e))))))) (q (q (q (q (q (q (w 0x4c410c40d18082 0x1a7410cc411040f 0x106073804101a2 0x1a42068c3711a7d) (w 0xb2474682519ec6 0x4f40bd42618006 0x7b41c48263908a 0x1a3c130c2610796)) (q (w 0x1042f182c901ce 0x9a61e584c50006 0x9ae48f867f075d 0x2024153c3c50eea) (w 0x1a3c5c2884106aa 0x8ae09e822a855f 0x9a4157885710de 0x9a6020800301ce))) (q (q (w 0x3bba086c69d0219 0x19dc33f86d30b8e 0x1a4409e85110a1a 0x6341d282af8a46) (w 0x39c134869d021a 0x4f4153410d8082 0x39c3478b8506aa 0x104086884b0006)) (q (w 0xf1415786f084d3 0x434425826904f6 0x1812020c04101ce 0x18fc4498a8d0722) (w 0x1a3c0738003144e 0x10442a804111ce 0x39c10c8854821b 0x866020810d0d3a)))) (q (q (q (w 0x43410c8b591aad 0x3bc2020c0411186 0x8c45d6410d8702 0x19fc1e2810c8433) (w 0x48410c80750cee 0xc02080e7059a 0x36c44b586568243 0x2aa418442198592)) (q (w 0xe84341821912e2 0x372403482fb0c62 0x1b5c3478b0f12ba 0xc2f1804101ce) (w 0xf2402142198242 0x104073821910ae 0x4f433c826a8087 0xe8415982198eea))) (q (q (w 0xf2c1ba83551fbe 0x2bcc42042698006 0xe7c0ec426b86a2 0x39c021826904d6) (w 0x10e09080030082 0xbec34186051125 0x2cc410041d9961e 0x48442a8b590fce)) (q (w 0x15bc02181d911ce 0x10607380030082 0x26843398215199d 0xe2445686270d82) (w 0x2a340f683911d16 0x2a6c34783c51c2a 0x4a41e288431c2a 0x6e40ae868f01ce))))) (q (q (q (q (w 0x2124020800302c2 0x5b443040438082 0x22dc42488ab1b22 0x2122021c0410086) (w 0x22ac0738161088a 0xc02080430fb6 0x48441b88b68243 0x10445580430fb6)) (q (w 0x21842f181de8087 0x34a090c003071a 0x32c425087bb1f9a 0x3efa069c5e3196e) (w 0x289c33c82031f32 0x64414080d30c62 0x96c0518b3101d2 0x58c42188611216))) (q (q (w 0xad47458887034a 0xe344be88ad0b2e 0x48445b83c50352 0x10c0e2812901ce) (w 0x2242069c0410006 0x10cc70a87bb0cda 0x25f4456888701a6 0x10c0e2838d0242)) (q (w 0xc02083c50252 0x22da069c0411092 0x1f6c07a81df1662 0x10c1c6886101a6) (w 0x22d402080030bc6 0x4c469140418082 0x213c17e833f002a 0x10e02080030592)))) (q (q (q (w 0x1d841a9867f0289 0x228c54d842505a2 0x34e08489910d66 0x7b44c486870372) (w 0x10452b8043014a 0x29443380438006 0x1a1c06940e78082 0xfcc13640d39312)) (q (w 0x1cc0d680d28243 0x7b44c4885d0962 0x21a443180030bc6 0x10c52b868701ce) (w 0x3462021c041014a 0x178c164804304a2 0x1252069c0030d1e 0x1edc0d98d870742))) (q (q (w 0x257c16480d30fae 0x10c2f1868f0d0e 0x236445e80030082 0x1c2c2886681a7) (w 0x10400180431cea 0x2364069811f01a6 0x180454686c081a7 0x35ac318863f0cae)) (q (w 0x2d2c1eb836b0742 0x178c16483cb01a6 0x1a3c02086870006 0x23bc2918b1281cf) (w 0x51612681ed1146 0xc1e580e7002a 0x39e06980430082 0x2adc00382db0289)))))) (q (q (q (q (q (w 0x10400180e71cea 0x47a0a2c0d30086 0x215a073c14501ce 0x39c46287e9156e) (w 0xc020804301a6 0x8dc0c28c588087 0x19e43b880230536 0xe8424486cf0cda)) (q (w 0xf5c2bc857d06d6 0xb24401874d1696 0x14fc2f18c091802 0x34c00a884e81a7) (w 0x10c34e83cb0de2 0x632073c0410006 0x20b4576411f8d3a 0x1a4208fc11f109e))) (q (q (w 0x47a0a2c041106a 0x39e020804301ce 0x47e052800b0675 0x1bc40698bb90af9) (w 0x1a740018041014a 0x1f5a069c0430a7e 0x34c29f857d0962 0x2adc348415d8086)) (q (w 0xc02080d302ba 0x11f438a40d381ce 0x213431881e50ad2 0xa1468c8079076e) (w 0x59c6cf83b50962 0x1c8c0c3884503da 0x6d460487b10212 0x14fc34e82c9002a)))) (q (q (q (w 0x47c4204079814a 0x29437880a500f2 0x1a7400185e30082 0x1e606980e70086) (w 0x5143e98ab71081 0x39c06980790e5a 0x104203cc0030082 0x218a069c69d0796)) (q (w 0xc8a069c0d3106a 0x34a073c11315c6 0x212c02180790082 0x17c52c404380f2) (w 0x1440ac88450f62 0x71409584210212 0xc2f18f7117d2 0x10c28c828314ce))) (q (q (w 0xe5c4ca40798082 0x109431640d38d16 0xee42a841138c7e 0xc0f4884e823f) (w 0x5760f48002828b 0x2b405389f50a65 0x5b628e81a90136 0x1b1c4778c811f7d)) (q (w 0x5b656c816d1666 0x4ec66d83991f7d 0x14420c2cad9023a 0x5b42c0890b084a) (w 0x44c48581a682db 0xd3c3d8818502da 0x8540f285970d16 0x245c52a8211109a))))) (q (q (q (q (w 0x178c1af824d0592 0x1040a280a910ae 0xc038804301be 0x2dd203cc0790fa2) (w 0x1a5c15c8631195e 0xe946b18bc50da2 0x211403c86df15ba 0xc02185e30082)) (q (w 0x1e409e808c80f3 0x1e60208043028a 0x258a046c3570589 0x44e1658ac504ce) (w 0x1ab432c83531d69 0xb2c25a82671376 0x6fc03c41458bc6 0x19dc0f840438086))) (q (q (w 0x115203cc50d0a22 0x16b44d9866d0716 0x10c0208d7482db 0xf1409e8172830b) (w 0x1f9c003815d0d1e 0xc02180411186 0x10c42a81850822 0x2adc6ba87e682bb)) (q (w 0x230c020885502ba 0x21520aec0030086 0x10c020815d106a 0x5ce28c828282bb) (w 0x19441ee804701b9 0x1c420287f10296 0x233c306889301bb 0x7fc054800b11ce)))) (q (q (q (w 0xc2b788dd002a 0x1040ae81730fce 0x20b40b640a98086 0x2a44368e391552) (w 0x15bc021804105fa 0x4ac2d940a982ba 0x10c054885482bb 0x38942728c1e8087)) (q (w 0x22ac44384b11676 0x2abc3ed80030bc6 0x2b7404640a99092 0x20b45bc87db000e) (w 0x2a4455886107b6 0xc02180411092 0x2e1c23f8236811b 0x23c4198812d042a))) (q (q (w 0x1c9a054c2fd067e 0x1a7c03081f50452 0x11a432b823b046e 0xddc01182a10536) (w 0x1c042fa83590592 0xdac1d080a90fb6 0x22c42f18b4b07ae 0x218442480150592)) (q (w 0x2340208003071a 0x10602188b50086 0x24e475c839d00fd 0x36c43dc81ad0742) (w 0xb2444d8b6d1696 0x10445285e30d1e 0xbd475c40438006 0x178c453868f0742))))))))) (q (q (q (q (q (q (q (q (w 0x1040988003114a 0xf5c0d68e5880c3 0xc45282c900c2 0x5ec02088a70d1e) (w 0x226c098804306d6 0x22942f188a70592 0x6aa021c0030082 0xe84453868f05ea)) (q (w 0x22942f182c91b0e 0x1f6413080410006 0xb2444d88470086 0x22942f188a70d1e) (w 0x1042021c0030082 0xf2c02180618d3a 0x212021c041108e 0x19e41a183b3040e))) (q (q (w 0x64a03fc1311bf6 0x1d4c4ef40858a46 0x226c442808d8a46 0x1fc452813d0fb2) (w 0x10c42f80030082 0xbea021c041108e 0x1e2054c95d0dda 0x229c7ef83a1021a)) (q (w 0x19dc338867f0152 0x4c403f807510be 0x1e645285190506 0x3f7c1d0821903fd) (w 0x317c45383cb06aa 0x2294423804300f2 0x221203fc0410006 0x4f419c821514aa)))) (q (q (q (w 0xbf400a83d70742 0x1e43ec82c900fe 0x229442380430bc6 0x217a03cc0410006) (w 0x1044238079073e 0x2a3c2a940438086 0x1fe0b3818680f3 0x10602080431131)) (q (w 0x2252021c01507ad 0x179c0208aab03c2 0x14c11740a98006 0x19fc3698e7d0c7a) (w 0x6a405b84d90cee 0x215c3f481310372 0x245454d410d97e6 0x14ac09481b91c2a))) (q (q (w 0x22dc3ed868f0daa 0x2252086c10d1092 0x3d40d9870917e6 0xe8402080c5021a) (w 0x102096c0030796 0x5b600183cb021a 0x7d4392874f06f9 0x39f410a823704ee)) (q (w 0x315445b885705fa 0x166c380836b06b2 0x10400381b31a7a 0xb4c46241738006) (w 0x5ec054817282f7 0xe84020812d02da 0x5b6192886e825b 0x4b460a832513ed))))) (q (q (q (q (w 0x3644096c0410c9e 0x26e41018fbe82e7 0x16643fb85e91e32 0x22ec10a899e82f7) (w 0x22f42cc817b1e4a 0x6b40d2851d02c6 0x1a741d0804107b2 0x4b400183750796)) (q (w 0x3bac0b9884b027a 0x5cc45581730006 0x1f8414684d082e7 0x6140058878830b) (w 0x18044d2418d8006 0x37a46cf86a1109a 0x1043e8884f0c6a 0x1ca46f741a78a7e))) (q (q (w 0x1224011879b0536 0xdec2cd83770e9a 0x34f40d98701081a 0x14fc604825f13ce) (w 0x6421c88288357 0x8dc11d8b7d1b12 0x8c244829b0ee2 0x15f405e874d0af2)) (q (w 0x30240d581a7002a 0x14fc00180410c9e 0x66096817304be 0x228c029817101a5) (w 0x4f473e8293045e 0x279c1bb836f0046 0x540c683d9156e 0x642f3884505fa)))) (q (q (q (w 0x5cc00183a104be 0x2abc3ed4019825a 0x2124020864f0356 0x2abc3ef40538006) (w 0x22ba05ec52d0016 0x14c2ee80bd156e 0xc09680191092 0x2c45d401982e6)) (q (w 0x39f2029c5dd117a 0x14c4558765006a 0x5cc00c884b05fa 0x1b744d540198006) (w 0x217201ac8670fc2 0x2943e840bd8e1a 0x21920d3c84102e7 0x1020d5c28d014a))) (q (q (w 0x4c42fe40bb8176 0x7661928840838b 0x14740d2816302f5 0x1f4c43288090372) (w 0xfa0bdc2cf03b2 0x7ac4cf823d0536 0x7640bd8034807f 0xe84020803f106e)) (q (w 0xe8c3ad872f0d3a 0xfe09680030032 0x2f605e832510cd 0x76401f85d30bce) (w 0xfe00c80410006 0x219a096c1d90081 0x4b405d8b4d156e 0x2a7c00c803f0006)))))) (q (q (q (q (q (w 0x176400c80410c9e 0x236200cc0410032 0x11ac180403f97e6 0x243c7c386a682f7) (w 0x23dc54d41d98a7e 0x1b6c367869503bf 0x23dc22c416f82de 0x10436d83a103e3)) (q (w 0xba413f40198032 0x1b6c001885710de 0x5bc02041f58082 0xc00f8aaa82df) (w 0x179c44385d30082 0x1b6c58241ff8006 0xf2c6c3810c8403 0x80e0018041018a))) (q (q (w 0x15fc65d80a71301 0x4ac58581010352 0x212c4d4872d0f62 0x6b41018375002a) (w 0x10400183d707a6 0x5b402041018032 0x1043278c15168e 0x356c30084f282db)) (q (w 0xc23986a10bd2 0x19b429f869d0082 0x219c31a85990186 0x5b434e804110c6) (w 0x2cac35240c38202 0x15cc17480410a7e 0x5b402080c30bae 0x2e0c42640c38202)))) (q (q (q (w 0x404494888c8203 0x1a3c36a8c5518d6 0xc1e9836b0082 0xf1442b42078032) (w 0x8a410384a68453 0x81e06180411666 0x8de42b83b310dd 0x9461d284ed0081)) (q (w 0x28ca103c0c3040e 0xedc2b4819d08e2 0x42403f818704ca 0x26a439687b11666) (w 0x6b41ba80151096 0x10400183d707a6 0xf14420407f8d3a 0x1fc12dc3a5033b))) (q (q (w 0x1fe0618019040e 0x30e6ad87f70459 0x80a059c0b30bbd 0x21241e2801506ea) (w 0x193c54f83d707a6 0x1fe00c807f0082 0x2f420b6c25102d9 0x10436d860b14f2)) (q (w 0xdac04e82288407 0x64020820307a6 0x1ae445b420380fe 0x1fc02086db0406) (w 0x9344a7831c8407 0x146433c86971386 0x29fc365876b0a6a 0x2a6c25e863b0316))))) (q (q (q (q (w 0xdac5e8845901be 0xf5c1e981ad002a 0xf2c00180410db6 0x6403f82031732) (w 0x37c021884881bf 0x10e00c82031732 0x804368863503e9 0x37e02086db17e6)) (q (w 0x27466a897107d9 0x5d636d83ad02ea 0x1040ba823701bd 0x5bc03f40df8006) (w 0xe94021819d00ff 0x3644086404380fe 0x6445e8d87030a 0x10c2f388450796))) (q (q (w 0x63200cc0410006 0x2a44448d91156e 0x10c2f388450032 0x2444a40198006) (w 0x21141e2801880ff 0x6600180430bce 0x174c02080bd1089 0x10c00c80030bce)) (q (w 0x640ff80428033 0x14240bd890e8033 0x120442b804381a2 0x2a62cd864f1096) (w 0x10408680f50e11 0x43205ec0030796 0x2252068c3cb0366 0x2f0c068810d817a)))) (q (q (q (w 0xaec16080a9018a 0x5be02080030032 0x166c32780431179 0x5ba021c2c10576) (w 0x1040548043078a 0xc00c82c10576 0x148c08e81928087 0x3444a80031692)) (q (w 0x2fcc42b8a5714d2 0x215a054c0410086 0xf142cd864f0f56 0x2a602180410152) (w 0x15f410984a30f35 0x1e4c0ec83d10e9a 0x1cf437e873f0f06 0x2120b7c53f1812))) (q (q (w 0x28220bac28d027a 0xf5430c820506d6 0x340ba83a112c2 0x2a40b7884b0f7a) (w 0xb1c15d82c10086 0xae4020864f0006 0x362cd825f0032 0xd2021c3710d49)) (q (w 0x4b40208d5701ea 0x2ec4048084806b 0x166c01a812d0356 0x3412d800d02da) (w 0x36020800d0bb2 0x213c1e2803f0081 0x84c00a8844807f 0x18346cf83190f06))))))) (q (q (q (q (q (q (w 0x14fc0b78c091b22 0xb0415d82c704be 0xc01f88bd010b 0xfe00c80410c9e) (w 0x1c0d380bb1699 0x176400180350153 0x104006803f02da 0x34405e400d915e)) (q (w 0x2442b800b0452 0xc006804100fe 0x131c49487be8013 0x2a6c30d86670dee) (w 0xc36a865d12ce 0x10431a80190572 0x21dc1e8810c806b 0x34163803511a2))) (q (q (w 0x8a400c80030012 0x64163800d006a 0xc05980090006 0x24020800d0c6a) (w 0x26020816d018a 0x19b434a8b8d1535 0x2a6c30c8d12806b 0x166434a89b9006a)) (q (w 0x1a74096870d1e32 0x3431a85e90d7a 0xd602080190572 0x2a7c01a83c50185) (w 0xc00c8009010a 0xd6020800d0c9e 0x33a01fc32510c9 0x217442287d7039e)))) (q (q (q (w 0x21dc0f5836b140e 0x21415c803f1b3e 0x193c00180190012 0xd405480350082) (w 0x1043278003010a 0x36ba01ac0090032 0x110411a80651c22 0x2e2459880ef0e8e)) (q (w 0x2c444842106ea 0x193c2ed88bf1c16 0x7344fa8a5e807f 0x19607e850f0212) (w 0x1943ee80dd1111 0xb1c3de88bf0a6a 0x22ec6d280150c1a 0xc0048019007e))) (q (q (w 0x34020864f0bb6 0x2222032c0351156 0xfc45d80651382 0x3402080090032) (w 0xd44258003006a 0x179c01a88888013 0x2132004c0030012 0x1f1a006c8571dae)) (q (w 0xfdc4858cd5062e 0xc16386db0572 0x2402082950032 0xd408088d0806b) (w 0x104004800d0db6 0x25742f488d0801b 0x1040068635003e 0xfbc45b400d8012))))) (q (q (q (q (w 0x24020800d115a 0xdac04e88d8801b 0xe9c46c403590ee 0xc020884f006a) (w 0x21aa01ac009001a 0x1c24144808f01d2 0x1fa400a86671536 0x1d42fc84c90c6e)) (q (w 0x19d442b87c712c2 0x257436885bf112a 0xd431a878118d6 0x10400486db0572) (w 0x3400c8003058e 0x2a7a006c0090a16 0x24020864f01be 0xae4177400d801a))) (q (q (w 0x3402080358032 0x196457803f8012 0x101449d805f07b9 0x36246f8845d0c1a) (w 0x17a4300828f115a 0x18d42a28667110e 0x1a7436d82b900ca 0x22c416082bb001a)) (q (w 0xb1c01f87bb0992 0x10400480190006 0x2a7c01a800c8033 0x10400480190c9e) (w 0x58c4c080d48013 0x28c26382df014e 0x27240d486af034a 0x360dd81290afe)))) (q (q (q (w 0x1f6200cc1290afd 0x2444f4035955e 0x8640068354807f 0x1ee41e583d50742) (w 0x373c453837516da 0xc44d8041007e 0xf1400640658012 0x1ee403281b30fb2)) (q (w 0x373c453837516da 0xc44d8041007e 0x2adc01a400d8012 0x226c01f8899001a) (w 0x2442380090006 0x1b6c1e281f08007 0x1afa001c0410006 0xeac54d8637054a))) (q (q (w 0x9540f08e0d1a02 0x363c086350db6 0xe0048003108d 0xc42f83830081) (w 0x2404001c03f0012 0x10dc4df840a8013 0x1b43a140358842 0x2dac1ff8612807f)) (q (w 0x11b436840658ee2 0x3efa03fc3a1079e 0x19203dc07b0102 0x15f42bd85350a4e) (w 0x15d2032cfd50006 0x5c45c583ff13de 0x108464284990ac2 0x4f45f78a271d72)))))) (q (q (q (q (q (w 0x33fc26a895f078a 0x235c00186850d1e 0x2164278411109e 0x3ae431881bb0df1) (w 0x33fc1e2813d144e 0x104434788891186 0x2164338085109e 0x197420f854f1535)) (q (w 0x26c2e2408f841a 0x2761388a9b1f7e 0x128c7d685cf007d 0x24c01a8f94807f) (w 0x138c0a5814d1f5a 0x272049c00309aa 0x20c21a409d8376 0x28e04a84968107))) (q (q (w 0x17dc46a84931b51 0xc042851509aa 0x1ec73280c0810b 0x4d409d874b062a) (w 0x4744258c390f62 0x215a054c003171e 0x1ec05140b3970a 0x47461c87b105ca)) (q (w 0x6f45758c171f7e 0x135442583a509ea 0x76c19940a38006 0xecc1a080bb827a) (w 0x316a042c84f010a 0x145c54a8c7f0ac2 0x358205ec68509aa 0xc52061c00309aa)))) (q (q (q (w 0x397c3d880c58712 0x1a14347884112be 0x6c479040cf8006 0x215406180ce81a3) (w 0x30e04280030aca 0x126c3de83930629 0x397c1c484470c02 0x230c43188890aca)) (q (w 0xc042868f0186 0x173c54282588187 0x3eb415f80630046 0xdd40d98d3d02d6) (w 0x215c42084b119e6 0x1f4426a8855108a 0x30c00486bb0006 0x17ba031cf3b1096))) (q (q (w 0x20c54a40c38db2 0x2140018517069a 0x29ac18a408380c6 0x110c03687b10026) (w 0x2e3c28984210856 0x1f4425880a30152 0x18c26a8855108a 0x212c0418003010a)) (q (w 0x27fc04240639e76 0x2e2a031c00300c6 0x27bc7df83ff0206 0x20c428984210856) (w 0xc147df408389aa 0x20c428983390856 0x1d2c54d40a38446 0x2a608a8b8b082e))))) (q (q (q (q (w 0x111c7df86271db1 0x144c1e189610856 0x1a3c26a88310146 0x1a142b080a90ac2) (w 0x10440018063010a 0x2ac42be40a380c6 0x28c2128bee8153 0x18c001808509aa)) (q (w 0x36f40318085002e 0x2a6a00bc00300c6 0x2e3c3098fbf082e 0x13546b08ad90e96) (w 0x18e0018017010a 0x20404b82e10195 0x4d424f8fbf05f2 0x13d40cb819f1666))) (q (q (w 0x35ac21285130c7e 0x21426a80630c7e 0x10ac53040638006 0x7dc18f83fd044a) (w 0x2b741618b8f0ffe 0xd1c34684d508be 0xd2431f8db28147 0xc56e82c30146)) (q (w 0x18c00b8347010a 0x235463f854880c7 0x1a3426a8515190e 0xc042801700c6) (w 0x18e0478856802f 0x1e7c0e440858006 0xa5c01f87710e6e 0x33cc69e81271faa)))) (q (q (q (w 0x21043e883750366 0x1aec32784d5108a 0x2140018017011e 0x9bc0018901049e) (w 0x8fc31a878f04da 0xfe425884f002e 0x16643ce818f1535 0x3efc26f81530cfa)) (q (w 0x358456c874b13ea 0x9b40fb82c309aa 0x103c127823f0f1e 0x23c01f884f0c6a) (w 0x282201fc003002e 0x152c31d84cd14d6 0x18640fd85b50cc6 0xbb400185d31e66))) (q (q (w 0x5c2b982650dba 0x9b43238b1a810b 0x5c11f86350f1e 0xfe001884f007e) (w 0x1f4a051c1151acd 0x23c46c405780ae 0x123a065c003002e 0x167c44687e10896)) (q (w 0x17246da801d03e6 0xa5c0b580231c22 0x6b41ba83d907aa 0x3dec192885c803b) (w 0x193c00e80571726 0x108412f852f002e 0x13545f78c850352 0x32c09e83c50006)))))))) (q (q (q (q (q (q (w 0x5c072803f117a 0x3c4433401d807e 0x22f479880850fc2 0x5c047864f11b2) (w 0xfc12f80030a5e 0x18d41c24057803a 0x5c00e85d300ae 0x28b4289401d807e)) (q (w 0x15e34684d5132e 0x4dc7df81190d01 0xbf419e813f00ae 0xc01f801d0d1a) (w 0xfe0cb8418803b 0x187c01f840f003d 0x5c00e86db1546 0x6cc5a540178006))) (q (q (w 0x7642a884106ea 0x16aa00fc6890b61 0x2cc25888410366 0x135442a88450fa2) (w 0x5c0018b07007f 0x358406240578012 0x5143de856503da 0x222446287dd0186)) (q (w 0x213c26a80571186 0x15e00480170006 0x397c55a8181042d 0x45404a83f514d6) (w 0xffc0d88fbf0f62 0x16ac6b081bd15d6 0x12c400e83a51ec2 0x135442a88450fa2)))) (q (q (q (w 0x2c1c004805706a2 0x212c001884f002e 0x12c47b18cb6803b 0x1fa43eb87d30d1e) (w 0x15e00b80030a5e 0x10840d988090a25 0x21625889df0b56 0xb246c383a10175)) (q (w 0xd5402b808510ba 0xc00e852f09aa 0x2fba059c017160e 0x22543f489df0842) (w 0x14bc26a80b3174a 0x2ce00b8003003a 0x341c01a87031715 0x6cc38485ab01d2))) (q (q (w 0x1f9c5d2868510da 0x14bc26a88e71126 0x2ee00b8b070006 0xb2469e836b04c5) (w 0x15c042889510ba 0x5c583800309aa 0x15e00e80bb0166 0x2cc02b80c30455)) (q (w 0xc00e80170176 0x85409e891e80af 0xd5443182c914aa 0x222446287dd174a) (w 0x5c58380571186 0x184001801d0a5e 0x6f40f44057803a 0x158c04f8a2480c3))))) (q (q (q (q (w 0x14743fc8fbf07c6 0x358410c81bd0ef6 0xecc030827b027a 0xc00e84d500ae) (w 0xc031801d802e 0x18600487d080af 0xd943b9821d0825 0x3f5409380eb0946)) (q (w 0x1c2403385ab006a 0x138c1ba81b31692 0x5c2f3800309aa 0x21143ae8841013f) (w 0x7402b8061064a 0x2dc01d824080af 0x2d8448f81bb0352 0x4740758cfb0452))) (q (q (w 0x2d2438480670b56 0x135443783550366 0x5c44a85e70fd2 0x23c19280030a5e) (w 0x1860018057003a 0x4f45f781bb0b81 0x1f4c1ba8b6d0f52 0x3c11740b386fe)) (q (w 0x1dd448f867900b6 0x2cc04f880917de 0xd54030825f09aa 0xc02b852f002e) (w 0x27c1e28218813f 0xc02b852f06aa 0xfa45f7409f802e 0xb1c3db89390376)))) (q (q (q (w 0x1f5c26a8d3d0572 0xe8410c40b38a5e 0x21741ba80b31eb6 0x14bc1aa809f0fae) (w 0x18400b800300ae 0x8ba02bc01d064a 0x19e402d800f0432 0x4f45f78775123e)) (q (w 0x212c2978355078a 0x15c00b84d50bae 0xfa007c003003a 0x1a4c499401d8282) (w 0x15e12687fa807f 0xc0078a69017a 0xc427801d002e 0xc03180170bce))) (q (q (w 0x22544808056803b 0x3c00b8003003a 0xb2400a803e803b 0x1f9c73a868f0962) (w 0x179c001868d14d2 0x2adc04288d6807f 0xc29784d5007e 0x236201fc0170bce)) (q (w 0xfc0478a69156e 0x223201fc0170006 0xfc44a87d7004e 0x3c001801d0a5e) (w 0xc8c3b6871a803b 0xbf43e18830804f 0x161442b8dfd105a 0xc00e817f000e)))))) (q (w 0x3ca00ec00f002e 0xb0c36886cb078e 0x1f4c2588cb70c62 0xc004824d0fce) (w 0x1a743788b07001e 0x1fc017003a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,2089172),(2,623994324093756124719844851765),(3,1026874044844417049),(4,17114521753),(5,127008962437172),(6,77078356138428425810927700),(7,140202766688309),(8,119860593524871),(9,1148544910317723688),(10,100609676443681),(11,17114521640),(12,918838789870395537),(13,46730921975813),(14,1148541064711209057),(15,8449581681490282053765),(16,2028481146425118696888655218515988),(17,477416199010238508),(18,66498889919009148279898245),(19,23295403317660858783860243830905386571755819147316),(22,9408879933364500881543),(24,936843839980765224),(25,17047003220),(26,64987621482093425165860889),(27,9408924972110761615400),(31,5172608727857811803800620071723032),(32,17114726612),(33,68725651234869),(40,65289779474322297157992593),(41,8264965561484491259945),(44,77077544427636638461911080),(46,7932969247039242248232),(50,42373503393226028750874515584179404832),(51,238713322386694149),(52,139103322218702),(53,139103321989303),(57,23112715657917417652790079856194024746426688995360),(58,1013428127752708249),(59,77078356151944722721333431),(60,534847527736942039470343110802),(61,80274080735272),(62,84122438541352),(63,5192928242110854936240601046704161),(64,79723788017704),(65,332153976035876721188395918416134724657225),(66,4361238057634217774954667862990873),(67,1148541614736023735),(68,648593671881523241),(69,684622468900487209),(70,37222745124974950923126521014715228185),(72,66496823545855086094917649),(73,5172546794582833440444650325344262),(78,4949447750135758054342993802043432),(80,9335178530961013309619),(81,1031445275377049733),(82,12953264180),(84,307041169856040792502164881440),(85,65894131807253458274287751),(88,14831755284),(90,1008889889078911009),(92,32040113316031070714110030),(96,8117436691073865973896),(99,828746454143213701),(100,562996687028002841),(102,1148550411634614312),(104,436889297707237393),(105,1031422182813761588),(107,9408979015304142577704),(109,139103322169557),(112,1013428677709955093),(113,70124486763717618589302824),(115,73752592410659409078820916),(123,4868332958840008307124918316834952),(126,968374536943902772),(127,959350843269759108),(130,972894631259308211),(132,10268876852),(136,117108257234996),(137,45943793340321228845678609),(139,9408924968811891458256),(141,123709488275508),(143,1153061707843117228),(144,77078024029469556333707316),(145,1148524020133732499),(161,594281042625068489440999505945),(167,968389381894643865),(168,64986551926765506207555719),(170,1139527817807560725),(174,7969961797884983779461),(176,9408979005949635633193),(180,8523427204578262851624),(185,106115086319640),(187,3579091728801431027721),(190,869298641998848141),(193,12282159236),(195,1148502577308114996),(197,9408924968811891384480),(202,4612194980716322824245),(205,896271856888782856),(208,981903480318443653),(215,9445872508401713111253),(224,8117490733720175542417),(226,968378385771470900),(229,9445818456958974992577),(233,1153027619828457617),(239,1153054010859274446),(241,633901773564567417596147302440),(243,270245117720600596),(247,77077913267912831046582324),(251,95118829191208),(252,95118829854760),(253,125905692565544),(254,90718635196456),(260,125905155432500),(261,40546241087151246336802813209815195689),(263,1026915284114505769),(264,328789163828871193),(267,1130524467044843668),(269,100617059360808),(271,7969961814928219381908),(272,100616522227752),(273,127005875298344),(280,864792845494951977),(281,20771479613851612010047423596588285996),(289,990910129816936500),(290,1071984270166614182),(291,64986515060305552884154408),(292,472950223541218124266982146088),(293,8560118009300832780328),(294,864792845495762985),(297,8560118009300698333224),(299,139104395829441),(302,9408979022454189686972),(303,107),(310,12483674284),(312,9002979499001959817349),(313,170159794802603160596894770792457960554504),(314,9335137995816192155860),(316,104466155307150),(318,623988277804234894565006475317),(322,4612194969170645196841),(325,139647976636440),(332,9335065929424986906758),(340,1144046262788145329),(341,7932969247040316112936),(344,118761685328007),(353,14295408692),(362,42373057341171739452289521093693800488),(363,97318524297256),(368,97318390079528),(369,132503030833192),(370,106114751537192),(373,1153060609204117697),(374,132504104607784),(376,132503030603816),(377,9445872508949119877265),(379,963876435411542112),(382,12282388532),(387,12953575613),(390,9335137992516650082369),(392,29139474259987),(393,567044850160771231534715207733),(396,14905446628855839596585),(397,846777896022474804),(398,9002857885867223318580),(400,9002839868169239298100),(401,9002857882567748780084),(402,17114734785),(404,66801010715975157009154181),(405,106114751537294),(407,1135007168165748756),(414,101717106917416),(415,101717107744820),(416,106115288719400),(418,101717107744808),(419,106115287646248),(420,1130506872912248884),(422,106115288473640),(423,73752924114242076028510225),(424,833265996822650921),(426,864792843481686057),(430,802216581217963555740656402436),(431,72544072586067930839711808),(434,328801260268757017),(435,628937015646912955181301923987),(436,8560329705974398378119),(447,105015642619928),(451,8523364137141049639047),(452,16980091054),(454,123709421158593),(455,139101174472756),(457,1040449721154461736),(461,16980090932),(466,1581247),(467,1148557009375125556),(468,106115691372716),(475,9408830365177337749556),(495,1144032515134251140),(496,1099002018432221337),(498,55528894308372),(503,1139543212245655766),(504,633902377658380194606356889640),(508,77378373754336014173110312),(512,100615582834820),(513,3837377684225433083936),(516,128108608659496),(518,563003285440167968),(519,132506789404712),(531,72846340790326953545629736),(532,69823768085957489353498677),(534,4706091024657542326580500145471528),(535,126457663250566),(536,8560329705973257527336),(537,1013423728363749521),(538,7969862735735947329669),(542,8707894651364685938852),(543,131951059804241),(547,1139548160517644462),(548,117110941868084),(549,3837359656632179695633),(555,113809252466820),(556,1148550411231789246),(559,959372835851370548),(561,1098998720098902164),(563,72846303851798961427906600),(570,1080995317242536077),(571,39034206437380),(573,139103322161345),(577,68009936535594184767217704),(579,72846303851792363083071528),(581,414377899056341029),(587,7637744768020833730696),(590,1139543211977146573),(596,752158315127275528),(599,1013427024415604872),(604,123709353918617),(605,4888635188482196504399435908841512),(607,123709689569425),(615,594277717488728213050944028805),(619,117112150016204),(621,7674624745369370665000),(623,7859159749997756579892),(634,118211594543239),(635,7969961819875551797288),(638,990910679573102740),(640,1130522268021588116),(642,9261364524272049627284),(654,9408807863674694008982),(660,1139534415145017417),(663,118211795673241),(664,9003002018100078551173),(669,9408879915220948369448),(672,563012082338471968),(685,71335072956957909446852756),(693,8449626711987856973876),(694,9335151509363248971948),(696,70126146975193350708174888),(699,8302007727800557142149),(708,4612194982366663843881),(716,77078319285472674971123902),(724,1040457422299242536),(725,532377689335526381674998005785),(726,9408807857626910064692),(732,1062977070777794724),(737,596757224566015142690160705576),(740,68723436593172),(742,779210706197209128),(754,1148557008704381141),(757,1085494518957334568),(760,9408924968811891458255),(772,77077322994638614969917480),(775,328784215422476295),(777,990910129817288756),(783,9445818456958974992544),(786,1153061707843207358),(788,9408879932813805543464),(789,1153054010859167937),(793,9335151512112028197038),(803,8892371100950303449128),(805,9335097462319832473640),(808,454910296508121096),(809,3136275291041106698257),(820,824257148368265256),(835,16980549684),(838,16443416628),(852,118210453495962),(853,77682819061743790233108658),(855,100616857895057),(858,76473561187221734990266528),(862,1085494519158989007),(865,46733271146521),(868,7969880749585170899077),(893,126458535805143),(896,382828510462550021),(900,328785314934104084),(902,9408924972660920164535),(903,8781690634858913194150),(904,3318037),(905,3350805),(909,7674638256168252850309),(910,1153060608666992819),(911,3318049),(913,108310284738645),(917,17281444662627844496142567349436874756),(918,684600474036764705),(922,73752887684684622807072900),(924,562985690569449504),(925,436895898267099168),(926,1819512527466643500),(933,17114554581),(943,936832844864520327),(948,8449622214436684669076),(952,477433793344028748),(957,14295687315),(958,4612194982366664065072),(959,9408965495159814340742),(960,1148550411634614491),(968,8523368657784918974599),(972,4132561611055247695909),(975,436900845800923153),(978,139647775719556),(979,571996308344739298056640659609),(983,7785350241959946649652),(993,8449568153646620778548),(999,959367336950964276),(1015,1103508367040241870),(1017,959367887646474292),(1018,117657543164036),(1020,14295408774),(1022,68723033874473),(1024,4827785482275393497908434744713224),(1027,83572547723273),(1028,118210386124864),(1029,1153045214162231456),(1043,1153045214162231489),(1045,77378373754333815620501654),(1046,106115288719412),(1050,118210453495860),(1051,563003285439946777),(1065,454910296507981865),(1083,55529364168745),(1084,15301681193),(1087,42041784868923809233638378988866027665),(1088,9445881522747994710199),(1093,1153061708514123948),(1096,73753330465089727553150993),(1130,123709488275654),(1136,1040450275608510599),(1142,382835107532316694),(1149,633901773527669425848832401556),(1152,14430150809),(1155,8302007711854148894856),(1156,12953575596),(1157,15101305038),(1162,140754602909879),(1163,55615199897253658359308340),(1180,118209782317201),(1181,32039854985043497118449708),(1199,626473226744648405331644784657),(1200,140200551833772),(1202,968380035106267314),(1204,88520954478656),(1206,950360688727212182),(1209,1148557008301629628),(1212,508942496047505425),(1214,9298122889030571696181),(1215,743151116342337574),(1219,1098999269854716051),(1223,869295895434543239),(1224,16980336855),(1227,9002839870917078843444),(1228,1026938368489332777),(1233,1080922741421121609),(1235,11073396756),(1236,436884902143926289),(1238,1026926273861558336),(1240,508960090381426720),(1245,4169292949822187552793),(1246,140753663172792),(1255,1139543211641413805),(1256,8892375605649576943782),(1260,1013428127484280985),(1261,9408924972111030304974),(1263,4169401049959085973529),(1268,454910296507981849),(1282,9002839868169843277876),(1283,46732801245209),(1286,37480611545690228369489991),(1299,140204511707319),(1303,990909028627644563),(1305,8892267487368991350926),(1306,1031445275444158597),(1308,3726571094801937383449),(1309,3837359658831538552840),(1312,594278926303732231058777817224),(1313,7342313105275409211460),(1314,1139529467276443801),(1316,118761685950614),(1317,292766963879583761),(1318,532377689335602942867589439496),(1319,8302025743848468701344),(1322,3837251556495415623705),(1331,123709487784083),(1332,138546787024920),(1333,12953559214),(1334,1026926273861517332),(1335,77077913263409231419187252),(1339,604183958513357732669514055828),(1350,16980353230),(1351,7969822190145161576581),(1356,1144032513120985220),(1357,14631420108),(1359,140202094755904),(1361,123709488275606),(1365,15435898921),(1367,140200014716980),(1371,8523219974115425591321),(1373,77380661434328480975609908),(1376,1085494519158849702),(1386,1099002018633785491),(1388,14429610036),(1389,828762948495474838),(1390,12953559092),(1395,68916889244808477129572404),(1400,1139534415213011092),(1402,8265109734953529311382),(1404,139653278244933),(1406,968375087236694163),(1407,73752887684684618646315140),(1411,16106987561),(1413,1148550408010080308),(1417,127008090284164),(1419,17047519337),(1421,15302312041),(1424,9445818456959310561487),(1432,68723839246356),(1433,17114325164),(1437,4169401060404647960601),(1440,4169432588350818648072),(1444,328785314934104086),(1445,508942496047636512),(1451,106115355779217),(1453,131948576833633),(1456,12645591728132),(1461,3837359659931050475552),(1462,436884902009708561),(1472,896320791733747847),(1479,14832804046),(1481,10805051408),(1485,1139548160517644476),(1486,7859236316688711581841),(1490,140204712665271),(1494,1040455223410622617),(1509,1139543212379906212),(1510,9335178535360133865660),(1513,3837215523849904463880),(1520,140204713058535),(1524,123709488251033),(1525,563012082606809141),(1527,118211594469559),(1532,508960090515644448),(1541,1139534415213011140),(1546,141295566585920),(1547,9408807865323961450646),(1566,972895731307823254),(1580,52232909922324),(1599,1040450275608510671),(1601,1148541614803255489),(1602,15436669071),(1603,118761685926023),(1604,972895730904801415),(1612,138003206561927),(1627,4169459613797343305769),(1629,8892253978219376681096),(1634,824256599484973119),(1635,120411020517526),(1639,1148518522240155798),(1640,1148533915738488982),(1653,3910970977696532979718),(1658,9408924972660920205478),(1663,16108011625),(1676,4169459613798484222000),(1679,118761685704851),(1683,6789226065828122886280),(1686,7969961801733610045575),(1688,12684009508),(1689,7933050317332106633369),(1692,9335178527112722571438),(1694,436884902009765913),(1696,9445800424966601416864),(1697,8707908163811694452869),(1700,1153061155536502808),(1703,1067476821242126496),(1708,968389378673025159),(1712,127008023134343),(1713,140204511600833),(1717,9408920472359357907134),(1722,1148549856643383348),(1731,436884902143983641),(1736,563003285440045109),(1738,968380035106267302),(1743,563005485268770889),(1746,563005483121025065),(1748,123709488275664),(1754,68726724976693),(1757,468426593351049284),(1758,123709488275639),(1763,508963938873499696),(1766,1148550411634614455),(1784,68726725025851),(1787,932349586739216529),(1792,7121271975400315388054),(1793,468400752277233669),(1800,68723436593188),(1807,9003096605238333579460),(1809,4169450606598088564777),(1810,3578997148809330630676),(1817,8818052631171032424489),(1838,42041906573286160531337529889851080849),(1839,140204511649967),(1840,4169450606595940933671),(1844,6494042131851214160008),(1846,1139531663681945745),(1854,1148536114761842854),(1863,76775645027646455489609894),(1866,436899746289295377),(1897,72846340961463739788607638),(1903,3837359656632179826705),(1905,4169401049959085973521),(1906,436871705521192977),(1913,125357211328576),(1917,1148557009375174839),(1920,824253300547436686),(1924,1040432681274671254),(1928,3837251565841264443409),(1933,8707854109071898083473),(1935,633901773675301928532467703975),(1938,1130507972356915350),(1942,1022421581367271574),(1945,15436906601),(1946,1153060608063275196),(1949,16107618409),(1954,118761685827737),(1955,8117526762517664243845),(1957,932349587208978577),(1964,1031444175731146949),(1965,436884902144081945),(1968,4169324488765286457369),(1975,8523265057949247438998),(1976,123709488152729),(1981,3837359656632313913361),(1983,499957836982730796),(1989,17047617641),(1992,855784546461073543),(1996,1040435979809603719),(2004,1153060607929049304),(2010,3136275284443231625238),(2015,9798992004),(2022,963854442695893129),(2025,1144052850327527509),(2026,563003284903239712),(2031,4612194960923569856553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755658 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xc01f89010fad 0x13540428854807f 0x1b3a02bc0170006 0xe841b582c30692) (w 0x21741648d871a7a 0x50412680571126 0x3c00186f1007e 0x5c583801d0d3a)) (q (w 0x15e0078173007f 0x2bc104832b004d 0x4ec09a8b8f1f7e 0x184c1d28add0586) (w 0x1ec41ff81ad0a26 0xd3c5a085ab0842 0x135442a84b113be 0x1c400380030d1a))) (q (q (w 0x824013405b802e 0x2c1c02d8056804f 0x15e007803f002e 0x184c3b884851eb1) (w 0x15f42bd85350a72 0x1c6c7df405b8006 0x14745ab813b0332 0x10fc0c38b9d02ca)) (q (w 0x2b643a5805b0942 0xc56e82c3037a 0x48202dc3b90a82 0x3d6454d85970ad6) (w 0x6a460b8c85015a 0x18634684d50a26 0x1c449888f00b5 0x16e00b80a50fae)))) (q (q (q (w 0x4ec5ab80271f7d 0x1840b281991536 0x1d2c0c383b9173a 0x1edc56e82c315b2) (w 0x1c02d81ad0362 0xfc05280570fae 0xc007868d002e 0x29bc1384027803a)) (q (w 0x356201fc1bb0d1a 0x7bc01f8fbf0276 0x128425987a90376 0x32ea02bcad909aa) (w 0x13d42898a9b009e 0x2c2c01f8fbf0276 0x15c03281ad016a 0x1f4c3f18ad90e96))) (q (q (w 0x3c00184d50012 0x5c2f38027003a 0x1d9a004c027064a 0x41ae80f90e26) (w 0x2d2404980d9006a 0x1cb401fc7090b56 0xc26a84e31082 0x1c2cd80710282)) (q (w 0x2419280170bce 0x264228027001e 0x1bc42588e330da1 0x9e3e985e70fce) (w 0x54013805700c9 0x5c2f3825f0fa6 0x1a74004852f06fe 0x20d400e8003001e))))) (q (q (q (q (w 0xfa00ec00f0012 0xc26a84e3002a 0x1c2cd80710bce 0x2e4c60b4027802e) (w 0x10845c0842f1ef6 0x13544048513078a 0x9c55b85e705fa 0x16b2013c003002e)) (q (w 0x9c01fc82d0f86 0xbf400b801d000e 0x7600780030012 0x8544038bd30f6d) (w 0xb0c0698e7d1272 0x2adc555800705fa 0xc29780170fae 0x9c01f885c804f))) (q (q (w 0xbf400e87d7000e 0x5c00180090a5e 0x764258009801e 0x380c06c860f16c1) (w 0xb24384814b14aa 0xe9c43188c3002a 0x9e0388053174a 0xb2418c87991be1)) (q (w 0xd9452a82390e22 0xd4000804501f2 0x16ac0a5809301b2 0x112443180150e12) (w 0x14c45f84d509c6 0x1f7401388c500e2 0x3c00e80030a5e 0x244448009002e)))) (q (q (q (w 0x215c14c87d08003 0x428a84d5190e 0x209c42040098006 0x21dc42a83750db6) (w 0x43c00f884d0b12 0x321c3e88a671f7e 0x4004851509aa 0x2600b85e70006)) (q (w 0x1c41ff80e10291 0x145400b800906ca 0x23542108aa3023a 0xc08d80030002) (w 0xc6de88450002 0x88c67a40018002 0x3e4c888ea8013 0x14fc45440178002))) (q (q (w 0x5c47484b10afa 0x41c3d240178002 0x2e4454401d81f6 0x268c0008527090a) (w 0x23a42588bf90afa 0x5e00b8a9b0002 0x5c00fc001112d 0x2b6c1c48072802f)) (q (w 0x1a0c42c83450556 0x371c5b582b915f2 0x15bc3b881b90256 0x23ac29b88e308c2) (w 0x4258857d0a7e 0x2be45218512804f 0x4c4111816912da 0x442c88db068a)))))) (q (q (q (q (q (w 0x1fac0138bf8806b 0x9e00b80011152 0x9c01fc00111d1 0x10242cb864a804f) (w 0x18840568c850ada 0x2be40dd8a410d06 0x371c5b587c90572 0x23ac02f806d0a22)) (q (w 0x10340a6811d0ee2 0x445480f511da 0x148c00b846108a2 0x12c45ad856f0282) (w 0x2fe44d885270a6a 0x225c00088e9004e 0x2bf403e40178002 0xd1420782230b86))) (q (q (w 0x442c88db004f 0x5c00087eb008b 0x2a6c206800e80a7 0x5da007c4850946) (w 0x13a429b84eb0ee2 0xbc40dd8cbb001e 0x3d400088e30f92 0x534036805f0e76)) (q (w 0x1b8c179400f81ea 0x14c00788a880af 0x444b80170002 0x1fac01a88e8801f) (w 0x43f580450002 0xd62608a9a802f 0x5e0008017112d 0x21c43e4805d10b1)))) (q (q (q (w 0x6c40d981ad0002 0x94a007c017001e 0x3c454401783f6 0x5a458b400f8002) (w 0x446d88590fd6 0x17ac2b64045801e 0x9d434186150c96 0x3cec42788570b2e)) (q (w 0x82029c5d31636 0xc44275859d0876 0x53401e801b16c2 0x3d400781b3028e) (w 0x1a74197401b808a 0x11407a800f00a6 0x88c25d886c8043 0x217477988670bc2))) (q (q (w 0xbb400b403d8ba6 0x86c7998cff1c02 0xf41a080e30446 0x51c0a6811d00be) (w 0x2f2a00bc0f50ba6 0xe4c436886f048e 0x178441b8223007a 0x3bcc43388090f66)) (q (w 0xf600b81b110ba 0x33fc029c2231b29 0xbb4155405b8682 0x5c0d6803d00b6) (w 0x3c022801b0042 0x3c00088a8801f 0x5e3118938801f 0x21fa00dc00111b5))))) (q (q (q (q (w 0x21c471186010162 0x225c47484b10ade 0x269c14840218002 0x3dbc17386230132) (w 0x4c401083950686 0x23a4341834f0f92 0x1742010c001112e 0x10940ab8df7064e)) (q (w 0x21fc4008a8d00be 0x388c65b86010c62 0x12c42b788710592 0x4c4000889711d2) (w 0xc14355403d839a 0x2643d2819109ba 0x3dbc0e980c702a2 0x3a401e83950686))) (q (q (w 0x165c09881cd0042 0x23a4341834f0f92 0xc42010c001112e 0x5c2de8b6103ca) (w 0x3d8402383ff080e 0x843f58fb513be 0x2164341834f0f92 0x444b88e90962)) (q (w 0x3dfc7ef40218b2e 0x2343f5403d996e 0x21c41d2882b0686 0x15f40d6813d007a) (w 0x1ba429f82850086 0x97c007856f11d6 0x225c47484b110b2 0x214c469403d8002)))) (q (q (q (w 0x225c01e8021008b 0x8600d800f0002 0x3164246829f1275 0xc2c1b683730886) (w 0x12cc3cf873b017e 0x2db44d48f1100de 0x24e201ec1b5058e 0x28cc7804047873a)) (q (w 0x6ec09e84c1015e 0x17607a8e2480b7 0x131c0e0875f0039 0x11c54d85670136) (w 0x23aa030c05b1322 0x1743f580611b22 0x216412f803d0f92 0x17c254403d8002))) (q (q (w 0x743d2815715fa 0x350c2dc836903ca 0x3dbc2cb85e90c32 0x367c39188d30036) (w 0x73c1a18d49182a 0x216432781410262 0x3c010803d10e2 0x20dc475401b8002)) (q (w 0x3b941d287c900ae 0x21c400d87eb01ea 0x840078001007a 0xce433f814e8037) (w 0xf040d482ad190a 0x6c00f401d8262 0x8633c80a08037 0x1dec178805b0139))))))) (q (q (q (q (q (q (w 0x62c36d81de807b 0x2c8454d4057837e 0x16e370849d1f52 0x130c54d87810df5) (w 0x39a202ec1170be2 0xde40f3406185ae 0x1967e988a880c7 0x58c51783070349)) (q (w 0x3c6a039c1bd026a 0x302042c617098e 0x6f47a380950102 0x28bc0be81888103) (w 0x2360de810302c6 0x14a047ce1104e5 0xaa42b840538682 0x2bf42e584251f7e))) (q (q (w 0x165c111843106d2 0x1aa41a840938812 0x3fa04cc9bd02ce 0x26e28c84f70906) (w 0x2760ee85190f4d 0xf634289910079 0x16e28a855700b5 0x57c0ad80fb00f9)) (q (w 0x28628c8c88813f 0x11644b80451151 0x172c13286430859 0x165c20482231d1e) (w 0x29dc017827c815f 0x3efc002841b087a 0x29aa017c6890ff2 0x75c1f886d10c82)))) (q (q (q (w 0x1fe410b40b18dbe 0x320c33c846f1f32 0x1b7c1d986251ac6 0x2d633685048167) (w 0x1dfa05bc105199d 0x172c1228b810cea 0x2ee77d825c8173 0x15e2ac874b00ad)) (q (w 0x166205ec2231da5 0x55a05fc2231e4a 0x19a407140c180fa 0xd142078223066a) (w 0x6e43bd80c08187 0x30608583450252 0x132a062c5651cd9 0x7e424b8039082e))) (q (q (w 0xe617084db012e 0xada04bc5650175 0xb5c03080ab08ea 0x6ec599827904da) (w 0x1860dd85cd014e 0x1dec7df8221131d 0x20403d8328814f 0x2063bd80a705ca)) (q (w 0x24a053caff1f7d 0x22e2049c0af0682 0x14e42c88db00a6 0x100c54d84850151) (w 0x28c29888d3035e 0x3c27186850106 0x12c447188eb1172 0x20e47485351f16))))) (q (q (q (q (w 0x1ec7df87f90071 0x35843bd81bb1272 0x25e445c87c909aa 0x20c34e837500ca) (w 0x1bbc43881b31676 0x23a446d885900a6 0x2fba01cc7eb118e 0x3e62029c13d15ea)) (q (w 0x3d450640658cfe 0x1c245fc89b11476 0x20e4ef80710bce 0x22e2054c01b1151) (w 0x21644ef842100a6 0xc2c18940398072 0x183c7df82390836 0x179c26a8b610076))) (q (q (w 0x1c24075806700e2 0x231c01c88e88077 0x442440398fd6 0x1843fc80c480a7) (w 0x261c03d874b0026 0x2cec4af85350f76 0x1a1411180d710c2 0x14c000868f115e)) (q (w 0x148445b80410bc2 0xe2009c0390002 0x60c05b406180a6 0x36ec0d08a9b07fe) (w 0x1dc4111874b090a 0x14840208001115e 0x17845ad80390002 0x14e45fc8fd500c2)))) (q (q (q (w 0x202055c0131362 0x20643387c10682 0x19e416a8e5f14d5 0x2be1e2853b0682) (w 0x4cc31f81a11f7d 0x2fc6b589150272 0x1a7402080af0de2 0x10404083c5035a)) (q (w 0x178401c80010a42 0x6cc03080130962 0x445a80ab0362 0x40b040138072) (w 0x404181b3116e 0x4c2f38b5b0072 0x13ec03287f880c3 0x1fe4280406589fa))) (q (q (w 0x2e3c31f802d144e 0xf142cb868900ca 0x162442488af115a 0x1045a083ff00c2) (w 0x1c401c80010a42 0x445a80130bce 0xe400088ab0072 0x4e01c80010fb6)) (q (w 0xe60098dbd10b1 0x16f2030c35f10cd 0x2be43418597002e 0x13ac3e481e507fe) (w 0x50c07a8653140e 0x236c47588a900d6 0x22e401c801310b2 0xe623d8860802f)))))) (q (q (q (q (q (w 0x474032c4211879 0x3a41ff814906ca 0x1c428a8af11816 0x1fe42bb84ce8103) (w 0x15644708da91626 0x14540de88db18fe 0x6fc405408389aa 0x1a7404186eb0a2a)) (q (w 0x24c42c40839172 0x65446980c900c2 0x5c04188db1152 0x32443040618026) (w 0x20c0308899071a 0xd92030c0170026 0x156427e83ff00ca 0x3d408e88a90a2a))) (q (q (w 0x1c4384814b01d2 0x156451a8b1280cb 0x162446d88d30a2a 0x4c00b80610bc2) (w 0x1c7c7ef81b68107 0x8ca049c73d0046 0x26ea049c0930596 0x1a7c04982bd1cc2)) (q (w 0x18c2f0830f09d2 0x20c45480f50b92 0x5c009856f00ca 0x5e12f88b900c2) (w 0x22da030c21b0661 0x1ac42c40398072 0x42f288b680c7 0x1ae1dc80b080cb)))) (q (q (q (w 0x18a4041cb3110c1 0x82a049c0011092 0x3d6425f8d410aaa 0x1b7c043811f0c4a) (w 0x10cc04186890b2e 0x22443dd8849078a 0x6b4456811d0d12 0x1c438483e50292)) (q (w 0x10403280010126 0x60a041c0170026 0xc4357827d012a 0x12fc424877b00f6) (w 0x1ac43080910f76 0x6fc074869d0002 0xc6020874b0ab2 0x10f4017802d1eb1))) (q (q (w 0x22b4108859703ca 0x21844be80050592 0xc4424877b0166 0x3a40df85590e96) (w 0x19434e80010106 0x22bc00980170082 0xfc002c0170002 0x1faa002c005116a)) (q (w 0x14009c7db0002 0x226c0078898800b 0xb602f819a802f 0xbe46d8001115d) (w 0x22e2018ca9f1171 0xc45488c70036 0x19600088588083 0x19f41c3406b9092))))) (q (q (q (q (w 0x109c125824706d2 0x88c20782ed0682 0x1f2402f84868107 0x1f22043c0d1029a) (w 0x5541ff844b007a 0xcc43881b3010e 0x20c26a88eb118e 0x1da01ec4e30002)) (q (w 0xf445b88b90d0a 0xf60178041081e 0x78c45489e911a5 0x27443708dbd00d2) (w 0xdc11188b911d6 0x1ac01e802f081e 0x16c2944037800a 0x1b8413a81e2807b))) (q (q (w 0x2c5c0198bca80b7 0x445b406997c2 0x3c463407791d6 0x1a427180031172) (w 0x16c58b406980ee 0x1dc294803d0002 0x1401b802f00d2 0x8542108ac0806f)) (q (w 0x7941ff823906ca 0x1a0c30a8bcb1c3e 0x1c3a01ec0710bce 0x3cd478f8a9b0c72) (w 0xbac12b83950c66 0x1a1443285650dc6 0x179c033872a80b7 0x7ac1888a3900e2)))) (q (q (q (w 0x1ad44e783a880cf 0x82034c6850aca 0x3c2419a80470c3a 0xd5440487b30aca) (w 0x19c0d681b100d2 0xf402d8a39042a 0x216403381b3000a 0x401e88c711a6)) (q (w 0x10403b802f000a 0x2122010c0370bce 0x8445c86d51102 0xdc2f380050082) (w 0x112010c077005e 0xf6000803d0102 0x22e44cc800d1091 0x1dc010803d07de))) (q (q (w 0x3601b8005005e 0x28c6b080731f7d 0x8626a86bd171e 0x2f200dc01b108d) (w 0x103c32385a90306 0xf637389bc806f 0x11e438800110c1 0x103c38680831171)) (q (w 0x1a60368a4c80b7 0x16e023805b00d5 0x1a446981eb011d 0x11c05484d50042) (w 0x193c018800111c6 0x8602d80710bce 0x1af431580991535 0x1b9c00081cb008a)))))))) (q (q (q (q (q (q (q (w 0x16c01088c7000a 0x193c02380310002 0x86017800d000a 0x1a4233807b0f91) (w 0x2c5c05e877b05c6 0x426a813d0066 0xf1405c4045881e 0x11445c86350012)) (q (w 0x5c0358223006e 0x26017840f1b22 0x5e4558001118d 0x1b0c45440098012) (w 0x33445c806b1b7a 0x2601783750012 0x1dec4698f2d0075 0x3d6c5a480670742))) (q (q (w 0xdd402088c70366 0x1ac09e80010bce 0x36f406488a8806f 0x240358001006e) (w 0x6ec08e8f4a806f 0x6cc4568b4913b6 0x37341e288ab10ee 0xbc01b88b90f76)) (q (w 0x1ac1ba8a4b06aa 0x8400280090796 0x22aa002c013001a 0x18c46340098072) (w 0x3603b80090002 0x8646980011159 0x221a01bc03f1169 0xc45c401f803e)))) (q (q (q (w 0x3600680468077 0x22a2002c005003d 0x18042ad403f8006 0x38446da853503ca) (w 0x15c01f40438086 0x22dc1868008808b 0xd345d640099156 0x3efa02dc86d00af)) (q (w 0x494097807d086a 0x19e0ee834d013e 0x22bc00281290185 0x10a2034c849116a) (w 0x1b61e58005004e 0x1b402380570009 0x141a28bac80af 0x1b600283cb0852))) (q (q (w 0x1a4002805700b6 0x9c4254057805e 0x15c00288c3117a 0x42c47d402780d2) (w 0x193c5f588b70dae 0x22e4001851b115a 0x212202bc0051156 0xc02b88610c12)) (q (w 0x9c00288ab1172 0x16e036802e80af 0x26c2418a9902b5 0x1a61a681dd0a32) (w 0x11c03481951151 0x8400f805b001a 0x15c0008027000a 0xd1402c400d802e))))) (q (q (q (q (w 0x1445788b91092 0x19c0234027801a 0x9c28c802f00da 0x5a44254027800a) (w 0x3400288ab117a 0x304424400d804e 0x9e0028901000a 0x34013800f0076)) (q (w 0x3e3428096801b 0x140988a490081 0x145c020402780ca 0x9e00280270083) (w 0x14640068231043d 0x15e002802703a2 0x2254453848b1e21 0x9429a855f0f8e))) (q (q (w 0x744006836b06ea 0x130c3754025800a 0x293c2c7858d1536 0x147b885190002) (w 0x85466283d280b3 0x1f24163823b004a 0x347c33f8fbf00a2 0x3dc46de8be9009e)) (q (w 0x15c098815900be 0x74428c8001001a 0x162012c005004e 0x15746a78179179a) (w 0x32643f780110346 0x3dc4663842b00aa 0x41c7df80a1025e 0x14640e8802501f6)))) (q (q (q (w 0x115a008c005004e 0x2a3c4ec82b101f6 0x4ac28c890702b6 0x164c32f886c804b) (w 0x128425a85bb0b7a 0x110c014802b135a 0x17c7df87b30882 0x10840ac8d2d00a2)) (q (w 0x25a4095851910ba 0x19ec3388f710ade 0x7469c80588053 0x29b42748b130a6a) (w 0x19dc01480e9020e 0x36f468f807510be 0x4ac66380250462 0x9c28c856f12d2))) (q (q (w 0x460068011000a 0x3400ec5e7003d 0x10947a240118022 0x3efc0468088804b) (w 0x9e0ac81a1171e 0xa6012890b0139 0x943c8810b004d 0x6c28b84d5198e)) (q (w 0x70c095884f001a 0xa200dc011000a 0x213c00d884b0a32 0x1e200dc011000a) (w 0x34cc1828be90082 0xd0c0e183b112ca 0x1400d81310022 0x2124008c00d003a)))))) (q (q (q (q (q (w 0x1400488b48037 0x4444340098022 0x22d400788b8803b 0x4444c88b70036) (w 0x140c1518cd0804b 0x2b47e684151482 0x4a43bd80191e96 0x388c30084470786)) (q (w 0x42c32788870962 0x257c3dd81cd0aca 0x58400d86850d1e 0x22ac00688b71172) (w 0x34c2013c0050022 0x9c4568e5d03d6 0x15944af87bb039a 0x1445586850216))) (q (q (w 0x22e40b0868f0c9e 0x3400888b71132 0x34e44564025804a 0x3411e81eb0782) (w 0x13419c801b0022 0x10047df84af00be 0x291405a86c90cfe 0x74408584b915aa)) (q (w 0x1428d86850036 0xb2444c88b70aae 0x2400680110072 0xea004c0250ade) (w 0x26008800909c6 0x241ba8b6d0019 0x2e3c7ac8084804b 0xf147a5874b0032)))) (q (q (q (w 0x1eec09481cd1172 0x6c00888b5004a 0x21dc4564019800a 0xdd4008800d0032) (w 0xc4008803b0012 0x3f7a00cc0111156 0x221c5a588b900fe 0x341e583750de2)) (q (w 0x4445580090d3a 0x349a012c0190c9e 0x74c37481231f9a 0x42c32780090d3a) (w 0x4400d81cf0686 0x10c6754027800a 0xffc456829d0092 0x3b8c3be8d190476))) (q (q (w 0x1eec165806f1dbe 0x221c25887fd004e 0x34085802510c2 0x4445580091162) (w 0x4401d8019000a 0x135c25e858c8033 0x744344876909fe 0x1428d85590216)) (q (w 0x9e6d2800c804b 0x163c0268ccf0dd5 0x100433f87f5095e 0x106c01284ff15aa) (w 0x146c01388ad0d12 0x1a7408584b90ab2 0xbdc43081d10012 0x1400d80190ade))))) (q (q (q (q (w 0x16008803b0022 0x3400285e70039 0x141cd8b9a800b 0x388c30088b90d1e) (w 0x22d444385e70962 0xd1c22f400990c2 0x2c017400d800a 0x3e42005c00500d6)) (q (w 0x4600282fd044e 0x7ba00cc0030fd5 0xc7200dc0050376 0x14190401d800a) (w 0x9e0028322804b 0xb0a014c0050635 0x14343402b800a 0xe6002868c805f))) (q (q (w 0xe3a020c00505f9 0x144cb4043800a 0x1360028aae8093 0x2aea027c0051409) (w 0x1456c4051800a 0x15e0028ae680ab 0x1a02cc00515b9 0x143f94007800a)) (q (w 0x17e002824280b7 0x35d2032c0051615 0x143e74067800a 0x1b60028a6880d3) (w 0x1122037c0050f5d 0x1441a4073800a 0x1e6002833e80eb 0x44203ec0050211)))) (q (q (q (w 0x1448b407f800a 0x20e0028a6e8103 0x292042c005076d 0x141a34087800a) (w 0x23600281fc8113 0xcf200ac0050029 0x140fb408f800a 0x24e00280fc8123)) (q (w 0x137a04ac00507f1 0x140734097800a 0x1600281c48133 0xf204dc1e5004d) (w 0xd9c7df403d8112 0x734063806f02a2 0x14098807900fa 0x24241f540058126))) (q (q (w 0x252037c059037a 0x24e02182ed0dc6 0x24430e871d0039 0x22437180931212) (w 0x3da017c043005e 0x154037807b0122 0x10e0e382e500b2 0x15603c803907c1)) (q (w 0x26404b8287041d 0x2c01580390322 0x75c02bc0570cfe 0x16600580590ab2) (w 0xdfc198821b00b5 0x122037c041011e 0xe4037807f0252 0xf0c0304049811e))))))) (q (q (q (q (q (w 0x16a030c08f0082 0x16e030808f0082 0x12646d80490005 0xcd4198812906fd) (w 0x23c02080490446 0x236c02d80028093 0x3a41b5802880c3 0xf7c0a383d5011a)) (q (w 0x47400a808f1172 0x88c19a83310742 0x124030808f0082 0x12c3fc402980d6) (w 0x24400e80250492 0xa400189610072 0x18411183350662 0x76035808f0082))) (q (q (w 0x21c401f80330019 0xbc03b400d803a 0x234c47488971b3e 0x96005801d10e2) (w 0x2be422580430f91 0x193c2ea803b112e 0x15bc00684e3004a 0x21c3f5808911a6)) (q (w 0x96005801d10e2 0xa600e803d10e1 0xa44748081112d 0x231c03188eb001a) (w 0x21c404488d3004a 0xea006c00b003a 0x4018401d80ea 0x16c029800c804b)))) (q (q (q (w 0xa014c00d007e 0x36006802909c6 0x8c013829b12fd 0x26a45b6835906d6) (w 0x29a011c00d058e 0x2e3c0d080850022 0xac01c8463078a 0x32ec01a40118016)) (q (w 0x1d2c0dd80650036 0x3a540ae87c88037 0x145c02f87350a6a 0x9e005803909aa) (w 0x3403480070fd5 0xcc46388590016 0x3400580568053 0x3d2c09c808a805f))) (q (q (w 0x6ec00d80110106 0xdfc39c80230f52 0x1b402687e30a42 0x10401c800f0056) (w 0x5c43c8001002a 0xa4035800b001a 0x2c003800c801f 0x3c008c017000f)) (q (w 0x3e01f8029004a 0x1c47480670fcd 0x2162003c00f1186 0x1faa007c007008a) (w 0x6e454803300d2 0x1fc03c804f1115 0x4c01c86db0082 0x1c007801b007e))))) (q (q (q (q (w 0x47455188b8801f 0x3400a80710296 0x1c00f88a910b2 0x65c22c400f801e) (w 0x145402e861f0aaa 0x3a009c6db1546 0x32007c007008a 0x1c454887100b2)) (q (w 0x4c0184023801e 0x3c0038023007e 0x178c0064007806e 0xa2c0138008801f) (w 0xf2c003864f0fd6 0x4e0068017003e 0x22010c00b0041 0x1b41e5800d0002))) (q (q (w 0x1c00b80130c9e 0x82000c01100da 0x12c4164800f0efa 0x1c000800d002e) (w 0xba000c03f003e 0x1e43ed40098ab2 0x1b5c06d897300a2 0x754004401380da)) (q (w 0x154089836b0f52 0x3400a82c907b2 0x7c003801b0026 0x6035803f0002) (w 0x8f4074836b0135 0x34038870907b2 0x10401c82c9001e 0x1ac000800d002a)))) (q (q (q (w 0x6003801f007e 0xfc0008073008d 0x1e271800180d6 0x3b7c3e4800500d5) (w 0x5c3f5889715f2 0x234c2ee803b0022 0x2c00680070002 0x3dc40168158800b)) (q (w 0x146403e81d10256 0x225c005800111a6 0x1600280070076 0x19440a580ed08ed) (w 0x1c0444b80710e12 0x1400c806b002a 0x400688d310e2 0x1c001800b000e))) (q (w 0x400e88588003 0x38003000e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h33 h44 h59 h60 h64 h78 h79 h81 h100 h111 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2755658 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4003 u51 51),(R u1 Z3 1),(R u1 Z3 1)⟩,Z925,Z1723,Z2753⟩,⟨⟨Z179,Z4100,Z179,Z179⟩,(R u85 Z1104 85),(R u101 Z1941 101),(R (R u121 Z2945 121) u123 123)⟩,⟨(R u78 Z491 78),(R u121 Z1271 121),Z2167,Z3326⟩,⟨(R u78 Z707 78),(R u78 Z1529 78),Z2473,Z3692⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4030,(R u1 Z45 1),(R u1 Z45 1)⟩,Z970,Z1765,Z2796⟩,⟨⟨Z292,Z4118,Z292,Z292⟩,(R u21 Z1144 21),Z2011,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u79 Z539 79),Z1338,(R (R Z2274 u100 100) u124 124),Z3488⟩,⟨(R u79 Z771 79),Z1553,(R (R (R Z2562 u49 49) u58 58) u178 178),Z3825⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4050 u27 27),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1020,(R (R Z1842 u44 44) u164 164),Z2850⟩,⟨⟨(R Z379 u136 136),Z4136,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1193,Z2047,Z3209⟩,⟨Z565,Z1425,Z2343,Z3545⟩,⟨(R u79 Z808 79),(R u79 Z1596 79),Z2626,(R Z3911 u51 51)⟩⟩,⟨⟨⟨Z149,(R Z4069 u43 43),Z149,Z149⟩,(R u21 Z1052 21),Z1905,Z2906⟩,⟨⟨(R u65 Z446 65),Z4159,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1219,Z2112,Z3304⟩,⟨Z617,(R u85 Z1487 85),Z2372,Z3633⟩,⟨(R u21 (R u1 Z836 1) 21),Z1644,(R u60 Z2664 60),(R Z3933 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4015 u63 63),(R u65 Z19 65),(R u65 Z19 65)⟩,Z929,Z1728,Z2767⟩,⟨⟨(R Z190 u100 100),(R Z4105 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1109 85),(R u37 Z1960 37),(R u121 Z2980 121)⟩,⟨(R u78 Z497 78),Z1288,Z2211,Z3376⟩,⟨(R u78 Z719 78),(R u78 Z1536 78),Z2480,Z3746⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4035,(R u65 Z64 65),(R u65 Z64 65)⟩,Z980,Z1810,Z2801⟩,⟨⟨Z332,(R Z4123 u63 63),Z332,Z332⟩,(R u85 Z1159 85),Z2020,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z544 79),Z1373,(R u101 Z2307 101),Z3496⟩,⟨(R (R u79 Z775 79) u111 111),Z1580,(R (R Z2567 u58 58) u178 178),Z3895⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4055 u27 27) u43 43),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1036,(R u37 Z1875 37),Z2855⟩,⟨⟨Z397,(R Z4141 u51 51),Z397,Z397⟩,Z1200,Z2057,Z3252⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1432,Z2356,Z3551⟩,⟨(R u79 Z812 79),Z1601,(R Z2641 u123 123),(R Z3917 u63 63)⟩⟩,⟨⟨⟨Z156,Z4073,Z156,Z156⟩,(R u85 Z1064 85),(R u37 Z1910 37),Z2910⟩,⟨⟨Z459,(R Z4164 u63 63),Z459,Z459⟩,Z1223,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R Z3311 u124 124)⟩,⟨(R u78 Z650 78),Z1496,Z2376,Z3644⟩,⟨Z896,Z1651,Z2674,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4021,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z933 u81 81),(R Z1735 u33 33),Z2776⟩,⟨⟨Z247,(R Z4109 u100 100),Z247,Z247⟩,Z1128,(R u37 Z1972 37),(R u121 Z3137 121)⟩,⟨Z501,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R (R Z2221 u111 111) u123 123),Z3418⟩,⟨(R u78 Z723 78),(R u78 Z1540 78),(R Z2485 u111 111),Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4040 u43 43),(R u65 Z68 65),(R u65 Z68 65)⟩,Z989,(R Z1815 u100 100),Z2806⟩,⟨⟨(R u79 Z343 79),(R Z4127 u43 43),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1169 85),Z2028,Z3193⟩,⟨Z548,(R Z1389 u123 123),(R u101 Z2322 101),Z3505⟩,⟨Z795,(R u79 Z1585 79),Z2583,(R Z3902 u27 27)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4059 u27 27),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1040,(R u101 Z1889 101),Z2862⟩,⟨⟨Z403,Z4146,Z403,Z403⟩,Z1205,(R Z2062 u100 100),(R (R Z3262 u111 111) u123 123)⟩,⟨Z607,(R Z1444 u124 124),(R u78 Z2362 78),Z3602⟩,⟨(R u78 Z816 78),Z1620,(R Z2646 u123 123),(R Z3924 u27 27)⟩⟩,⟨⟨⟨Z161,(R Z4078 u63 63),Z161,Z161⟩,(R u21 Z1077 21),(R u101 Z1933 101),(R u121 Z2933 121)⟩,⟨Z473,Z1227,Z2154,(R Z3316 u124 124)⟩,⟨(R u78 Z698 78),Z1507,Z2437,Z3663⟩,⟨Z904,Z1656,(R (R Z2697 u100 100) u124 124),(R Z3985 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4025,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z962 u27 27) u51 51),Z1757,Z2792⟩,⟨⟨(R u78 Z287 78),(R Z4114 u43 43),(R u78 Z287 78),(R u78 Z287 78)⟩,(R u21 Z1133 21),(R u101 Z1996 101),(R u121 Z3150 121)⟩,⟨Z505,Z1329,Z2256,Z3425⟩,⟨(R u79 Z761 79),Z1544,(R Z2537 u81 81),Z3816⟩⟩,⟨⟨⟨Z87,Z4044,Z87,Z87⟩,(R (R Z1013 u28 28) u148 148),Z1831,Z2839⟩,⟨⟨Z353,(R (R Z4132 u43 43) u63 63),Z353,Z353⟩,Z1182,Z2034,Z3205⟩,⟨(R u79 Z555 79),(R Z1393 u123 123),Z2332,Z3521⟩,⟨(R u79 (R u78 Z804 78) 79),(R u79 Z1589 79),Z2590,Z3907⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4064 u27 27) u63 63),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1046 21),(R u101 Z1895 101),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u1 Z408 1),(R Z4152 u51 51),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1215,(R u121 Z2100 121),Z3294⟩,⟨Z613,(R u21 Z1449 21),(R u78 Z2368 78),Z3608⟩,⟨Z820,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2660,Z3929⟩⟩,⟨⟨⟨Z172,Z4086,Z172,Z172⟩,(R u21 Z1083 21),(R u101 Z1937 101),(R u121 Z2941 121)⟩,⟨(R Z484 u14 14),Z1233,Z2159,Z3321⟩,⟨(R u78 Z703 78),Z1518,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3670⟩,⟨Z921,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2716 21) 37),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4006,(R u1 Z6 1),(R u1 Z6 1)⟩,Z926,Z1724,Z2764⟩,⟨⟨Z181,(R Z4102 u63 63),Z181,Z181⟩,(R u85 Z1106 85),Z1957,(R u121 Z2977 121)⟩,⟨(R u78 Z492 78),(R u121 Z1274 121),Z2168,Z3327⟩,⟨(R u78 Z715 78),Z1530,Z2475,Z3694⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4032,(R Z61 u130 130),(R Z61 u130 130)⟩,Z971,(R (R (R Z1791 u33 33) u43 43) u51 51),Z2797⟩,⟨⟨(R u78 Z293 78),Z4119,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u85 Z1156 85),Z2016,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z541,Z1339,(R (R Z2275 u100 100) u124 124),Z3489⟩,⟨(R (R u79 Z772 79) u111 111),(R (R (R Z1576 u15 15) u27 27) u63 63),(R (R (R Z2563 u49 49) u58 58) u178 178),Z3854⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4052 u27 27),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1021,(R (R Z1843 u44 44) u164 164),Z2851⟩,⟨⟨Z382,Z4137,Z382,Z382⟩,Z1195,Z2051,Z3210⟩,⟨Z567,Z1426,Z2346,Z3546⟩,⟨(R u79 Z809 79),Z1597,Z2627,Z3912⟩⟩,⟨⟨⟨Z150,Z4070,Z150,Z150⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1906 37),Z2907⟩,⟨⟨(R u65 Z447 65),(R Z4160 u63 63),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1220,Z2117,Z3305⟩,⟨(R u79 (R u78 Z645 78) 79),(R u85 Z1488 85),(R u78 Z2373 78),Z3635⟩,⟨(R u21 (R u1 Z842 1) 21),Z1645,(R u60 Z2665 60),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4017,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z930 u81 81),Z1729,Z2768⟩,⟨⟨(R Z191 u100 100),(R Z4106 u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1110 85),(R u37 Z1961 37),(R u121 Z2981 121)⟩,⟨(R u78 Z498 78),Z1305,(R (R Z2217 u111 111) u123 123),Z3412⟩,⟨(R u78 Z720 78),Z1537,(R Z2482 u111 111),Z3747⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4037,(R u65 Z65 65),(R u65 Z65 65)⟩,Z982,Z1811,Z2802⟩,⟨⟨Z333,(R Z4124 u43 43),Z333,Z333⟩,(R u85 Z1166 85),Z2022,Z3187⟩,⟨(R u79 Z545 79),Z1375,(R u101 Z2310 101),Z3500⟩,⟨(R (R u79 Z776 79) u111 111),(R u79 Z1582 79),Z2577,Z3898⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4056 u27 27),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1037,(R u37 Z1879 37),Z2856⟩,⟨⟨Z400,Z4142,Z400,Z400⟩,Z1201,(R Z2058 u100 100),(R (R Z3258 u111 111) u123 123)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1434,Z2358,Z3598⟩,⟨(R u79 Z813 79),Z1606,(R Z2642 u123 123),Z3920⟩⟩,⟨⟨⟨Z158,Z4074,Z158,Z158⟩,(R u85 Z1066 85),(R u37 Z1911 37),Z2911⟩,⟨⟨Z462,(R Z4167 u63 63),Z462,Z462⟩,Z1224,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R Z3312 u124 124)⟩,⟨(R u78 Z651 78),Z1500,(R (R Z2404 u15 15) u43 43),Z3645⟩,⟨Z898,Z1653,Z2677,(R Z3939 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4022 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z934 u81 81),(R Z1737 u33 33),Z2777⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R Z4110 u100 100),(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1129,(R u101 Z1985 101),(R u121 Z3138 121)⟩,⟨(R u78 Z502 78),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2222 u111 111) u123 123),Z3420⟩,⟨(R u79 Z752 79),Z1541,(R Z2486 u111 111),Z3810⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4041,(R u65 Z69 65),(R u65 Z69 65)⟩,Z995,Z1819,(R (R Z2832 u51 51) u63 63)⟩,⟨⟨(R u79 Z344 79),(R Z4128 u43 43),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1170 85),Z2029,Z3197⟩,⟨(R u79 Z550 79),(R Z1390 u123 123),(R Z2325 u111 111),Z3506⟩,⟨Z796,Z1586,Z2586,Z3903⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4060 u27 27),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1041,(R u101 Z1890 101),Z2869⟩,⟨⟨Z404,(R Z4147 u63 63),Z404,Z404⟩,Z1206,(R Z2063 u100 100),(R (R Z3263 u111 111) u123 123)⟩,⟨Z610,(R Z1445 u124 124),(R u78 Z2365 78),Z3603⟩,⟨(R u78 Z817 78),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2647,Z3925⟩⟩,⟨⟨⟨Z162,(R Z4080 u100 100),Z162,Z162⟩,(R u21 Z1078 21),(R u101 Z1934 101),(R u121 Z2934 121)⟩,⟨Z474,Z1228,Z2155,Z3317⟩,⟨(R u78 Z700 78),Z1511,Z2444,Z3665⟩,⟨Z906,Z1657,(R (R Z2698 u100 100) u124 124),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4026,(R u1 Z39 1),(R u1 Z39 1)⟩,Z967,Z1758,Z2793⟩,⟨⟨(R u78 Z288 78),Z4115,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u21 Z1140 21),(R u101 Z1997 101),Z3155⟩,⟨Z509,Z1335,Z2262,Z3427⟩,⟨(R u79 Z762 79),(R u78 Z1545 78),Z2541,Z3817⟩⟩,⟨⟨⟨Z88,Z4046,Z88,Z88⟩,(R (R Z1014 u28 28) u148 148),Z1834,Z2840⟩,⟨⟨Z369,Z4133,Z369,Z369⟩,Z1187,Z2035,Z3206⟩,⟨(R u79 Z556 79),Z1421,Z2335,Z3522⟩,⟨(R u79 (R u78 Z805 78) 79),(R u79 Z1591 79),Z2591,(R Z3908 u43 43)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4066,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1048 21),(R u101 Z1896 101),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u65 Z434 65),(R (R Z4153 u51 51) u63 63),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1216,(R u121 Z2102 121),Z3298⟩,⟨Z614,(R u85 Z1475 85),Z2369,Z3610⟩,⟨Z821,Z1634,(R u60 Z2661 60),(R Z3930 u43 43)⟩⟩,⟨⟨⟨Z173,Z4088,Z173,Z173⟩,(R u21 Z1084 21),(R u101 Z1938 101),(R u121 Z2942 121)⟩,⟨(R u78 Z486 78),Z1234,Z2164,Z3322⟩,⟨(R u78 Z704 78),(R Z1521 u14 14),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3689⟩,⟨Z922,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2736 85) 101),(R Z3997 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4009,(R u1 Z10 1),(R u1 Z10 1)⟩,Z927,Z1726,Z2765⟩,⟨⟨Z184,(R Z4103 u100 100),Z184,Z184⟩,(R u85 Z1107 85),Z1958,(R u121 Z2978 121)⟩,⟨Z495,(R u121 Z1277 121),Z2169,Z3328⟩,⟨(R u78 Z717 78),(R u78 Z1532 78),Z2476,Z3742⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4033 u63 63),(R u65 Z62 65),(R u65 Z62 65)⟩,Z972,Z1808,Z2798⟩,⟨⟨(R Z296 u69 69),Z4120,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1157 85),Z2017,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z542,Z1340,Z2276,Z3491⟩,⟨(R (R u79 Z773 79) u111 111),(R (R (R Z1578 u15 15) u27 27) u63 63),(R (R (R Z2565 u49 49) u58 58) u178 178),Z3866⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4053 u27 27) u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,(R (R Z1844 u44 44) u164 164),Z2852⟩,⟨⟨Z383,Z4139,Z383,Z383⟩,Z1197,Z2052,Z3239⟩,⟨Z576,Z1428,(R Z2353 u14 14),Z3548⟩,⟨(R u79 Z810 79),(R u79 Z1598 79),Z2630,Z3914⟩⟩,⟨⟨⟨Z151,Z4071,Z151,Z151⟩,(R u85 Z1060 85),(R u37 Z1907 37),Z2908⟩,⟨⟨(R u65 Z450 65),(R Z4161 u63 63),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1221,Z2135,Z3306⟩,⟨(R u79 (R u78 Z647 78) 79),(R u85 Z1490 85),(R u78 Z2374 78),Z3639⟩,⟨Z883,Z1647,Z2666,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4018 u27 27),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z931 u81 81),Z1732,Z2770⟩,⟨⟨(R Z192 u100 100),(R (R Z4107 u51 51) u100 100),(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1111 85),(R u37 Z1969 37),(R u121 Z2982 121)⟩,⟨Z499,(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R (R Z2219 u111 111) u123 123),Z3413⟩,⟨(R u78 Z721 78),(R u78 Z1538 78),(R Z2483 u111 111),Z3750⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4038 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z983 u81 81),(R Z1813 u100 100),Z2803⟩,⟨⟨(R u79 Z334 79),(R Z4125 u43 43),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1167 85),Z2023,Z3188⟩,⟨Z546,Z1381,(R u101 Z2311 101),Z3501⟩,⟨Z777,Z1583,Z2579,Z3900⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4057 u27 27),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,(R u37 Z1880 37),Z2858⟩,⟨⟨Z401,Z4143,Z401,Z401⟩,Z1202,(R Z2059 u100 100),(R Z3259 u123 123)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1437,(R u78 Z2359 78),Z3599⟩,⟨(R u78 Z814 78),Z1609,(R Z2644 u123 123),Z3922⟩⟩,⟨⟨⟨Z159,Z4075,Z159,Z159⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1913 37),(R u121 Z2931 121)⟩,⟨Z463,Z1225,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3313 u124 124)⟩,⟨(R u78 Z654 78),Z1501,(R (R (R Z2408 u15 15) u43 43) u63 63),Z3651⟩,⟨Z899,Z1654,Z2680,Z3981⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4023,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z936,Z1755,Z2790⟩,⟨⟨(R u78 Z284 78),(R Z4112 u100 100),(R u78 Z284 78),(R u78 Z284 78)⟩,(R u21 Z1130 21),(R u101 Z1987 101),(R u121 Z3143 121)⟩,⟨(R u78 Z503 78),Z1325,Z2250,Z3422⟩,⟨(R u79 Z753 79),(R u78 Z1542 78),Z2487,Z3811⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4042,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1001,Z1822,Z2837⟩,⟨⟨(R u79 Z346 79),(R Z4129 u43 43),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1171 85),Z2030,Z3199⟩,⟨(R u79 Z551 79),(R Z1391 u123 123),Z2329,Z3517⟩,⟨Z797,(R u79 Z1587 79),Z2588,Z3905⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4061 u27 27),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1044 21),(R u101 Z1891 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z405,(R Z4148 u51 51),Z405,Z405⟩,Z1213,(R u121 Z2093 121),Z3292⟩,⟨Z611,(R Z1446 u124 124),Z2366,Z3604⟩,⟨(R u78 Z818 78),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u60 Z2658 60),Z3927⟩⟩,⟨⟨⟨Z163,Z4082,Z163,Z163⟩,(R u21 Z1080 21),(R u101 Z1935 101),(R u121 Z2939 121)⟩,⟨Z475,Z1230,Z2157,Z3318⟩,⟨(R u78 Z701 78),Z1513,Z2450,Z3666⟩,⟨Z908,Z1658,(R (R Z2699 u100 100) u124 124),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4027 u51 51),(R u1 Z43 1),(R u1 Z43 1)⟩,Z968,(R Z1760 u100 100),Z2794⟩,⟨⟨(R u78 Z290 78),Z4116,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u21 Z1142 21),(R u101 Z2000 101),Z3158⟩,⟨Z512,Z1336,(R (R Z2270 u100 100) u124 124),Z3428⟩,⟨(R u79 Z764 79),(R u78 Z1546 78),Z2557,Z3818⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4048,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1015 u28 28) u148 148),(R (R Z1839 u44 44) u164 164),Z2841⟩,⟨⟨(R Z375 u136 136),(R Z4134 u51 51),(R Z375 u136 136),(R Z375 u136 136)⟩,Z1189,Z2045,Z3207⟩,⟨(R u79 Z557 79),Z1422,Z2340,Z3524⟩,⟨(R u79 (R u78 Z806 78) 79),Z1592,Z2592,Z3909⟩⟩,⟨⟨⟨Z139,(R Z4067 u100 100),Z139,Z139⟩,(R u21 Z1049 21),(R u101 Z1898 101),Z2887⟩,⟨⟨(R u65 Z437 65),Z4154,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1217,(R u121 Z2106 121),Z3299⟩,⟨Z615,(R u85 Z1481 85),(R u78 Z2370 78),Z3613⟩,⟨Z822,Z1635,(R u60 Z2662 60),Z3931⟩⟩,⟨⟨⟨Z175,(R Z4090 u51 51),Z175,Z175⟩,(R u21 Z1085 21),(R u101 Z1939 101),(R u121 Z2943 121)⟩,⟨Z488,(R u121 Z1265 121),Z2165,Z3323⟩,⟨(R u78 Z705 78),(R Z1525 u14 14),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3690⟩,⟨Z923,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2742 85) 101),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4013,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z928,Z1727,Z2766⟩,⟨⟨(R Z189 u100 100),(R (R Z4104 u43 43) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1108 85),(R u37 Z1959 37),(R u121 Z2979 121)⟩,⟨(R u78 Z496 78),(R u121 Z1280 121),Z2205,Z3352⟩,⟨(R u78 Z718 78),Z1533,Z2478,Z3745⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4034 u27 27),(R u65 Z63 65),(R u65 Z63 65)⟩,Z979,Z1809,Z2799⟩,⟨⟨(R u79 Z331 79),Z4122,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1158 85),Z2019,(R (R (R Z3182 u61 61) u64 64) u190 190)⟩,⟨(R u79 Z543 79),Z1372,(R u37 Z2278 37),Z3495⟩,⟨(R (R u79 Z774 79) u111 111),(R (R (R Z1579 u15 15) u27 27) u63 63),(R (R (R Z2566 u49 49) u58 58) u178 178),Z3868⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4054 u27 27),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1029,(R u37 Z1873 37),Z2854⟩,⟨⟨Z386,(R Z4140 u63 63),Z386,Z386⟩,Z1199,Z2053,Z3246⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1431,(R Z2354 u14 14),Z3550⟩,⟨(R u79 Z811 79),(R u79 Z1599 79),Z2639,Z3916⟩⟩,⟨⟨⟨Z155,(R Z4072 u51 51),Z155,Z155⟩,(R u85 Z1062 85),(R u37 Z1908 37),Z2909⟩,⟨⟨Z455,Z4163,Z455,Z455⟩,Z1222,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3310⟩,⟨(R u79 (R u78 Z648 78) 79),(R u85 Z1493 85),(R u78 Z2375 78),Z3641⟩,⟨Z894,Z1650,(R u60 Z2667 60),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4019,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z932 u81 81),(R Z1734 u33 33),Z2771⟩,⟨⟨(R Z193 u100 100),(R Z4108 u100 100),(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1112 85),(R u37 Z1970 37),(R u121 Z3132 121)⟩,⟨Z500,(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R Z2220 u123 123),Z3417⟩,⟨(R u78 Z722 78),Z1539,(R Z2484 u111 111),Z3752⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4039,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z985 u81 81),(R Z1814 u100 100),Z2804⟩,⟨⟨(R u79 Z335 79),(R (R Z4126 u43 43) u51 51),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1168 85),Z2025,Z3192⟩,⟨Z547,Z1384,(R u101 Z2320 101),Z3503⟩,⟨Z794,Z1584,Z2580,Z3901⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4058 u27 27) u51 51),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2859⟩,⟨⟨Z402,Z4144,Z402,Z402⟩,Z1203,(R Z2060 u100 100),(R (R Z3260 u111 111) u123 123)⟩,⟨Z601,(R Z1442 u124 124),Z2361,Z3601⟩,⟨(R u78 Z815 78),Z1614,(R Z2645 u123 123),Z3923⟩⟩,⟨⟨⟨Z160,Z4077,Z160,Z160⟩,Z1076,(R u101 Z1932 101),(R u121 Z2932 121)⟩,⟨Z469,Z1226,Z2152,(R Z3315 u124 124)⟩,⟨(R u79 Z656 79),Z1504,Z2435,Z3661⟩,⟨Z903,Z1655,Z2686,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4024 u43 43),(R u1 Z37 1),(R u1 Z37 1)⟩,Z942,Z1756,Z2791⟩,⟨⟨Z285,(R (R Z4113 u63 63) u100 100),Z285,Z285⟩,(R u21 Z1131 21),(R u101 Z1988 101),(R u121 Z3144 121)⟩,⟨(R u78 Z504 78),Z1328,Z2253,Z3424⟩,⟨(R u79 Z756 79),(R u78 Z1543 78),(R u121 Z2516 121),Z3813⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4043 u51 51),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1011 u28 28) u148 148),Z1825,Z2838⟩,⟨⟨(R Z349 u69 69),(R Z4131 u43 43),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1180,Z2031,Z3204⟩,⟨Z554,(R Z1392 u123 123),Z2330,Z3519⟩,⟨(R (R Z801 u14 14) u15 15),Z1588,Z2589,(R Z3906 u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4063 u27 27),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1045 21),(R u101 Z1894 101),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z406,(R Z4150 u51 51),Z406,Z406⟩,Z1214,(R u121 Z2096 121),Z3293⟩,⟨Z612,Z1447,Z2367,Z3606⟩,⟨(R u78 Z819 78),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2659,(R Z3928 u100 100)⟩⟩,⟨⟨⟨Z164,(R Z4084 u43 43),Z164,Z164⟩,(R u21 Z1081 21),(R u101 Z1936 101),(R u121 Z2940 121)⟩,⟨Z479,Z1231,Z2158,Z3319⟩,⟨(R u78 Z702 78),Z1515,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3668⟩,⟨Z920,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2710 21) 37),(R Z3993 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4028,(R u1 Z44 1),(R u1 Z44 1)⟩,Z969,(R Z1761 u100 100),Z2795⟩,⟨⟨(R u78 Z291 78),(R Z4117 u51 51),(R u78 Z291 78),(R u78 Z291 78)⟩,(R u21 Z1143 21),(R Z2009 u111 111),Z3178⟩,⟨(R (R (R Z538 u15 15) u27 27) u43 43),Z1337,(R (R Z2273 u100 100) u124 124),Z3473⟩,⟨(R u79 Z767 79),Z1548,Z2560,Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4049 u63 63),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1019,(R (R Z1840 u44 44) u164 164),Z2849⟩,⟨⟨(R Z378 u136 136),Z4135,(R Z378 u136 136),(R Z378 u136 136)⟩,Z1191,Z2046,Z3208⟩,⟨Z558,Z1423,Z2341,Z3525⟩,⟨(R u79 (R u78 Z807 78) 79),(R u79 Z1595 79),Z2593,Z3910⟩⟩,⟨⟨⟨Z141,Z4068,Z141,Z141⟩,(R u21 Z1050 21),(R u101 (R Z1904 u69 69) 101),Z2896⟩,⟨⟨(R u65 Z441 65),Z4158,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1218,(R u121 Z2109 121),Z3300⟩,⟨Z616,(R u85 Z1482 85),(R u78 Z2371 78),Z3632⟩,⟨Z823,Z1637,Z2663,Z3932⟩⟩,⟨⟨⟨Z178,Z4096,Z178,Z178⟩,(R u85 Z1103 85),(R u101 Z1940 101),(R u121 Z2944 121)⟩,⟨Z489,(R u121 Z1268 121),Z2166,Z3325⟩,⟨(R u78 Z706 78),Z1527,Z2472,Z3691⟩,⟨Z924,Z1712,(R u101 (R u85 Z2746 85) 101),Z4001⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
