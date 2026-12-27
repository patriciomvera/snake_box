import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2744337 : Store4 := (node (node (node (node (node (lf 57349) (lf 34638307680295) (lf 17114587351) (lf 1925160)) (node (lf 7674638256168252833928) (lf 4161241136) (lf 67076786634802) (lf 835684)) (node (lf 4093911061) (lf 7449731143) (lf 3219847) (lf 4093911061)) (node (lf 1532067) (lf 9076798001593970114710) (lf 3342691) (lf 1532067))) (node (node (lf 1089541) (lf 4228358203) (lf 106993846205060452603936802) (lf 13087719478)) (node (lf 5704425477) (lf 11953868503918561476612) (lf 17114783927) (lf 5704425477)) (node (lf 15100813457) (lf 123709085573265) (lf 3244315) (lf 15100813457)) (node (lf 4228259887) (lf 68725987057755) (lf 3219847) (lf 4228259887))) (node (node (lf 1543577607) (lf 4094074925) (lf 1925227) (lf 819267)) (node (lf 1237139) (lf 114362498449544) (lf 68727664902236) (lf 1237139)) (node (lf 55528894275589) (lf 14430150867) (lf 3211569) (lf 55528894275589)) (node (lf 26941055115281) (lf 139103322218715) (lf 327715) (lf 26941055115281))) (node (node (lf 9731907719) (lf 8523341879) (lf 1957999) (lf 15772319828)) (node (lf 12416458903) (lf 7315529805) (lf 69827176415294) (lf 12416458903)) (node (lf 26940786663461) (lf 1098999269653364884) (lf 3342663) (lf 26940786663461)) (node (lf 12148170899) (lf 12913288357932669026382) (lf 1335398) (lf 12148170899)))) (node (node (node (lf 286727) (lf 34088551858214) (lf 53332689952801) (lf 12080144436)) (node (lf 5570207763) (lf 1597507) (lf 2007219) (lf 17046683748)) (node (lf 414364153214615564) (lf 14027448463) (lf 3293443) (lf 414364153214615564)) (node (lf 4094042157) (lf 8255152219) (lf 3342701) (lf 4094042157))) (node (node (lf 2483200005) (lf 8254906427) (lf 59930162274341) (lf 12214632502)) (node (lf 14295408787) (lf 954875284410613892) (lf 8389615707) (lf 14295408787)) (node (lf 811043) (lf 14027432081) (lf 3309861) (lf 811043)) (node (lf 7449600047) (lf 8389369947) (lf 9664004112) (lf 7449600047))) (node (node (lf 4765048839) (lf 8389107757) (lf 1007723) (lf 1925187)) (node (lf 1499287) (lf 876623) (lf 141304224522429) (lf 1499287)) (node (lf 1368103) (lf 14430134419) (lf 3162431) (lf 1368103)) (node (lf 11879702673) (lf 139103322218701) (lf 12214255651) (lf 11879702673))) (node (node (lf 9731907717) (lf 140200551866551) (lf 13503584176538449985582) (lf 14362116182)) (node (lf 87970997764232) (lf 7315628109) (lf 9445881521099733975230) (lf 87970997764232)) (node (lf 26391030824968) (lf 1761367) (lf 3260747) (lf 26391030824968)) (node (lf 33538661834773) (lf 15101321435) (lf 17046683683) (lf 33538661834773)))) (node (node (node (lf 1335429) (lf 7010591510958326464662) (lf 53332488618016) (lf 123157382692916)) (node (lf 10403111059) (lf 811075) (lf 2056403) (lf 17046683750)) (node (lf 1318945) (lf 1712209) (lf 3178761) (lf 1318945)) (node (lf 7315365933) (lf 14832853147) (lf 3260783) (lf 7315365933))) (node (node (lf 11074084997) (lf 9224227824150620029082) (lf 59380406452260) (lf 138550679928886)) (node (lf 14295670933) (lf 56630687883271) (lf 114248139091603012690067514) (lf 14295670933)) (node (lf 1859747) (lf 15101206673) (lf 3260711) (lf 1859747)) (node (lf 16040452263) (lf 68725987057741) (lf 116557896908816) (lf 16040452263))) (node (node (lf 13355786375) (lf 8389107765) (lf 2056427) (lf 16913031292)) (node (lf 14429905047) (lf 1925325) (lf 9445872513900345000124) (lf 14429905047)) (node (lf 56628540153895) (lf 50583239802900) (lf 3227973) (lf 56628540153895)) (node (lf 3691421747) (lf 1826911) (lf 14227767331) (lf 3691421747))) (node (node (lf 112161729912964) (lf 17114325175) (lf 1712305) (lf 138552827412566)) (node (lf 101165808386184) (lf 15906611405) (lf 17249067261) (lf 101165808386184)) (node (lf 385059) (lf 51682885648406) (lf 3293521) (lf 385059)) (node (lf 32988905898004) (lf 140202833862863) (lf 548904) (lf 32988905898004)))) (node (node (node (lf 1597575) (lf 9076653869361651826838) (lf 9445746397716005126304) (lf 15772057652)) (node (lf 3556941843) (lf 1859779) (lf 16980549845) (lf 17047576702)) (node (lf 6509830161) (lf 15101206735) (lf 3227927) (lf 6509830161)) (node (lf 11611185293) (lf 16846119067) (lf 3252619) (lf 11611185293))) (node (node (lf 11074183301) (lf 8389107771) (lf 60480052543526) (lf 14362001475)) (node (lf 47832446984211) (lf 14430036103) (lf 17114816731) (lf 47832446984211)) (node (lf 29139809902597) (lf 5839167571) (lf 3244331) (lf 29139809902597)) (node (lf 3288719401) (lf 6241820749) (lf 9664512016) (lf 3288719401))) (node (node (lf 13355901063) (lf 1564735) (lf 13429720636300764741676) (lf 123159530176596)) (node (lf 14429905047) (lf 1053962173398220994) (lf 2089087) (lf 14429905047)) (node (lf 88859811084653856798556166) (lf 121510330671253) (lf 3211591) (lf 88859811084653856798556166)) (node (lf 3691405331) (lf 69825498701911) (lf 15033720928) (lf 3691405331))) (node (node (lf 1187857) (lf 4228358177) (lf 1007667) (lf 15033262176)) (node (lf 119859250946194) (lf 5436465223) (lf 141304291885280) (lf 119859250946194)) (node (lf 10994736881380318609442) (lf 999917328870719638) (lf 3277151) (lf 10994736881380318609442)) (node (lf 9002839869819446395028) (lf 14967070935) (lf 15033172008) (lf 9002839869819446395028))))) (node (node (node (node (lf 155653) (lf 34638307680279) (lf 17114587343) (lf 16912449576)) (node (lf 1204243) (lf 4161241120) (lf 2023669) (lf 876644)) (node (lf 6241394709) (lf 7449862223) (lf 3227907) (lf 6241394709)) (node (lf 1053944579064430754) (lf 1794139) (lf 3178861) (lf 1053944579064430754))) (node (node (lf 1409359877) (lf 4094124083) (lf 128658095751330) (lf 116560447045686)) (node (lf 5704687637) (lf 11953940561512599404548) (lf 16577650871) (lf 5704687637)) (node (lf 303139) (lf 14027448465) (lf 3178789) (lf 303139)) (node (lf 7449485359) (lf 6510321755) (lf 3309947) (lf 7449485359))) (node (node (lf 4764803079) (lf 499765) (lf 893035) (lf 1597540)) (node (lf 12282159251) (lf 647245) (lf 68727664902204) (lf 12282159251)) (node (lf 88255274378863047984037892) (lf 14698586323) (lf 3227955) (lf 88255274378863047984037892)) (node (lf 3288702993) (lf 139103053766869) (lf 1335336) (lf 3288702993))) (node (node (lf 9731907719) (lf 8523341871) (lf 69826438291535) (lf 138552693194836)) (node (lf 12416376969) (lf 6241755205) (lf 69826371108926) (lf 12416376969)) (node (lf 26391030841380) (lf 1098995421161226388) (lf 3162443) (lf 26391030841380)) (node (lf 12550856883) (lf 12913288357382577635406) (lf 1335403) (lf 12550856883)))) (node (node (node (lf 9518817198302440767492) (lf 34088551858198) (lf 53332622934096) (lf 13087703092)) (node (lf 3422740499) (lf 565315) (lf 2056439) (lf 876646)) (node (lf 999887088542466190) (lf 16040714439) (lf 3318163) (lf 999887088542466190)) (node (lf 7315267629) (lf 6376087635) (lf 3162479) (lf 7315267629))) (node (node (lf 4630683653) (lf 4501284810151336230938) (lf 59380406698052) (lf 12214648886)) (node (lf 117110136283283) (lf 1630279) (lf 8389615675) (lf 117110136283283)) (node (lf 1351843) (lf 15101206733) (lf 3326245) (lf 1351843)) (node (lf 12819243183) (lf 53332555767885) (lf 98965710602256) (lf 12819243183))) (node (node (lf 9597689991) (lf 1024061) (lf 1941739) (lf 1597547)) (node (lf 1761431) (lf 876635) (lf 139104127525053) (lf 1761431)) (node (lf 30239724216359) (lf 1744981) (lf 3277119) (lf 30239724216359)) (node (lf 11879686289) (lf 139103053717709) (lf 12215148598) (lf 11879686289))) (node (node (lf 1122437) (lf 17114325179) (lf 17114718415) (lf 14362132566)) (node (lf 101165808402580) (lf 14832771277) (lf 9445881521099197104318) (lf 101165808402580)) (node (lf 385069) (lf 52232641470535) (lf 3293515) (lf 385069)) (node (lf 32988906012708) (lf 123710025162959) (lf 17046986878) (lf 32988906012708)))) (node (node (node (lf 1597573) (lf 9076653869361651925158) (lf 1153045214564942032) (lf 12080414772)) (node (lf 14161240211) (lf 1614019) (lf 2056371) (lf 16912449643)) (node (lf 270353) (lf 53331750412305) (lf 3211529) (lf 270353)) (node (lf 12685025453) (lf 16846151899) (lf 3285391) (lf 12685025453))) (node (node (lf 13221568645) (lf 1548349) (lf 61029808365639) (lf 139650191573046)) (node (lf 117110136283269) (lf 12027664488512300269574) (lf 17114833147) (lf 117110136283269)) (node (lf 1351717) (lf 1712273) (lf 3309863) (lf 1351717)) (node (lf 12819226767) (lf 6510321741) (lf 117657408552976) (lf 12819226767))) (node (node (lf 10134610055) (lf 139100906021045) (lf 1941613) (lf 17046683715)) (node (lf 14429642899) (lf 1695939) (lf 9445872513899808129212) (lf 14429642899)) (node (lf 56627600613383) (lf 46734747664404) (lf 3293509) (lf 56627600613383)) (node (lf 3959857203) (lf 53332690034775) (lf 14228414548) (lf 3959857203))) (node (node (lf 9731956871) (lf 17114325167) (lf 1153052362329948336) (lf 139652339056726)) (node (lf 1270064576834265106) (lf 14832738445) (lf 141304359002337) (lf 1270064576834265106)) (node (lf 483375) (lf 47834259308566) (lf 3342673) (lf 483375)) (node (lf 6936804533563976614036) (lf 15101321423) (lf 1597480) (lf 6936804533563976614036)))) (node (node (node (lf 1335443) (lf 9076653868811560468630) (lf 1153045214564843680) (lf 138550545711156)) (node (lf 5704425491) (lf 1613893) (lf 16980549813) (lf 139654889193596)) (node (lf 1319057) (lf 1712335) (lf 3277079) (lf 1319057)) (node (lf 15906349229) (lf 9224371956933029675162) (lf 3162491) (lf 15906349229))) (node (node (lf 13221666949) (lf 4094124085) (lf 56631426072614) (lf 14362894422)) (node (lf 47832446984199) (lf 1630405) (lf 17114816699) (lf 47832446984199)) (node (lf 55528894308389) (lf 6107603027) (lf 3260715) (lf 55528894308389)) (node (lf 26941189333009) (lf 8389369941) (lf 15771762704) (lf 26941189333009))) (node (node (lf 13356032135) (lf 4228341815) (lf 13429788191944845393964) (lf 14227898452)) (node (lf 118209782145159) (lf 1679437) (lf 69826438225983) (lf 118209782145159)) (node (lf 88859811120685952352403462) (lf 134704470204565) (lf 3227975) (lf 88859811120685952352403462)) (node (lf 92484965266054652776169490) (lf 69825498701903) (lf 819235) (lf 92484965266054652776169490))) (node (node (lf 7674566190327676371080) (lf 4228259873) (lf 811091) (lf 15772418144)) (node (lf 2214813717) (lf 6376005711) (lf 3162371) (lf 2214813717)) (node (lf 1417379) (lf 1108007568553951382) (lf 3318163) (lf 1417379)) (node (lf 9002857884217955877012) (lf 17114587355) (lf 819240) (lf 9002857884217955877012))))) (node (node (node (node (lf 286725) (lf 30239992635415) (lf 1843297) (lf 17046683688)) (node (lf 1543675923) (lf 4161142816) (lf 2056437) (lf 1925220)) (node (lf 6241624097) (lf 14027448519) (lf 3252619) (lf 6241624097)) (node (lf 1417261) (lf 6376104027) (lf 3195245) (lf 1417261))) (node (node (lf 2483101701) (lf 8254890043) (lf 59930162520101) (lf 117659958689846)) (node (lf 46732801122309) (lf 14295867589) (lf 2056315) (lf 46732801122309)) (node (lf 319523) (lf 15101206733) (lf 3195173) (lf 319523)) (node (lf 4228243495) (lf 68725718605909) (lf 3342715) (lf 4228243495))) (node (node (lf 2617434119) (lf 8389107765) (lf 909419) (lf 835651)) (node (lf 14429642899) (lf 745549) (lf 68727664771132) (lf 14429642899)) (node (lf 88255274414894044026257412) (lf 14295916691) (lf 3277107) (lf 88255274414894044026257412)) (node (lf 3288670225) (lf 123709890928845) (lf 12080021539) (lf 3288670225))) (node (node (lf 1122439) (lf 11732696719070832541742) (lf 69826438291503) (lf 139652204838996)) (node (lf 12416458901) (lf 7315497029) (lf 9445881521099734106334) (lf 12416458901)) (node (lf 22542538801160) (lf 9003002017000365523092) (lf 3195211) (lf 22542538801160)) (node (lf 12282388627) (lf 123710025195735) (lf 1925283) (lf 12282388627)))) (node (node (node (lf 1106053) (lf 30239925518358) (lf 53332622934048) (lf 116560312827956)) (node (lf 3025491222364862709779) (lf 581699) (lf 2023635) (lf 1925222)) (node (lf 999903581619568790) (lf 13893165199) (lf 3326211) (lf 999903581619568790)) (node (lf 4094009381) (lf 4501428942933745877018) (lf 3211631) (lf 4094009381))) (node (node (lf 4630814725) (lf 12819341499) (lf 59380406698020) (lf 12214689846)) (node (lf 12147925125) (lf 56630687948871) (lf 8523833435) (lf 12147925125)) (node (lf 1368227) (lf 123709085556881) (lf 3162407) (lf 1368227)) (node (lf 12819226791) (lf 68725987057749) (lf 100065222246416) (lf 12819226791))) (node (node (lf 10134560903) (lf 4094074925) (lf 1958123) (lf 1925315)) (node (lf 12282159239) (lf 12175328519692063703106) (lf 9445872513900345131228) (lf 12282159239)) (node (lf 56628003282983) (lf 51132995510293) (lf 3350935) (lf 56628003282983)) (node (lf 97318457409680) (lf 1008927827197329612) (lf 1335363) (lf 97318457409680))) (node (node (lf 1187977) (lf 12819292335) (lf 17114718383) (lf 14362173526)) (node (lf 101165137297544) (lf 14832738501) (lf 9445881518900173848766) (lf 101165137297544)) (node (lf 368675) (lf 52232641372183) (lf 3342667) (lf 368675)) (node (lf 32988906012692) (lf 140202833862871) (lf 12080021544) (lf 32988906012692)))) (node (node (node (lf 1204359) (lf 9076653869361651925142) (lf 1013431976714698912) (lf 12080431156)) (node (lf 7748434236364146507923) (lf 1630403) (lf 1728691) (lf 16913358972)) (node (lf 6509830161) (lf 53331750395921) (lf 3326217) (lf 6509830161)) (node (lf 11879686285) (lf 14967070875) (lf 3309935) (lf 11879686285))) (node (node (lf 10000375941) (lf 4094124085) (lf 61029808136231) (lf 14227767363)) (node (lf 954862087049461892) (lf 12027736546106338197510) (lf 16980599003) (lf 954862087049461892)) (node (lf 29140078370853) (lf 15101206673) (lf 3162411) (lf 29140078370853)) (node (lf 16040583343) (lf 8389402717) (lf 123154966773776) (lf 16040583343))) (node (node (lf 11208351879) (lf 139100905971885) (lf 68726792429645) (lf 17047249022)) (node (lf 118209782145171) (lf 1925327) (lf 9335178535360133824700) (lf 118209782145171)) (node (lf 56628540203047) (lf 50583239688212) (lf 3342661) (lf 56628540203047)) (node (lf 3557187603) (lf 69825498701915) (lf 14362001443) (lf 3557187603))) (node (node (lf 13892722831) (lf 1144019321196298414) (lf 1007715) (lf 15033204832)) (node (lf 14698111123) (lf 8707854109071898083468) (lf 17249067233) (lf 14698111123)) (node (lf 876591) (lf 122609976533143) (lf 3277139) (lf 876591)) (node (lf 9002857885867424759972) (lf 17114603743) (lf 14227767336) (lf 9002857885867424759972)))) (node (node (node (lf 1597587) (lf 12416639157) (lf 1153045214430625952) (lf 139650057355316)) (node (lf 46732801122323) (lf 55531042086981) (lf 16443416757) (lf 46732801122323)) (node (lf 1843361) (lf 14027448465) (lf 3293463) (lf 1843361)) (node (lf 1433647) (lf 1810525) (lf 3187075) (lf 1433647))) (node (node (lf 13221798021) (lf 68723570860085) (lf 60480052314150) (lf 15033172035)) (node (lf 1252030384766599174) (lf 1712327) (lf 2072701) (lf 1252030384766599174)) (node (lf 55528088969221) (lf 5704933395) (lf 3309867) (lf 55528088969221)) (node (lf 3288719377) (lf 8389369933) (lf 138548129792016) (lf 3288719377))) (node (node (lf 1122313) (lf 8523341883) (lf 16980484301) (lf 14227914836)) (node (lf 10134659209) (lf 5436448837) (lf 69827176546398) (lf 10134659209)) (node (lf 100067236438178) (lf 1098999269653364932) (lf 3260743) (lf 100067236438178)) (node (lf 12282405043) (lf 69825364451415) (lf 1335396) (lf 12282405043))) (node (node (lf 7674638247921714299016) (lf 4094042145) (lf 811059) (lf 138553498501216)) (node (lf 4093861909) (lf 7449747535) (lf 3187075) (lf 4093861909)) (node (lf 1925293) (lf 1108003719927611542) (lf 3195235) (lf 1925293)) (node (lf 9002857885867424645268) (lf 140202699579599) (lf 835624) (lf 9002857885867424645268))))) (node (node (node (node (lf 155655) (lf 34638307581975) (lf 53332690051105) (lf 100067638165556)) (node (lf 3422724115) (lf 4026925088) (lf 2007251) (lf 16912449636)) (node (lf 6241624085) (lf 14966989007) (lf 3260675) (lf 6241624085)) (node (lf 3288703013) (lf 6241869907) (lf 3309933) (lf 3288703013))) (node (node (lf 4630585349) (lf 4228341811) (lf 55531981545509) (lf 123157516910646)) (node (lf 12147925139) (lf 14295801989) (lf 8523849851) (lf 12147925139)) (node (lf 417827) (lf 1712333) (lf 3227941) (lf 417827)) (node (lf 7449468967) (lf 6241869909) (lf 10939924496) (lf 7449468967))) (node (node (lf 4764917767) (lf 499757) (lf 876643) (lf 1597542)) (node (lf 1237127) (lf 745551) (lf 68726725247036) (lf 1237127)) (node (lf 94569074278532) (lf 14698602707) (lf 3309875) (lf 94569074278532)) (node (lf 11215841098488869093392) (lf 139103322218709) (lf 12080930868) (lf 11215841098488869093392))) (node (node (lf 9731907717) (lf 12819325111) (lf 13503516619794991923246) (lf 123159664394326)) (node (lf 828750302433935496) (lf 5167947789) (lf 9445881521099734106302) (lf 828750302433935496)) (node (lf 26391030841352) (lf 1098999269653250196) (lf 3244363) (lf 26391030841352)) (node (lf 1482805) (lf 140202833862875) (lf 16912769148) (lf 1482805)))) (node (node (node (lf 1204357) (lf 34088551759894) (lf 53332622835744) (lf 117659824472116)) (node (lf 10403094675) (lf 680003) (lf 2023603) (lf 16912449638)) (node (lf 999903581619536014) (lf 8781650092566125265038) (lf 3350935) (lf 999903581619536014)) (node (lf 7315234853) (lf 14967087323) (lf 3244399) (lf 7315234853))) (node (node (lf 10000343173) (lf 12819325083) (lf 55531914428452) (lf 15772074038)) (node (lf 14295408773) (lf 56630151012359) (lf 8523833403) (lf 14295408773)) (node (lf 1466531) (lf 1843409) (lf 3211559) (lf 1466531)) (node (lf 11745419407) (lf 6510321749) (lf 13087408144) (lf 11745419407))) (node (node (lf 11208302727) (lf 68723570810925) (lf 1925347) (lf 16912449603)) (node (lf 14429642887) (lf 1679555) (lf 9445872513900345131196) (lf 14429642887)) (node (lf 30239321546759) (lf 50583239802948) (lf 3178821) (lf 30239321546759)) (node (lf 1466419) (lf 1135030266232520908) (lf 1597603) (lf 1466419))) (node (node (lf 112709673787525) (lf 140200551833775) (lf 2105521) (lf 15772336214)) (node (lf 101165808402568) (lf 13758931085) (lf 9408965512754617893054) (lf 101165808402568)) (node (lf 483373) (lf 51682885648454) (lf 3178833) (lf 483373)) (node (lf 29140413874196) (lf 15101321431) (lf 12214255656) (lf 29140413874196)))) (node (node (node (lf 1335431) (lf 9076626847213796245654) (lf 1153045214564941984) (lf 12080472116)) (node (lf 1220629) (lf 1728707) (lf 9224480056518695862450) (lf 17046683755)) (node (lf 794657) (lf 1513254010252525584) (lf 3211543) (lf 794657)) (node (lf 12684992677) (lf 14698569883) (lf 3342703) (lf 12684992677))) (node (node (lf 13221601413) (lf 499771) (lf 60480052543558) (lf 14228676692)) (node (lf 1237015) (lf 14430101703) (lf 16980598971) (lf 1237015)) (node (lf 55528357437477) (lf 1728595) (lf 3195179) (lf 55528357437477)) (node (lf 1450033) (lf 68725718556749) (lf 9664495632) (lf 1450033))) (node (node (lf 13355835527) (lf 138551150198956) (lf 68726792429613) (lf 117661971955796)) (node (lf 14429642887) (lf 1794243) (lf 9445872510601273245884) (lf 14429642887)) (node (lf 56628540137479) (lf 117112149942421) (lf 3162439) (lf 56628540137479)) (node (lf 3959873587) (lf 53332690001999) (lf 14362632278) (lf 3959873587))) (node (node (lf 927837190414786694) (lf 4228358193) (lf 1007699) (lf 15033221216)) (node (lf 14698373275) (lf 1695823) (lf 17249050849) (lf 14698373275)) (node (lf 876603) (lf 1108007568553951430) (lf 3211615) (lf 876603)) (node (lf 9002857885867424759956) (lf 140202699612375) (lf 14362001448) (lf 9002857885867424759956)))) (node (node (node (lf 873787397950718084) (lf 12416630964) (lf 6913040483) (lf 12214362166)) (node (lf 3556941829) (lf 55531042021381) (lf 17114783959) (lf 3556941829)) (node (lf 15100813457) (lf 15101206735) (lf 3326231) (lf 15100813457)) (node (lf 3288719399) (lf 53332555817045) (lf 3195259) (lf 3288719399))) (node (node (lf 1105927) (lf 8389107771) (lf 495452590436827174) (lf 15033983072)) (node (lf 1252047976952643590) (lf 1630345) (lf 68727732019293) (lf 1252047976952643590)) (node (lf 55528894341157) (lf 102157552558725185994768402) (lf 3326251) (lf 55528894341157)) (node (lf 3288703017) (lf 123709890978005) (lf 139647641436176) (lf 3288703017))) (node (node (lf 1188959098322862084) (lf 4228309039) (lf 16980484269) (lf 14227955796)) (node (lf 12416376981) (lf 6241787981) (lf 69827176546366) (lf 12416376981)) (node (lf 95668720124038) (lf 990909030104334484) (lf 3293511) (lf 95668720124038)) (node (lf 12550840499) (lf 69825364418639) (lf 835619) (lf 12550840499))) (node (node (lf 7674638256168252850312) (lf 34088887386144) (lf 679987) (lf 139653010145376)) (node (lf 6241624091) (lf 6375989319) (lf 3195139) (lf 6241624091)) (node (lf 1925295) (lf 1108007568553853078) (lf 3309923) (lf 1925295)) (node (lf 1499191) (lf 14967038159) (lf 876584) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdba258c4490961 0x86234ec2ad07ae 0x7f2108c211091e 0x8520f9c1f30912) (w 0x129c27041fd83ba 0x1a7e19c83708433 0x1a862608477069d 0x134a351c47709c1)) (q (w 0xdda269c4d7090a 0x83226bc49f07fa 0x1392352c43b08fa 0x82a353c48d0922) (w 0xfa416c46a988f2 0x11fc1b846ab87e6 0xd9c243835e8d5b 0xd9e0e8820a86bf))) (q (q (w 0x1abe24c84b30999 0xdea358c33906a1 0x1ad606586b3893e 0x1ade06080c7003d) (w 0xde61bc848d06fd 0xd8a1bfc3eb056e 0x2ce05986b9854e 0x3ba298c5930a61)) (q (w 0x107c21b46bb823a 0x1afe05883608d7b 0x3a2360c5a10ac9 0x95426846c3823a) (w 0x1aca362c4f30966 0x183430e83410802 0x9c410a46c78c1e 0xfbc1bd46c98942)))) (q (q (q (w 0x1b36152835c8d97 0x1afa367c4b3099d 0xae41bc46bf893a 0x1b4e13084e08da3) (w 0x2f236ac3ed0da1 0x145c05f46d78a2e 0x1b6e152835e8db3 0x7ba36ec32f0839)) (q (w 0x2c42f646df83a2 0x10041bc46e18bea 0x142e285851c8dc7 0x199228ec4990c19) (w 0x1472372c61d0162 0x15ec2b5451d8936 0x1b9e0bc82cd0a7a 0x14fe0bc850f0a7d))) (q (q (w 0x10ba374c34106c1 0x100435a46eb88fa 0x14662cc85188d6b 0x17ba376c49906c1) (w 0x147a377c5ed043a 0x9a40c1451f8a1e 0x1bc622984d284d3 0xde2379c33906a5)) (q (w 0x12b427046f587de 0x123424a82168def 0x1bee25a839a8df3 0x5e237ec3c90825) (w 0xfd420d453d8a7a 0x1a8c1b846ff823a 0x175c31d86b686e3 0x128c10b46b78196))))) (q (q (q (q (w 0x4b409785cb0e03 0x1c160e881ec8e07 0x1312383c06d01d1 0x9841044709894e) (w 0x1c3623c84c48e17 0x822387c47f03d9 0x1b042c6471184b2 0x12cc2724713859a)) (q (w 0x1c5e2cc85028e2b 0x60a38cc00b0a72 0x159a38dc25304aa 0x1c5e166800b0e2e) (w 0x1b5a38ec02d02c9 0x140600584ff0a02 0x159a38fc1d103d5 0x11d421647218b32))) (q (q (w 0x1c961ec836e8e47 0x822393c1190821 0x744104472988fa 0x1cb609d842e8e57) (w 0x43c085822f04e9 0x1436287850c84eb 0x10aa287c1e10129 0x60a397c34f08f6)) (q (w 0x7e40fb8267032e 0x58a398c1dd03fa 0x98439547338276 0x1cde25a84968e6b) (w 0xebc39cc0a306a1 0x1cf613884e68e77 0xdea25dc4bb0305 0x140c005473f87f2)))) (q (q (q (w 0x2dc10745038a0a 0x1d0617284c08a0b 0x18623a1c1dd03e9 0x96426f474583ba) (w 0x1c6638c81788e8f 0x130229cc53902f1 0x11d4215474988f2 0x159e2b382cc8e97)) (q (w 0x1d361a784770989 0x13820cbc19703ed 0x1d46385874f88f2 0x13ee27e84fb0015) (w 0x1ac227ec3af06a1 0xebc2064753875e 0x1d5e13884ee8eab 0x114425d475987a2))) (q (q (w 0x1d6e12584c48977 0xdca3aec4b309cd 0x744106475f8672 0x1d8e12284c28ec3) (w 0x1aca3b2c70d03d9 0xf64302476787a2 0x32407347698bee 0x1db61a0837a8ed7)) (q (w 0xf8c16686c10aed 0x6be0d7807687c7 0x1b4a360c1c5050d 0x44420c476f894e) (w 0xfbc20a4771873a 0x1dd614d835e8ee7 0xd8a182c3050829 0xeec26247778682)))))) (q (q (q (q (q (w 0x1dee23e842c8ef3 0xeec358477d83de 0xdcc23d84368eff 0x1e0e1dd83508f03) (w 0x13a23c2c32f0581 0x129c3bc478787ea 0x16402d82168ef3 0x118c23286e68f13)) (q (w 0x1e3623d843a8f17 0x8543c7c1ad02bd 0x1e3a3c8c4950df2 0xdf410b82150f12) (w 0xc40fc478f81a2 0x10723c9c0ad01e2 0x1e5e1e48795864a 0x1aae30586190d55))) (q (q (w 0x106a3ccc31f0835 0x344381479b87de 0x3aa3c7c78f0e07 0xdca3cec0ef005e) (w 0xaac21d478d8f1a 0xbc01881f28f3f 0x1e8e26786948f43 0xd043d2c0b106c5)) (q (w 0x143400547a7893a 0x1ea61f283788a1b 0x9a23d5c3ed06f1 0x6c4109426984de) (w 0x1284259826f09ce 0x7f40d682168427 0x107c21c41ad83ba 0x65e0cb81f884df)))) (q (q (q (w 0x7f23d6c3ed0d65 0x107c21d47af84d2 0x1cc60d687308f63 0xc3a3d7c4a10f5d) (w 0x84c38d47b380ea 0x51c0fc421383ba 0x1c0e0ff87028f6b 0xd8a3c1c0a30f05)) (q (w 0x129c26f47b78066 0x1eee12586308f73 0x13b4274846d0975 0x1efe125868e8f7b) (w 0x1294105825909d1 0x1c842a847c188f2 0x1b222a8c2a3059a 0x13a2364c1dd0192))) (q (q (w 0x12ee25d818304d6 0x13ae275848b09d9 0x5720d7c055035d 0xa64211415d825a) (w 0xaa614982a88847 0x51a0afc12d02bd 0x87436441478256 0x116e221845a89db)) (q (w 0x56a22cc44308b1 0x4940ac415b824a 0x76e09381da82b3 0xa8a19fc28f067d) (w 0xa3415942a38516 0xad614682b48567 0xa82234c44508d1 0x111423342a18516))))) (q (q (q (q (w 0x1086223842088cf 0x5120a1c1230285 0x126c36241458246 0x1b2624e87a48d8b) (w 0x1e2a390c48d0f21 0x7fc3c7478b888a 0x1426284800a8f1f 0x2a27fc4ff0015)) (q (w 0x14d40bc400b8a0e 0x14d629b81788a0f 0x76a0bcc53b02f1 0x15140ed45378a86) (w 0x76e2a381da8a77 0xb322a1c5630599 0x15a416645458aca 0x158e2b582cc8a8f))) (q (q (w 0xcfa166c56d0599 0x1604210433f8aea 0x15a62be84208acb 0x12c2210c57f0841) (w 0x167c258456b8b4a 0x15d62d184b08adb 0x1522258c59b0961 0x167429645498b3a)) (q (w 0x155e2ce85568a5b 0x141a2bec59d0b15 0x16742a145078b3a 0x12c62ce84b08a87) (w 0x1612292c5a10a49 0x168427f457f8b42 0x14d62d0853489ff 0x15a22a2c5a10a89)))) (q (q (q (w 0x16842b645698b42 0x149e2cc85268adb 0x14da2adc5990ab5 0x164c2c845378b32) (w 0x15762c9855c8b03 0x5e2005c5930015 0x164c2a341798b26 0x154e2bd85528a8f)) (q (w 0x15c22afc57b0abd 0x15ec28445718af6 0x158e2bd85628a13 0x1452295c54d0a55) (w 0x193400f45158a9a 0xb4e169801e8a9b 0x7a14bc297003d 0x192c00f42938526))) (q (q (w 0xa26144801e8af7 0x7a14ac295003d 0xb3c00f42998532 0xb5e16b801e859f) (w 0x7a2c2c5f3003d 0x18dc00f458b8c86 0x164e328801e8b23 0x7a2ccc655003d)) (q (w 0x188400f459b8c76 0x167e323801e8b3b 0x7a2d0c63f003d 0x16bc00f45a38c16) (w 0x7600e82d8803f 0xb622d2c5cf05b1 0x6416c40138026 0xb662f285a48033))))))) (q (q (q (q (q (q (w 0x108a2a6c5e50a99 0x178c2bd44238262 0xa262e682888af7 0x159214cc1310531) (w 0x4a421045658252 0x15a609485688843 0x162a2c2c5c30b09 0x174c2c8458b8bba)) (q (w 0x164e2f385928b23 0x166a2ccc5eb0b31 0x172c2ce459b8bae 0x167e2f0859e8b3b) (w 0x168a2d0c5d90b41 0x169c00f45a38b8e 0x1696251878e803f 0x10c22d3c13b0ef9))) (q (q (w 0x1bac0f545af8276 0x74c38c45cf8276 0x7b409c85d383aa 0xc40a345d783e2) (w 0xa4a2f9c1f9032e 0x62305c0cd0186 0x1342310c3e707e2 0x90c14346378336)) (q (w 0x2a405785848c77 0x62c17286e68c7f 0x190e216842f0886 0x191e1f8831f0825) (w 0x192e06680c30b45 0xd92326c39d0819 0xe40fa46518536 0xcf419d87168cab)))) (q (q (q (w 0x5340a987188dd7 0x1c5e25984e8829b 0x1bda3bec1510871 0x12441be46f787aa) (w 0x1e460a8826e8f1f 0x1e96092812302c5 0xd3a3e1c1d90415 0xf5420647c5873e)) (q (w 0x58a3e4c39f0f8f 0x100438b47cb82b6 0x1f3e24f87168f9b 0x13423e8c40109dd) (w 0xe8c3e347d3896e 0xbbe17780708f8f 0x107c3eac1510875 0x1f6617884d08faf))) (q (q (w 0x1b3226bc2b709ad 0x11e410447db8796 0x1f7e0a7820c8fbb 0x1a6400980190b31) (w 0x4a421685da8fc3 0x35c36847e38246 0x1f9622484c081af 0xde23f3c1d70901)) (q (w 0x12ac26247e987fe 0x127c277423f847e 0x2ce24e80b28957 0x1fae0d081a309bd) (w 0x1fb6147828b069d 0x1fbe224844509bd 0x110c2a1858308b5 0x1faa3f9c18b0fe3))))) (q (q (q (q (w 0x1f760d0819f0fba 0x15ba3fac02b0861 0x116a2b7c3170a86 0x14342aa47f78316) (w 0xa86145802b0542 0x1c5a3fcc4f10e29 0x111c21647fb84e2 0x1ffe27887ce8ffb)) (q (w 0x83a400c47d0875 0x1f92401c1a1033e 0x107c24047e58886 0x201e0c484c6900b) (w 0x202622a829d0e5d 0x10ea405c571062d 0x67c137480d808e 0x107c216480f8346))) (q (q (w 0xd5414e86ea9023 0x10da1aac7ed06a2 0x2032409c2ff0606 0x107c215480d808a) (w 0x1fd609e87f4902b 0x10c617182e90861 0x124e0fd849309a1 0x110c3fb853f0b11)) (q (w 0x112422284dc902f 0x97425784e09033 0x2076174842a9037 0xa0a249c49b0925) (w 0x13c43e6481f8466 0xbf426e47cd893e 0x1ff2410c3db081e 0x62426147fd8886)))) (q (q (q (w 0x974141482388ae 0x12fc2128480904b 0x12fe3a584c2884b 0x208a3a5c03d0525) (w 0x592391c4570e46 0x642c548238052 0x201a413c013003a 0x13c426848078316)) (q (w 0x1d2a414c49b0966 0x36410d474b8256 0x20b61e883789057 0x1cbe16e82e10e5d) (w 0x10aa416c2ab1059 0x137a417c443088e 0xbb41e74831895e 0x11ac38a483386c6))) (q (q (w 0x95422f86ce906b 0x52410d48378936 0x20ee00e82949073 0x1a8616e82e10d41) (w 0x1c6241ec59708cd 0x8e4412483f8492 0x6e40df853c904b 0x210e13182849083)) (q (w 0x166a422c4f1106d 0x19bc00e80130032 0x212625484c4908f 0x1ed22a5c54b04c9) (w 0x12740f080ab032e 0x36c1be41e18166 0x13a23dac4a30572 0x12cc278883704d2)))))) (q (q (q (q (q (w 0x213611b82829097 0xd3a427c81b0dcd 0x107c21748518676 0x21562ca846690a7) (w 0x107c3c883010875 0xaac1bc485782a2 0x6d425d4859816e 0x12ee41b87cf0e2a)) (q (w 0x60c38d845f099d 0x1d6e1da875a906f 0xf561ed83d50ac5 0x1f8219dc33b0f89) (w 0x19923e2c699003a 0xed420647e18802 0x4bc09581f490b7 0xadc15c883a83eb))) (q (q (w 0x2176253875a9077 0x2ca42fc24b0505 0x1cdc16c48618682 0xa6614c8295025e) (w 0xd8a211c44f0845 0x19540fb40ab8156 0x19560a88162889f 0xde239bc04d0581)) (q (w 0xb02431c2b901b6 0x129c26e42a98552 0x11741e586ae90cb 0x11b413984e690cf) (w 0x21ae17d83e290d3 0x161a409c813081d 0x21b622c82a30aa6 0x21be12f81550411)))) (q (q (q (w 0x10da438c1570419 0x204c439c2fd05f2 0xabc0ab843a9027 0xabe08b875482af) (w 0x1da43ac3f30f31 0x6ce086810b0366 0x65401a82f300e1 0x3c201ac07b00fe)) (q (w 0x1d72038c06b015a 0x32c365407b8942 0x107c229842a832b 0x1d76068837a8d97) (w 0x6c602d81b102bd 0x3ba43bc065052d 0x21e6030811b018e 0x21ee03880c10b09))) (q (q (w 0x3c243ec03d028d 0xa8a43fc0eb009a 0x51a440c4fb0a9e 0xc0415a4883832e) (w 0x221e24e81f6910b 0xdf23a5c74b06c9 0xf1c26948898682 0x92440382869117)) (q (w 0x223e197841a911b 0xe2e1c2838b06a1 0x224609281270411 0x224e1ae803b06c1) (w 0x1fb244ac1510419 0xd4c31a4897875a 0x226e08e84169133 0x103244ec24b0e11))))) (q (q (q (q (w 0xf64157489f822e 0x228e1dd87ec9143 0x7b2452c46d09d5 0x22a60e888a78486) (w 0x106627b83350831 0x22ae147828d0e49 0x1f9a456c1170505 0xd0435a47e7844a)) (q (w 0xc161f58304915f 0x22c6147828d06e5 0xce1af803301d1 0x13aa459c21f01d5) (w 0x1bfa45ac46b07e2 0x28c45348b789ea 0x43a45dc1d11173 0x1cb2184c41b0612))) (q (q (w 0x1f5245ec2910516 0x13aa45fc291051a 0x100c27548c187ea 0xcbc20a48c388d6) (w 0x21a62598868918b 0x21d2463c2610501 0x46c38348c9823a 0x233613082829197)) (q (w 0xbb61b082ed06c5 0x71a419c83306c1 0x22fc2f841c78a82 0x71414245418c8a) (w 0x22fe23084368c8b 0xdea467c26109bd 0x7b202cc37700b2 0x13240fb48d1812e)))) (q (q (q (w 0x2c4364835f092a 0x1f6e24c87da91a7 0xe6407c48d58682 0xe441b04399896e) (w 0xffc06b4391872e 0x235e03280e8896f 0x1b4606783ef0da1 0xa1a46cc24b0e09)) (q (w 0x6ac23948db8226 0x237e12284c691bb 0x12ea434c4f110d1 0x25c38244bb89e2) (w 0x15062a0861e91c3 0x1ba230fc2591159 0xd1c39f46e98162 0x238e1a3837a8e7f))) (q (q (w 0xa3c04b80b11131 0x19407748998516 0x86a066c0cd01df 0x128c10d48e584e2) (w 0x1d5e250875691cf 0x23a632088bd0be1 0x23ae058849d03f1 0x18d424d88a30c9d)) (q (w 0x10bc09988eb03f2 0x1904148828b1132 0x23a4304821d03ba 0x47407548998a82) (w 0x23a6251876c9147 0x1392476c5f301d9 0xfc441a48ef87da 0x23c61148280906b)))))))) (q (q (q (q (q (q (q (w 0x10fa379c0a30de5 0x8a4141443f8292 0x239625088e491e7 0x832034c0690581) (w 0x742c848f58d5a 0x23de33080190026 0x23e605380ad0b21 0x83412d80850e31)) (q (w 0x1eca437c20910de 0xeb43a647b3863a 0x8be11780f88e9b 0x23ee18c83250031) (w 0x60a03dc26900f5 0x1344266819b045a 0x8b62e981ec8337 0x14022e9c06d01cd))) (q (q (w 0x7c40e881d5005a 0xde2280c34d03da 0xf1436648fd81a2 0x2ec3ef814291ff) (w 0x14f429c85090a4e 0x7ac0c784c68fbf 0x1241b94901849e 0xdc2481c0bb041a)) (q (w 0x39a1b8c26107b2 0x158c2ba49058236 0x24262a286d6920f 0x1752485c0d106f9) (w 0x1b242e885a50672 0x48c2ed842f0536 0x120419b821d03ba 0x17460938129094e)))) (q (q (q (w 0x1442486c39d0e11 0xc0402f84690afa 0x59421c843b038a 0x1409285df0f4a) (w 0x5c409481230012 0xfb447e457d8ba2 0x15f62be85c08ba3 0x17c22d857f0a25)) (q (w 0x176c3f1842f05ca 0x4943d28165038a 0x4a40918009000a 0x5b62e0857d02da) (w 0x144e19a812100fd 0x15f609381250e15 0x7142cb851500bd 0xab40b287a508d2))) (q (q (w 0x1409284390876 0x5c409481230012 0x262488380800b 0x142ef417189de) (w 0x17040b685c90afa 0x127c2008170800b 0x2dc12c84610556 0x224421c843b0bd2)) (q (w 0x4942ef857d041a 0x5b42e48129024e 0x782002c0050baa 0x90c0f54125868a) (w 0x142e28123024e 0x48e11986f0800b 0x1dd2093c5590569 0x11dc3924129812e))))) (q (q (q (q (w 0x1bb20b6c82105f2 0xcd420d41718682 0xa4421041e18242 0x11de14885648843) (w 0x23e2148c2910ad1 0x127437445658162 0x15f627a86468ad3 0x2022092c01b0249)) (q (w 0x1284425457f876e 0x171624e88d28b83 0x1c8a2e4c49b106d 0xb7c39745d5830e) (w 0x177e1db86a08bb7 0x1b7a25dc49f0975 0xeac16645e98276 0x107c3964647873e))) (q (q (w 0x21440687188d43 0x7bc0f581a10442 0x744395820d02c6 0x7aa374c00502a2) (w 0x74437481630312 0x8c0f7418982a2 0x7fc2a081d10312 0x1ba600288808313)) (q (w 0x1fea376c4f30e29 0x1ca421c46f18942 0x1c8e0d181a10e33 0x134a396c685104d) (w 0x78212ac45f04aa 0x13b434d472f87da 0x1e9630d86310eeb 0x5600a800d0169)))) (q (q (q (w 0x1f8e2a2857707c1 0x1fee05c81d90419 0x1d061db8741069d 0xd3c262802b107d) (w 0x512404c00506a2 0x148c0a24827830e 0x127444188ea906f 0x3042d0483f8162)) (q (w 0x924262484b818e 0x82402280be9103 0x1441bc48838416 0xa9c034404d809a) (w 0x3403182a880d3 0x12b41ee84dc80c7 0x12b635484de8553 0x1b9a26ec5610569))) (q (q (w 0x1aa600283dd07be 0x224619683210025 0x1032469c4f30de1 0x1e2a16fc40f05be) (w 0x142eb478b800a 0x536002814c8baf 0x13ea321c0050c85 0x1400544fb800a)) (q (w 0x13fe00284fe8017 0x1432375c0050dd5 0x14281450d800a 0x142600285088a07) (w 0x14fa29ec0050a79 0x1429c453f800a 0x141e00285068a73 0x5e229ac0050a69)))))) (q (q (q (q (q (w 0x141aa4179800a 0x213e002884e86ab 0x2102373c0050dcd 0x141504841800a) (w 0x205e00288168543 0x1402437c00510dd 0x141164501800a 0x1600287de845b)) (q (w 0x163a3efc5090a79 0x23e6233858f8a06 0x243e2b781c30dcd 0x14a2288c4fb0a21) (w 0x138a488c1430a12 0xe24483491387be 0x16821aac48106aa 0x19ec00e80130032))) (q (q (w 0x245628682cc920f 0xa0c143825b1081 0x216e08b885a922f 0x2466106847d0871) (w 0xd2425180d506f5 0x247609d81ee9237 0x3e20d6c21d0359 0x23a2049c093072e)) (q (w 0xa448840f981a2 0x1b5a1cbc1eb03da 0x5e42a546d789fe 0xf5c1e9856682f3) (w 0x23a60d184668a97 0x24461dd80a30ec9 0x247e15380af06bd 0x24862b3855b0569)))) (q (q (q (w 0x133a491c0970efd 0x249622584510936 0x2452493c1510e55 0x5440b349298176) (w 0x137628684dc9257 0x24b605380ad0a99 0x1d6622684510eb1 0xee01d808f0529)) (q (w 0x23e0ee821d107d 0x112c22884990999 0x24c608b8284925f 0xdea499c2430501) (w 0x44c14246f98df2 0x24de32487f0926b 0x24e613087d10d31 0xa1a49dc3f509dd))) (q (q (w 0xdb4107493d822e 0x24e24a0c7b1127f 0x24e6226845104b2 0x250e0c681910859) (w 0x24e4130849f0d31 0x114424f88ee9273 0x7540a648ef889a 0xe7444e494583a6)) (q (w 0x1c2a4a3c415113b 0x1582400c1511002 0x18624a4c2b30a1a 0x2284330494b811e) (w 0x18ec3a288e6929b 0x6dc088828504b2 0x13fc36c474581b2 0x5a2473c1d90db3))))) (q (q (q (q (w 0x24e4498494f8272 0x144402f4951836e 0xac405d878c8a23 0x19bc3fd85110f1b) (w 0x1a3403c864912a2 0x5444958163004a 0x6dc25089518c5e 0x1a340bf817d039a)) (q (w 0x139c138895092a7 0x11440be81cd12a6 0x1a340db817f089a 0x13024a8c46f0c02) (w 0x24ea4a9c4a9074a 0x9c43c3495584b2 0x11c437f47878942 0x25464a8867b08de))) (q (q (w 0x20024abc0cb06f1 0x1d424acc68d0556 0x544416c801105a 0x984300895b8196) (w 0x25764a886990d1a 0x1e6c4afc1170cf5 0xa14088847108de 0x9143d14961836e)) (q (w 0x1e8e22584510466 0x258e0f680970e0d 0x12240ee86190f46 0x3643a2821b039e) (w 0x734237896104b2 0x18bc251817f02fa 0x414358474592ba 0x7dc04b80b10cc2)))) (q (q (q (w 0x6dc14282810466 0x96424187450cde 0x8740648211042e 0x6dc12c893292bb) (w 0x32410d895d0c32 0xf1c38486949267 0x4444af841d073a 0x254434c81b7050e)) (q (w 0x259604e86d692c3 0xd3c1a880470056 0xf441ce869f06de 0x192419c81e1083a) (w 0x5f40e6847108de 0x257c3a2866f02fe 0xa1c08889610cc2 0x11c449984830f46))) (q (q (w 0x18640ff81b708de 0x24fc3a8441d92ba 0x11c60a882611002 0x1a3420e862f0c02) (w 0x1d1433789510d32 0x24ce09d8684883b 0x77430c87a303d6 0x180423784710c5e)) (q (w 0x19bc4a886990d1a 0x107424481cf0e8a 0x1226027815e883b 0xa6c34286a11295) (w 0xccc0ae84890582 0x16c006817d039a 0x180420e817f02be 0x18c0af415d8d1a))))))) (q (q (q (q (q (q (w 0x5f43d882ab039a 0x10740a4868d05a2 0x1a14197815d02fe 0x136c20640638cf6) (w 0x14fc2cb864708d2 0xa1c14281a90442 0x18040b18137022e 0x19840db86490882)) (q (w 0x1ec4137830102ba 0x524346868500c6 0x129c2614063883a 0x73609d81ea82bb) (w 0x1c82168c5690cc1 0x1be41bd837900b6 0x125426486be80b7 0xa9c43e883f03e6))) (q (q (w 0x82220ec0b10b8a 0x141c2c1448983ae 0x1d160a6843a8993 0x1e8e09b81bf02d1) (w 0x20fe09e829f085d 0x21f60a982b10f61 0x140a49fc32f08e5 0x24ea4a5c539029e)) (q (w 0x544346493b84e2 0x257612c84ea92a3 0x134a497c3c7125d 0xd440f6839d0466) (w 0x1134228893a92bf 0x114439e493b8942 0x1cf634c84a1089a 0xf6434c84a10eb1)))) (q (q (q (w 0x192422087e28eb3 0xbfc181878092c3 0x14f23c0c9610d1a 0x3aa4b0c26304ba) (w 0x47410e80cd125a 0x44c141492d8192 0x249419a82330b76 0x112c22684f708e6)) (q (w 0x24b4317826100c6 0x9428149258d2a 0x1fec0b181670176 0x119c47481a7041e) (w 0x11042b385450b1a 0xce43a044678c92 0x12c036807692cf 0xb540bf80b101d2))) (q (q (w 0x12e08e817f04ea 0x52c0a7802111f1 0x82c107854d03b2 0x12c05b80c1018e) (w 0x11c423389670cc2 0xc0c1e884d90c92 0x1dbc1ee84a709be 0x2494496862f04c2)) (q (w 0x2564300404b8c02 0x1dbc1e880cb06f2 0x19bc492892d0c5e 0x248c330404b8096) (w 0x4d40a640778162 0x11040b481670272 0x13dc49f417f8c92 0x1a54031844b089a))))) (q (q (q (q (w 0x244433042758cf6 0x5fc34642d58152 0x16ea0bfc28104ba 0x1740bf81c51196) (w 0x153404182d501d2 0x186408e80c9048a 0x175a0bfc6010096 0x110412ec1f1026a)) (q (w 0xa0413181030c92 0x3a216ac03f050e 0x175c2dd809700c2 0xb540df87eb038a) (w 0x1924220817f007e 0x3241228709094e 0x18040258619023a 0x1984057803280c3))) (q (q (w 0x1c241ce80611222 0x186408e80c9048a 0xce33d82750096 0x1c14030c1030505) (w 0x1c24019862f04c2 0x12c30c8275048a 0xc0416640338cf6 0x112c19c895e8097)) (q (w 0xcbc37f417f83a2 0x24ac346427589e6 0x1b42dd81c505ab 0x1b0c300862f00ba) (w 0x13b413a869500ee 0x259c1d287808a9b 0x96c12f84791012 0xac43fd820f041a)))) (q (q (q (w 0x1a7c3af868d02a2 0xcc32484410672 0x83a361c0b70c02 0x1144346815112aa) (w 0x1c323afc0b7089a 0xe740a8820d0496 0x1d7c24683610d1a 0x2dc3618661093a)) (q (w 0x1a5403b86010a9a 0x1a64276862f04ea 0x11ca03bc67b0066 0x7142dd84f5066a) (w 0x9d6031844b089a 0x24bc33080a302fd 0x17416a417f89e6 0x180410f827501e2))) (q (q (w 0x18643178705012e 0x5fc34a8245023a 0x1dc49d86190c5e 0x1de33d80330d32) (w 0x1dc33784f511dd 0xce33d80330d32 0xccc20781190b75 0x253203bc0330622)) (q (w 0x874019817d083a 0xcc34c840509f2 0x1de03b847282fb 0x18c225844d02fa) (w 0x5f6019869907b2 0xc04233811705bd 0x1a8c27186f70e4a 0x5f4317847104c2)))))) (q (q (q (q (q (w 0x1804019869907b2 0x754015851082fb 0x9ec0f581f102d2 0xcc324811904f2) (w 0xa1c0df881682ff 0x206c131817f0486 0x4ec40882e510fa 0xf6434686850d42)) (q (w 0x90449b417f8066 0x1d3c37b869d03d6 0x2044172817f0d46 0x1a34342813b0d42) (w 0x1a6425e803307b2 0x5f6300817d0c32 0x11340be84f900ed 0xf6420280630896))) (q (q (w 0x18ea03bc0330d32 0x5443fd417d838a 0x4d40bfc68d000a 0x1c140f580290276) (w 0x9d60e886490882 0x754356802b0dad 0x4ec35081eb03e2 0x1924346868510fa)) (q (w 0x914019875903fe 0x1cf430084f10d2a 0x1dc276861909b2 0xb5608b841084f3) (w 0x11cc2668311073a 0x1134228849b09e2 0x186403b80630896 0x216c01940638066)))) (q (q (q (w 0x940c787de883b 0x101c4958163098e 0xcc324844104f6 0x1a340a8825f04b6) (w 0x104417084c688cf 0x119c48b85630762 0x1a340a8878d0ff6 0x110420e83d707a6)) (q (w 0xcc13c862f0c92 0x107645680328763 0x180403186950762 0x18e03186950496) (w 0x9d21d8c1170065 0x18bc140825b04be 0x140a13ac06304f2 0x119e3fd88f50176))) (q (q (w 0x119c395825b0a71 0x4e409a81b902c2 0x192422081eb04ea 0x18c13c862f03a2) (w 0x9d603186010486 0x110412d825f02fd 0x584395417f8c92 0x4ec09a817f0502)) (q (w 0x5fe0e881eb0272 0x1394233c483099d 0x8cc122869509e2 0x180413a83d102fe) (w 0x1dc225844d08a2 0x18e03182790c5e 0x1de0d281a90871 0x8740fe82590839))))) (q (q (q (q (w 0x18c33784a301a2 0x6a60e7883882ff 0x186213ac1eb02c6 0x9e6300817f1266) (w 0x208420782df1015 0x11e413d81c51082 0x206c13c81eb04ea 0x128c06884410d32)) (q (w 0xcc12c80630cde 0x1f44300817f0c32 0x19bc251844d08a2 0x1f4213ac25900c6) (w 0x258a13cc44d08a2 0x9e4220c6990e9e 0x18c33784a301a2 0xa0c08c85bb0222))) (q (q (w 0x5fc30c82750066 0x9e4138844084f3 0xa0c08881190b76 0x18c33780d10066) (w 0x5fe13a817f0c32 0x18c33789390839 0x7aa0bfc17f0c5e 0x744140872b02c2)) (q (w 0x220c005851a84eb 0x19841d8875484f3 0xca1d8c0330162 0x1c1c2dd441d8eaa) (w 0x110601981110232 0x103420e839d05a1 0x18641d880330882 0x19bc06580630cde)))) (q (q (q (w 0x90c0bf42d180c6 0x6240b2417f85a2 0x16a0c4c13b083e 0x128c0bf83d10bca) (w 0x16e10e80630cde 0xaac23e843b0d19 0x19bc4a883790412 0x24e40bf83d100c6)) (q (w 0x19bc30c805b0c5e 0x191202dc60100c6 0x11fc39d42d18232 0xcc02d83b19172) (w 0x3e4400862e8067 0xaac031866f07a2 0x1acc0bf86990d1a 0xcc330834106f2))) (q (q (w 0xf44031866f0c02 0x18c33780cb02fe 0x10c02481668067 0x91c4b0405b856a) (w 0x4f40b44063850e 0xfd4469417f8046 0xa140808280883b 0x110627987168203)) (q (w 0xb34151838510a1 0x2584489444b8aaa 0xa2c15185510aa6 0xa7440e834e889b) (w 0x5dc29d848088a3 0x11a421c41778892 0x13e61c48480899f 0x20c229dc4f50c09))))))))) (q (q (q (q (q (q (q (q (w 0x15364b083df11d2 0xe9442445bb8a72 0x18062ed84108bcb 0xd3a30cc4570985) (w 0x111448a462f853a 0x19160a887910ff6 0x56a113c22703b5 0x19260b28169033e)) (q (w 0x592330c2590f71 0x5bc0ed466f8092 0x5ac0ad467b828a 0x1924413814502ce) (w 0x634132827e8d0b 0x209c0a2816f02d6 0x12bc21a84de82d7 0x83c0a784dc82df))) (q (q (w 0xbfc458826108e2 0x592132c33906e6 0x14a40a8892b104e 0x59a257c50909ba) (w 0x1ba2346c165104e 0x9c374469585c6 0x1ab616e84108d33 0x85e10b84a10d21)) (q (w 0x1ace22184490ec5 0x2104031c0630509 0x187238bc81b0d87 0x181c30d8611083a) (w 0x1cf612181f08e77 0xab437347598276 0x106620c85aa8ebf 0xf7c25389670599)))) (q (q (q (w 0x4fc0f8478187ba 0xe2402547d18482 0x14244b084e109c6 0xad42af88548097) (w 0x22c240841f0fbf 0xaa436982630dae 0xdbc023889909c2 0x1a7c19c8389058e)) (q (w 0x1e8c4b044e1853e 0x44c082805f0502 0x158c28a88410e2e 0x41640d8899059a) (w 0x167a30cc2490c31 0x87408e879d019a 0x202609b81628da7 0x18c440ec4f70db9))) (q (q (w 0x20c33b86d3023a 0xab448982610dae 0x2dc44c81050602 0xdbc02382e3073a) (w 0x41614f869f0672 0x156c04588050569 0xc0416685670a1a 0x1b4e0238865094e)) (q (w 0x186c402c11d1039 0x138436981050c22 0xd44171839d1132 0xd4c14f869f06de) (w 0x58413741058672 0x1fcc23484e19022 0x189c276867e8da7 0x8a436982809043))))) (q (q (q (q (w 0x12041aa8173046e 0x163404582b5083e 0x159c2a2850d0ab6 0xd441718899059a) (w 0xce41a9829f008e 0x85c09687ae86ab 0x85e019821d03ba 0x4742b3c3f51189)) (q (w 0x2014413c69b0f5f 0xce40828351073a 0x1a7c1aa82ad0cee 0xd4408283a706de) (w 0x164a082c77f0672 0x191426e406580ca 0x1204045800b02ee 0x112416482cb088e))) (q (q (w 0xb8c44c829f020a 0xdbc023835106a6 0x1202082c69f0672 0xe2415482b50866) (w 0x44c02f4177858e 0x154415687170d0a 0x155c295851502ee 0x153c2aa85530a5a)) (q (w 0x226437482a30116 0xaa61b7804705c6 0x226415480b90dd1 0xce41b7804705c6) (w 0x5dc3af42a98d3e 0x14bc29c853702b6 0x2214271415b8a6a 0x157c0ad826108e2)))) (q (q (q (w 0x67c40d81bf1082 0x9c016816902ca 0xb8c44c82a90006 0x1a7c19c836f008e) (w 0xab41d3855082b7 0x5cc3e5417785c6 0x71408984b102d6 0x1084163805f0902)) (q (w 0xce40bb82b50d0a 0x1ba405c85530116 0x14b42a48899008e 0x1454295854f0aae) (w 0x5ae17182a30aaa 0x2f20b9c8991211 0x192429981778a16 0x11c1d38173055a))) (q (q (w 0x19d43d7869082e7 0xb40b2817302a2 0x1a7c0b58003004e 0xce41b782e3073a) (w 0x1c74374415b82b6 0x56a0b5c69902a2 0xce41a883530efe 0x4160828683020a)) (q (w 0x14e2025c50d0095 0x1654369415b9012 0x5ce0dc85631242 0xaa62ba822511e1) (w 0x82423a81610859 0x9ec13e81d70456 0x894240422b9082 0x814213853d0502)))))) (q (q (q (q (q (w 0x59c0b4814b040e 0x8163d1845b0456 0xce41a883af0209 0xe9c1dc8914820b) (w 0x8c41142258142 0x8c01481688457 0x138c180822486ab 0x11c042889904c2)) (q (w 0x206434f833906de 0x116e10e86308713 0xd540bbc1771081 0x12c636b8047010a) (w 0x226440c881b0712 0xdbc0238105010a 0x1b5a285c69f0672 0x14b604288990142))) (q (q (w 0x1a7c19c836f008e 0x112422384808a5f 0x40c34b89168a93 0x15560508509020e) (w 0x159e08e839d0acd 0x14e409b82ad08ed 0x15240b18481044a 0x97c10182070aea)) (q (w 0x40c19c827f04b6 0x14341dd83a7020e 0x21405085090a06 0x19e448b4225808e) (w 0x41c08185550ace 0x11c04280a10a12 0x226434f833906de 0xe9e082850b0a5e)))) (q (q (q (w 0x11c36b447783ce 0x402285c89906de 0x206440d82611082 0xac04285090a16) (w 0x11c44c8477069e 0x41434f833906de 0x6ec29c447783ce 0x4d412081f08377)) (q (w 0x5a413b874e8aab 0x9c01681ef03e2 0x1a1605289648acf 0x155417185670095) (w 0x904463404b86a6 0x140c28485391082 0x11c44c84b08acf 0x1372258c81b010a))) (q (q (w 0x138c1a783010056 0x12c413084710712 0x22640828617010a 0xce41b7804708ee) (w 0x154c15143898d3e 0x1b7c09d86e888ef 0x1a7c1b780470172 0xce41a8835305c6)) (q (w 0x1cd40a585668963 0xdbc02388991036 0x29440c869f0672 0x12c22b3c389013a) (w 0x1b5a258c6df0272 0x1c5e02386d39132 0x142e34f83390a15 0x4ec14f81ef03aa))))) (q (q (q (q (w 0x22e238ec33906a6 0x4e4285873583aa 0x7bc0ea804a8a17 0x226440c850b0097) (w 0xd4434f836f008e 0x11c342450b8672 0x142c3d1c8990ebf 0x142e34f833906de)) (q (w 0xe2428585670961 0xb7418b43899132 0xd3c205811505f2 0x14341d787550ae6) (w 0xce41b780471132 0x23a2205c69f010a 0x138c18085630b2a 0xcec10381510756))) (q (q (w 0xa41aa8165069e 0x14bc20580230056 0xdbc34f8899020a 0x8e1c488190672) (w 0x2482014c69d0aa1 0xd561d5839f1032 0xa41aa83010899 0x11c44c8139026a)) (q (w 0xe7c1a9869f06de 0xce41a8871d0756 0x22641a8804b1032 0xce41b780471032) (w 0x11c44c86850d3e 0xa634f833906de 0x249c271830109b9 0x2e425880a504c2)))) (q (q (q (w 0x11c44c80230052 0xe2434f833906de 0x19d420e86888047 0x4e436b40298c52) (w 0x5a2025c0471132 0x74c38b802702ee 0xd4c023804b03de 0x1cd434f833906de)) (q (w 0x110c2d386828097 0x6ea025c1050096 0x14440b241778382 0x140c29c8177033e) (w 0x144c2d541779132 0x70604286d28377 0x14e2025c52f0095 0xd4a1aac1630296))) (q (q (w 0x21ba1c4c3510d2a 0x4e436f439f82a2 0x17a41c4440b814a 0xd52226c40b0672) (w 0x7ac12082351082 0x28c226435583a2 0x113605d80b91132 0x422258c225069d)) (q (w 0x12bc07985110226 0xd3c37482c3058a 0x140c2908339044a 0x3ce44c80bb0172) (w 0x80c1c680fd04fd 0x3f61cf811308f2 0x42605b88cb0b79 0x165c26e84690f21))))))) (q (q (q (q (q (q (w 0x8a4240427f8a1a 0x203c13f42298412 0x634079438d89ba 0x58c2a4853905ce) (w 0x80c12f825b0dd2 0x894080834f040e 0x2ec05c85030672 0x1a7c19c836f1132)) (q (w 0xd3c16186e881e7 0x71428883a7095e 0x3cc05d80b91132 0xce41b7844d020a) (w 0x3ce011804b0d3e 0x1114288813701f9 0x1e44495864502c6 0x2e405d84dd02a2))) (q (q (w 0x1134082834d1132 0x12c34f833906de 0x56a07ec0f3053a 0x404103825f04b6) (w 0x140c07e82c902b7 0x2ec226810501e6 0x2264025869f0172 0x8c22681050962)) (q (w 0x12c34f833906de 0x3ec10240fd9132 0x144412d82370506 0x162428481c51082) (w 0xe3416488990a1a 0x113408280f3053a 0x2ec19c836f0046 0x2264025869f0172)))) (q (q (q (w 0x40c48b402381fa 0x8c1a7882f020e 0x113408280f30a12 0x1a7c05c80bb0672) (w 0x56a011c8990096 0x2ec1dd87e50a06 0x210434f80b91132 0x8c1dd87e5047e)) (q (w 0x2e444c850901e6 0x1a7c22681050176 0x113408280a10096 0x253a011c04b0d3e) (w 0xb62025c6e90d32 0xebc01140f387f6 0x19f2011c023113e 0x3ee1ce80290f5e))) (q (q (w 0xd4207ec1d31081 0x1bc207dc33901f6 0x80e314810589e2 0x4e402580fd03dd) (w 0x158c2a880030002 0x3ec1eb82030d26 0xb8c1c583d11132 0x1a2419c835306a2)) (q (w 0x189a025c0230146 0x47444740fb8de2 0x80e021866e83df 0xdcc022804102c9) (w 0x28c3ac42038406 0xa02025c04b040b 0x258412188b901fa 0x155417186830ac6))))) (q (q (q (q (w 0x223a07ec35106a6 0x3f2103c11d09ee 0x8c1ee83df0146 0x3f619c88990096) (w 0x143416684310c5d 0x1ff410180a5013a 0xf7c07e813b0eb2 0x226419c804b07ba)) (q (w 0x3ec33f404b8046 0x23605c808c81f7 0x240c20580ff0712 0xce41a881d103da) (w 0x3f602588990146 0x274284850306a9 0x240c07e813b0dbe 0x12c0e8840b0a92))) (q (q (w 0x1162025c8990672 0x12a07ec4c705ca 0x10f2025c3390f06 0x5bc1b9422582a2) (w 0x15dc28b80bd07c2 0x158c29986490a8a 0xa0a0b7c1651132 0x89c111816f080e)) (q (w 0xc016802703b6 0x158c2a1854f0546 0xd4c171838b1132 0x19220b7c33906a2) (w 0x146c01680270a62 0x10dc04580bd0dae 0x5bc17f830306e6 0xce41a9847d1132)))) (q (q (q (w 0x11dc294867a82df 0x5bc00380010406 0xce41a8835305c6 0x1a5a0b7c04b0046) (w 0x1a0c0b741db8b82 0x13c427b867e82df 0xa601487a48447 0x18a164c4f70c21)) (q (w 0x20c2031c1c50226 0x6fc420843512c2 0x19240b4816506e6 0xc0168027017a) (w 0x151428b85510a66 0x226401483df0ac6 0xe2c0b785490096 0xd441a982e30046))) (q (q (w 0x154c29440298672 0x104022868d0546 0x2f600082ff06e6 0xa4173c0010aa2) (w 0xd441a9838b05c6 0x8c44c83390a92 0xa63a9816f0096 0xcc2f181db0c59)) (q (w 0xac44c855082df 0x19d41e881ee83b7 0xd5606488a283df 0x189a1c4c4f70ce9) (w 0xe240f7438d89ee 0x19f422d835483df 0x7bc1c4c61b0c62 0xa40258023012e)))))) (q (q (q (q (q (w 0x76c16e82d483df 0xf4c1eb868303b7 0xebc1a7439f869a 0x7bc19c839f074f) (w 0x1062014c0230052 0x1a020f7c56300c6 0xbfc1cfc303044a 0x106434187e28833)) (q (w 0x10c605c87c28833 0x5a40df854d1081 0x1654286802d004e 0xf7c1738563059a) (w 0x98423884310fde 0x9c0b241698832 0x9e3fd850d005a 0xd4c171838b02d1))) (q (q (w 0x59644c833906a2 0x1a320b4c8270cf9 0x10660a7838b8086 0x2ec0a7838b06e5) (w 0xad21c5c52509fe 0x9c2ab844d82a2 0xa8c295854f0832 0x226416282cb0896)) (q (w 0x1c4427542cb8056 0x89421d846108fa 0x2ec374441982a2 0xb141658373010a) (w 0x12c01188990672 0x11341b942c58056 0x157400380b90ff6 0xf842bb85790716)))) (q (q (q (w 0x8c44c8339058a 0x1ba2162c02b0096 0xbfc05e8373010a 0xce401582c50586) (w 0x12c01481651132 0x97c26740bd8046 0x544106820f08fa 0xf842bc85810d02)) (q (w 0xb161c282ff06da 0xf842bb80a10715 0xb141b98085070a 0x59419c8899069e) (w 0x2f41a782c5073e 0x8c02580290672 0x9842188264817b 0x16ec22484de84cb))) (q (q (w 0x4040dc81bf11d2 0x99405d85030a12 0xce4015838b0b1a 0x98421883df1132) (w 0x41c03042c588e2 0x984162834f00c3 0x5a2083c1650672 0x41c05e4165873a)) (q (w 0x2f6011804b0052 0x1cc2083c0330305 0xcc13441698066 0x9a6019871a8307) (w 0x4a109c0330425 0xcc00c40138066 0x76019801c8033 0x1702162c0330c41))))) (q (q (q (q (w 0xcc25d42cb8066 0xf8601985c8873f 0x66a225c0331075 0xcc03d419b8066) (w 0x113601988fa80f7 0x2f2019c0331121 0x75c1144477897a 0x45c35682cc8453)) (q (w 0xb3601588990a1a 0xb74208827b00b5 0x53c1738373041e 0xe2c2ac82cd0176) (w 0xa444c804b0672 0x8c1e983d7097a 0x9ee015834d08ee 0x49c148856d0901))) (q (q (w 0x21c218837304b6 0xce413d80070172 0xf641eb84bd0052 0x49e011847707a6) (w 0x15d414282010901 0xe9a13dc7e71082 0x11dc3458339024e 0x245c13d8026824f)) (q (w 0x191c2b182e70842 0xd441a984070756 0x12c19c868b024e 0xf5c25e80291132) (w 0x11dc01183d307b2 0x104416e86e8824f 0x8ac1d78117069e 0xeac0b5427b9132)))) (q (q (q (w 0x1e3413d835106a6 0x11dc09381510ff6 0x226419c84bd0052 0x49e3f286928053) (w 0x164a0b5c2b506e5 0x13d4447427b8182 0xe2e41086108523 0x76a1d3c0130b45)) (q (w 0x1ba20edc3d307ae 0x179426382e505ce 0xeec1258683069e 0x8c19c809b0142) (w 0x1f92203c8990096 0x97c29e44218776 0x101e203877e88ef 0xb7404d82e70599))) (q (q (w 0xebc2088351069e 0x22640258339022e 0x8c1e983d70d26 0xa60148407017a) (w 0x18ca05ec8990fc5 0x69429c42918522 0x5dc281810102c6 0x28421484570406)) (q (w 0x1dfc1a784c70136 0xce41dd824b047e 0x5de21080291132 0x1c05c864502d5) (w 0x16c0d0853c82d7 0xdcc0eb820f026e 0x240c0a7820310fa 0x156c0b585030176)))))))) (q (q (q (q (q (q (q (w 0xf5c1e9854b0ac6 0x114441f864480b7 0xce420f885710fa 0x12020a7c0291132) (w 0x5cc490841f0552 0x7041668373010e 0x23ca0b5c8990ac6 0x21320b9c575046e)) (q (w 0x5cc2408537044e 0x1c1018427022e 0xa742a5856302d6 0xce41a8834f053e) (w 0x5dc01488990096 0x8c1e983d907ae 0xa7402d4007875e 0x8c19c834f053e))) (q (q (w 0x5ae00380291132 0x8c19c829f00b5 0xeac00380291132 0x1fdc3fa417382d6) (w 0x5cc1a9805b02fe 0x5ac1d585630b0e 0xce41eb83d3000e 0x5dc01488990046)) (q (w 0x5dc02587a4800f 0x5ae279889a80b7 0x77410e80c911d9 0x16720bfc63302e7) (w 0x11340e0c013003a 0x89e08e86ff10ea 0x7dc0fc812b0425 0xf2411381dd043a)))) (q (q (q (w 0x5fc279816b0782 0xf44025849b0716 0xd4404b80070046 0x12c39d805b0672) (w 0x16d20bfc00702ee 0x17cc03180e70236 0x189c0ee821d0192 0xe3420d41f78936)) (q (w 0x47403185ad0662 0xa741ef856307a2 0xe2444c83dd069e 0xce41a8809702fe) (w 0x12c0bb80070052 0x126c0fb81730046 0xd3c14e83df0ac6 0x5fc1c4889907ba))) (q (q (w 0xa419c8351012e 0x8c0258177000e 0x232c03185aa8427 0x158c10986070192) (w 0xa740bf83dd07be 0xce41a8834f012e 0xa444c804b0046 0xf4408e829082ff)) (q (w 0x1a4436282168427 0xc0c1b986bd016e 0xee43f1421785fe 0x84c10b83851132) (w 0xa419c805b0716 0x8c003817f073a 0x5dc025873b0096 0x1b435d405b800e))))) (q (q (q (q (w 0xee42b180630b7a 0x18c433e845b0192 0x5dc44c804b0c36 0xf7c0bf8385000e) (w 0x1352109c05b0046 0xe64134810708be 0x43c085826d04ce 0x16d42d0811b00e6)) (q (w 0x7dc03180a7015a 0x176406483b90ac6 0x18e24d839d0c4e 0x8740ee85f30ed5) (w 0x2264402806280e7 0xe141ce800707a2 0x16c01183df02fe 0xee40f740638426))) (q (q (w 0x84c0318611023a 0xe741c2805b07be 0xf4444c804b02fe 0x2f202dc0070046) (w 0xce41a7829d000e 0x18e01182ff0052 0x4c05ec01d0b25 0x22dc1928319089a)) (q (w 0x19f434d80630706 0x56a031c00702ee 0x2ec0848503038a 0xa7c03183730172) (w 0xce41a8834f012e 0x5dc02d80291132 0x18e003817702ca 0x1c02d814f0ced)))) (q (q (q (w 0x21f413f84188173 0x4261348677033a 0x176444c84f11052 0x424367415b8cfe) (w 0x56c1e682f109e2 0x2e416383830136 0x1764308867f0936 0xf4444c804b0696)) (q (w 0x18c02d80070046 0xce41a7829f06a2 0x642cf40b98052 0x81a084c013003a) (w 0x2e4031802307a2 0x11844ae89408173 0x19da0adc79102a2 0xe140a78007100a))) (q (q (w 0x16c03180b9073a 0x24a413240078046 0xa444c829f053a 0x10c401183df07ba) (w 0x18e02d800704c2 0x18c1a7806106a5 0xce402d800704c2 0x1a2c3c8816e800f)) (q (w 0x1114014802307a2 0x1c349804b0c2e 0x233c316402982ee 0x11241a8809700e6) (w 0x19e408e849b088a 0x16c1ce881c80b7 0xa41ec8679023a 0x5dc00386170d26)))))) (q (q (q (q (q (w 0x1e19c80230096 0xe9a011c1d11205 0x1612014c01d0032 0x1134025c013003a) (w 0x18613988a480b7 0x9cc083406384d2 0x140c05d880280e7 0x2e612f8431050a)) (q (w 0x15ba0a7c88d0a79 0x8fc0a741658386 0x180c2f780b9029f 0x152c2b184ed0056) (w 0xf5c00382dd0812 0xd3c3f686b107a6 0x115c263416f8672 0x5be0b782d482ef))) (q (q (w 0x240429384290285 0xb9423c854b03d6 0x17b412284c7098a 0x684141417f8c06) (w 0x5fa0a7c14f050e 0xd3c3f686b10056 0x5be0b780070672 0x18120bfc47903d5)) (q (w 0x17ba0b7c00702de 0x228c2fc41ef800e 0xbfc1b980b7000e 0x7de3588339012e) (w 0x84e3f1824b0bc9 0x180c2a0816f03ee 0x92c26341f7800e 0x85e19c834f05ca)))) (q (q (q (w 0x7de00381f70c06 0x53c08988cb0b51 0x21405d824b0a12 0x1c17f8373016e) (w 0xce41a7802b012e 0x1c37782130d62 0x7dc0f3854102de 0x53e0038603042e)) (q (w 0x2f600980190179 0x24040f58429072d 0x8c0e888df048a 0xce41a78351013a) (w 0x5bc00385ec82df 0x53c2a0800703de 0x5bc051861a82df 0x53e19c814f06a2))) (q (q (w 0x5be00384ed0c09 0x5fc262414f829e 0x237c122817f8852 0xd3c0a785fb0bda) (w 0x180a0a7c0070672 0x190a0a7c14f000e 0x1b9c4a18287030e 0xb34481847d03ae)) (q (w 0x17bc08b809b0172 0xf5c358802b000e 0xd3c14e854b07a6 0xd3a04dc8990672) (w 0x26c358833903b6 0x1bfc43a805a8137 0x16e1e083c9023a 0x18142fc84f302d6))))) (q (q (q (q (w 0x26c0a783d1000e 0x4bc09581f88137 0x26e0b7809a8173 0xd4400380a30bd9) (w 0x20a204dc3390136 0x26a031c4f100c6 0x18c301414f875e 0x1c1e8816f8b86)) (q (w 0x61e04d839d0776 0x26a0edc0070bf1 0x53c30841ef8776 0x7bc30d816b030e) (w 0x61c04d839d07a2 0xf4427880fa82d7 0x22ec0f7814f0cfa 0x10742f740fb82d6))) (q (q (w 0x26c1dd80070c06 0x109c0a140fb81f6 0x13ec2b585230902 0x3fc126808d0a1a) (w 0x7b41a9802d0476 0x150405183bb0dbe 0x3ec0ff802303a2 0xe14003833902d6)) (q (w 0x1c30240238136 0xdba011c023011b 0x8c157409b8f46 0xce4296835081f7) (w 0x4040cf820881ff 0x115c29c80ff04be 0x131417284790dd2 0x2841258503098e)))) (q (q (q (w 0xd441a7823f010a 0xce41b780471132 0x241a042c3bb0d3e 0x5ba07fc3fb0806) (w 0x180c27983f500b6 0x3ec042800703b6 0x16e00385ed0046 0x216120813f03d5)) (q (w 0x140207dc0a300b5 0x40602388990486 0x50e19c835306a2 0x702025c0190095) (w 0x50c1b7414f8032 0xce407d80230d3e 0x21ea011c08d00b6 0x16e08e80eb10fe))) (q (q (w 0x1c01183d90bf2 0x3ee08e80cc811b 0x16140a1c0c701dd 0x47404680a7015a) (w 0x1c01183d90bf2 0x14cc2af82b4811b 0x69c024815982b2 0xdcc256820f086a)) (q (w 0x8c13083df0672 0x2843bf4049800e 0x8c2f887810a1a 0x81c30140a1800e) (w 0xf642fc83d10142 0x12405d80070046 0x23437782610862 0x8a024c0070046))))))) (q (q (q (q (q (q (w 0x1bbc02d408d9142 0x10d40d3815880b7 0x98427187510602 0xce41b78047000e) (w 0x1612050c0230d3e 0x16c05380ad01f6 0x17e405086ef0bde 0x1260038049011a)) (q (w 0x17b202dc41f08a1 0x1bcc024c0070092 0x137c4748280811b 0x3ee3f582808143) (w 0xa8c3e889610d52 0x7c423c81d3005a 0xd3402482431172 0xb8c2a1854f0ac6))) (q (q (w 0xa2c01183dd07be 0x12419c808d0e72 0xd4c3af836e8047 0x12419c88990d3e) (w 0x4041b7402d8046 0x8c024869f0672 0x26c34f402d805a 0xb419c83510046)) (q (w 0x22ec02440238092 0x1e00385ff0046 0x13aa011c0c902d1 0x44c2da402d87f6) (w 0x23608e80f08093 0xf3204dc24902ed 0xa2080c2f1071e 0x3ea0acc3c10792)))) (q (q (q (w 0x31c13d40fb84c6 0x5be3c4829482d7 0x5de1db83a50dcd 0x1b9a0c3c4c908b1) (w 0xab448a413f827e 0x1d403f41c18562 0x76e12d847680ff 0x53a0f7c1af0435)) (q (w 0x249a0fbc3fb0806 0x4ec216420784c2 0xf040254213883e 0x7c409185a6842f) (w 0x40608086ce8247 0x13fa113c3f30611 0x9ac083423b8042 0x1b7443a81588483))) (q (q (w 0x46402f424d823a 0x21d43cb821680bf 0x1ca10bc11d0dba 0x324074407384d6) (w 0x9b606488ca84cb 0x12a07fc0ff0de1 0x158c4b0427b87f6 0xa2e1fd810884ff)) (q (w 0x20d201bc03705dd 0x13d4397429189e6 0xa3e14786ea853f 0x205a154c401073d) (w 0x128c37c42ad8316 0x3fe20e80fe8563 0x70205cc0b902d1 0x5543914169851a))))) (q (q (q (q (w 0xa3612889108383 0xf8215ac4030e29 0x177413982c784d6 0x1f6436742cd8966) (w 0xb8e1f8879885ab 0x1e42173c1171199 0x741d342ef88c2 0xb161f883e7058a)) (q (w 0x126c13487d3020d 0x48e09d812285e3 0x1f440f881410459 0xc261908414845b) (w 0xc661e183cb0095 0x1aba01cc03906bd 0xcc624c84b30c6e 0xa219cc1b91085))) (q (q (w 0xab4216438387f6 0x8dc123853c8713 0xe5e0e981ec871b 0x74409d81350009) (w 0x22a2002c1ff0a82 0xf1c36e4399812e 0xe9608e839f89ee 0x114c09d877b0399)) (q (w 0x19421d3c4cd0cea 0x126409185cf012e 0x173c09481f08773 0x14fc41e41298276) (w 0xf7612181cc879b 0x123c059814703f5 0x7541504407891a 0xd0c1ae42a183e2)))) (q (q (q (w 0x2252204c4990786 0x9c2cb442183a2 0x9ac461402788d2 0xb641a1849684d7) (w 0x11ca213c12f0262 0x64e183845f0326 0x9ce25982730335 0x12641dc8491074d)) (q (w 0xd9414d85ae860f 0x1344269849108a6 0x48c04b83070466 0x12441ae43078932) (w 0x3fe43380fe874f 0x128403d81930e29 0x107c33b419388d6 0x2c41b2829b0856))) (q (q (w 0xee635784530932 0x9a41dc848d10d1 0x6ac46143b98bb2 0x132c483831b08e6) (w 0x9a423683b90786 0xad20d5c8670bb2 0x11ac24c80b1080e 0x20a41e18907108a)) (q (w 0x6ae33a81ab10ce 0x241a15ac40300c1 0x23421dcc3c30796 0x126426883610466) (w 0xbc612a82f0880f 0x18420c4c1510311 0xad412041ab8356 0xa840e642419186)))))) (q (q (q (q (q (w 0xb9422986cf0466 0x4ec43e86a11022 0xf742fe442d800e 0x1422218c1d10d02) (w 0x75401588410406 0x173c0f8847f03a6 0x113609d87fd039a 0x11462758061058d)) (q (w 0x422145c4030515 0x1841e183e104d6 0x178430a828b00c6 0x18a135c8670966) (w 0x1cb41e1828b87f6 0xb3630982cd1186 0x12cc03d81f708a1 0x1ff40c4407b908a))) (q (q (w 0xf7430241f78276 0x113431d43dd83a2 0x114608b844d8486 0x104222bc38d122d) (w 0x6e4142445f8766 0x1b0a23bc45704be 0x21da256c7c70ac6 0x247c1b080e9068a)) (q (w 0x31c0608292895f 0x12be48f84af06be 0x12a258c91f011d 0x9cc20388c30686) (w 0x170c43384b30932 0x230c121861e880f 0x10c40fb84070632 0x9ea1eec1d107ba)))) (q (q (q (w 0x219c13886f11186 0x114213dc6050bde 0xf761ee827b117a 0x12cc46182b5058d) (w 0x12c18c828a856b 0x18142f68867056a 0x215c234428b8b86 0xb2163c58d0f22)) (q (w 0x230c3c8802908c2 0x171c43382730c2a 0x10aa016c4990c3a 0x5443c88857004e) (w 0x97c135841f10fa 0x2c425740279132 0x8cc01388ac84e7 0xb4357882908a6))) (q (q (w 0x16fc11986c0804f 0x12bc0a3811b0926 0x17ac24c80b1123e 0xb412a8027022e) (w 0x56c13540278516 0xb61ce889f07a2 0x97c18a856308ad 0xdb43d9820f0b7e)) (q (w 0x1e443d884610556 0x45c34b889902a2 0x1a441e983d105ee 0x1f1408b840d0822) (w 0xe741e183cb005a 0x1bc2013c28b004e 0x171c30381930706 0x1ec07984ea805b))))) (q (q (w 0x20440b0826f08c2 0xa1c12c88c304d6 0x8cc35784530506 0x12cc24c84d1005a) (w 0x53a016c11710ce 0x1bc42e58607056a 0xf0c08b840d07a2 0xb6433802d073a)) (q (w 0xbf417c86bd0d21 0x15bc1c686c080f7 0xb7c1d1807b0ac6 0x194c34b840f081a) (w 0x1a4203dc19d022e 0x11a414387f309c2 0x15142b1858d071a 0x3ce0ce86530d2e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(3,712789),(4,9261373532570748764310),(5,1805979735667294212),(9,119860593524869),(10,116560313360519),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(17,74357940746170613403762836),(19,5192923320574654959852068163477556),(20,981897982156111924),(22,5192928284427280030988282754400297),(25,1013429776952729733),(26,66800826099900788803485832),(27,13221855373),(28,990909029164556421),(29,7342691439533838475398),(36,123154966773793),(37,119860593524776),(38,122060220211335),(44,1108007568553951367),(45,463926292661289037),(47,9740317738225044078596),(48,140754602934447),(49,9408979010358152175778),(50,1134987379641188476),(52,959381083127947397),(56,101167217770629),(57,140200551743650),(59,56631426015279),(61,76773246473463835833122857),(63,7674777876553801015432),(66,55528894382125),(70,123707407368328),(71,117110270763140),(73,14161494171),(77,68726255484973),(80,110621398517228526578942012),(85,9002970490152766840979),(89,117112082702469),(92,74357940746170613403664532),(94,1135026966690889852),(102,101167351988359),(107,14899929223),(119,101165808402567),(121,42206538599850088333991617453718052896),(124,122060220833975),(125,69827176136751),(126,110016861721360227189096492),(127,9445881522746786504800),(128,5192928284428424283132887354212540),(130,140204712902839),(131,102266259734690),(132,119860593524838),(145,77380587498685011130130452),(146,117110337872019),(147,16912310364),(148,8117526714682196795433),(159,17614319690372888063741565640496234533),(161,12349341831),(162,10773348927599370608644),(163,11544076420),(166,2150190453584585897409895756611588),(171,463924642990972935),(172,9335065932723052249140),(174,69827377856572),(175,11678310534),(178,262470492148165809932798926893),(180,262474421489161483201370275844),(181,138548599619708),(182,4685909891720273322016),(183,609126650177158998776142250116),(184,1139531666433941652),(185,134152700993684),(187,2535563671855448907461402672087084),(188,38085074311363111413989420),(190,29139809861649),(191,37782953708079374922121269),(193,1148522920622260386),(195,32947139744644019507281964),(196,3911173669917072728105),(202,135255031472338),(203,9002839869819446468756),(205,633901773896676362166604251298),(212,9076653868809680478247),(213,77380661434347724374540340),(214,1107986125795221654),(215,113260906021007),(216,16040648871),(217,67102983767830900373586054),(221,68008718973901035385815056),(224,56628540219439),(227,14462468055461750177808),(230,454896551270432809),(237,1819512527802261548),(240,140752589668497),(247,609128766018704253260907282575),(249,846777897163456660),(250,1098981675520925859),(251,463926290647785513),(254,9076653869361651949718),(257,391858250309730311),(258,55531041890345),(259,572013781216305193),(264,855785096552431766),(265,486445391383273513),(267,140754468741160),(268,69827377741886),(273,141304223744096),(274,495452588557656105),(275,9445746389467654258838),(276,441397847418920998),(277,22542538678277),(278,262473816140686350512724017158),(279,119859586490514),(285,1769987775509184518),(287,8389361723),(288,1153061706232332450),(294,1153060607928729652),(302,262463237818372264576912883718),(306,100616052572296),(308,1139514621721690274),(310,12282134673),(311,60480052568102),(313,9003002016998419087520),(314,279256165937225769),(316,212945636320753039272520499204),(317,9445872493551459680296),(319,314468809833471633322033012780),(324,80273342496835),(326,8389304373),(327,32039670540121858879045636),(328,1148557009711014095),(329,887298196832829572),(330,896305396087570564),(331,950348591616016516),(332,42041825443638678169279933591151755396),(335,140202833797265),(336,207996898736437491427413622790),(337,1459221259950268420),(340,1148557007630278818),(342,4575283464424686755886),(343,6510329941),(344,8191322743814277611670),(345,1468220762757849094),(354,9408852910117267865652),(355,118479379365666524575940649),(356,1157564204535513140),(357,9408979010355669147810),(358,633902378470127013536960643124),(359,923326993851793540),(360,53330475032593),(361,932334193106534532),(362,77380661434362020106969276),(363,986377388634980484),(364,119860593524899),(367,53332622811168),(369,1153061707440578720),(371,69825498415159),(374,1098995421161300116),(375,1076416942568824873),(376,9445872497403442348194),(386,8302025743298712887456),(387,5192923323902669456083513682337833),(388,8302034753246746378385),(396,1139532216055480360),(408,9445881522747256512685),(412,69822142816288),(413,53332421550148),(415,14757800630218742456338),(426,123707407655060),(431,120960574849172),(435,34088551882774),(440,572010484828921878),(444,122060220711062),(447,123709488226454),(452,307039658735623721469522329636),(453,1008875592206434356),(454,222108462850094),(456,1098998719897100436),(459,32989308690452),(460,9999671349),(463,139103322153120),(466,16980386005),(467,1130537661654278340),(472,6510256181),(476,9335061429123894853728),(486,33551602663459632861003820),(490,122408425186410819356295234),(494,633901772531085810528816914485),(496,77380587633839737786450082),(497,311992929939422362203222278210),(516,139102919499972),(517,382836208453361669),(524,77380661294669605875671081),(526,140204712927415),(528,463901001746030614),(529,227),(530,37782953708079925550268453),(531,75566940622994009411387555),(534,5192928284428423738130253239197737),(536,6845554741),(543,752161617823416390),(544,9408979023552627589310),(549,8043748802220791185540),(550,3726634152344351481888),(551,9002857885867424759941),(552,3726679199886369792041),(556,1639370194458083372),(557,1135008823070654518),(559,53331683287072),(563,9445872513900546457788),(564,1648386740299874350),(568,572013783363805225),(571,1819512527265275936),(580,34088820334630),(597,9408965508355497582782),(598,2576128492271419804499695160860704),(599,9003002016997144002708),(600,120960574742709),(603,14430101639),(607,563009333827764284),(619,140202162667727),(624,4058770141607484596265),(629,1153061708313116862),(630,17114259637),(636,441403896880578610),(638,53332018872340),(642,83017289097254),(643,1751958533056086060),(647,7748447747163028619411),(649,1013406682913554568),(650,3350793),(652,3252503),(654,139104663273524),(655,3350807),(661,3350821),(666,1769972931565568044),(668,1783483730447679532),(669,141302344695848),(670,1819512527466643500),(672,1491011),(675,14794766178158820032578),(682,29140078370836),(687,3318087),(689,14942340130748496445506),(690,99515802632276),(692,120960709206197),(695,32039854998555396720312336),(696,3318097),(701,80273342496875),(702,140202833838287),(703,68726255427661),(706,80273342496808),(709,80273342496868),(711,1652857348336697348),(712,954843394345042004),(713,1134987379439861884),(716,1143994578694602878),(717,963850593599782998),(718,819735405523927094),(720,1008886589873487968),(721,810728206269186100),(722,968389380955103410),(738,9482765981703577469109),(743,454900949786730537),(744,1148541614467629239),(745,828750302433935505),(746,68726255132717),(747,2150098844208105591415721020260358),(749,55531042119757),(751,68725181653069),(756,454893802491289620),(768,3726679202636424126496),(773,887309742778802308),(780,68727664844845),(797,3557163040),(799,117107988676648),(801,2048766033420227578026672261546020),(805,824257697989820468),(806,121502545199136),(810,463901001410486308),(816,105011884302446),(848,463926291520200745),(849,69825297276990),(850,463909248217432086),(851,1153061708313116883),(853,1013432525396541492),(857,8389484597),(858,17114521810),(859,10134519894),(860,1098995421160833157),(861,123707407384712),(862,60480052568134),(863,120960574963893),(864,32988100558865),(867,6641503475754548756532),(868,117112082825397),(869,130299040931908),(870,1098999269653364941),(872,15101255815),(874,1148541614467235975),(876,3173137230899041058820),(877,120960574922900),(878,140752589652128),(880,81919253839912),(881,140202162569366),(882,1143996227424780340),(883,262470492037476332793191841836),(886,9408979023553500029150),(887,101708449873960),(888,1153061709319749815),(890,123709488152726),(891,69825498669118),(893,9335052421375286984858),(894,9445872500154973159629),(896,7932928714643804045462),(897,118209849516195),(898,32989040254996),(899,87970997764241),(900,69827377725500),(901,69822679760934),(902,68725651243059),(903,45633759518740),(904,105007051849766),(905,13540387581146570522690),(906,9445881522749001547998),(908,495452588020785190),(911,32989040255012),(912,7785354762053053759622),(914,572010484829143110),(915,53332488618001),(916,54429986775078),(917,34088551882790),(918,119860593524836),(921,454892702644117542),(923,936857587298787463),(926,3557064724),(927,135254628819094),(928,563017029335531597),(929,9002857885867559002276),(930,17614360274996717775038350706438455300),(931,105011884277870),(932,68726725247027),(933,604181237950603200797040853126),(934,563003285440069692),(935,69825297104947),(936,572008833883758630),(938,53332622876704),(939,1148555359906676919),(940,55528894308372),(941,8389607521),(942,1108007568553951415),(944,30240126844950),(945,68727664902197),(946,563000534983155732),(947,1148536116573552735),(948,1144031959606616104),(950,1108007568553975958),(951,69827377741879),(952,9445746397715198877729),(953,1013430876867526816),(954,1135007723559043196),(955,1098996520874180756),(956,69827377668156),(958,495452590436704297),(962,123708347285640),(963,1153061709118447799),(965,314470321470415540720478142508),(967,1130538760830238870),(968,495452590638030889),(969,9002839869819446362245),(970,1153045214430601376),(973,1153045214095081632),(974,101165808402565),(975,109408319979558),(976,846777897163235461),(978,1134976383651856436),(979,118211795779765),(980,1013430327111630998),(981,1148541614467629206),(982,1148541614467727510),(984,56631627399206),(986,118211594346631),(987,9002970490149545255045),(988,69827377872958),(989,138550679412790),(990,77380661402821425928437922),(991,16912269373),(992,77380661402821421431185430),(994,1144034165945630846),(995,69825498669088),(996,572010485097603104),(998,140204712845502),(999,9445881522747390746814),(1002,463924642386993193),(1003,463926291654434857),(1005,139102516822221),(1006,69822679752751),(1007,4095636594411230838790),(1008,1004420928631717972),(1010,8389484636),(1012,118211393142934),(1016,37480722203628425615786028),(1020,1148557009711120606),(1021,47832447107091),(1023,1148557008100319422),(1024,572013782222954537),(1026,16980386012),(1027,68725651152941),(1029,1824002384541089808),(1030,56631425687559),(1032,59380540940324),(1033,463924644199129120),(1034,59380540940356),(1036,8523702366),(1037,8523595835),(1039,12684083232),(1042,69827377455136),(1044,1148557007965880501),(1045,9076766462650871070886),(1046,532359556296885966373071953958),(1049,76171329655755785862004884),(1051,14315123789751604518916),(1055,454917444138770437),(1056,1819512527466668073),(1058,140204712566957),(1059,981902380337037398),(1060,68725651497020),(1061,123155436830816),(1063,2576128491365168170659189658861612),(1065,56631627382820),(1067,463926292258414633),(1068,122060219670551),(1069,8389402718),(1070,8523849825),(1071,8389115936),(1072,118211795656837),(1073,122060220588167),(1074,69827377872990),(1075,1153061709319676109),(1077,311992929939422362203423604802),(1078,4021840609817492029444),(1080,463901001544548359),(1081,56631426162767),(1083,950348591616041092),(1084,12349218951),(1086,463926292795170823),(1088,68727664771117),(1091,7859159753297432559764),(1092,1108003720128938134),(1093,9445872506202488479932),(1094,68725651120160),(1095,140752589668512),(1097,1098999269653364869),(1099,68725986992195),(1100,67),(1101,140752589668572),(1102,14832099453),(1107,3557179412),(1109,69825498636355),(1110,6510067772),(1111,17114521813),(1113,819754098966577300),(1114,1153061707440578750),(1115,17114603728),(1117,5704704053),(1119,131398552535110),(1120,1153061708313141438),(1121,140754602811582),(1122,123709958095008),(1124,17181712591),(1125,10067542161),(1126,69823015346208),(1127,69827176546359),(1130,139102651064525),(1131,87970997764231),(1132,68723168157716),(1133,4026925073),(1134,9445804952206936891567),(1135,68726725247029),(1136,81917643251765),(1137,1108007568822427798),(1138,1148518522240155798),(1139,25994340339658275512434692),(1141,959367887847833764),(1142,9002839869819446280340),(1147,981901280825409620),(1150,122060220711095),(1151,1099002018432434381),(1154,828744804741554312),(1155,1008926177124515936),(1157,1108003719927611575),(1158,121504558719036),(1159,2150158271677774314969489413120046),(1160,68725181481013),(1164,495452587550883862),(1165,122060220588179),(1166,454892702778335252),(1167,14765695109),(1171,463904850171043881),(1173,463901001410486280),(1176,6510067760),(1178,4161142801),(1182,6510051376),(1186,2150190453584401461496005454520324),(1187,8302034746646522224765),(1188,25994783133581884581265412),(1189,17613609726801645310645872814238875652),(1193,68726725238869),(1195,14899929286),(1197,7932671965476793278505),(1200,1819524075560099884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2744337,get4 s2744337 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2744337 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb84215841f0d21 0x3cc1d9841105ba 0x45c03d83d707a6 0xa1c03b838c80f7) (w 0x158c2b781c505a2 0xb8421540f3822e 0x1a4420f80f305ba 0x10441eb83d301e7)) (q (w 0x1ec178839d081a 0x194c2f5861d022e 0x9c13d802d0d2e 0x1f7a013c4bd07ba) (w 0x1c9421a81a70602 0x1a8c271874f0412 0xf641b882610176 0x2044409813e805b))) (q (q (w 0x98c15685fd083e 0x90c3e38283050e 0x206c40c88ab097a 0x114408b83d905be) (w 0xe74258407b9156 0x17bc2f68117081a 0x5b425640bb87b2 0x2064455840f05be)) (q (w 0x1ec05d83d91036 0x9e0138117005a 0xf0c2048331006d 0x230c08d872d0102) (w 0x7142db833300da 0xa0c1438259036e 0x219c01385fb0486 0x45c2ee8867059a)))) (q (q (q (w 0x7142b74037804e 0x5b412187c7050e 0x1904341840f05be 0x1ee1ec81170bf6) (w 0x184c01684b10c51 0x1a241ec864d00f6 0x9e0138117006e 0x10b421880ff0c4d)) (q (w 0x19d42fc84990356 0x11c433b4037804e 0x189c058817280f7 0x1264226861100f6) (w 0x19fc33a85f90c7a 0x184205dc027006e 0x176424c830704e6 0x1ec31340ff8222))) (q (q (w 0x1b401a80e90192 0xc6c08985b500ea 0x2ec08880ff0772 0x17e433a80370cfe) (w 0x7240834027804e 0x1ee03682c0806f 0x2ee24c83a709a1 0x246207fc1f50b8d)) (q (w 0x5b4405413f82a2 0xa0c20782df12c2 0xf6414381bf038a 0x2c410e8022829f) (w 0x9c27886048047 0x1234011415b880a 0x23c475803d06ca 0x17b437086ef03ba))))) (q (q (q (q (w 0x25820b0c5ef0b86 0x90c143828302ca 0x5b42b1802d02c2 0xf643e382df081e) (w 0x17c424c800702b6 0x1da20adc1170bfe 0x56c1ce840d09e2 0x45c202802706d2)) (q (w 0x73415085ce82b7 0x5b420741618276 0x10341d180f282cb 0x1a5c44c8117081e) (w 0xdbc19b86be82db 0x114430e816d05f2 0x10341ce840f1132 0x594256416d822e))) (q (q (w 0x45c16f88191036 0x9c278816c82e7 0x56c44c8173080a 0x5ce40c869682db) (w 0x34246874b03f1 0x8c10e81dd001e 0x158c23b8633011e 0x45c44c839d0766)) (q (w 0x3ca006c5eb0d2e 0x3420888990d2e 0x1c27886e50c3a 0xf6420280270932) (w 0x45c0b683d307ae 0x360ad889908a2 0x3e08b8243029d 0x23c10e82a70b89)))) (q (q (q (w 0x18a400786130047 0x1a24341815b005a 0x34202802709e2 0x3e1ec8164801b) (w 0xb612381bf050d 0x3ce1e983a30819 0x71a0a7c21d0171 0x56e4878535062a)) (q (w 0x1fa0b2c31508bd 0xdac21b407f863a 0x414316416d88f6 0x189c23882228327) (w 0x3433b80270bf2 0x90c0b0419d874a 0x1a8443e881105ca 0x184433a80070276))) (q (q (w 0x9c011800d0bf2 0xe940ce800d0cee 0xc6c1938012801b 0x9e13182808047) (w 0x67630282610bdd 0x185a0d5c3ed06ed 0x10040c941c78ec6 0x87430b87630d26)) (q (w 0x64e31684490886 0xde415882ab087d 0x10040688447088a 0x18b434b868b0326) (w 0x8740e341938cda 0x7f20e3c4490886 0x111435986170cc2 0x1a4c0e380d10946)))))) (q (q (q (q (q (w 0x12541e8837a838f 0x5cc06884a3042a 0x1114224874709b2 0x89c0f7810e82e7) (w 0x13dc0f0811d092a 0x78606884a3032a 0x19e208cc1190d81 0x3e432f81e10762)) (q (w 0x206426f83d104b2 0x71c0b9821d0c2e 0x5ce31684450892 0x71e22384450871) (w 0xd420f0c48706ed 0x5cc0c941ef8e1e 0x52c4a541738cda 0xfa41df84148327))) (q (q (w 0x7e61f9830883eb 0x21cc17d847b06dd 0x5560aa826e842b 0x5f2111c3c11135) (w 0x4c424b42278226 0x1c3074131825e 0x1c2c842558c1a 0xdda139c00d04d7)) (q (w 0x242a13dc3eb056e 0x1c47b428b8946 0x127c37642a1908e 0x88e1f28222855b) (w 0x6aa0f0c48303c1 0x122c3c741ab893e 0x36c06a82928563 0x127c1f6844081b7)))) (q (q (q (w 0xb3603685aa856b 0x2520dec1bd0add 0x3561a481e501aa 0x7a16ec3d10431) (w 0x45c1438707038a 0x7a17ec0cb0466 0xbf4088811b0d82 0xbf62c2859b0466)) (q (w 0xc1e31280070c45 0xc26003800d0cb1 0xc6e307800d04a9 0x1564114c2290a69) (w 0x58a18ec2b3051e 0x4de09b88110316 0x163410681d70a69 0x1c18e8469101a))) (q (q (w 0x10c0458948863b 0x1dc495820f0412 0x1c0a045c1510382 0x12640984331843a) (w 0x22bc2cc43658682 0xab61f682ac86d7 0x964130882b0b39 0x5c008812f0036)) (q (w 0xbac16c436d825a 0x484111841b082e 0x1adc371436f89e6 0x166c1b6859906e3) (w 0xdb600b801b0022 0x6c00883710b35 0xe742634371802e 0x4ec2e1438386be))))) (q (q (q (q (w 0x168c0f8858b0747 0x4400d80970162 0xe842ec43a5802e 0x10ec3fd857d02d2) (w 0x12342488151084e 0x127404786bf0b3a 0x161409e813b0b8e 0xa6c152841f085e)) (q (w 0xba41ce835f0b16 0x4400d84c3098a 0x7ea09ec5e3002e 0x4bc0bd849d04ae) (w 0x5c13981810256 0x170a0b4c0110036 0x5a42d1858b039a 0x92c1d2813d08f2))) (q (q (w 0x179c2f080070b22 0x5c008801b04e6 0x167404785c6827b 0xa6c2c284710d42) (w 0xe941ce835f0b16 0x1c2c8824b0e12 0x6c00b82730bce 0x178409e85eb0022)) (q (w 0xa6c2148382811f 0x2c0ab8546827b 0x10941c38089067e 0x2e20f85e30b9a) (w 0x1154005870906d5 0x1c7c0a0813d097e 0x166c125859103a2 0x2e00b801b0022)))) (q (q (q (w 0x1ec4015c02b1289 0xaac35081cd0baa 0x9641be85850502 0x1674251882b01a2) (w 0x1734096812f0016 0x92c2c883410bc6 0x5c00d80110b36 0x2261d181f08017)) (q (w 0x92c04480970015 0xadc35b87e88017 0x23540b883c305b2 0x4400d80170b36) (w 0x128c382859c8113 0x4f600b80110036 0x4400d82b70531 0xffc16c4141802e))) (q (q (w 0xd9425a814106ee 0x90c0448097027a 0x2c2f388d50932 0x166c2c883410bc2) (w 0x177400b801b0022 0x17641e382568017 0x12742b481fb05fa 0x164400585c70aca)) (q (w 0x604095812f02f6 0x5c008801b0b36 0x24c1b781b28017 0x166415686b50616) (w 0x4741bc82ab1002 0x16740c080cb07de 0x4400d80170bc2 0x9843e685988113))))))) (q (q (q (q (q (q (w 0x176408b828304b2 0x6040bd82570112 0x6c00b80110b3a 0x7ec2c280898466) (w 0x23c2cd812b025e 0x6c00b80110b8e 0x11d43cf83708257 0x92c38484c50b32)) (q (w 0x5c00d80110776 0x10ec12c8728827b 0xdc420082ab021a 0x5c00d80110b36) (w 0x4400d85e10b3a 0x12cc0988093002e 0x179c2cd8181093e 0x6c2f0800b027a))) (q (q (w 0x20b2049c0170022 0x1662086c15104c2 0x37c072810d0126 0x17840a8808901fe) (w 0x5c008859d0b36 0x1662044c5c30036 0xeec12587090d6a 0x224243849b0bce)) (q (w 0x442e3800b0b36 0x1412044c01b002e 0x1ec4155837d06da 0x121c2c5858502a2) (w 0x1674044812b0906 0x5c008801b0b36 0x171c19885e1011e 0x6c008808f0b36)))) (q (q (q (w 0x28c12e4089802e 0x24e2f185cd0486 0x1e2a06fc2b70fd1 0x206c27186f7010a) (w 0x17ac1f785d90e9e 0xdc41e882590b9a 0x3442f0858b06f2 0x128c097812d1056)) (q (w 0x6c00b80110b36 0x1ec40a98092810b 0x9c42f5843708ca 0x161416d80850556) (w 0x1784005858b083e 0x4bc09684a31056 0x5c00d80110b36 0x21439f82d8810b))) (q (q (w 0x166c06884a301be 0x21600b801b0022 0x74404e80a504f1 0x29617f86e68127) (w 0x2142ce88bb0015 0x4400d808f0112 0xcf41a8400b802e 0x6cc186810a8023)) (q (w 0xf143ca401786f2 0x2161df84168037 0x2261e283bf05b1 0xe02047c0cb0de9) (w 0xfac02c40df8802 0x1661f2805881cb 0x166a07fc1db0509 0x221a085c0a7015a))))) (q (q (q (q (w 0x1c340e6410d8162 0xc8419687c48257 0x4be1eb8562825b 0x2aa01cc03d0071) (w 0x62c143403d893a 0xd1401e40ab8322 0x4c62c78468807b 0x104420682fb062d)) (q (w 0x50612588da827b 0x23320abc3e511c5 0x177c20841698496 0xf5429e417b875a) (w 0xadc00941818672 0x3142d141918896 0x6441be41b3819e 0xd0446a876d07f2))) (q (q (w 0xcac014425781b2 0x128c3ae425d863e 0xccc39385aa8533 0xcbc1ce86110622) (w 0xb661e88956855b 0xa217ec80d10e1 0x232a014c3f907fe 0x1ac43b42ff8196)) (q (w 0xc4604b84fc8617 0xa41bc431781d2 0x127c3fc43318196 0x18240b283d4867f) (w 0x104a0b2c1130c2e 0x1844164832f02b2 0xa0c0b2838c82b3 0xf440ac81150c2e)))) (q (q (q (w 0x185423284db056e 0xec37d41658636 0xd0446a835d0322 0xae42e3860d0a3a) (w 0xcfc30e403b8636 0xf4418d846102ca 0x185415586130d7a 0xe7401d817082cb)) (q (w 0x4543aa840d0c1a 0xee18d82b702b2 0x184430681150ea9 0xec01483ef11aa) (w 0xee2d5831b02ca 0x64408ac0d911c5 0xc6c25185c708ba 0x99c0f1882a82cb))) (q (q (w 0x171c0e481cb020e 0x59430341078946 0xcfc30e85ed1002 0xaac30986bd08c2) (w 0x4520b2c31b0c2a 0x15ba08ac31b0946 0xe7408884110f92 0x1bc30682f50102)) (q (w 0x4540c882db11aa 0xafc15d891b0b46 0x2004303810702ca 0x171c30b86090bda) (w 0xec19980790572 0x118c20f843b0292 0x1af4230833f0c3a 0xaac30982b702b2)))))) (q (q (q (q (q (w 0x1842037c31b0c2a 0x41c303407987de 0x7240af843b02a2 0x185420f82b90556) (w 0x17b401d86130636 0xc6c014806e820f 0xa3c08d8316822b 0xb6c46a860d107e)) (q (w 0x10ec2318153022a 0x185c278861d086e 0x184c30a841f0556 0xc6c03783750076) (w 0xa208ac2bf0bda 0x1af4230847308ba 0x184c18d86150556 0x41c037803b0666))) (q (q (w 0xc6c0378079022a 0x1844164824c8053 0x2354157860c8077 0xa416c803b0636) (w 0x98440f403b8636 0xa4198831a80df 0xff419f40298076 0xab420b403b88d6)) (q (w 0x2bc3db40798836 0x4560e28140820f 0xb34014861b0bda 0xda426c86c682a7) (w 0x186a0acc0cb0696 0x181c1e880290ede 0x6ea0b2c1590c3a 0xa0c1408113036e)))) (q (q (q (w 0x15c3ad824b0c22 0xe4408e83ce80af 0x25407482ed06c2 0x25624784830152) (w 0x2542d1889d1125 0x120c25e84a700ae 0xa430d405784c2 0x1874303815300ae)) (q (w 0x5941bd837902b2 0x186a02bc0cb0682 0x56430e802910ba 0x2540ca8610812b) (w 0x15e1a080570946 0x1c5204ac4f110cd 0x12cc274819b036a 0x56613082d082a7))) (q (q (w 0x12a0b2c2f90429 0x1b9a0cac3bf078a 0x131c0cdc1a105c2 0x223411f82870506) (w 0x6d623c870a8343 0x130c05082e90e25 0x13141c284a70e12 0x1ee410c8303094e)) (q (w 0xce0ab80328143 0x924140818b0985 0x6ee1f780f88317 0x20aa02cc34700b1) (w 0x11141e641c98946 0x243c0ba81bc83c7 0x24e44c809282eb 0x24d20d0c7e50341))))) (q (q (q (q (w 0x85613081bd838a 0x60e25081830f79 0xc7c187424d87ea 0xa5c145859c84cf) (w 0x1a8433b428b852a 0xe14262428f8cea 0x1c32d42bf8952 0x222a166c6690593)) (q (w 0x62c0c942d989ee 0x7640eb84790402 0x1c006865c8327 0x82c0c9820e8403) (w 0x64e0ff854104c2 0xb86301800d0be9 0xde43ab81b111c9 0x32414c8491092a))) (q (q (w 0xfa404241b18802 0x2061798080810b 0x1a92179c0cb0ce1 0x46c07842f582a2) (w 0x1a3a187c0ad05f3 0x7140b1831782a2 0x4cc301830f0b7a 0xbe42de430f8c36)) (q (w 0xc3c0f982330232 0x7ce05681e70c06 0x1e842de82330231 0x7ce30181f300ce) (w 0xbe605680a70b25 0x13a2032c06b00c9 0x1e4a035c4b907f6 0x41e0b58107092a)))) (q (q (q (w 0x232a187c0eb01e2 0x11bc289431f8162 0x1a405e830d1192 0x5ac071891f078a) (w 0x47419a831f03ea 0x22dc10a869a80d3 0x116c03485bd065e 0xefc35f40698c06)) (q (w 0x1a433e41f58686 0x23408380ea80d3 0x19f424e80b1023a 0x2c4187406980d2) (w 0x3d4419408d893a 0x19424e83450a1e 0x1a420280b101d2 0xaac01182c081eb))) (q (q (w 0x19c419b834306e6 0x5ac06582a70166 0x23407a80b701c6 0x3b409280648047) (w 0x7cc318408d8162 0x1a4070816b0192 0xecc09740b38046 0x386208840f070a)) (q (w 0xc5418980f30dcd 0xb4423b825f01c2 0x1a4c1438247046e 0x71408880690c9e) (w 0x8c08d85bd0c06 0x8c22d808c8047 0x200430140238166 0xde431882ab0d1e)))))))) (q (q (q (q (q (q (q (w 0x20cc34d838f01f2 0x19c42b48341115e 0x127405880b30046 0x5ba011c069080a) (w 0x1a60ee80ad014e 0xbca046c4d90ee9 0x2ce0118663000e 0x1c02070c0cf01dd)) (q (w 0x38433840e383ba 0x3860118663000e 0x1d42077c8010d1d 0xde41e880f5862e) (w 0x38422d82610572 0x180c0038671019e 0x38634d80230cc6 0xf441bc82ab01dd))) (q (q (w 0x1c33880b301ea 0x98401186630c06 0x34407540ef8d36 0xbe4077863108b6) (w 0x198c003867101c2 0x23431840e18046 0xcdc3b382ae811b 0x198c00386710622)) (q (w 0x24ac34740ef8046 0x3a42de805d038a 0x23405980ef0e0e 0x23607086030cfa) (w 0x31606283490f59 0x19436a82f901d1 0x19c4070808d018a 0x2cc0118663000e)))) (q (q (q (w 0x1e943eb868e80cb 0xc541bc81810556 0x464208822107a2 0xebc0de802d0eaa) (w 0x1a4c065811b0b7a 0x44400386710c9e 0x198c032860303ce 0x19f2011c6870046)) (q (w 0x8e0328023023a 0x19601483b50c35 0x223420882fb0335 0xa1c26382bf0506) (w 0x8fc125811710b6 0xa430d86090c2e 0xcbc45b406580ca 0x1960328610811b))) (q (q (w 0x1ec430940b3811a 0x1e2062c2c10556 0x38627a801b058a 0xda077c4f51135) (w 0xfac47e40378396 0x3e60d8861c81eb 0x107c0a680870901 0x314440823f06a2)) (q (w 0xeb401086130bda 0x168c15e82bb094e 0xa4431830b0c36 0x185430486170b8e) (w 0x246c064837901f2 0xd2c12a8299066e 0x227430d40878c22 0x1e412e84f7082a))))) (q (q (q (q (w 0x3240438157023a 0xd2c12a80f90946 0xfbc157861080f3 0xd2c12a807907a2) (w 0x9bc0d4848080f3 0x183c0b68613083e 0x185426f825910ca 0x15c18d861b094e)) (q (w 0x251a043c0790c1a 0x186c10c83d1023a 0x184a062c0570636 0xea41de884f0c32) (w 0x182430b824b0e12 0x15c18d861b094e 0x118c19780c509b6 0x183430a808708ca))) (q (q (w 0xf6442d408780f2 0xc6c30d860f01f3 0x41e03c860d00ae 0xe7404384830d99) (w 0x41c308824b0e12 0x183402b831b0c36 0x1aac462408780f2 0x1c241ce811d010e)) (q (w 0x186c08386110496 0x1e430680570636 0x2cc30e40578192 0x104202bc057010f) (w 0x41e1da824b0342 0x4960cf81a30879 0x247c15382ad0581 0x48408a85aa825f)))) (q (q (q (w 0x192c2d1835711ae 0xc2c2f6812f0582 0x186c1a285c70556 0xd0c12e83410636) (w 0x4be03c860d00ae 0x96407080c50c39 0x5242d5821b0242 0x123430987b1022a)) (q (w 0x4bc1a1825d092a 0xc6c30d86150bda 0x1e430680570682 0x216c30d40e18192) (w 0x183402b83410636 0x4be070861100f2 0x183c09783d9010d 0x1e430680570682))) (q (q (w 0x141a02bc0e10c22 0x45c083407984be 0x6cc0108192810f 0x15c3038617016e) (w 0xaac40086148043 0x181c1f7802106f2 0xa430d806500ae 0x187430680070c1e)) (q (w 0x312010c5ed0166 0x181c1308065065e 0x2cc30e802100ae 0x200442c820e8043) (w 0x1ee2014c26102a2 0xabc333405784c2 0xf041e4884680cb 0xf9c1f888468167)))))) (q (q (q (q (q (w 0x5440da84de818b 0x39400c40e184c2 0x13dc37e405980b2 0x121c246814e81cb) (w 0x53600682c8825f 0x53e0ee821d11d5 0x5ae33880070cc5 0x5b621482e510d9)) (q (w 0x2c40b7c3c50db5 0x576128815c8303 0x64e33980070cc9 0x66e33580070cb9) (w 0x7c20cfc3e10041 0xbc169418f831e 0x6a6100866a8343 0x95a0d8c3090ccd))) (q (q (w 0x53433441b38946 0x6d623c8762829b 0x7b201fc03f0459 0xcc20a41b5836a) (w 0x4aa019c3ef01b2 0x41a094c129073a 0x1140494107857e 0x24e0e8820b0412)) (q (w 0x1fa20dec24504e9 0x8dc37341cb8196 0x806125860283e7 0x7b210ac3f9120d) (w 0x7440b487090206 0x96c03c41698496 0x7b6154802080f3 0x72a10dc44f0041)))) (q (q (q (w 0x34c1bc41cb856e 0xa14092838c8443 0x2312092c4db115a 0x6562fc811d032a) (w 0x25c31f803f0bf5 0x6040b782010042 0x1814025821904c6 0x6541e883f507d2)) (q (w 0xe7c30185ff0be2 0x1de201fc5f9023a 0xcac07241958402 0x3961f6803b0096) (w 0x8b623688dd09cd 0x2f2025c3ff0095 0x7f401042558496 0x2c6058802083fb))) (q (q (w 0x2d20fdc1fb0041 0x29c01040b583ce 0x2b60568020814f 0x8212bc49b0041) (w 0x874010425d893a 0x7760ee8020843b 0x820efc1df0041 0x79c10f425384a6)) (q (w 0x98e35f8020843f 0x8213ac7430041 0x13b401040b98172 0xab636480208553) (w 0x8215dc7a70041 0x9a40104197832e 0xaf6165802084d3 0x8215fc8450041))))) (q (q (q (q (w 0x1c401042c59052 0xb262b2802080e3 0x82165c8ed0041 0x79c00a42f390c2) (w 0x6b60d68020802b 0x82031c0630041 0x79c45942f185e2 0x436086802083cf)) (q (w 0x8201ec03d0041 0x38c01041f583ea 0x8e011802081c7 0x82034c0690041) (w 0x42c010414f829e 0x4be09780208217 0x223a010c1810041 0xd0426b418187da))) (q (q (w 0x7f610e81fc85f3 0x158c456802d12c1 0xb7c4274309822e 0xc46005828a861f) (w 0xc4e15c87371111 0x247c054800b0529 0x2a400582ce862b 0x23fc2418313123e)) (q (w 0x5bc19282a50682 0xdfc3d4801882df 0x3743c242b98572 0x16418a82931112) (w 0x2a448f816f0682 0x33c15c40dd8016 0x374241835d0526 0xd0448f80a90016)))) (q (q (q (w 0x2c14940cf82de 0x1641af82a701bb 0xd0406783610906 0x2441cd405982de) (w 0x16400e83e511c6 0xd84241848504f6 0x1661a0816f019e 0xefc00e80d306fd)) (q (w 0x682048c059078a 0x1361ac82c1009a 0xd0402686b905a5 0x179a026c2b703c2) (w 0x1b4402683c700ae 0x164048832f07d6 0x1b4402685cb0bd6 0xbe4197809100b2))) (q (q (w 0xd0413d84a307d6 0x14c005804c80af 0x16402b846104ce 0xfac1bf832f0122) (w 0x954262404d856e 0xa540d587c5094e 0x640448013017a 0xefc1e28091009a)) (q (w 0xd0402c839d078e 0x82423e87d4809b 0x15e429865a80a7 0x1eb415588bf0d4d) (w 0x16627a83ed0f56 0x22624f86a706f5 0x127c25c83f709c9 0xa64068812e8123))))))) (q (q (q (q (q (q (w 0x83417e86d8817b 0x1692067c47f067a 0x14a069c21d03ba 0x914094405382a2) (w 0x11c0ec80be82df 0x544029870b041e 0x98429c81e30a32 0x10341eb8106808f)) (q (w 0x41e2fb85f90402 0x180a0d0c2450369 0x17e408b85f1020e 0x41e2028603076a) (w 0x14ea0f0c00705c1 0x106c1ce82010e12 0xc8408f83f303f2 0x1342fb81e1001a))) (q (q (w 0x7e627a88b4823f 0x1c241de83a904fd 0x70c12c81f90c0a 0x80408981410506) (w 0x3417b85f10bfe 0x16a402685f703c2 0x101401f411f823e 0x34083403f823e)) (q (w 0x41e01f85f906d2 0x1812025c3f90095 0x12f41008709115e 0x17dc01f85f9076a) (w 0xbec42d403f820e 0x13142548411010e 0x180c0e58318810f 0x47e08385f7007e)))) (q (q (q (w 0x5c402580d70c7d 0xfc30187db023e 0xfe08385f70682 0x2122025c235072d) (w 0x7ba06bc6e702ee 0x65430141078146 0x5060ca8604823f 0x116395804506cd)) (q (w 0x56a0cac21d0171 0xa1412382370fba 0x17fc2f7819d05ce 0xf6c3e384d90be2) (w 0x45c01f85f50eaa 0x237c0bf874c82b7 0x17d20bfc3ad048a 0x47a0cec03f000e))) (q (q (w 0x47e01f85f5042e 0x131406887c10bdd 0x17dc24f86030402 0x3920e1c0b7033a) (w 0x107c02c81c30446 0xfb444d85fd073a 0x17dc2fd811f0c0a 0x34c0ad4059833a)) (q (w 0xcdc35a86050822 0xebc0ce85f7069e 0x34e08b803f0bea 0x22430283d50249) (w 0xaac2fe86bd08c2 0xabc1e880cb06f2 0x17dc2fd85f10bfe 0x45c01f85f5033a))))) (q (q (q (q (w 0x34c14e80590bf2 0x17e401f85f50bf6 0x1642fc83b100b2 0x180a02cc03f0bea) (w 0x17d427b84f50282 0x1c82044c059007e 0x32c14c8863043a 0xabc20883d102b6)) (q (w 0xebc0ce85f70b86 0x2242fc83b1022e 0x21aa072c03f0bea 0x131415784110952) (w 0x181427886030402 0xec4069829d01ca 0x2242fc83af022e 0x17ec2f885ff00b2))) (q (q (w 0xfe0ce803f0bea 0xe41af860b025d 0xe60a780b104c6 0x2c40ee821d0595) (w 0x16c400385b280b3 0x25406280ee8113 0x20540d440d3878e 0xb6405d84530536)) (q (w 0x19a436e811100de 0x34c33984f7078e 0x13dc464406f8c4a 0x2ec05988048177) (w 0x2ee06881ac8167 0x78a069c3ff0429 0x3be46780e58606 0x168208fc4790e9e)))) (q (q (q (w 0x4440664125822e 0x1c08540cd843a 0x2b405382c90622 0x874066835503fe) (w 0x19c08b8048819b 0x87408880ad01ce 0x174a024c0c9019a 0x32408985b5043a)) (q (w 0x492056c0cd0222 0x16d405680a710f2 0x124066821d0226 0x12cc16a4049822e) (w 0x18940068306815b 0xac41198466819b 0x114c05b871f06fa 0x4240a882130ec2))) (q (q (w 0xa54139859b0516 0xb3c16b82d3052e 0x39e01f858b0276 0x1ea085c295011d) (w 0x56418e407b8666 0x215c067808b00b6 0x4dc41f87910faa 0xaec2c8810b0b42)) (q (w 0xda4144857b01ce 0x1ec00f803f02a2 0x4242c5841f0526 0xb3c16b82d3052a) (w 0x16640ac85a080b7 0xfc02d84f109ee 0xa54149807b003e 0xa2c1cc877680b7)))))) (q (q (q (q (q (w 0x164c24c800b01ba 0x22c006859a8117 0xa5c06e82ad0b26 0x16c145408b8016) (w 0xb3c16b808b0542 0x16e2c9800b05a6 0x22e24f80cb01bd 0x34a062c3ed0189)) (q (w 0x87403440d387de 0x37e221818680d3 0x3ea073c46502a9 0x128c01940fb894e) (w 0x1609c80048067 0x11a084c8990db1 0x22c2cd404783ae 0x22e14a8297000e))) (q (q (w 0x162c156816f007d 0x16c06e808b0b22 0x4a402d408b852e 0xfc02d82450b16) (w 0x77410e810c80b7 0x2c14b8362821b 0x37402d825d0162 0x166c005810a80b7)) (q (w 0x7a085c05b04d6 0x1664188807b02b2 0x166c08585a10116 0xa5402d80dd04d6) (w 0x80a00fc03f0016 0x16e0f5816108fe 0x83c0eb81a7023d 0x98446786190416)))) (q (q (q (w 0x9740fd407b894e 0xbcc01e85a08117 0x125c1ad80d4807b 0x7940c88393072a) (w 0xdec2d088890846 0x176415382a501b6 0x3561a087b50946 0x30606380c1003d)) (q (w 0x12aa063c86302bd 0x1f54230847d0e22 0xfa06dc151044a 0xf206ec47305de) (w 0xf61a087b501aa 0x16206ac25d0329 0x32433a816f04ba 0x1c32c84710c4e))) (q (q (w 0xfc1b481b10cfa 0x98405040598cee 0x44e00386588217 0x6e401f411f821a) (w 0x97c12581258502 0x6c433e811f0c4e 0x2c4089411f86d2 0x1640ff838a8227)) (q (w 0x189c12f8124825f 0x47e08f8233025e 0xa040d287330ce9 0x47c122803f0372) (w 0x47e1b481b10cfa 0x19f2092c23d072d 0x19641b481b102de 0x4be003803f0cea))))) (q (q (q (q (w 0x4c209cc0590715 0x1e4442b87fb0456 0x18f443e813902a2 0x4bc01f811f00b2) (w 0x16d2097c6770cea 0x1222098c8cb022a 0x5060df884103b6 0x11a4425823b0b19)) (q (w 0x1e4442b87fb0262 0x18f433b887d02a2 0x19f401f811f00b2 0x4e408983690362) (w 0xba406f41138cea 0x6843b281250276 0x44c12281f10aaa 0x19f408f803f025e))) (q (q (w 0x292089c3690362 0x137c35e886500ee 0x296253841f0f16 0x133413482eb0459) (w 0x95c259845d015a 0x6c42ec81ec823f 0xac3ac412f8cfa 0x19d414781cd04de)) (q (w 0x90c33b86790c7a 0x249c3138183030a 0x1f3c23082590cee 0x6c42ec83f70122) (w 0x1cf409d86748057 0x25432c80a30123 0x6c401d802b120e 0xfc015c67d025e)))) (q (q (q (w 0x4be0a887188147 0x4c00c801d003d 0x661e483c10027 0x2f200ec1c51255) (w 0x90c08340bd80d2 0x30c05380b8820f 0x4c608986668187 0x13e2049c2590125)) (q (w 0x92c0434139870e 0x55631a8087876a 0x28e33e84f10145 0x620acc41d02d5) (w 0x18c20a9c1530522 0x4a0adc00b03da 0x1ae27a81f900d6 0x127c1f684f502a5))) (q (q (w 0x57e23084aa82a7 0x6820c1c49106ed 0xc1a092c12501be 0x5520c3c16b083a) (w 0x6563318155822e 0x17420cec1ed0045 0x2c1f6849f017a 0x3ce08b80f2817b)) (q (w 0x15c05582e50fe1 0x4a02bc6351022 0x2427440ab87ee 0x106412c80b70556) (w 0x2624f89270842 0xde424882ab01b5 0x4206dc49f06f6 0x2dc06d4011813a))))))))) (q (q (q (q (q (q (q (q (w 0x4fc12c815e8343 0x6aa09fc151041e 0xbd409f82ab0922 0xfb406d80b707da) (w 0x4fe0d0813e816f 0x106409f82ab0305 0x32c06d413f893e 0x24741d582a281b7)) (q (w 0xcf400881d506a6 0x332001c003013a 0x4600582bd0ffe 0x276121893d0145) (w 0xa1c11981010589 0x45c27882570022 0x27426c838b0046 0x276146801184b2))) (q (q (w 0x107c03b809b02f1 0xda40b9862b0c52 0x1de1d6823f09b2 0xcec4a9802502d9) (w 0x6941f1816302ce 0x5ec206817905f6 0x1dc0248411111a 0xfc26c8897047e)) (q (w 0x2741b48173075a 0xaa418340118022 0x2741c5809d0022 0x3440fe401189b2) (w 0x4242a7800280ef 0x71c0b1813500f2 0x24ac21081510082 0x1f3434740038816)))) (q (q (q (w 0x96401f80030137 0x2aa04ec3690022 0x13c43ff803b023e 0x2c04e8023093e) (w 0x1e441b403b84b2 0xeb407e874c80f3 0x4dc41f831c813b 0x1e4442b841f0f62)) (q (w 0x92c49e40ab82a2 0xb1c03c403b8076 0x1e612f825b0a6a 0xc03c818d1279) (w 0x24ac0a88163004a 0x1364003866b0cda 0xe01d8011007e 0x13bc230877d0ced))) (q (q (w 0x37a01dc4a508ea 0x1e626284c3076e 0x150406b88570ced 0x19e412f825b03fe) (w 0xc05186750afe 0x28c1258011007e 0x186433a40fd8006 0x199c24f84010076)) (q (w 0x3f4051803f000e 0xe12c80110006 0x13a431884910531 0x13d424f82b507da) (w 0x1892008c00304b2 0xc003801102b2 0xa1c3b884c48023 0x13041ce889a8147))))) (q (q (q (q (w 0x14ac2c4845901fb 0x58c0b38025028a 0x91411c8179034a 0x5cc01f84d90146) (w 0xb6c2528011000e 0x13a425c80130656 0x7e427a83ed093e 0x1efa080c00304b2)) (q (w 0x8e40bc81a504de 0x12f400381730146 0x118400981010656 0x13a427584a50972) (w 0x13d426c849f07da 0x4412c800303f2 0x129412580a28203 0xfd403587870656))) (q (q (w 0x128400184f504b2 0x1c00881010c4a 0x1ae05b868e8023 0x2de16d80df01f9) (w 0x28c05b87910f7d 0x12e4009806b0656 0x13ac2748461094a 0x13d424f82b507da)) (q (w 0x19a2051c03f03f2 0x2304230819b0f22 0x96c12f80a3016f 0x4401f84f504b2) (w 0x1ef2008c003000e 0x28e27a849f07da 0x440c284f50499 0xc1a07ec00b0006)))) (q (q (q (w 0x61405180fd016e 0xc00384f50022 0xe01f800b04b2 0x24c2008c6f10c51) (w 0x13c433e40a38006 0xa04125802b8056 0x28e051803f0006 0x13d414281110301)) (q (w 0x5aa05bc0a30006 0x1c14080b30496 0xe00180a3016e 0x28e3a4874101bd) (w 0x27413e817b0279 0x14f428385710b06 0xe2204ec3ad047e 0x173c23e81d3053a))) (q (q (w 0x67205bc13b039a 0xfc005802b0762 0x15c408b813c8057 0x27411f857f1082) (w 0x1c0b983ad01fb 0x4060df81b9038a 0x4ec095834d03e1 0x42633a8245051e)) (q (w 0x424138849f00ed 0xfc01581010c4e 0xf4415e402b8006 0x5ac00583b1055e) (w 0x2740bf82a88203 0x7140dc81bf0202 0x5cc01583070cce 0xae001803f000e)))))) (q (q (q (q (q (w 0x17a2004c4010011 0x24340809b0126 0x1a2a004c03f000e 0x110c222868309c2) (w 0x1a3c0c486868127 0xc049800909e2 0x2c0ce8009807e 0x163406782288127)) (q (w 0x1e4420f8469107e 0x19b40a8866910ae 0x6e40df80930cd6 0x7fc2a0800309b2) (w 0x24e003803f0056 0x49c0e281b901f9 0xc1d68807097a 0x75c051409b807e))) (q (q (w 0xea04ec47908fe 0x96c13b80790802 0xee0df849f04b2 0xc040eb81770139) (w 0xec09780530412 0x54433c81ff0a82 0x2aa01dc1bf0382 0x199c0e0803b0afe)) (q (w 0x24c04d86790cee 0xac00184d9000e 0x44343402b807e 0x19a401583ed09ea) (w 0x8140ad4011800e 0x6e412180b68077 0x14c15e802280a7 0xc01f800b0076)))) (q (q (q (w 0x61c01583ed0022 0x2412b40118056 0x44015800b02a6 0xfc015801100d6) (w 0x37414e86ca8013 0xb3419a819b0156 0x6e4004866d0112 0xc0db84d9038a)) (q (w 0xfc01584f5000e 0x16b2004c28d0022 0x71400480bd053e 0x26015803f0006) (w 0x13d414f813f0b71 0xc0e283ed007e 0x2601f802b0012 0x223c03680810189))) (q (q (w 0x1c0db81210dba 0x714044833509ea 0xac0048003007e 0xc32c81950007) (w 0x4608c85b08013 0xc31181050011 0xc26c87e10013 0x1f8406d803e8057)) (q (w 0x1974015800309b2 0x7a409c402b8006 0x4ec091816100ae 0x59432d887d083e) (w 0x103420782df073a 0xc33184f1007e 0x197415483d1022e 0x188c00481550006))))) (q (q (q (q (w 0xac00186590cae 0xfc0c4865a8013 0x4a015c0030cbe 0x77c11880ad01ee) (w 0x67c13480730482 0x18401582bf04ae 0x197400584b309e2 0x3fa01dc0030012)) (q (w 0xec0ca40538282 0x4201dc0030cb2 0x3741198253006e 0xac12b865b015a) (w 0xfc00584f108ba 0x65419380030cb2 0xec1fd84030026 0xc32c865d0012))) (q (q (w 0x2609d805a8007 0x4a001c08d0005 0x45c04340118786 0xde45780028057) (w 0xbb201dc0af003d 0x15e12e83410162 0x112422288cf02e5 0x186191801280b7)) (q (w 0x4a035c1a303c5 0x642039c321065a 0x2c03140798016 0x20600584ae80c7) (w 0xc2a043c00b05e1 0x2c03440938016 0x26e00581b280d3 0xe204ec00b0481)))) (q (q (q (w 0x27c13c400b8016 0x233201cc1d10132 0xea04fc1170486 0x6a4347403b8152) (w 0x64c006869a8147 0xdc33540a986d2 0xdc31940ab8d22 0xdc33840ad8c4a)) (q (w 0xdc33f40af8d36 0xdc34b40b78cce 0x33431840bd8cda 0x93c0c781b4818b) (w 0x461e58010819b 0x33e34480370cd1 0x1992030c32900c1 0x33409240db8006))) (q (q (w 0x12dc110801e819b 0x44153807907fe 0xd040b883630786 0x19c203cc8d50932) (w 0x229a059c1310166 0x1140e888990072 0xb8c009403984c2 0x13d408e80850036)) (q (w 0x11644c802a8037 0x188a042c169060d 0x4ec31440dd851a 0xfc121870503e2) (w 0x32c10f80ed012e 0x90c08c85ac81db 0x3b4036803f013e 0x2b400e85be813f))))))) (q (q (q (q (q (q (w 0x174036809f0d22 0xfc01b836901da 0x2dc1038676803b 0xfc1b4801d0c4e) (w 0x16dc0b785bc803b 0x26c17f82430232 0xd0401f87b50076 0x5f42d8405d803a)) (q (w 0x232c08b83b1007e 0x1d6432d409b81a2 0x26c04b83b1007e 0x16d202ec05d003a) (w 0x34401f88cb044e 0x26c04b80908137 0x7602e803f003a 0x175c01f81b9004d))) (q (q (w 0x9e01f85551132 0xc1420a832b0025 0xfa02ec3ef011e 0x3743184091844e) (w 0x3ac02880390076 0x23c1b4821f0d76 0x26e00e811d0196 0xe7438481070cc5)) (q (w 0x128c0dd815700ba 0x47406582430136 0x11f43a2405d803a 0x229c31580830002) (w 0x7c013804b0aaa 0x14404b82430072 0x87c35d80eb0f3a 0xaac08e80cb1132)))) (q (q (q (w 0xfc02d801d011e 0x24c074400186d2 0xa64065891b023a 0xc340d7402787de) (w 0x5c117810f0392 0x1d400c40179236 0x5c0198073006a 0x9c00a80b5005e)) (q (w 0x246c14c8157092a 0x17400084a30376 0xfbc08e80cb011e 0x23840754001803a) (w 0x2ba01cc21f015a 0xd403a8019051a 0x5c0178033025a 0x199424a8015016a))) (q (q (w 0x246c14c802702ae 0x90c01c84a30376 0x32c08e83ef0002 0x7401b8369011e) (w 0x1a3c0fb86868003 0x7dc0a64015807e 0x401f80150146 0x11400ac001018a)) (q (w 0x760b78668802f 0x12013c03f0002 0x97c12d871f0132 0xfc0de824511b2) (w 0x1600a86b3004e 0x79c07880670181 0x16b409088790076 0x5c09880050122))))) (q (q (q (q (w 0x64a002c001043e 0x40028003010a 0x9b42d94005802a 0x143ac8091012e) (w 0x19c40a6803f0002 0x7401f40158002 0x195a00bc001002a 0x5412880171222)) (q (w 0x74c32140158002 0x240e682c308fa 0x18ec34381b90276 0x3cc12181170056) (w 0x3401f80071132 0x260008131002a 0x25c090806d04c9 0x1a1c04887590b7a))) (q (q (w 0x1400a800d007e 0x209406f40178012 0xef40668103005a 0xfc0ae870901f6) (w 0x6c344401d84a2 0x9440048129003a 0x9b2004c03f002e 0x2443ac8089012e)) (q (w 0x2401f80050002 0x5400380090cb6 0x161e880288003 0x352004c38d0611) (w 0x4cc045401581a2 0x52c3858163039e 0x8cc11c806b03c6 0x111423880a10316)))) (q (q (q (w 0x129c0ff85410f72 0x1dba00bc00104c2 0x129c19c882501de 0x763dd890c8037) (w 0x425e80ad04c6 0x128c0588014804f 0x13401e40158002 0x1410c40298002)) (q (w 0x9844ad400584c2 0x2fc28f8560805f 0x10cc0ec880d0566 0x2004385820f08c6) (w 0xce130815101c2 0xae000802b0045 0x95a01ac001014d 0x412e40378002))) (q (q (w 0xee00081dc8073 0x2e201ec00104e9 0x40cb404b8002 0x17600082be80a3) (w 0x86a033c00100e1 0x4031406b8002 0x1c6000808680c7 0x1a2039c00101c5)) (q (w 0x40a740698002 0x8e000802280eb 0x7d2010c0010041 0x410e40838002) (w 0x21e00080b0810b 0x2a024c0010091 0x405d400b8002 0x22e000810c8113)))))) (q (q (q (q (q (w 0x15a048c0010185 0x403b40578002 0x1c2c0c580468003 0x984070846508c6) (w 0x71c0038193094e 0x3aa03bc1510006 0x19c060801f006a 0x19e08e80358286)) (q (w 0x1ee411c824901c9 0x19ca049c0a10432 0x44c05b40978006 0x186030807c8133) (w 0xf6400780f3061d 0x1f642e8022801f 0x1f403cc08700f1 0x188c019865c80fb))) (q (q (w 0x19aa03ec07d007e 0x1f431285f70066 0xaac400867680fb 0x32c0698379007e) (w 0x189c32c866700ae 0x46c01a405780fa 0x96401f82d10b62 0x5425180850002)) (q (w 0x24142d9401580ae 0xa1c01881c50192 0x144119803f028e 0x21c03a808b010a) (w 0x195c01c80490076 0x199a00ac057002a 0x15c00a86590052 0xf6c2ed8174802b)))) (q (q (q (w 0x8dc1578411050a 0x1bdc1d7811705ce 0x1504340802984c2 0xfc00a805b0066) (w 0x176c0f983088063 0xabc19c841107b6 0xebc08b87c7005a 0x150401f80310c52)) (q (w 0x19da018c01500b6 0xc4313803f005e 0xce1d586008063 0x21404480c700e5) (w 0xabc1e880358946 0x1a41bc405181b2 0xdc25180850096 0xc4028801480af))) (q (q (w 0x6641fc806080eb 0x7c0a3804f00aa 0x15c048806b007a 0x16d442f8023006e) (w 0xa0c0db81c50466 0x1cc12c803f050a 0xec04280d10002 0xc403a80490946)) (q (w 0x19a431c8028803f 0x7c33380150cda 0xf6c1ea80088053 0xfc19c803300ca) (w 0x1f2433686690c72 0xa431286670092 0x12a004c015003e 0x3e4004401581a2))))) (q (q (q (q (w 0x8c0068008803f 0xb419c800e8053 0x1c32f8635022e 0x7c0048029007e) (w 0x7e0a68686801f 0x2600780590011 0x1a04334802f007d 0x1a407a8018801f)) (q (w 0x214044801500e2 0x128c00484f7006e 0x1a1c334800f0c52 0x541b4801e802b) (w 0x34416e8034802b 0x6251800104b2 0x19a40078629002a 0xfc2388680801f))) (q (q (w 0x2141aa4015801e 0x196c04380150c52 0x3e0078009000e 0x1c2a00ac04d00dd) (w 0x11140a880e7008e 0x98410c87b90606 0x6600784a70c32 0x111400c824b0141)) (q (w 0x54011803f0f72 0x226400481ff04c2 0x101402680b2802b 0x18941a080268033) (w 0x7c44e800a803f 0x2e00480150032 0x13dc197811d0f35 0x101405980230012)))) (q (q (q (w 0x10447340158012 0x59c0b1870b004a 0x1ec0dc80198296 0x226413080050126) (w 0x16007805b002a 0x12f4197801d0ee5 0x140008009023a 0x62000c03f002a)) (q (w 0x24c00d807b04fa 0x226413080770216 0x16c00a84a70c32 0x432b800f007e) (w 0x92c06b40058016 0x19ac0a4826f08c6 0x15fc42f82590422 0x21419c88250192))) (q (q (w 0x195c00283070092 0xfc30c805b0002 0x129c005800f1132 0x2940cd4001802a) (w 0x1638483bd0752 0x2e1b484710145 0x2c062808500cd 0x2e000800906d2)) (q (w 0x43b783df002d 0x12f400e8080802b 0x2408e80870072 0x2c0428087002a) (w 0x260048067007e 0x4238824b0215 0x20941258004802b 0x197c00a83070092)))))))) (q (q (q (q (w 0x1c1b488990012 0xfc00584a70c32 0x18a000c001001e 0x274008801307f6) (w 0x1604a84f100ba 0x400680790ce5 0x226433f86650056 0x1401140098002)) (q (w 0x406d40058012 0x402280988013 0x1fa002c009000a 0x16fc464806d08de) (w 0x19cc0548115023a 0x84041804d0026 0x2e01f8001000a 0x24005808d0009))) (q (q (w 0x145402f8052800b 0x10c15985610abe 0x24ac3eb8857004a 0x2f40a88655026e) (w 0x26000803f019e 0x2aa005c34b0009 0x15c409e81c50012 0xebc08b84770066)) (q (w 0xfc0028001000e 0x1a2400380ad0d2e 0x1402880050002 0x140038097016e) (w 0x1a42004c0010016 0x1a2404782ab0fae 0x2b404b8001007e 0x2c0028001000e)))) (w 0x3441f78034801b 0x240038097001a 0xc002800b0002 0x16))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H4 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  intro h14 h28 h32 h44 h58 h59 h64 h76 h79 h100 h108 h116 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u100 Z2679 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2685 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2690 100) 116) 120)
  have u84 := (R u120 (R u116 (R u100 Z2692 100) 116) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2744337 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1352,(R u79 Z2427 79),(R Z4029 u84 84)⟩,⟨Z405,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z4141 u114 114) u115 115)⟩,⟨(R u14 Z683 14),(R u37 Z1970 37),Z3320,(R u14 Z683 14)⟩,⟨(R u85 Z1069 85),Z2222,Z3774,(R u85 Z1069 85)⟩⟩,⟨⟨Z35,(R u21 Z1449 21),Z2511,Z4052⟩,⟨(R u14 Z477 14),(R Z1734 u36 36),(R u121 Z3038 121),(R u14 Z477 14)⟩,⟨(R u76 Z821 76),Z2046,Z3445,(R u76 Z821 76)⟩,⟨(R u21 Z1131 21),Z2332,Z3868,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1511 32),Z2700,(R Z4087 u114 114)⟩,⟨(R u79 (R u76 Z539 76) 79),(R (R u100 Z1866 100) u108 108),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u79 (R u76 Z539 76) 79)⟩,⟨Z903,(R u121 Z2093 121),Z3546,Z903⟩,⟨Z1194,Z2358,(R Z3981 u84 84),Z1194⟩⟩,⟨⟨(R u76 Z172 76),(R u32 Z1560 32),Z2806,Z4119⟩,⟨(R u76 Z597 76),(R u37 Z1908 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u76 Z597 76)⟩,⟨Z990,(R Z2166 u108 108),Z3651,Z990⟩,⟨(R u121 Z1271 121),(R Z2406 u15 15),(R Z4004 u115 115),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2444,Z4036⟩,⟨(R u1 Z415 1),Z1659,(R u121 Z2934 121),(R Z4147 u114 114)⟩,⟨(R (R u14 Z695 14) u142 142),(R u101 Z1988 101),Z3325,(R (R u14 Z695 14) u142 142)⟩,⟨(R u21 Z1078 21),(R u37 Z2284 37),Z3817,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1462 21),Z2560,(R Z4057 u114 114)⟩,⟨(R u76 Z489 76),(R Z1763 u114 114),(R u57 Z3111 57),(R u76 Z489 76)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z2050 100),Z3495,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1144 21),(R u14 Z2339 14),(R Z3900 u84 84),(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1515 32),(R u37 (R u21 Z2720 21) 37),Z4092⟩,⟨(R u79 (R u76 Z544 76) 79),(R u37 Z1880 37),Z3200,(R u79 (R u76 Z544 76) 79)⟩,⟨Z936,(R u121 Z2106 121),Z3606,Z936⟩,⟨(R u120 Z1218 120),Z2369,Z3985,(R u120 Z1218 120)⟩⟩,⟨⟨(R u100 Z180 100),Z1592,(R Z2830 u56 56),(R Z4125 u114 114)⟩,⟨(R (R u76 Z613 76) u108 108),(R u37 Z1913 37),Z3260,(R (R u76 Z613 76) u108 108)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2170,Z3666,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1294,(R u79 Z2412 79),Z4015,Z1294⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1388,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4041⟩,⟨(R u65 Z443 65),(R u37 (R u1 Z1678 1) 37),(R u121 Z2940 121),(R Z4153 u115 115)⟩,⟨Z777,Z2011,Z3351,Z777⟩,⟨(R u21 Z1085 21),(R u101 Z2311 101),Z3822,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z64 65),Z1496,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4063⟩,⟨(R u76 Z501 76),Z1785,Z3129,(R u76 Z501 76)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z2055 100),Z3503,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1168 85),Z2343,Z3907,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u14 Z1519 14),(R u101 (R u85 Z2746 85) 101),Z4100⟩,⟨(R u76 Z548 76),(R u101 Z1892 101),Z3207,(R u76 Z548 76)⟩,⟨Z945,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3635,Z945⟩,⟨(R u57 Z1239 57),Z2382,Z3995,(R u57 Z1239 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u79 Z1598 79),(R u120 (R u116 Z2904 116) 120),Z4131⟩,⟨(R (R u76 Z617 76) u108 108),(R u101 Z1939 101),(R u120 Z3292 120),(R (R u76 Z617 76) u108 108)⟩,⟨(R u21 Z1049 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3694,(R u21 Z1049 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2416,(R Z4020 u84 84),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1392,Z2485,Z4045⟩,⟨(R u14 Z465 14),(R u101 (R u65 Z1704 65) 101),(R u121 Z2978 121),Z4161⟩,⟨(R u32 Z797 32),(R u100 Z2042 100),Z3425,(R u32 Z797 32)⟩,⟨(R u85 Z1108 85),(R u101 Z2322 101),Z3854,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1504 32),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4083⟩,⟨Z528,(R u100 Z1800 100),(R u121 Z3143 121),Z528⟩,⟨Z897,(R u57 Z2067 57),Z3521,Z897⟩,⟨(R u32 Z1187 32),(R u14 Z2347 14),(R Z3911 u115 115),(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z129 65),Z1553,(R Z2776 u56 56),Z4115⟩,⟨(R u79 Z557 79),(R u101 (R Z1904 u69 69) 101),Z3211,(R u79 Z557 79)⟩,⟨Z959,Z2161,Z3644,Z959⟩,⟨(R u57 Z1251 57),Z2388,Z4000,(R u57 Z1251 57)⟩⟩,⟨⟨Z353,(R u32 Z1609 32),(R u57 Z2925 57),Z4135⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 Z1959 37),(R (R Z3313 u96 96) u124 124),(R (R Z669 u69 69) u78 78)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2218 u108 108),Z3754,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1338,(R u79 Z2421 79),(R Z4025 u84 84),Z1338⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1353,(R u79 Z2428 79),(R Z4032 u84 84)⟩,⟨Z406,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u121 Z2930 121),(R Z4142 u114 114)⟩,⟨(R u14 Z684 14),(R u37 Z1972 37),Z3321,(R u14 Z684 14)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2276,Z3810,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1452 21),(R (R Z2537 u114 114) u115 115),Z4054⟩,⟨(R u14 Z478 14),(R Z1735 u36 36),(R u121 Z3041 121),(R u14 Z478 14)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u120 Z2047 120),Z3488,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1133 21),(R u14 Z2333 14),Z3871,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u32 (R u14 Z1512 14) 32),(R u37 (R u21 Z2710 21) 37),(R Z4088 u114 114)⟩,⟨(R u76 Z541 76),(R u37 Z1873 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u76 Z541 76)⟩,⟨Z906,(R u121 Z2096 121),Z3557,Z906⟩,⟨(R u32 Z1196 32),Z2361,(R Z3982 u84 84),(R u32 Z1196 32)⟩⟩,⟨⟨(R u100 Z174 100),(R u32 Z1562 32),Z2823,Z4122⟩,⟨(R u76 Z599 76),(R u37 Z1910 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u76 Z599 76)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z2167 u108 108),Z3661,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1274 121),(R Z2408 u15 15),Z4007,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4037⟩,⟨(R u1 Z420 1),(R u37 (R u1 Z1666 1) 37),(R u121 Z2935 121),(R Z4148 u115 115)⟩,⟨(R u79 Z772 79),(R u101 Z1996 101),Z3326,(R u79 Z772 79)⟩,⟨(R u21 Z1080 21),(R u37 Z2287 37),Z3818,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z44 1),(R Z1470 u157 157),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z4058 u115 115)⟩,⟨Z495,Z1765,(R u57 Z3112 57),Z495⟩,⟨(R u85 (R u65 Z862 65) 85),(R u120 Z2051 120),Z3496,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1157 85),Z2340,Z3901,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z115 65),(R u32 (R u14 Z1516 14) 32),(R u101 (R u85 Z2736 85) 101),Z4093⟩,⟨(R u79 (R u76 Z545 76) 79),(R u37 Z1885 37),Z3204,(R u79 (R u76 Z545 76) 79)⟩,⟨Z941,Z2117,Z3610,Z941⟩,⟨(R u120 Z1224 120),Z2372,Z3986,(R u120 Z1224 120)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u79 Z1595 79),(R u120 Z2840 120),(R Z4126 u115 115)⟩,⟨(R (R u76 Z614 76) u108 108),(R u101 Z1933 101),Z3261,(R (R u76 Z614 76) u108 108)⟩,⟨(R u21 Z1044 21),Z2181,Z3668,(R u21 Z1044 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2413,Z4016,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1389,(R Z2482 u108 108),(R Z4042 u114 114)⟩,⟨(R u65 Z450 65),(R u101 (R u65 Z1692 65) 101),(R u121 Z2941 121),Z4158⟩,⟨(R u32 (R u14 Z791 14) 32),Z2020,Z3352,(R u32 (R u14 Z791 14) 32)⟩,⟨(R u85 Z1104 85),(R u101 Z2316 101),Z3823,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z65 65),Z1500,Z2606,Z4064⟩,⟨Z505,(R Z1787 u36 36),(R u121 Z3132 121),Z505⟩,⟨Z883,(R u120 (R u100 Z2056 100) 120),Z3505,Z883⟩,⟨(R u85 Z1169 85),(R u14 Z2344 14),Z3908,(R u85 Z1169 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1533,Z2753,Z4101⟩,⟨(R u79 Z551 79),(R u101 Z1894 101),Z3208,(R u79 Z551 79)⟩,⟨Z946,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3639,Z946⟩,⟨(R u57 Z1242 57),Z2383,Z3996,(R u57 Z1242 57)⟩⟩,⟨⟨(R u79 Z331 79),(R u79 Z1599 79),(R u120 Z2909 120),Z4132⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 Z1940 101),Z3293,(R (R Z644 u5 5) u15 15)⟩,⟨(R u21 Z1050 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3696,(R u21 Z1050 21)⟩,⟨Z1335,(R u79 Z2417 79),(R Z4021 u84 84),Z1335⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1393,(R Z2486 u108 108),Z4048⟩,⟨(R u14 Z466 14),Z1712,(R u121 Z2979 121),Z4167⟩,⟨(R u79 (R u76 Z808 76) 79),(R u120 (R u100 Z2043 100) 120),Z3427,(R u79 (R u76 Z808 76) 79)⟩,⟨(R u85 Z1111 85),Z2325,Z3865,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u14 Z1506 14),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4084⟩,⟨Z532,(R u116 (R u100 Z1847 100) 116),(R u121 Z3144 121),Z532⟩,⟨Z898,(R u57 Z2070 57),Z3522,Z898⟩,⟨Z1188,(R u14 Z2348 14),Z3913,Z1188⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1554 32),(R Z2777 u56 56),(R Z4116 u114 114)⟩,⟨Z558,Z1905,Z3231,Z558⟩,⟨Z962,Z2163,Z3645,Z962⟩,⟨Z1256,Z2390,(R Z4001 u114 114),Z1256⟩⟩,⟨⟨Z401,(R u32 Z1614 32),(R u57 Z2926 57),Z4136⟩,⟨(R u14 Z672 14),(R u37 Z1960 37),Z3317,(R u14 Z672 14)⟩,⟨(R u85 Z1061 85),(R Z2219 u108 108),Z3756,(R u85 Z1061 85)⟩,⟨Z1339,(R u79 Z2424 79),(R (R Z4026 u84 84) u114 114),Z1339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1355,Z2435,(R Z4033 u84 84)⟩,⟨(R u1 Z408 1),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u121 Z2931 121),(R Z4143 u114 114)⟩,⟨(R u14 Z687 14),(R u101 Z1985 101),Z3322,(R u14 Z687 14)⟩,⟨Z1076,(R u37 Z2278 37),Z3811,Z1076⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1456 21),Z2548,Z4055⟩,⟨Z479,(R u100 Z1749 100),Z3105,Z479⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z2048 100),Z3489,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1140 21),Z2335,Z3872,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1513 32),(R u37 (R u21 Z2716 21) 37),(R Z4089 u115 115)⟩,⟨(R u76 Z542 76),(R u37 Z1875 37),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u76 Z542 76)⟩,⟨Z908,(R u121 Z2100 121),Z3559,Z908⟩,⟨(R u32 Z1199 32),Z2366,Z3983,(R u32 Z1199 32)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R Z1579 u15 15),Z2824,Z4123⟩,⟨(R u76 Z603 76),(R u37 Z1911 37),Z3258,(R u76 Z603 76)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2168,Z3663,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1277 121),Z2409,Z4008,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4039⟩,⟨(R Z429 u137 137),(R u37 (R u1 Z1672 1) 37),(R u121 Z2937 121),(R Z4149 u115 115)⟩,⟨(R u79 Z773 79),(R u101 Z1997 101),Z3327,(R u79 Z773 79)⟩,⟨(R u21 Z1081 21),(R Z2299 u173 173),Z3820,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1475 85),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4059⟩,⟨(R u76 Z499 76),Z1782,(R u57 Z3117 57),(R u76 Z499 76)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2052,Z3498,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1166 85),Z2341,Z3902,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u14 Z1517 14),(R u101 (R u85 Z2742 85) 101),Z4094⟩,⟨(R u76 Z546 76),(R u37 (R Z1888 u5 5) 37),Z3205,(R u76 Z546 76)⟩,⟨Z943,Z2135,Z3613,Z943⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z2377 u78 78),Z3991,(R (R Z1229 u84 84) u96 96)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u79 Z1596 79),(R u120 Z2841 120),Z4127⟩,⟨(R (R u76 Z615 76) u108 108),(R u101 Z1936 101),Z3262,(R (R u76 Z615 76) u108 108)⟩,⟨(R u21 Z1045 21),Z2188,Z3670,(R u21 Z1045 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2414,(R Z4017 u84 84),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1390,(R Z2483 u108 108),(R Z4043 u115 115)⟩,⟨Z455,(R u101 (R u65 Z1698 65) 101),(R u121 Z2944 121),Z4159⟩,⟨(R u14 Z792 14),Z2026,Z3359,(R u14 Z792 14)⟩,⟨(R u85 Z1105 85),(R u101 Z2317 101),Z3824,(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z66 65),(R u32 Z1501 32),Z2613,Z4081⟩,⟨(R Z510 u78 78),(R Z1788 u36 36),(R u121 Z3137 121),(R Z510 u78 78)⟩,⟨Z894,(R u120 Z2057 120),Z3517,Z894⟩,⟨(R u85 Z1170 85),(R u14 Z2345 14),Z3909,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1544,Z2770,Z4102⟩,⟨Z554,(R u101 Z1896 101),Z3209,Z554⟩,⟨Z954,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3641,Z954⟩,⟨(R u57 Z1245 57),Z2385,Z3997,(R u57 Z1245 57)⟩⟩,⟨⟨(R u79 Z335 79),(R Z1601 u96 96),(R u57 Z2923 57),(R Z4133 u114 114)⟩,⟨(R u79 Z657 79),Z1957,(R u120 Z3298 120),(R u79 Z657 79)⟩,⟨(R u21 Z1052 21),Z2214,Z3703,(R u21 Z1052 21)⟩,⟨Z1336,(R u79 Z2418 79),(R Z4023 u84 84),Z1336⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u76 Z1423 76),(R Z2487 u108 108),Z4049⟩,⟨Z469,Z1729,(R u121 Z2982 121),Z469⟩,⟨(R u79 (R u76 Z810 76) 79),(R u100 Z2044 100),Z3428,(R u79 (R u76 Z810 76) 79)⟩,⟨Z1129,Z2329,Z3866,Z1129⟩⟩,⟨⟨(R u65 Z71 65),Z1507,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4085⟩,⟨(R (R Z533 u12 12) u15 15),(R u116 (R u100 Z1850 100) 116),Z3158,(R (R Z533 u12 12) u15 15)⟩,⟨Z899,(R u57 Z2074 57),Z3524,Z899⟩,⟨(R u32 Z1190 32),(R u14 Z2349 14),Z3916,(R u32 Z1190 32)⟩⟩,⟨⟨Z141,(R u32 Z1557 32),(R u120 Z2793 120),(R Z4117 u115 115)⟩,⟨(R u76 Z593 76),(R u37 Z1906 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u76 Z593 76)⟩,⟨(R (R Z984 u84 84) u115 115),(R Z2164 u108 108),Z3647,(R (R Z984 u84 84) u115 115)⟩,⟨(R u121 Z1265 121),Z2394,(R Z4002 u114 114),(R u121 Z1265 121)⟩⟩,⟨⟨Z402,(R u32 Z1620 32),(R u57 Z2927 57),Z4139⟩,⟨(R u14 Z677 14),(R u37 Z1961 37),Z3318,(R u14 Z677 14)⟩,⟨(R u85 Z1064 85),(R Z2220 u108 108),Z3767,(R u85 Z1064 85)⟩,⟨Z1340,Z2425,(R (R Z4027 u84 84) u115 115),Z1340⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1358,Z2439,Z4034⟩,⟨(R u1 Z414 1),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u121 Z2933 121),(R Z4146 u114 114)⟩,⟨(R u14 Z690 14),(R u101 Z1986 101),Z3323,(R u14 Z690 14)⟩,⟨(R u21 Z1077 21),(R u37 Z2281 37),Z3816,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1458 21),Z2551,Z4056⟩,⟨(R u76 Z488 76),(R u100 Z1753 100),(R u57 Z3106 57),(R u76 Z488 76)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u120 (R u100 Z2049 100) 120),Z3491,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1142 21),(R u14 Z2336 14),Z3899,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u32 (R u14 Z1514 14) 32),(R u37 (R u21 Z2719 21) 37),(R Z4090 u115 115)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u37 Z1879 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z932 u84 84) u114 114),(R u121 Z2102 121),Z3560,(R (R Z932 u84 84) u114 114)⟩,⟨(R Z1205 u56 56),Z2367,Z3984,(R Z1205 u56 56)⟩⟩,⟨⟨(R u76 Z178 76),(R u79 Z1591 79),(R Z2829 u56 56),Z4124⟩,⟨(R u76 Z612 76),(R u37 Z1912 37),Z3259,(R u76 Z612 76)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z2169 u108 108),Z3665,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1288,Z2411,Z4014,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4040⟩,⟨(R u65 Z437 65),(R u37 (R u1 Z1677 1) 37),(R u121 Z2938 121),(R Z4152 u115 115)⟩,⟨(R u79 Z775 79),Z2009,Z3328,(R u79 Z775 79)⟩,⟨(R u21 Z1083 21),(R u101 Z2304 101),Z3821,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1487 85),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4060⟩,⟨(R u76 Z500 76),Z1784,(R u57 Z3118 57),(R u76 Z500 76)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u120 (R u100 Z2054 100) 120),Z3500,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1167 85),(R u14 Z2342 14),Z3905,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1518,(R u101 (R u85 Z2745 85) 101),Z4099⟩,⟨(R u76 Z547 76),(R u101 Z1890 101),Z3206,(R u76 Z547 76)⟩,⟨Z944,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3632,Z944⟩,⟨Z1235,(R Z2379 u78 78),Z3992,Z1235⟩⟩,⟨⟨Z286,Z1597,(R u120 (R u116 Z2903 116) 120),Z4128⟩,⟨(R (R u76 Z616 76) u108 108),(R u101 Z1938 101),Z3263,(R (R u76 Z616 76) u108 108)⟩,⟨(R u21 Z1046 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3689,(R u21 Z1046 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2415 79),(R Z4018 u84 84),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1391,(R Z2484 u108 108),Z4044⟩,⟨Z459,(R u101 (R u65 Z1703 65) 101),(R u121 Z2945 121),Z4160⟩,⟨(R u32 (R u14 Z793 14) 32),(R (R Z2034 u36 36) u56 56),Z3424,(R u32 (R u14 Z793 14) 32)⟩,⟨(R u85 Z1107 85),(R u101 Z2320 101),Z3825,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u32 (R u14 Z1503 14) 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4082⟩,⟨Z512,(R u100 Z1796 100),(R u121 Z3138 121),Z512⟩,⟨Z896,Z2064,Z3519,Z896⟩,⟨Z1182,Z2346,(R Z3910 u114 114),Z1182⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1550 u78 78) u96 96),Z2771,Z4114⟩,⟨(R u79 Z556 79),(R u101 Z1898 101),Z3210,(R u79 Z556 79)⟩,⟨Z956,Z2152,Z3642,Z956⟩,⟨(R u57 Z1248 57),Z2387,Z3998,(R u57 Z1248 57)⟩⟩,⟨⟨(R Z349 u69 69),(R u32 Z1608 32),(R u57 Z2924 57),(R Z4134 u115 115)⟩,⟨(R u79 Z660 79),Z1958,(R u120 Z3304 120),(R u79 Z660 79)⟩,⟨(R u21 Z1057 21),(R Z2217 u108 108),Z3752,(R u21 Z1057 21)⟩,⟨Z1337,Z2420,(R Z4024 u84 84),Z1337⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z1442 u84 84) u96 96) u124 124),(R u57 Z2490 57),Z4051⟩,⟨(R u14 Z476 14),Z1732,(R u121 Z3037 121),(R u14 Z476 14)⟩,⟨(R u79 Z812 79),(R u120 Z2045 120),Z3430,(R u79 Z812 79)⟩,⟨(R u21 Z1130 21),Z2330,Z3867,(R u21 Z1130 21)⟩⟩,⟨⟨Z88,(R u14 Z1510 14),(R (R Z2620 u59 59) u179 179),Z4086⟩,⟨(R (R Z534 u12 12) u15 15),(R u116 (R u100 Z1854 100) 116),Z3166,(R (R Z534 u12 12) u15 15)⟩,⟨Z901,Z2086,Z3525,Z901⟩,⟨(R u32 Z1193 32),Z2356,Z3917,(R u32 Z1193 32)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u32 Z1558 32),(R u120 Z2794 120),Z4118⟩,⟨(R u76 Z594 76),(R u37 Z1907 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u76 Z594 76)⟩,⟨(R (R Z985 u84 84) u115 115),(R Z2165 u108 108),Z3649,(R (R Z985 u84 84) u115 115)⟩,⟨(R u121 Z1268 121),Z2399,(R Z4003 u115 115),(R u121 Z1268 121)⟩⟩,⟨⟨Z404,(R (R u32 (R Z1627 u28 28) 32) u160 160),(R u57 Z2928 57),Z4140⟩,⟨(R u14 Z681 14),(R u37 Z1969 37),Z3319,(R u14 Z681 14)⟩,⟨(R u85 Z1068 85),(R Z2221 u108 108),Z3773,(R u85 Z1068 85)⟩,⟨Z1341,(R u79 Z2426 79),(R Z4028 u84 84),Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
