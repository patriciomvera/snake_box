import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2743073 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 97318524493969) (lf 123710025162959) (lf 131951059927056)) (node (lf 113811198828687) (lf 69823350956087) (lf 136905372803241) (lf 131953475846196)) (node (lf 120407194837147) (lf 118210990497927) (lf 17114816731) (lf 136354877866086)) (node (lf 99517413499013) (lf 132506252353741) (lf 3408193) (lf 99517413499013))) (node (node (lf 13221568645) (lf 12550824083) (lf 1843297) (lf 100066027552796)) (node (lf 12013723795) (lf 105015911309471) (lf 1957999) (lf 123158187999296)) (node (lf 1302559) (lf 12175328519692063703106) (lf 1148555359906676926) (lf 17046683772)) (node (lf 8486285992611741450374) (lf 1802436) (lf 3473751) (lf 8486285992611741450374))) (node (node (lf 22541666164743) (lf 104465887019158) (lf 1153045214564843680) (lf 117658348077086)) (node (lf 87421443301523) (lf 175926223011888) (lf 1974385) (lf 1015875)) (node (lf 8191210140077751713934) (lf 14027432077) (lf 3260675) (lf 8191210140077751713934)) (node (lf 1532079) (lf 16846151899) (lf 3285391) (lf 1532079))) (node (node (lf 92919001391241) (lf 68723839311917) (lf 57731273498697) (lf 15436374118)) (node (lf 6715326495144419672198) (lf 1859779) (lf 1859763) (lf 14362312790)) (node (lf 123705863905425) (lf 62128917192783) (lf 3522841) (lf 123705863905425)) (node (lf 11745419407) (lf 1826911) (lf 3441023) (lf 11745419407)))) (node (node (node (lf 1597573) (lf 97318390276241) (lf 123710025097375) (lf 86871619387416)) (node (lf 10035389090457605750792) (lf 69823216705591) (lf 893035) (lf 117659958689846)) (node (lf 981886983952621714) (lf 8486430125394151096454) (lf 2089087) (lf 16108052592)) (node (lf 56628003282983) (lf 8855446076609906966728) (lf 3522881) (lf 56628003282983))) (node (node (lf 1006706695) (lf 12148162724) (lf 193520556818524) (lf 123155772080156)) (node (lf 29139004497941) (lf 140200551833775) (lf 69826438291535) (lf 131954281152576)) (node (lf 122606352326807) (lf 1925325) (lf 141304358904033) (lf 122606352326807)) (node (lf 10920940892388331929636) (lf 188022327394326) (lf 3375457) (lf 10920940892388331929636))) (node (node (lf 40133852274697) (lf 12819341499) (lf 61029808136231) (lf 131951999451166)) (node (lf 100615985504407) (lf 106115557105825) (lf 13577312605488242360368) (lf 126457259802696)) (node (lf 123705863954589) (lf 7449747535) (lf 3449251) (lf 123705863954589)) (node (lf 12685025453) (lf 68725987057755) (lf 3457393) (lf 12685025453))) (node (node (lf 86321394720901) (lf 103916399665309) (lf 57731273269289) (lf 1015843)) (node (lf 1253401) (lf 13490495621) (lf 991333) (lf 131956428636256)) (node (lf 319523) (lf 62128917192781) (lf 3375401) (lf 319523)) (node (lf 1450033) (lf 53332690001999) (lf 85771570872336) (lf 1450033)))) (node (node (node (lf 1335443) (lf 106114751733905) (lf 140202699612319) (lf 10201366552)) (node (lf 6493974569610265067656) (lf 106115691405471) (lf 2056427) (lf 12214689846)) (node (lf 121506572230797) (lf 12101532526851584983048) (lf 1720444884026638398) (lf 1925244)) (node (lf 100617059377319) (lf 1728659) (lf 3424585) (lf 100617059377319))) (node (node (lf 11208302727) (lf 34638307581975) (lf 141302345490653) (lf 15771861020)) (node (lf 47830433718291) (lf 9371810785588751548590) (lf 110621361574202983892762670) (lf 13422362691)) (node (lf 105014031999119) (lf 1794243) (lf 141303956250817) (lf 105014031999119)) (node (lf 97318121808009) (lf 122060220809366) (lf 3514795) (lf 97318121808009))) (node (node (lf 92918464454791) (lf 12819325083) (lf 13208364209916567142438) (lf 11275624488)) (node (lf 118209782161559) (lf 1153027620231151776) (lf 9445818464107210014928) (lf 136352864600136)) (node (lf 106113677910161) (lf 14027448463) (lf 3383707) (lf 106113677910161)) (node (lf 15906218149) (lf 68725987057693) (lf 3375481) (lf 15906218149))) (node (node (lf 9961593105863934074886) (lf 103915996946589) (lf 57731139051561) (lf 109962437656616)) (node (lf 88520954929289) (lf 47834058006599) (lf 827445) (lf 15435874404)) (node (lf 1859747) (lf 62127843385361) (lf 3522857) (lf 1859747)) (node (lf 35737416605737) (lf 53332689936415) (lf 105562780467216) (lf 35737416605737)))) (node (node (node (lf 2483200005) (lf 12550840499) (lf 140202699514015) (lf 10201563160)) (node (lf 7674638256168252850312) (lf 140200686117047) (lf 68727060930605) (lf 139650191573046)) (node (lf 846764701413228684) (lf 128106595131529) (lf 1153061709118554334) (lf 16107143280)) (node (lf 127005875364007) (lf 14765670596) (lf 3293515) (lf 127005875364007))) (node (node (lf 13355901063) (lf 170427993604118) (lf 141302345474209) (lf 92369580261406)) (node (lf 47830433718279) (lf 1441187619047702576) (lf 140203773452495) (lf 15436636262)) (node (lf 8191075032088930599054) (lf 6241755205) (lf 1157564758318907584) (lf 8191075032088930599054)) (node (lf 10994736881380318609442) (lf 14967087323) (lf 3457383) (lf 10994736881380318609442))) (node (node (lf 84122371432581) (lf 35738222026781) (lf 1071984270166999206) (lf 13422362659)) (node (lf 100615985488007) (lf 581699) (lf 2056419) (lf 14362116182)) (node (lf 106113677893785) (lf 16040845519) (lf 3375385) (lf 106113677893785)) (node (lf 12819243183) (lf 15101304989) (lf 3391869) (lf 12819243183))) (node (node (lf 96217938927759) (lf 35738356244511) (lf 136905372803303) (lf 131952670539816)) (node (lf 87971199107208) (lf 56630687883271) (lf 17181909224) (lf 1015908)) (node (lf 55528894308389) (lf 132506252353743) (lf 3424567) (lf 55528894308389)) (node (lf 62126769446953) (lf 69825364418591) (lf 117657408552976) (lf 62126769446953))))) (node (node (node (node (lf 1106053) (lf 106114751783057) (lf 140202833862871) (lf 136349106503696)) (node (lf 927837190414786694) (lf 35738356146207) (lf 136904835670185) (lf 12080611380)) (node (lf 102815008776339) (lf 127008023109831) (lf 17114816699) (lf 15436054630)) (node (lf 774711505958748292) (lf 123709085556881) (lf 3440961) (lf 774711505958748292))) (node (node (lf 11074117765) (lf 1482805) (lf 53332690051153) (lf 13087506460)) (node (lf 945853788618670227) (lf 140200551866551) (lf 69826572574823) (lf 12885721152)) (node (lf 10551960982613777399830) (lf 1695949) (lf 141304358969585) (lf 10551960982613777399830)) (node (lf 8486322021408760414342) (lf 1761367) (lf 3490135) (lf 8486322021408760414342))) (node (node (lf 22541666164741) (lf 100617260679318) (lf 1153045214430625952) (lf 123155906297886)) (node (lf 100615582834835) (lf 106115691421873) (lf 13577312605488510992464) (lf 1597564)) (node (lf 88521357631641) (lf 14832738501) (lf 3293443) (lf 88521357631641)) (node (lf 1532067) (lf 14967070875) (lf 3342703) (lf 1532067))) (node (node (lf 110511187435657) (lf 68723839311901) (lf 57731273498665) (lf 1925283)) (node (lf 7895918115861830975622) (lf 1613893) (lf 1728691) (lf 139652339056726)) (node (lf 123708011454617) (lf 53331750412305) (lf 3359007) (lf 123708011454617)) (node (lf 16040452263) (lf 53332690034775) (lf 3473791) (lf 16040452263)))) (node (node (node (lf 1204359) (lf 106114751766673) (lf 140202833862815) (lf 100065759117336)) (node (lf 97316510998665) (lf 69823216672815) (lf 909419) (lf 123157516910646)) (node (lf 1286173) (lf 8486466157489704943750) (lf 210015244632158) (lf 16643981419)) (node (lf 30239321546759) (lf 8855446076609906966672) (lf 3547567) (lf 30239321546759))) (node (node (lf 2617319431) (lf 103366241173668) (lf 1585320401457348688) (lf 10469802012)) (node (lf 10182836931262867980292) (lf 140200551833759) (lf 69826438291503) (lf 136352327729216)) (node (lf 122606352326799) (lf 1695939) (lf 141304358904001) (lf 122606352326799)) (node (lf 10920940892388331929608) (lf 1540282755446259734) (lf 3440993) (lf 10920940892388331929608))) (node (node (lf 40134926016521) (lf 12685107379) (lf 1612349146718330950) (lf 136350046027806)) (node (lf 118208171548823) (lf 141300197728417) (lf 13577312604388730732592) (lf 13422649416)) (node (lf 88521357598865) (lf 14027448519) (lf 3482023) (lf 88521357598865)) (node (lf 15906250925) (lf 53332555816989) (lf 3482023) (lf 15906250925))) (node (node (lf 95118293082253) (lf 106115557138605) (lf 62129454227529) (lf 1335420)) (node (lf 153933305790484) (lf 13758931077) (lf 991285) (lf 136354475212896)) (node (lf 1351843) (lf 53331750395921) (lf 3424553) (lf 1351843)) (node (lf 35737416622121) (lf 69825498701911) (lf 86871082516496) (lf 35737416622121)))) (node (node (node (lf 1597587) (lf 132504104607889) (lf 140202699579599) (lf 126454038577176)) (node (lf 7674566190327676371080) (lf 140200686117051) (lf 68727060930661) (lf 131953610063926)) (node (lf 121508719730843) (lf 12101532530700077023240) (lf 1720444884026638398) (lf 17046683755)) (node (lf 96218610196615) (lf 14698602707) (lf 3457353) (lf 96218610196615))) (node (node (lf 13355786375) (lf 1396149973036613654) (lf 123710025212065) (lf 131951865233436)) (node (lf 30238650343447) (lf 9371810785588751483038) (lf 140203907735783) (lf 13423370312)) (node (lf 122606218043535) (lf 1925339) (lf 141303956119745) (lf 122606218043535)) (node (lf 128104447385737) (lf 118211594469526) (lf 3539297) (lf 128104447385737))) (node (node (lf 110510650499207) (lf 16845889723) (lf 128108608643271) (lf 12080930868)) (node (lf 100615985488019) (lf 9445602264933595480224) (lf 9445818464107210014896) (lf 13422788680)) (node (lf 123705863954577) (lf 14966972615) (lf 3293455) (lf 123705863954577)) (node (lf 15906349229) (lf 15101305051) (lf 3424633) (lf 15906349229))) (node (node (lf 9961593105864873598982) (lf 864795044787617948) (lf 66528037642281) (lf 117659019165736)) (node (lf 87971199107208) (lf 56630687899719) (lf 2039929) (lf 1925220)) (node (lf 1351717) (lf 62128917192721) (lf 3309867) (lf 1351717)) (node (lf 35737416605713) (lf 69825498701855) (lf 9664225296) (lf 35737416605713)))) (node (node (node (lf 4630683653) (lf 12148170899) (lf 9371954918371161194702) (lf 139648178307096)) (node (lf 7674638256168252833928) (lf 106115691307167) (lf 68726792429613) (lf 13087801408)) (node (lf 990879889489084556) (lf 936859236700815496) (lf 1153061709118554302) (lf 139654083887216)) (node (lf 127005338427527) (lf 1802450) (lf 3342667) (lf 127005338427527))) (node (node (lf 13356032135) (lf 1396149973036613654) (lf 1153045214564942032) (lf 100066161770526)) (node (lf 47832447000599) (lf 175926223028284) (lf 131407143362735) (lf 16107724912)) (node (lf 8191210140627843104918) (lf 14027432133) (lf 1157561459784024256) (lf 8191210140627843104918)) (node (lf 1433773) (lf 14832853203) (lf 3506535) (lf 1433773))) (node (node (lf 110510650499205) (lf 68723839311931) (lf 1071983720075411622) (lf 13423108168)) (node (lf 118208171532423) (lf 1614019) (lf 2056403) (lf 126458199326806)) (node (lf 123705863938201) (lf 8781650092566125265038) (lf 3424537) (lf 123705863938201)) (node (lf 11879702671) (lf 123709890863261) (lf 3416479) (lf 11879702671))) (node (node (lf 113810124972175) (lf 69823350956091) (lf 136904835915977) (lf 11275305000)) (node (lf 10738671752) (lf 98531217821735768159698950) (lf 2097401) (lf 17046683748)) (node (lf 55528088969221) (lf 123709085573265) (lf 3506487) (lf 55528088969221)) (node (lf 62125695639569) (lf 123710025195735) (lf 9664495632) (lf 62125695639569))))) (node (node (node (node (lf 1204357) (lf 132504104607919) (lf 123710025162911) (lf 9664692240)) (node (lf 927837191354310790) (lf 69823350956079) (lf 1080992019110232232) (lf 105565330604086)) (node (lf 981886983952629915) (lf 118211393151111) (lf 1144052309766652090) (lf 139653412798566)) (node (lf 1368103) (lf 132506252353737) (lf 3473729) (lf 1368103))) (node (node (lf 13221601413) (lf 103366241173668) (lf 1585320401457348688) (lf 109961632350236)) (node (lf 15944596496403) (lf 140200551866527) (lf 62129856897103) (lf 126456722931776)) (node (lf 10551960982613777367054) (lf 1679555) (lf 141304358969569) (lf 10551960982613777367054)) (node (lf 1384489) (lf 188022797295686) (lf 3539287) (lf 1384489))) (node (node (lf 40133852209157) (lf 104465886920854) (lf 1053968771877191842) (lf 10604019742)) (node (lf 118207768879251) (lf 141300197744829) (lf 13577312605488510992432) (lf 123158724870216)) (node (lf 88521357631633) (lf 15906480325) (lf 3326211) (lf 88521357631633)) (node (lf 1053944579064430754) (lf 9224371956933029675162) (lf 3375473) (lf 1053944579064430754))) (node (node (lf 110512261243017) (lf 106115557187765) (lf 62129454243913) (lf 16107462768)) (node (lf 7896026202252887867526) (lf 55530236715013) (lf 137454121795762) (lf 15033204832)) (node (lf 7084274890716363292816) (lf 53331750395977) (lf 3490079) (lf 7084274890716363292816)) (node (lf 16040583343) (lf 69825498701915) (lf 3539327) (lf 16040583343)))) (node (node (node (lf 1335431) (lf 132504104607917) (lf 140202699612375) (lf 105563317338136)) (node (lf 114908697043081) (lf 69823216672799) (lf 1958123) (lf 12214632502)) (node (lf 51131384569877) (lf 1646665) (lf 210015244632126) (lf 16644923512)) (node (lf 56628540153895) (lf 1761491) (lf 3227975) (lf 56628540153895))) (node (node (lf 9597689991) (lf 12617949348) (lf 193520556818512) (lf 126454307012636)) (node (lf 1237015) (lf 140200551768223) (lf 110620845065368920025317422) (lf 12885917760)) (node (lf 105014032031895) (lf 1794255) (lf 141304358772929) (lf 105014032031895)) (node (lf 10920940892388331913224) (lf 1540282755446259734) (lf 3473761) (lf 10920940892388331913224))) (node (node (lf 40134926082057) (lf 12685107355) (lf 1612349146718330918) (lf 10604216350)) (node (lf 100615582834823) (lf 869299194305052832) (lf 132507192074449) (lf 15772221512)) (node (lf 106113677910169) (lf 14966989007) (lf 3514795) (lf 106113677910169)) (node (lf 12684992677) (lf 68725987057741) (lf 3539313) (lf 12684992677))) (node (node (lf 112710479126669) (lf 106115557138589) (lf 62129454227497) (lf 105564391079976)) (node (lf 153933305790472) (lf 918844288368394372) (lf 1024101) (lf 15033401440)) (node (lf 1368227) (lf 62128917192777) (lf 3457321) (lf 1368227)) (node (lf 35737416622097) (lf 53332690001951) (lf 10939924496) (lf 35737416622097)))) (node (node (node (lf 873787397950718084) (lf 8855301943827497320616) (lf 122609976598687) (lf 131951596797976)) (node (lf 7674638247921714299016) (lf 106115691372719) (lf 62129722662989) (lf 136351656640566)) (node (lf 121508719763613) (lf 12101532530700077006856) (lf 141304358985951) (lf 17047576702)) (node (lf 127005338443943) (lf 14430134419) (lf 3490121) (lf 127005338443943))) (node (node (lf 11208351879) (lf 170428463505446) (lf 141302345474257) (lf 136349911810076)) (node (lf 47830836387863) (lf 1581121) (lf 140203907735759) (lf 819267)) (node (lf 122608365592727) (lf 1053962173398220994) (lf 141303419248833) (lf 122608365592727)) (node (lf 792726454291169416) (lf 122060220711062) (lf 3359079) (lf 792726454291169416))) (node (node (lf 92919001325703) (lf 9224227824150620029082) (lf 128108608413863) (lf 12886237248)) (node (lf 118208171532435) (lf 1153027620231053472) (lf 9445818464107209818288) (lf 139651399532616)) (node (lf 123708011454623) (lf 16040714439) (lf 3522833) (lf 123708011454623)) (node (lf 4228243471) (lf 14832853149) (lf 3449251) (lf 4228243471))) (node (node (lf 87420906365063) (lf 1564735) (lf 62129453998121) (lf 123156577386536)) (node (lf 10738671766) (lf 47833655336967) (lf 25233924200) (lf 16107044964)) (node (lf 24741763391493) (lf 123709085573321) (lf 3326251) (lf 24741763391493)) (node (lf 62126769446957) (lf 69825364451415) (lf 13087408144) (lf 62126769446957)))) (node (node (node (lf 9463472261) (lf 12550856883) (lf 8265145767599913156766) (lf 86871887822876)) (node (lf 1543675923) (lf 140200686117039) (lf 132507057627309) (lf 109964048269376)) (node (lf 990895282853224602) (lf 1044945627757707400) (lf 1153061709118423230) (lf 16644014200)) (node (lf 127005875298439) (lf 1720516) (lf 3359063) (lf 127005875298439))) (node (node (lf 7305658333200028598407) (lf 105015642742935) (lf 1153045214564941984) (lf 105563719991326)) (node (lf 47832446984211) (lf 1441187619047702576) (lf 140203773255855) (lf 16643981379)) (node (lf 8191210140627843104910) (lf 14832771277) (lf 3227907) (lf 8191210140627843104910)) (node (lf 1532077) (lf 16846135515) (lf 3539303) (lf 1532077))) (node (node (lf 92919001325701) (lf 35738221977629) (lf 1908841) (lf 819235)) (node (lf 118209782210711) (lf 1630403) (lf 2056371) (lf 131955757547606)) (node (lf 123705863938193) (lf 1712209) (lf 3473689) (lf 123705863938193)) (node (lf 16040468655) (lf 14832738461) (lf 3359103) (lf 16040468655))) (node (node (lf 113811198713999) (lf 35738356211759) (lf 136904835915945) (lf 13087703092)) (node (lf 87421711769747) (lf 118211393167559) (lf 2040040) (lf 15435915366)) (node (lf 99517413531813) (lf 123709085556937) (lf 3522871) (lf 99517413531813)) (node (lf 62126769446929) (lf 140202833862875) (lf 126453501706256) (lf 62126769446929))))) (node (node (node (node (lf 1335429) (lf 106114751766697) (lf 140202833862863) (lf 85772107743256)) (node (lf 1187857) (lf 69823350956063) (lf 1117020816129196200) (lf 109963377180726)) (node (lf 981886983818403986) (lf 127007486173319) (lf 1711436585126035516) (lf 16107044971)) (node (lf 30239724216359) (lf 132506252353681) (lf 3506497) (lf 30239724216359))) (node (node (lf 13221798021) (lf 12617949362) (lf 1585320401457348688) (lf 117658213859356)) (node (lf 15944596496389) (lf 105015642808479) (lf 62129856897071) (lf 15772155968)) (node (lf 105014166282391) (lf 1794253) (lf 141304358969537) (lf 105014166282391)) (node (lf 57727649128487) (lf 188022797295638) (lf 3318163) (lf 57727649128487))) (node (node (lf 22541666230281) (lf 855784546461073558) (lf 59930162274341) (lf 126454441230366)) (node (lf 87421443301511) (lf 141300197744801) (lf 111225344864161882050265136) (lf 13422592072)) (node (lf 106113677910173) (lf 1695823) (lf 3350935) (lf 106113677910173)) (node (lf 11879686309) (lf 1810525) (lf 3441009) (lf 11879686309))) (node (node (lf 7379454313395251101828) (lf 106115557187741) (lf 62129454243881) (lf 16644333688)) (node (lf 7896026205551422750854) (lf 13758963909) (lf 1024121) (lf 126458870415456)) (node (lf 8265006124671624773776) (lf 62127843418185) (lf 3522847) (lf 8265006124671624773776)) (node (lf 8781505959783715618958) (lf 53332690034719) (lf 83572547584016) (lf 8781505959783715618958)))) (node (node (node (lf 1597575) (lf 132503030833297) (lf 122610245099679) (lf 109961363914776)) (node (lf 114910844559501) (lf 106115691405495) (lf 1925347) (lf 126456051843126)) (node (lf 103914386186381) (lf 12101532530700077023300) (lf 210015244501054) (lf 1015915)) (node (lf 56628540137479) (lf 1794259) (lf 3375433) (lf 56628540137479))) (node (node (lf 10134560903) (lf 1499191) (lf 193520556802128) (lf 10469859356)) (node (lf 30238247673875) (lf 7084410014100092207262) (lf 110621361578709332567638062) (lf 139650862661696)) (node (lf 122606218076311) (lf 1925327) (lf 141303956250849) (lf 122606218076311)) (node (lf 92919941079177) (lf 122060220809414) (lf 3490145) (lf 92919941079177))) (node (node (lf 84122371432583) (lf 16845873339) (lf 1612345848116068390) (lf 139648580960286)) (node (lf 118207768879239) (lf 1153027620231151792) (lf 132507192074417) (lf 131954818023496)) (node (lf 123705863954585) (lf 16040730831) (lf 3547567) (lf 123705863954585)) (node (lf 11611185293) (lf 53332555702301) (lf 3252619) (lf 11611185293))) (node (node (lf 1171471) (lf 106115557073053) (lf 66527500738601) (lf 13087604776)) (node (lf 153933305774088) (lf 1630279) (lf 1024053) (lf 139653010145376)) (node (lf 1466531) (lf 53331750363153) (lf 3506473) (lf 1466531)) (node (lf 62126769446959) (lf 69825498701903) (lf 100065222246416) (lf 62126769446959)))) (node (node (node (lf 1409359877) (lf 12282405043) (lf 140202699579551) (lf 136349643374616)) (node (lf 7674638256168252850316) (lf 106115691372703) (lf 68727060930637) (lf 12214829110)) (node (lf 121508719730829) (lf 128106595147973) (lf 141304358756543) (lf 136355548954736)) (node (lf 100616656707719) (lf 14832787653) (lf 3244363) (lf 100616656707719))) (node (node (lf 11208417415) (lf 170428463505430) (lf 123709890896033) (lf 10469998620)) (node (lf 30238247673863) (lf 1441187619047702576) (lf 140203907735727) (lf 1597540)) (node (lf 7010483411371519295630) (lf 6241787981) (lf 1157564758855909600) (lf 7010483411371519295630)) (node (lf 1044931881915957384) (lf 999917328870719638) (lf 3424615) (lf 1044931881915957384))) (node (node (lf 110511187370119) (lf 1548349) (lf 1071984270166999238) (lf 1597603)) (node (lf 118209782145171) (lf 1153027620096835744) (lf 9445818464106941382832) (lf 123159664394326)) (node (lf 88521223381137) (lf 13893165199) (lf 3277077) (lf 88521223381137)) (node (lf 11879702695) (lf 15101305037) (lf 3506553) (lf 11879702695))) (node (node (lf 113809185431687) (lf 35738356244535) (lf 66527500509225) (lf 11275108392)) (node (lf 10268885128) (lf 56630687948871) (lf 17181909224) (lf 16643981412)) (node (lf 55528357437477) (lf 114912858284177) (lf 3359031) (lf 55528357437477)) (node (lf 35737416572945) (lf 69825364418639) (lf 109960827043856) (lf 35737416572945)))) (node (node (node (lf 11074084997) (lf 12282388627) (lf 9371954918371161129118) (lf 10940022812)) (node (lf 1812111379) (lf 140200686117023) (lf 130307833036972) (lf 117660629778496)) (node (lf 990895282853224588) (lf 1044949476249747592) (lf 1153061708313116862) (lf 139654620758136)) (node (lf 6715398561535624495238) (lf 14765670596) (lf 3424599) (lf 6715398561535624495238))) (node (node (lf 1122313) (lf 104465887019174) (lf 9445746397716005126304) (lf 109961766567966)) (node (lf 47832447049751) (lf 175926223028272) (lf 8855513644349823500462) (lf 16644595832)) (node (lf 8191210140627843072142) (lf 15906513101) (lf 3252619) (lf 8191210140627843072142)) (node (lf 1433763) (lf 14832853147) (lf 3244399) (lf 1433763))) (node (node (lf 110511187370117) (lf 35738221912093) (lf 62129454243941) (lf 1335396)) (node (lf 118209782145159) (lf 1728707) (lf 1859795) (lf 136353804124246)) (node (lf 106113677861009) (lf 53331750412361) (lf 3490073) (lf 106113677861009)) (node (lf 12819226791) (lf 1008927827197264028) (lf 3383707) (lf 12819226791))) (node (node (lf 113810124955783) (lf 35738356211743) (lf 136905372803273) (lf 12080414772)) (node (lf 102815008792731) (lf 113812943986823) (lf 17181909224) (lf 131956831289446)) (node (lf 99517145063557) (lf 114912724066449) (lf 3375425) (lf 99517145063557)) (node (lf 106114751783081) (lf 123710025195679) (lf 9664552976) (lf 106114751783081))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe92391c27f0575 0x17542d5472585e6 0x9c411647278ab6 0x85c12041818302) (w 0x1cae0bf822c8e53 0x712396c28d0a1d 0xd6a149c293053a 0x424204813f0072)) (q (w 0x1cbe0e081d903ba 0x15642a8859d0755 0x1cce1f6873181da 0xeba39ac26d044d) (w 0x177c2ce47378826 0xc441d5858f0e73 0x113a39dc2f308d2 0x152e2d0854b0b72))) (q (q (w 0x156439ec5df0aed 0x1cb23a0c2370e7f 0x176c2ec474387e6 0x1d1e251850c8e8b) (w 0x15623a4c4db0a31 0x1d2e07683a70e72 0x1784287474d8092 0x8da2a4c59f0a92)) (q (w 0x32c1d8474f817e 0x1d4e2ef85dc8ea3 0x136c3aac2e90739 0x1bb429986ac8eaf) (w 0xa4414d81c48eb3 0xa6e2ed85808523 0x176e39085270d59 0x17743adc5df0b51)))) (q (q (q (w 0x13f23afc42d0ebb 0x1a74355876188f6 0x176c38e47638d4a 0x16e42e585a08ecb) (w 0x1d9e15582408b43 0xe943adc75b0b39 0x16be2d885ae8ed3 0x10141d8476b8b0e)) (q (w 0x1dbe140850e8edb 0x15fa3b8c5df0afd 0x50c09b47738e7a 0x1dde23f84fe8eeb) (w 0x1712103c2070389 0x120c27e47798bbe 0x15cc2d385988ef7 0x7123bec1b90642))) (q (q (w 0x89a3bfc48d096e 0xc0400a47818436 0x6e42a385748f07 0x1e161c6839a8aeb) (w 0xc7a3a8c4170ea1 0x71218ec31d0676 0x1afc00a433b838e 0xc041d946678cce)) (q (w 0xb9c1ee83a08d7f 0x1e2615181c48f0f 0xafc3b8c7710bb9 0x1e0e16e87828f17) (w 0x174e2c185d50ba5 0x90a3c6c5df0b69 0x15cc0dc478f89c6 0x15ce3bc85dc8373))))) (q (q (q (q (w 0xe9a2eec7710e8d 0x16a42cec5510b3a 0x1e460ac80fa8ef3 0x1b1a3c9c7730575) (w 0x1e5e369879589da 0x1e662a885770471 0xec23cdc06301e5 0x1dcc119479d871a)) (q (w 0x1dce27686108467 0xa0411a479f8c32 0xa043c982348f43 0xa6e14d85d88f27) (w 0x17662b585d50b05 0xd4c20dc3c30835 0xe6a3d1c13f026e 0x6a21dec38d077a))) (q (q (w 0x168c1d247a582e6 0xfac11a857b0a9a 0x17542cf454d8502 0x1e9e1d285e10b3f) (w 0x16ac3d4c5d50b21 0x10b43d6c3130f57 0x17842ea85788f5f 0x1ec628782350af3)) (q (w 0x15aa3d9c04b0bcd 0x85c114456b8baa 0x4e412882b08f6b 0x151c2a247b7827e) (w 0x151e10d80a28a8b 0x89c15081cd0389 0x1ee610b87290452 0x168a10ec21d09c9)))) (q (q (q (w 0x10a22d1c57b0b62 0xdb421747698ed2 0x135c0e584d08f77 0x1ef60fc82be8397) (w 0x72e26881cb093d 0x8e2268c5030389 0x2d439945a38b46 0x16562d885948e67)) (q (w 0x6ac189856f8ade 0x1efe0fc847506da 0x3b22b0c54f0ac1 0xdcc21647c1815a) (w 0x14fc29e80008f87 0x135c19f849e8a7b 0x11c4188433f89a6 0x1b3c14087bc893f))) (q (q (w 0x134e338869d0d0e 0x127a29fc04701d9 0x85c112449f809a 0x15c62a785708ce3) (w 0xc422bec54f0af9 0x11c437a47bd809a 0x165e2cb83208f8b 0x7123e3c2650389)) (q (w 0x1722134c27104d2 0x1f262d685c98b96 0x1c623e5c42f0996 0x1f3e39087cd8a46) (w 0x10441e2c1010789 0x153c2e647d18a02 0x89a2a7c5890996 0x172c2c947d3839a)))))) (q (q (q (q (q (w 0x1e823eac55d0b27 0xafa2a8c5510aee 0x2cc11d45778b06 0x1cfe39f80ec8f43) (w 0x15b23ebc28d0f41 0x1f662ae856d8b96 0x13423edc0ad0755 0x17542ad44d18922)) (q (w 0x3ac3eec5830ab7 0x1f8613f823a8fbf 0x13f23f1c0b50c75 0x13b433b47e588aa) (w 0x1fa62d484288fcf 0x3b23f5c7dd01d9 0xf443f447ed809a 0x1fc605987988fdf))) (q (q (w 0x10b23f9c0fd0239 0x3b23fac3ab0eb6 0x13c437c47d58faa 0xe4410f84e48fef) (w 0x1fee07e80a28ff3 0x15a233fc4ed0cfd 0x40408e47fd8bbe 0x20e0f080828fff)) (q (w 0xb02400c06501f5 0x9ac3e3480383ee 0x7360e682728f8f 0xb02119c233057d) (w 0xe341ce47df8fbe 0xfe4143850e900b 0x2cc39f87a0900f 0x202602681aa8f43)))) (q (q (q (w 0xb5416882030f8d 0x2036040813c9017 0x1322407c4a30a15 0x178428545738ae6) (w 0x1782408c5b70baa 0x14cc27d48138baa 0x11e429784f8902b 0x6ec0de82b289f3)) (q (w 0x1400180e2902f 0x206e12482729033 0x89a40ec401075d 0xe541d9481f842e) (w 0xe341d9482181ae 0xb5c0e3822c9047 0x13402385f6904b 0x99c13781c4904f))) (q (q (w 0x9be205851c84cf 0x20a601c803b0485 0x6822e3c5d50b8d 0x138c3c7824103be) (w 0x3ec00f82288f1f 0x20b61fc872c9057 0x16dc2ea85e10a25 0x175610282d48a27)) (q (w 0xa341fc85130899 0x20c61be8442905f 0xa422dbc8130b6d 0x204e16882d7041a) (w 0x11022dcc5cb0b71 0x100422045cb86f2 0x1ff42da440186f2 0x1ff602f80fa8b6b))))) (q (q (q (q (w 0x11561d984550485 0x13fa419c0210739 0x9240e6483588f2 0x16420e6c229044e) (w 0xdc418a84cb0b8e 0x75c16a43718096 0x164613587c70522 0xb4416b820b0521)) (q (w 0x20de03c81e68b8f 0x1f1c2c882910406 0x7122c8c5c704d6 0xb5c1478295041a) (w 0x66411f483985a2 0x20f607f82549077 0x47241fc299047d 0x58c07a484181fe))) (q (q (w 0xcee0ec833a9087 0x211622d84d90a35 0x2423c1dd0a35 0x12c18a45458a8a) (w 0x212e10287c69093 0x1f1a0cec19d0485 0x213616b82d5052a 0xaca417c4a3105d)) (q (w 0xaa43c4484f8492 0x21460e082728f13 0x90a429c1e3047d 0x215610b872903be) (w 0x213a42bc7710a21 0x8a2427c72910aa 0xc07347d38fa6 0x7dc3004859800a)))) (q (q (q (w 0x10e407d460183f2 0x16262c5858890b7 0xaf242ec5e5057a 0xbcc22742bd850e) (w 0x71e0e3821490bf 0x89c42a87b9109d 0xa643944861842e 0x219603d835a90c7)) (q (w 0x8a2433c4d10a35 0x7ec38c48698306 0xa4416a486b8c0a 0xdc11f486d82aa) (w 0x5ac0b7822890df 0x21ce0fd86a890e3 0x2176143885d100d 0x18822b3c58b0acd))) (q (q (w 0x134243ac69704c6 0x21de28f851d096e 0x21e638182630c59 0x21ee36982630c49) (w 0x1e2e40382870f15 0x201e10b80c90ecd 0x20e6426884b1071 0x212e135820d05ad)) (q (w 0x213610b821b01cd 0x21f601181cf0305 0x21f201ac0350105 0x5b40d1408382d6) (w 0x141624885048347 0x12fa185c2dd0615 0xb74184448d891a 0x111617084448613))))))) (q (q (q (q (q (q (w 0x67a176c2db05d9 0x5b40d0419f82da 0x60e0b581828343 0x1dda19dc16b0675) (w 0xb6417d44bf8a5e 0x12be24584ae85f7 0x12b2258c48b0961 0x118442f44ad8916)) (q (w 0x1f8605f87e08eef 0xdc22e3c1510b8d 0x5442c8437183f6 0x76e0ed872e8b23) (w 0x2397c8550f71 0x150400045438a86 0x15062cc83208003 0x158a190c59b0641))) (q (q (w 0x16c42af45638bbe 0x15962d885648abf 0x16322aac58b0aa9 0x1704000458b8b9e) (w 0x154e2d385528003 0x15022a1c5a70a85 0xcac00a45418b4e 0xb7e16f80148657)) (q (w 0x5216dc2db0029 0xb8400a42dd85ba 0xc96192801485c3 0x52198c3310029) (w 0x1adc00a458d8cde 0x166e35980148b33 0x522d3c69b0029 0x1aec00a45b18d86)))) (q (q (q (w 0x173e35c80148b83 0x522efc67d0029 0x188c00a45f58bea 0x4e0098334802b) (w 0xcd2311c6570669 0x3c19a40098012 0xcd63318622801f 0xb82222c1710889)) (q (w 0x19442c6417182e2 0x163632f859885c3 0x169a2ccc65b0b35 0x19ac2d8459b8caa) (w 0x16c633285c08b4f 0x177a2e0c6610b9d 0x17b42fa45cf8ca6 0x5630f80148bbf))) (q (q (w 0x76a1b8c47506e1 0x7c0c141db8016 0x199a2f6c2290fa6 0x1c34004800f0026) (w 0x33406182da8beb 0x188e13f874e8c3f 0x19462f2857d046d 0x195e05f828d105a)) (q (w 0x196e1fe8407001d 0x140c3e98273044d 0x1e24120466189ba 0x19be2e982ba8cc7) (w 0x19f6143827f0d31 0x85c34dc17f0451 0x1ade27486f88d67 0xde421d46b989ce))))) (q (q (q (q (w 0xe4416d46bb880e 0x18fc13f86868d87 0x217e05683b28f73 0x47e1168083023d) (w 0x6a243ec36d0629 0x864113487f830a 0x82c10181c49103 0x220e0c6844c8417)) (q (w 0x5dc0dc48858946 0xa2c11882890352 0xa261f2850e8353 0xa2e1b083690641) (w 0x132c1f784950641 0x6a4144828b085a 0x10405785450a86 0x6a607780eb0086))) (q (q (w 0x10a2144c0a701dd 0x86441e488787ce 0x22260fc82c0907b 0x222e1ca80d50145) (w 0x1512446c0fd0436 0x10a2447c0430082 0x2bc11b475d8eba 0x5ec0c585451123)) (q (w 0x224444781ad0356 0x37414b8240911f 0x1bda449c2171123 0x10a2239c47308da) (w 0x42ab43e587ca 0xf961e583e48003 0x6a405285450516 0x3b22abc0410086)))) (q (q (q (w 0x13a437d48958166 0x226601382ec912f 0x2be05780a501d5 0x223a44dc3c70735) (w 0x14f244ec57d0ae2 0x155c05380ed016e 0x15ec2af80af0352 0xda41b08597111e)) (q (w 0xf94145889d0bca 0x2de17e8736815f 0x112a052c0a50a85 0x4c2cd41a98946) (w 0x26a145c009001e 0xb4a1f2c06900b6 0x226c21742d3853e 0x2cc11b4543871a))) (q (q (w 0x165e1e387848aaf 0x1afa2cdc7530a1d 0x10541da46bf81b6 0x227627686f6911f) (w 0x228635c889f8e3a 0x20da169c52b05a5 0x9ac43b4837854e 0x228e2958299059e)) (q (w 0x229606f80d70b4d 0x1aba000c0010155 0x2055c63d082e 0x9c16d409d813a) (w 0x96c13c82ba914f 0x4c007858c84f3 0x12cc29d48a98012 0x6b229dc51d0a42)))))) (q (q (q (q (q (w 0x229a0bdc17b0086 0x174c27a48a782d6 0x1a9c14545d38582 0xe741a183de8517) (w 0x22b6029831a9157 0xb72457c0db0b19 0x139c37c48b18026 0x22d639380ec9167)) (q (w 0x22de0f581f10371 0xa64451820d10ed 0x1eac18a42998a56 0x15fa45cc42d1147) (w 0x17640d548bb8b36 0x1ae444e48bd857e 0x86c3e98868917f 0x37c1d948698eaa))) (q (q (w 0x162415d48c18602 0x1eb63d6842e9187 0xafa45dc8bb0575 0x144c441485790ae) (w 0x231639e82368a27 0xc522dac5b50355 0x219a463c55d0b26 0x14ac10682050526)) (q (w 0xb96172831090cf 0x3b2464c26d103d 0x1d0614680b30e82 0x8ea465c4ed0e39) (w 0x1fc42ac473f8e7e 0x165c21447f1831a 0x1f5c2bc8742919b 0x1f5e23c84fc8e87)))) (q (q (q (w 0xef4282824f103d 0x13ec1c6852309ca 0x1f5c22288cf842e 0x1414127888091a3) (w 0x11e422284e50782 0x13ec1c684fd0a46 0xe741a182ec9103 0x235600288d38736)) (q (w 0x143a46bc4ed0da5 0x1343cb475d8eba 0x1b34468868691b3 0x70c159823e91b7) (w 0x233a0dfc16d037e 0x13ea159c8d1091e 0xe407048cf8a46 0xe3446a83b1075e))) (q (q (w 0xe74171831091a3 0xbbc076855d0b26 0xe341d883af015a 0x1a3446ec4710623) (w 0x228446c88db0566 0x124424784e48567 0x124610b838d1102 0xbb2427c84f103d)) (q (w 0x13b434b48818012 0xd0c44048db8d1a 0x236a440c39b073a 0xace45082b30922) (w 0x8ec0c683110d91 0xc2425a851f04ea 0x148c27b845d08f2 0x8bc46880db075e))))) (q (q (q (q (w 0x3b42ac873d01d2 0x12461c683b1015a 0x8da46fc8dd0da9 0x1cf446f88e18502) (w 0xec405680ed0ab2 0x69c15f48df871a 0x1bec18882810476 0x156439e88df0d8e)) (q (w 0x2b4076855b0b06 0x69e248838d0762 0x8d2248c57d0b79 0x69c45042358afa) (w 0x1a8c46e869c834f 0x69e15988d9034e 0x1ee63dc84170da9 0x237620784151101))) (q (q (w 0x233c38a88df8c9e 0x238e140827f071a 0x193c1a9840f1101 0xe3446783b30e2a) (w 0x15442d488cc91cb 0x1cfc05680b311ca 0x154645083e111c6 0x3b439fc2ef10bd)) (q (w 0x105c31f485f893e 0x105c32248cd8daa 0x2396140827f0df6 0x1b24473c5231069) (w 0xe3446f48e98daa 0x154c45b47158e2a 0x49415f827900e2 0x15642ad85630b06)))) (q (q (q (w 0x1f3c38a80b301da 0x1c4c382847909ee 0x22e41b7835f119e 0xb8c47184c108e2) (w 0x1c647483e1100a 0x1bea2b1c52309ed 0x1c603886f111ce 0x14422c7c59b0b1d)) (q (w 0x3b42b084ad0bca 0xecc2c580ad0b7e 0x127a17dc2ef05f6 0x22e41af82fb0b1e) (w 0x201446b82e308e2 0x1c41f084c1071a 0x238c0b481870316 0xbee4508551031a))) (q (q (w 0x103c20a838d1101 0x1d0417d86450de6 0x62c0c3816900e2 0x1c64508551031a) (w 0x3b423c87f10d49 0x2ac29180b309ee 0x237431e40ab8d5e 0x2ac1c686a70e82)) (q (w 0xacc46c88a100e2 0x9fc3d04071834e 0x6342da844e8157 0xef4440416988c6) (w 0x1214229830309ca 0x1b341c684fd075e 0x1340d3c687042e 0x11d43e242b3834a)))))))) (q (q (q (q (q (q (q (w 0xef63ec80ec85f7 0x61405681ab8356 0x113e10b823f0e52 0x69c188c2fb0621) (w 0x1f0412141a7834a 0x22f42c181850ab6 0x85c2278275057e 0x1b3c34381f908da)) (q (w 0xacc0d3444f8d8e 0xe720d3c8a100e2 0x115406f87b5114e 0x13f446a82b3890a) (w 0x1343438217071a 0x113c34e4453834a 0x201417188b8889f 0x13f224fc36d08ab))) (q (q (w 0x127c34982170566 0xbec0d2838d11aa 0x69c1f08453089e 0x21ea0d3c0711142) (w 0x160c44082c107aa 0x1b242ad83030f0a 0xbbc056816901da 0x1b1c1c683af0762)) (q (w 0x1a7436781f90d9a 0x2cc3f542b391b2 0x8bc3dc88cd057e 0x150c057809c889f) (w 0x5ec35886cb0cb2 0x16bc07680ef08da 0x62c2ad856b0b92 0x22f42c185850b0e)))) (q (q (q (w 0xacc227828109a6 0x1a7436781f908da 0x8bc0d282230d8e 0x2364188409d91b2) (w 0x2be03881a7013a 0x1c2420684131101 0x2374324417b871a 0x1c240bd871b0e82)) (q (w 0x1c40d388d9071a 0xf8422a417b815e 0xbec057817b06da 0x1c40d388d9013a) (w 0x2761a5838880e3 0x164440581e50f8d 0x10ba057c1510b8e 0x8140e2417b86d6))) (q (q (w 0x1374114418b841a 0x83629884fa834f 0xc42038c8a100e2 0x10b2111c797009a) (w 0x1c411142b38e4e 0xc4627182268447 0x16ac2b087a910bd 0x1bd42cb84290b66)) (q (w 0x1154402836d05c6 0x13f422e8797009a 0x1c411183e1071a 0x228c21240719142) (w 0x1bcc05785fa8447 0xbf418088b086d7 0x113e20f83ae8603 0xb6a229c4ed0c99))))) (q (q (q (q (w 0xb9c1ea8013001e 0x18dc388839d0f0a 0x11561c687550cd6 0x1e1417383d51151) (w 0x13b4379862b073a 0x14e41c680b708aa 0x23142bf44558842 0x1bd427687cc893f)) (q (w 0x134e27686f0895b 0x1f2421545438e06 0xe343aa442b8996 0x169c276858c8aa3) (w 0xeba2c7c0d50b17 0xc022c8c2fd082a 0x1e741d983c305ce 0x86c06a80a3073a))) (q (q (w 0xb6a180c551071a 0x3541ce82e7066a 0x15441d783b3081e 0xcd22cbc38d0b22) (w 0x5600a82dd07aa 0x4444686310601 0x1e141738014866b 0x16442a88597073a)) (q (w 0xf7a00ac335071a 0x1e143ce83c30652 0x86c06a80a30602 0x1544210858b0022) (w 0xe3435f80150216 0xc0614088c4802b 0x144a194c55b0aed 0x148c22a43358946)))) (q (q (q (w 0xc7c18e838a8787 0xc7e2478444863b 0xafa1c5c18d0e85 0xa04222c3010afe) (w 0x123e0fb887288ab 0xebc0b8851509c9 0xc5c1ce41719042 0x85c4608171062f)) (q (w 0x13f446d8551071a 0x113a0b8c0711142 0x21a419882dd0656 0xe3410b88c1037e) (w 0xfcc42b41bf8aa2 0x1a640fc84a30cfa 0x1a14349868f0c76 0x6942108171037e))) (q (q (w 0x228427e847b08fe 0x5c6038801500e2 0x9fc0dfc18d0465 0x8ea227c64d0e06) (w 0x23942bf818d0e7a 0x98c27682c10de2 0x113e25681f9089e 0xdfc17388ad0649)) (q (w 0x19542f8828b10d2 0xecc20680ad089e 0x11ec23f81a5075e 0xe3405b855109fa) (w 0xe3427e83c3062e 0xa3419a428b802a 0x18f435787630d52 0x1084145853885cf)))))) (q (q (q (q (q (w 0x10aa145c4fd08fe 0x1aa424983d106e6 0x2b422786a30d5a 0x123c1d783b307c2) (w 0x11ec22e83c3062e 0xcd623f8015071a 0x1c1413f818d1179 0x2b417384550c9e)) (q (w 0xc5c1d783b307c2 0xa2c023848f066a 0x13cc1c68171002a 0x11ec23f845d061a) (w 0x5603888a109fa 0xc5a0b8c56b0f49 0xe2c324428b871a 0xeba173c71b0dfe))) (q (q (w 0x1bea18bc38d0516 0x177415f433589da 0xf0e35f85b08717 0x56450801509f5) (w 0x107c28281c30655 0xa2c41083af0782 0x85c44988c109ca 0x108446d8551071a)) (q (w 0x11ec27d8527063e 0x1c4450801509fa 0x1bec27687208387 0xb9c43483c28657) (w 0x15441c681a50cca 0x1cb4146865085cf 0xf061f086470166 0xf0425188111109)))) (q (q (q (w 0xc5e22e831707c2 0x1afc145858f0765 0x154419582e7062e 0x13ec2938531071a) (w 0x540e184fd08f6 0x191200ac8a100e2 0x12d40e5407188a6 0x72e25b851a8387)) (q (w 0xa2e36c84ed0dc1 0x9a41134015802a 0xc5e27686d885cf 0x2421e0c53909f5) (w 0x2cc32043c380ea 0x2cc13f8236889f 0x2cc13f812488a7 0x26400e809688f7))) (q (q (w 0x7ce0f982c0803b 0xeba1f8c3f10859 0x1f9422c448f881a 0x16bc2eb445788ae) (w 0x12b629884fe88b3 0x149427d44e588fe 0xa4c13588248a0b 0x10e41d045138a5a)) (q (w 0xe961f083a48a2b 0x842adc4e30739 0x149c27d456b9056 0x90c01880f68aef) (w 0x16463bc84288b1f 0x1fd22cbc05901f5 0x31c07c459b85e6 0x16c6027814b0b57))))) (q (q (q (q (w 0x10ba2dac4a30a21 0xb422e3c4c90f92 0x16422ebc84b0526 0x9c0c14631878e) (w 0x3d401780fa8cab 0x3ec165822c8cb3 0x60a332c021004e 0x10b233ec2290fa6)) (q (w 0x794429469987da 0x85c43787288d4f 0x1afe2db844c8d63 0x1342365c0370341) (w 0x1e2428f851d0d4e 0x1b3601180908d4f 0xcea382c7390751 0x1432384c671051e))) (q (q (w 0x37c41145b78b6e 0xed4202884e8e27 0x1c5610b882901be 0x4be094812f0235) (w 0x1cb61e483e30b21 0x229a3a0c0bb0751 0x1d0e11682270436 0x152235ac4ed0d69)) (q (w 0x147a2a4c3eb0502 0xfb42c84763896e 0xe823d0c0bf0ef3 0xe1c21f47a585d2) (w 0x1f0625985188f73 0x147a3a8c38d0ea1 0x1f6625a87c5880e 0x3da3f8c14d01e9)))) (q (q (q (w 0x102c28f480b80ca 0x12d420c851e9023 0xec41a983b29043 0x1e6e0a5879a904b) (w 0xe72415c47f0ac5 0xe6a427c39b0686 0x1ad436048539156 0x215e18187368d6b)) (q (w 0xaea42fc4130761 0x7dc15f486f893e 0x21ee29284f690e7 0x13da442c52f09f5) (w 0xa342ab488d8a66 0x228e1c683ae8aaf 0x22ae1d780390761 0x22aa456c27f057d))) (q (q (w 0x15942bd48b1871a 0x114c13f81230acb 0x52421e41238166 0x15ee02480ec88a7) (w 0x6da45cc3eb0edd 0x98c15d48bd80aa 0x86c1ca80a29183 0x100c21d4395818a)) (q (w 0x23361c8839a918b 0x235e181838d1039 0x238221dc3d70875 0xe4c45548d98176) (w 0x14bc24084f69157 0x237e23e84fc91bb 0x1432470c1f90991 0x11fc27e48e38502))))))) (q (q (q (q (q (q (w 0x15360c6854c91cb 0xeca473c48109f9 0x69424348e9819e 0x23ae1f68428890f) (w 0xee4476c309075d 0x23be42783df065a 0x163a1d8c3930761 0x8407b458f819a)) (q (w 0x145e28b841e91e3 0xc6a479c2ab048d 0xde40e148f580b6 0x20f20e1c5290646) (w 0x7fc103483d854a 0x81e1bb886483ff 0x8da128c251020d 0x123a432c73d0176))) (q (q (w 0xfac1d343938726 0x19a4276865c891f 0x1ddc2d083aa8cbb 0xbcc399466985e6) (w 0xfac28548f7809a 0x23ee271822891f3 0x1afe3a384a30d7d 0x21a247ec3d1085d)) (q (w 0xa4c2ea48698722 0x17562eb884b0f8e 0x2ec247c549091d 0x1aee29486ba8baf) (w 0x6a242fc38d10bd 0x4443441a988be 0x70e19781c288bf 0xdaa0edc32d03b5)))) (q (q (q (w 0x14ac2ea432f8cbe 0x175640a871486d7 0x235238ac4631105 0x29c05248698722) (w 0x1ecc30740a58cba 0x14a43dc40a7904e 0xe7442788988f67 0x17b402a82de8f73)) (q (w 0x209e0b584e3003e 0x22a2441c2f30895 0x13a438f48998de6 0xea617983a89153) (w 0x19a205ec0bd0471 0x58c07d4669815a 0x1f1c0ca88ee91ab 0xb241998859036a))) (q (q (w 0xe6c07b8853029a 0x174001800701f6 0x5fc116826d042e 0x1d5634d84e30eaa) (w 0x1c72379c4ed0de5 0xf7c1cf48ef8d72 0xc96192833105b6 0xcc61f983ed0dc5)) (q (w 0xcc432083eb0c9d 0x5ac41383248663 0x17a41e886048c9f 0x1bac27486e4904f) (w 0x64e0c981b491ff 0x13ea480c4e70dd5 0x1dec44f49038596 0x138c427839d05da))))) (q (q (q (q (w 0x240c44f42ed844e 0x1d5417681b301f6 0x6dc45e864e9207 0x3ea327c26d0eaa) (w 0x21a20d8c2c90362 0x6c40db864f00ca 0xcb4185831c836f 0x78c0ca8853067e)) (q (w 0x7141c88869018a 0xdc27f870d0cce 0x3ec07b815f0596 0x240c0d881b7035e) (w 0x9b4132826b02d6 0x7120cac75505da 0xccc02a81ff0326 0x138c10d8853064a))) (q (q (w 0x9b40ca822902de 0x1d54176826b04ca 0x12840f341938d72 0xe041ed843e832b) (w 0x6c63af880e835f 0xae20dbc2ad1019 0x7fe14081e3893e 0xbb601780330769)) (q (w 0x8ea18ec5730a21 0x23d2192c28d017e 0xfd4285433385d2 0xed605a80ec867f) (w 0xf6e21683370851 0x14f21fac65d0a89 0x19740dc44ff8cba 0x14f632e85748373)))) (q (q (q (w 0x22da2a2c65d0ef9 0x197400045738cba 0x15d61dc841c8003 0xaea327c35f0a89) (w 0xee420f465d850e 0x1b4c1b78604883f 0x199e46185e486df 0x15ca386c3f50641)) (q (w 0x15ce15d82c104ee 0x9523aac33d0635 0x116a12ac4d909c2 0x5e40d6475f833e) (w 0x89c3a1855a82f3 0x23b2406c6590efb 0x151245bc8b1071a 0x1b2c12044998932))) (q (q (w 0xbcc18746cb847e 0x22f605d8798861f 0x116c12382ef0fb5 0x1bce37987108fb7) (w 0xeaa22ac0bb08a9 0x19f21d5c3eb0a92 0x1ce43924549842e 0x230e13085448e23)) (q (w 0x170a215c3d10855 0xec18445c38a7a 0x129e25385448077 0x6c61f5836d0361) (w 0x2ec14086510a21 0x1ce41d4451187d6 0xeac22487b091db 0x2ec140851107d6)))))) (q (q (q (q (q (w 0x17842cf87248757 0xf02224c3eb11f2 0x1f741da459f8982 0x19443b745e1857e) (w 0x203a392c2810176 0x6b23d3c2f30f4e 0x142a2ecc2c10bb2 0x6b2254c3ef0952)) (q (w 0x1fea0bbc17703e2 0x142e1c8821f01a6 0xd9418a8339085d 0xce60fc82b8862b) (w 0xfd605880b907e9 0x1ec606e84050f39 0x1fee05d802b0471 0x9ee142827b0371))) (q (q (w 0x3ea142c6651009 0x1d4c40748f58042 0x5ee1e6817a91f3 0x1092337c66f09e9) (w 0x534073442586da 0x240e20587b281cf 0x102c15585290a3d 0x15c2d349058966)) (q (w 0x564136811e920f 0xa540b681c4823f 0x1bcc1208243051e 0x5c00c81ac82db) (w 0x242610b82428033 0x1ca485c0750079 0x12cc28d407383aa 0x243606685a683ab)))) (q (q (q (w 0x1bcc0b1851305a1 0x243e08682ba8a27 0x712149c6f30525 0x1bcc14841c58de6) (w 0x1cbe379872e8523 0x1f1a134c6f304d1 0x1bcc13347c78de6 0x204e379881284cf)) (q (w 0xcea41cc6f31071 0x1bcc3c4433b8de6 0x21b6379886c8f13 0x198a430c6f310c1) (w 0x1bcc00446638de6 0x82e379820a8013 0x4a007c6f3001d 0x1bcc32d40138de6))) (q (q (w 0x219e37988668cb7 0xb9a440c6f31101 0x1bcc05742e78de6 0x62e379818a815f) (w 0x1a9a1b5c6f306d5 0x1bcc38446a78de6 0x1c2606085a68de7 0x6e2488c1f90995)) (q (w 0x4c2d3491384fa 0x4c00785c0922b 0x136428c45c18012 0x11360c2844c922f) (w 0xb8248cc0ad01e9 0x1d8a170c0090026 0xab40e2491b855a 0x8643bf8520923b))))) (q (q (q (q (w 0x3c48a477f89ba 0x52c2f449158012 0x55c2f545e98286 0x2422f4c5e90c3a) (w 0x3fc0e2491f80f2 0xa9c15081c49243 0xa9e15682688543 0xb82486c90d0d2d)) (q (w 0xa3c0e242e1801e 0x53c07a428f852a 0x16841d449238192 0x13263e484c88b43) (w 0x85c3e9816d10c1 0x714268883c82db 0x152e2a587408f93 0xea23a0c0bb01d5))) (q (q (w 0x1542d343a98eb6 0x2bc326475b80ba 0x304322483d8c0a 0xbdc3fa49258b1a) (w 0x12621b0c3e906c2 0xd242624497892e 0xca407643498996 0x7be0f782be8653)) (q (w 0x3b224cc4bd0a41 0x23b42ac48c7918e 0xff420385f491db 0x1c260638708924f) (w 0xb020d4c2f30351 0xb723b5c42f0ed6 0x3642d342dd9052 0xe04221492981a6)))) (q (q (q (w 0x114e20584528887 0xbde17c82f70e19 0x244a386c07b0131 0xa1c2da491384ee) (w 0x24b605a80ea9257 0xe9a497c1450121 0x133c43343a78b46 0x168e05a864a899f)) (q (w 0x2472498c28f047d 0xbcc2a642a5854a 0x24761bb80928a9b 0x3b21b1c3630859) (w 0x10442e040418082 0x24ce43285588b83 0x5c00c856f10f9 0x129625284a68033))) (q (q (w 0x6da253c4b90e91 0x54c48141b78832 0xb0e16186f28adf 0x1cba379c2690f91) (w 0x14b4289472f90e2 0x125e24484968a27 0x129216cc2d905ed 0x21c443042f78916)) (q (w 0x1f262308882894b 0x1de20b7c16f0efd 0x15c443f4779816a 0x11d423486fe8ae3) (w 0x15e41fc892a8dff 0x91a2bcc2810e9e 0x170c258424789ba 0xca602383288963))))))))) (q (q (q (q (q (q (q (q (w 0x126620c82ad0931 0x16922e1c07b1239 0x1fec0764235846a 0x1d3e27886f48b4b) (w 0x3aa264c4c90859 0x1d3c34047278e4e 0x1d3e03d813e8d03 0x1ec09f834d0131)) (q (w 0x1fee0ec81c48eff 0x6e21b3c3670985 0xd9a0dcc25904be 0x96619f8321092a) (w 0x16720f6c1ed057d 0x4f212fc3eb0176 0xd3c1a681e71242 0xd9e0fb81ac867f))) (q (q (w 0x1fa2020c0b90081 0x11b436340b987d6 0x3b217dc2fb0d9e 0x1343a544958ab2) (w 0x167605d87e28987 0xdb43a5c2b301d9 0x1fa61f687e3809a 0xc9e19183270839)) (q (w 0x107601280210125 0x6623a801b0031 0x24a00dc3f90c79 0x1c442d4409380ea) (w 0x1c46388855890c3 0x1dfc09b841b027d 0x2ec29f441b80f2 0x188e39e86228eff)))) (q (q (q (w 0x125204fc09f0245 0x6f4157412390ca 0x61433444958376 0xc4a334c23f0482) (w 0x9d411b43138faa 0x8ec2488714846f 0x1f061fe87c08923 0x20823eac18d0eed)) (q (w 0xbcc2a5487f853e 0x13a437a4883831a 0x66c183845a9207 0x15641da419b8976) (w 0x63437344bb90ca 0x9fc499892c923b 0x1b3c23386c89243 0x11a444146ff8dfe))) (q (q (w 0x170620c85c09107 0x10ba2b9c1b90ae5 0x7ac15f492b879e 0x15ce2b9892d84fa) (w 0xd9e0b9804b06cd 0x188c475c5a911d5 0x24d631185a89267 0x89a49bc1c90429)) (q (w 0x3240b6455b8ab6 0xaec0fa89129273 0xda449541f58582 0xa2602182889227) (w 0x7ba2ccc0590b31 0x7be0fa81b904fa 0x6e40fa492b8a82 0x7d622c84f48373))))) (q (q (q (q (w 0x16a222cc3770e19 0x188c2e8470d91f2 0x1ef617987bc9277 0xaea3e8c38f0fa1) (w 0x114172425d84ba 0x3ac05281b8808b 0x1c1411884508373 0x16940dc42318f1a)) (q (w 0xb962c3892a8373 0x6b2228c9350d31 0x7e443e8911088e 0x17242c9856d06da) (w 0x1a66201879c8b4b 0x1be2286c7710a19 0x1dc6278870589de 0x14be376852f0e31))) (q (q (w 0x13122f0c27f0bc1 0x62a43ec49308da 0x212c409886d04ca 0x212e00180e09027) (w 0x1f42436c04d1169 0x119418747d187aa 0x3b400b80ea861f 0x63c17c854a802f)) (q (w 0x7c413085d881d7 0xbe6140886e831f 0xac23d85650fc1 0xeec1ef40298052) (w 0x177a015c3a1073a 0x18c02f85eb0182 0x17dc060859880c7 0x3d432c80630c7e)))) (q (q (q (w 0xf24190406381f6 0x11ee27183ae8777 0x1cba2b2c8ed01d9 0x19ca2ccc0ed015a) (w 0x13c42e745d9802a 0x44006800710e2 0xdb43fa40078cbe 0xdb447e400d85e6)) (q (w 0x12d418483b68b9f 0x177e28e851f09b6 0x194a2f5c3d71061 0xf641d0465390e2) (w 0x1cbe1e9843c8ce7 0xf643c2483187f6 0x85c3e38226916b 0x15f42f2880e91db))) (q (q (w 0x143e328850e901f 0xb46168833b05ad 0x9ca16bc06b0231 0x194612481bb053a) (w 0x85c4318037107d 0x14a41ec8452907f 0x114e292845291fb 0x141a488c0530125)) (q (w 0x22222c0c5810e8a 0xa6e13185070536 0x1d92283c7b90459 0xef40d6474589da) (w 0xfa41788730835b 0xd941e6842e877b 0x1d2e026874a926b 0x13f4271847f0a0d)))))) (q (q (q (q (q (w 0x9c1d0493d844e 0xec620783b0927f 0x216e00f885b127d 0x1fd24a0c3ed0019) (w 0xe724a1c3e906be 0x224a2c38d004e 0x20724a3c3dd07aa 0xf4c004481d8606)) (q (w 0x110a4a4c93f07ae 0xefc084444387ae 0x252e1c8839c8213 0x242a4a6c3d50735) (w 0x1d43d1841b03ae 0x1e8e28286ec8837 0x8d41d6490b8e42 0x2fc1fc867b031a))) (q (q (w 0x15e438c423585e6 0x8d6143823511ba 0x1c6433d81f90889 0x8d438184f911be) (w 0x8d63698287017e 0xe6c1ce843911e9 0x1ed42788682875b 0x163c16f444590b6)) (q (w 0x111446984e30722 0x1a5c37c84fb000e 0x13ea11ac90b046a 0x8436144458eb2) (w 0x19cc32c80fb0736 0x1b822bcc15b07b2 0x10e43268785046a 0x21a43ad80fb029e)))) (q (q (q (w 0x8d621084fb0ef6 0xc6405087b90451 0x3d432c80fb05b6 0x2861cd839d0872) (w 0x8a432c86550a29 0x138c1c882df0fa6 0x23ec1d640a18142 0x13f4050c0a110b6)) (q (w 0x1a0c11a83ad89f6 0x1084222866b0fee 0xc8c19683de846b 0x14562db87148647) (w 0x116a253c525094d 0xc2c3aa45b7922e 0x195643288ea8617 0x7e4143850d057d))) (q (q (w 0x63440782388a1b 0x2b417783128473 0x19ce1c6879d075e 0xf843a5873f0f5d) (w 0x6343c946738ce6 0x19fe33f86828d87 0x109e21387ab1091 0xace29f83730565)) (q (w 0x2f616c873d0179 0xc2216cc727085d 0x10ba184c3931156 0x1d2439b41f583ea) (w 0xcb41fd88b68727 0x87c06b824287f7 0x5a60fb81688e4f 0x222a1f3c3e70a89))))) (q (q (q (q (w 0xf541e241038206 0x1260248312878b 0xafc16082831185 0xd7c1f8428384f2) (w 0xfc61408872857f 0x1fea35fc2810d7d 0x244239bc2490392 0x1fac444473f86fe)) (q (w 0x1e4e3dc822a8eab 0x12923d5c0cd0339 0x198e10b87d30cc6 0x1fae03d837b0129) (w 0x24e23fdc09502cd 0x10427f480f900e 0x5743d942898512 0x10b41e4864e82bb))) (q (q (w 0x17d21edc3db0852 0x4f227fc3d307ae 0x14ac43f45f581fe 0x40e11081028c9f) (w 0xf12110c407094d 0x11a43de43c5871e 0xe4e2098392894f 0x204a0b6c87102d9)) (q (w 0xbc44a144138a6a 0x198e43886628f67 0xcfa194c1f70651 0x11c42d2433f86a2) (w 0x96623582588b4b 0x1ef629485010f81 0x7ca3e0c78910ed 0x11bc33d41f384c2)))) (q (q (q (w 0x242c5446f8df2 0x1b4c23b867a9027 0x21260dd885088ef 0x114a39fc06d0e7d) (w 0x199c471445387b2 0x13b434646678502 0x46439b813c90a3 0x21b43dd485b81fa)) (q (w 0x6f40e0821490db 0x1cbe1ff872e842b 0x1932438c7f70d05 0x23642ab86e1080a) (w 0x1c0c2da85e50afa 0x237438c828111be 0x1db4326455787c2 0xfd41fb82588b6b))) (q (q (w 0x17142f180450f4e 0x16ec3c685b90b2a 0x186439081a90946 0x1b0438782350f46) (w 0x1b4c17986f90842 0x6a611a8618808b 0x120438180450e31 0x13f422e848308fa)) (q (w 0x1f22022c6e10cf6 0x128c37086f90b42 0x237c38187a30e42 0x16e42f188e284b3) (w 0x9643bd86d287ef 0x19ec21088dd0e32 0xfdc2254045808a 0x128c2ab83af05de))))))) (q (q (q (q (q (q (w 0x237438c85050e42 0x177412e4259871a 0xe6c34183d90c6e 0x1934143838d0d66) (w 0x1d6428287210f62 0x96434b88d30842 0x237438c877b071a 0x117421084fb0eb2)) (q (w 0x11427e88df0e06 0x12ea022c1a90cf6 0x5e20d4c27f009a 0x134091417988e2) (w 0x13446342598176 0x114140825884bb 0x1afa12cc2350c32 0x16d21d7c467031a))) (q (q (w 0x8d430c80ad0166 0x12fc1fd89148167 0x1c6441a84430802 0x1be21fbc4210a5e) (w 0x1c6438184a30a2a 0xa0402284bf0ec2 0x1a0a1fdc5050e42 0xae40bc82570a0e)) (q (w 0x1b4c026857f0ad2 0xe3411a8619008a 0x2cc0fc86f90602 0x964370838d07ee) (w 0x1c8414083fb0da6 0x1e12059c0450a0a 0x96437084fb0872 0x2ce210890b0166)))) (q (q (q (w 0x2ce05983fb0da5 0x1112023c0470355 0x6b2059c4210166 0x1ed42528173015a) (w 0x13405986970a0a 0x1be423882350c32 0x5e615a86d3008a 0x108412cc52f09f5)) (q (w 0x13c40bc86828573 0x111437c804503f2 0x5e621082590842 0x15fc121878d0899) (w 0x9663ef82c1015a 0x85c12c8257103d 0x1d8438184a303f2 0x1c8427e845d0572))) (q (q (w 0x186402286830a0a 0x5e43fb8445046a 0x96621080b30d2e 0x193406e878f0ed9) (w 0x1c0c2ea84a30a1a 0x108433584450ec2 0x2cc34b8045034a 0x141439082b902f2)) (q (w 0x17b4013831a87ef 0x1e9218dc2170f6a 0x1a0c054863707b2 0x9640bc82350c32) (w 0x1140d2831b0153 0x9660bc80b30d2e 0xdd405489490f69 0x5e4059869704b2))))) (q (q (q (q (w 0x2a42a488708153 0x1140598697034a 0x5e63b081788153 0xa842de8571047d) (w 0xfdc25180e30896 0x20a40b9800503f2 0x15242228721094a 0x205410b87b50fa6)) (q (w 0x2a417788710a0a 0xae40bc870308ce 0x69411a80b30d2e 0x116210866b008a) (w 0x21a43ad40a991de 0x11c437c406580ca 0x2ec1f5823882e7 0x17e02f890682f3))) (q (q (w 0x52c2cb870901f1 0x1efc01f804b0c0a 0x147207cc4fb0f9e 0x243211ac5010822) (w 0x96635982398186 0x12841cd83c70b8d 0x181429084e303fa 0x1c240a581270d36)) (q (w 0x344a083e10c9a 0x3dc07d8661015a 0x11940d8875b0e42 0x1dec369886906da) (w 0x1ab438188e70e32 0x114376819311be 0xf3c2c4892a8573 0x96612c86968637)))) (q (q (q (w 0x7121fbc2b911dd 0x1e043e9824d1092 0xfee1c8821b0a8e 0x109a222c5ed01ed) (w 0x15c369847706de 0xe6c2d382e3078e 0x138c10d8833073a 0x181432683ed088a)) (q (w 0x3d407b815f029a 0xfdc42186ed0cf6 0xe7418c87b8884f 0x89c11684e309fa) (w 0x13ec07a80f70596 0x1c0a18cc4270e3a 0x1ee418e87610946 0x1a5c27e828d08ba))) (q (q (w 0x207c116837309c6 0xb2c38c886b044e 0x1c7427d85310eca 0x58c37682b50cf6) (w 0x534326815f0c0a 0x53432683ed0d72 0xc760b186ed07ee 0xe8c090884d0bd9)) (q (w 0x3ec32c83f70632 0x15ac3844427863a 0xc6407d84270c9a 0x8e434b431d863a) (w 0x1ff432c85a68473 0x13c2d3442788be 0x3142d3444580b2 0x11bc27a444b819e)))))) (q (q (q (q (q (w 0x1c8c12b893d0e3a 0x1cf438c857f0ba2 0x9fc119823b03f2 0x8ee08583f70cf6) (w 0x1136237893b09e9 0x234c23bc4e30cf9 0x1c72252c76108fb 0x63438184a5089a)) (q (w 0x1c2432680ad0476 0x112c37083f70cf6 0xe6a11dc2390216 0x1bb225dc38f07a6) (w 0x19407d44bf8152 0x13d613f866e80cb 0x13d435687350639 0x1c0c252871d08de))) (q (q (w 0x19341f682e30e76 0x1c24370884d1296 0x95c22585a70472 0x2b401f856b0da6) (w 0x196407d8427101a 0x19433d84bf01ea 0x202c22f805e80cb 0x1e04222405f81ee)) (q (w 0x21cc15d860504ae 0x1e0408a83fa884f 0x45428343fb919a 0x188c3708785071a) (w 0x15fc1fd844502ce 0x19ac15a827f084e 0x17c03284bf0842 0xfee07b867b0c9a)))) (q (q (q (w 0x214c03383b905d9 0x1e14402838d0042 0x57c0ac83190dc2 0x3dc03284bf0842) (w 0xbb41fd86ac85db 0x1d6c07b431980be 0xbb433143fb90d2 0x17c1fd83190d2e)) (q (w 0x1c7423785d285db 0x2540f482150fae 0x1ab43658085067a 0x73442482730056) (w 0x454191831d02ce 0x229c12b8083127e 0x89c37082290fa6 0x34410b80c3019a))) (q (q (w 0x108434b82590472 0x19417680f1097e 0x33c12b8742819b 0x127c37082bb100a) (w 0x1ab413f80ad089a 0x2543eb809c842b 0xee40e488b708f6 0xc8c4298273010a)) (q (w 0x45410c81671092 0x9c01287430452 0x33c22582e90686 0x10843c28805071a) (w 0x19417680f1097e 0x18140fb8232812b 0x18dc3818157031a 0x25442c823b094a))))) (q (q (q (q (w 0x1ab413f82150e3a 0x19417680ad0c9a 0x27633d80cd045e 0x1be423881f50e39) (w 0x1994369836f09f6 0x201422583c705d2 0x1e4418e86e10f0a 0x12fc33d809d02be)) (q (w 0x27603282ed01e2 0x1dec369836f0b35 0x1b841f682b902ae 0x1c7446f80950e06) (w 0x2b404e81930d72 0x12fc210864d05da 0x154c039409580ca 0x155443985730112))) (q (q (w 0x10b417a85b30b12 0x12c3d981f70fea 0x171c18d85cc8097 0x148423a84a111c2) (w 0xf8c39087cf0cc2 0xdbc3d9804b07d6 0x18dc360870f0da6 0x12e30286ad03ee)) (q (w 0x1d84191830b0055 0x13ec02587a505d2 0x52c09084bf0842 0x3c409480c7015a) (w 0x32434b81270e12 0x32c37083f70cf6 0x19404a814d0286 0x7c47d404b91de)))) (q (q (q (w 0x153407c40739066 0x1294381818d05e6 0x1b4c35c871d00e6 0x12c25f80f700be) (w 0xfdc33d814d0d5a 0x17e03280950286 0x19ac02f880f0d2d 0xec4429405f812a)) (q (w 0x12c02f86e1071a 0x108403280950286 0x106420d404b897e 0x126c2c082c080bf) (w 0x21ba032c1f104c2 0xbac1d0408984b6 0x17942c483f0812b 0x3360ba818e813b))) (q (q (w 0x3c613183d10ed5 0xf0204ec09d1171 0xa0415d40f98fae 0xd7c17887ae82cf) (w 0x63e1f1876882eb 0x7c626d83a50a41 0x7d60e284d10439 0x19fa10ac4070b95)) (q (w 0x1f1c33f421d86d6 0x8ee277867e8473 0x1b3212cc4f10cfd 0x19f20a8c92902a2) (w 0x12c1d182171032 0xdcc25184c88573 0x1b4c272871910d6 0x1bb410b83eb0cd2)))))))) (q (q (q (q (q (q (q (w 0xb5215dc605008a 0x1c843b286a70252 0xaea16ac66b056a 0x1be40a882d508c6) (w 0x8a415c8929003e 0x21540f081d70e06 0x19ec0dd82951076 0x19ac476871d042e)) (q (w 0x5443e9893082a3 0x1a5c10b866b0d72 0x22944a2822882a3 0x5b215cc6e1042e) (w 0x1a5c0a882b910c6 0xae61f587e282a3 0xad429887650e32 0x1b4c05986ed0176))) (q (q (w 0x54433d86b90e3a 0x20f215dc04b0c32 0x19ac1f582b30cae 0xace02586190176) (w 0x211216ac3ed0e95 0xbbc2e484c70942 0xc4c2ae8447030a 0x1dfc0d681ab118e)) (q (w 0x2bc14f860510d6 0x1c0c02680bb0cd6 0xdb402586191106 0x2be38c82b30e42) (w 0x2bc32683ed0985 0x5cc37c82bb106a 0x19ec36988830e06 0x1bb402586190176)))) (q (q (q (w 0x54435c871d0166 0x1c640bc8720815f 0x1d8427285770e06 0x12c30c867b015e) (w 0x1ae438e80b30dda 0x2cc376801502a2 0x18640a886b90e3a 0x2492057c04b0cf6)) (q (w 0x1632059c121018e 0x3f40e2889900be 0x1dd409f80ff0202 0x1ac05981450cbe) (w 0x92c051405f80da 0x22640e2858d071e 0x4dc03d807900ea 0x93c0e240a38cbe))) (q (q (w 0x4cc03c8899078a 0x1b4035865f00f6 0x142c06c858c8267 0x5ce382867e82a3) (w 0x123c35141ad84da 0x106444c41ad835a 0x6b2127c7d10497 0x1bec0a8868d015a)) (q (w 0x28c099813d049e 0x43c0a2806b00d2 0x102444c41ad80da 0x3542c642b387fe) (w 0x6b436c82bb81b6 0x4cc09e82b30dca 0x1b403581450146 0x2262051c10f00d2))))) (q (q (q (q (w 0x1842099c415081e 0x264378804f0756 0xb7c44c834d0336 0xe6c26f838f0722) (w 0xacc37281330db2 0x21ba0d6c0790cbe 0x2b435182df84ae 0x1bec03c81ad0272)) (q (w 0x924351868d0562 0xa4415082a50e6e 0x43c08b80a304ea 0x1b403581450cbe) (w 0x2341ad40a380d2 0x77c0f2803d011b 0x36c007813f060a 0x1fcc08e858d0202))) (q (q (w 0x1e40518069028a 0x4e206dc06d0266 0x4cc06d81110576 0x1e4034806d028a) (w 0x43e2eb868c81b7 0x54437d81178c22 0x1b9409c81b70166 0xf541ec81111132)) (q (w 0x14440f48194835b 0x76c04c419588aa 0x23c1ad41db86f6 0x65437d84bd03ce) (w 0x184434681db0dca 0x5440178039006e 0x1634007812d0166 0x51403c81ad0fe6)))) (q (q (q (w 0x40403680690146 0x236019808c8073 0x23401e834b0131 0x4fc0ef81e503b2) (w 0x1634080800f0072 0x5140d687f3023a 0x1e4051806900da 0x1a3201cc0db0db2)) (q (w 0x17c0a88611032a 0x5140ec81d70836 0x1bec36c807900d2 0xf543ff403d8dca) (w 0x184441b810e80bf 0x22e027808b0062 0x1e4045803d0131 0x93c37d80db0db2))) (q (q (w 0xd341ac82b30dca 0x514051805f1132 0x234a01ec03900da 0x175c30880b30f36) (w 0x163428583910d1a 0xacc37d86e5007a 0x36c36c8039049e 0x4f201cc06900da)) (q (w 0x22ba01ec2a50832 0x18442eb86d90206 0x4e415080b30d1a 0x22e07f865f0bea) (w 0x13c46983910b19 0x175c30880f30f36 0x197c15081350d1a 0x2cc0a88116809f)))))) (q (q (q (q (q (w 0x4cc36c804f026e 0x1b9401e86fb0116 0x71407f811d07b2 0x1a4035865f0072) (w 0x28c02f889900f6 0x1bc201cc06d028a 0x19dc0cf817908b6 0x1a3410982110dea)) (q (w 0x70436c86e5059a 0x19da01ec61104aa 0x84437886f502f2 0xdc04c845b0426) (w 0x1844346803d005e 0x95409b80b302a2 0x1b64372814501fe 0x4dc05683a6807b))) (q (q (w 0x163428580fd0d1a 0x2640f381850062 0x1b6401e81c50416 0xd641a683530df6) (w 0xf8412782b30266 0x17c44c807b00d2 0xa4403681450146 0x197c03580390d46)) (q (w 0xdc19f80988063 0x82c07e858d005e 0xc42fa813d027e 0x1ec01c86a30522) (w 0x51432f805f1132 0x28c034806d00d6 0xe63e888988063 0x1e408c826902e5)))) (q (q (q (w 0x3f401881450cbe 0xcf41a68898807b 0x46c39b83b9012e 0xf409c865f0232) (w 0xf607e8031028a 0x1b64048803f0245 0x354308885b0d1a 0x2cc098813501a6)) (q (w 0x197c13a803d015a 0x92a01ec031028a 0x1ec01c404f8772 0xf740a2804f027a) (w 0x46c16f82810df6 0x51405680d30d1a 0xe601e80fd0062 0x4ec1dc83dd1131))) (q (q (w 0x51407e813700f6 0xc40a280390236 0x226201cc03d01fa 0xd3408d83b9067a) (w 0x1e4101813d012e 0x197c01c86a304ce 0xf407e8031028a 0xc40a280fd0232)) (q (w 0xe6330867e8063 0x16aa01ec4ed0d45 0x3042c5404f80ae 0x1bd2027c04f00af) (w 0x1a638c805f89da 0x13bc369407b841a 0x23632c858a8117 0x162a047c9030e2d))))) (q (q (q (q (w 0x1f02048c0df01ae 0x20e433f40a38806 0x30614c867e8167 0x2102069c8c90cfd) (w 0x51c102818b04ce 0xe44071816c81ab 0x3ce025861881b7 0x1bb207fc34f0711)) (q (w 0x43e2778103808a 0x162a07fc34101fd 0xe4a08bc7a5119a 0x234a08dc4b90606) (w 0x23c4402411d871a 0x14f2091c761023a 0x248c322412d84c2 0x1bec09186d90f16))) (q (q (w 0x1912098c8db0a0a 0x34406486d90f16 0x236c28286fb0262 0x19dc40a86a303f2) (w 0x32646f84ed0c22 0x1ed41ec893f0cf9 0x13bc33f8131842e 0xf2099c8df11b6)) (q (w 0x206c40f4135902a 0x1ac40ce80d9102e 0x29c3aa4137842e 0x252406d80ad0fd6) (w 0x5b40e38083128a 0x21243da87b90bda 0x4dc2c5881f04ae 0x85c07488690a0a)))) (q (q (q (w 0x237c09a82b50ec2 0x1f9c46d81330192 0x326022823b11be 0x1fac0c286010355) (w 0x252405680e3047e 0x7342f68083128a 0x212449b87b502da 0x162c30a881f009a)) (q (w 0x13f435481370142 0x4c443484fb0a0a 0x1b3c10b8007102a 0x19e4340876105f6) (w 0x28646d88df0192 0x20ea064c2a91075 0x34409140db852a 0x13b433d412391b6))) (q (q (w 0x13433941318cee 0x138c3f283b28267 0x237c0984135848a 0x9141dc8516826f) (w 0xecc41287e50736 0x4ee1c684fb0f3a 0x48609080a111b6 0x236c09080d10f3d)) (q (w 0x37444986628243 0x23b4331413f8c12 0x1c09f80d110aa 0x19fc2778618827f) (w 0x48409188db027e 0x224414b81348243 0x28446d813b01ba 0x1e7420b85388247))))))) (q (q (q (q (q (q (w 0x5433f413589f6 0x236c09a813a827f 0x4ca091c1230142 0x25143da4133871a) (w 0x22c1b68132826b 0x48403481350cfe 0xbec46d81230122 0x1f1a045c1370ec2)) (q (w 0x24610b881f01b6 0x3e206dc0b505a9 0x24633f80070122 0x18ac0fc836d01e1) (w 0xa6a07cc6a30d8e 0x13b407c412187a2 0x3243b082e701f3 0x4c40038577042e))) (q (q (w 0x19342ae85988193 0xdb402680db0b4a 0x3cc35687610da6 0x15dc09880c90df2) (w 0x1dc433f80910516 0x28446d88df0116 0x13b4372408b80d2 0x284064c6ed0123)) (q (w 0xe6a045c7d70116 0x13b431540a1928e 0x4ce0fc887c8247 0x8aa09ac4790959) (w 0x207444041378436 0x199433f413b87a6 0x28605088d282a3 0x25600489470129)))) (q (q (q (w 0x3d2044c2770111 0x12e43e2417380ae 0x6762768644832b 0x1b940d6c4ed0205) (w 0x12e41a585b6838f 0x43c1d6867e83b3 0x237c003879f038e 0x76e01e86ac821f)) (q (w 0x2141c487fb01f5 0x212449b8003004a 0xd0c42b80a11066 0xe3428384a50ea2) (w 0x43c21088df0f0a 0x796065888e810b 0x8ec27d82850949 0xa343ae420391be))) (q (q (w 0x12c438420587e6 0x1e52101c2030417 0x39c07b42118ec2 0x21a4001807301f6) (w 0x8ec045822f094a 0x844186820311be 0x1864073c1db0416 0x39e073861109da)) (q (w 0x2820edc38f1299 0x138427184570972 0x21640a1862a8407 0xdb407d80f701e2) (w 0x19dc363807303f2 0x8bc3eb84a50dea 0x39c08788df0116 0x1dcc277867f0ec2))))) (q (q (q (q (w 0x84e113867e8423 0x5ca108c4ed0421 0x52e0a585b10b2e 0x20120b9c36d08a1) (w 0x13ec3b08539010a 0x43c21084ef0cfe 0x1dcc10880e7056a 0x39e37c80858fae)) (q (w 0x214073804b04b1 0x4f2042c0850c32 0xb5a03cc079055a 0x3f403c86f304d2) (w 0x46403586f281cf 0x2ec22740fd80f2 0x18ac1318338821f 0x17942c484ed0cee))) (q (q (w 0x18cc1318666827b 0xf414088e3027a 0x84625083d9027b 0x18ba113c4930535) (w 0x122438787070242 0x2e612f80b88477 0x23ea122c7450d45 0x162c124c39b127e)) (q (w 0x3e4356424b919a 0x97207cc66d0d52 0x93e38c86d306da 0x1f9c3ca82b900bd) (w 0x5409842558176 0xc46f867c84b3 0x92e1cd824b09c6 0x1c9434e874d0be1)))) (q (q (q (w 0x2304091425d8176 0x48e14085e50b12 0x2ec194425f8ede 0x1a7c131862684cf) (w 0x92e125867e84ef 0x156c142c3970a0d 0xe3409d428d84ae 0x2ec17c803c8277)) (q (w 0xcac21888b1062e 0x21421081030a4a 0xdc2148c28d0116 0x1a7435485f10926) (w 0x18040ff42958d46 0x141a0ffc0bb052a 0x107446f807d126e 0x8401281ff0136))) (q (q (w 0x214045839d05c6 0x24da0ffc8690b16 0x237c00e877d1092 0x7627c88690b16) (w 0x741ab807d0ebd 0x2446f808b045e 0x67a00ec8690b16 0x8bc188845b1092)) (q (w 0x97203ec4df0116 0x21243db82f90036 0x7403e83570efa 0x2ec10881ff09be) (w 0x2409d831701ca 0x1f9c14682910b16 0x3a4045822f10d2 0xf4c27c88df010a)))))) (q (q (q (q (q (w 0x10e421a83d907ae 0x40c292832b0862 0x4f419540098842 0x40c04584a10972) (w 0x1fc0b2401b8842 0x76220835b00ee 0x1f636c82670bf5 0x1fe01e828109da)) (q (w 0x97c01e413b86f6 0x4ec00e83e1027b 0x3a4045832b0fce 0x6c2108103010a) (w 0x4e4157419f860e 0x7641a8819b006e 0x94c12884d9086e 0x196c0ca8519003a))) (q (q (w 0x22c1178307033e 0x7600d808501d2 0x19da09cc2950cd9 0x1fac09c84ed00fa) (w 0x8ac1398737092a 0x13741718021004a 0xe743dc827504a6 0x8bc11081950a32)) (q (w 0x40c00380850116 0x162c46f801b0842 0x187200dc4f910d2 0xbe413b8263105a) (w 0x54c01e810f0246 0x1f9c09d844100fe 0x214045801b0656 0x6e210810311be)))) (q (q (q (w 0xf84203813d0655 0x237c045801d0036 0xf641eb83d309f2 0x2443484210206) (w 0x3e00788128013 0x21a400788d70011 0x2640a83d707a6 0x21200dc5d90dad)) (q (w 0x2bc048808b04aa 0x15dc195813511be 0x237c27680ae803b 0x1f9a012c0090dca) (w 0x2bc00e8025002a 0x7600488df010a 0xc542b9872d0a81 0x161c2d987190c66))) (q (q (w 0x1584436823b0b26 0x3e43d9855d0abe 0x1ad400a80bb01da 0x40a012c04d05f6) (w 0x1b9431486a1044e 0x1e5c04580250dd2 0x1562012c131010a 0xc469407d8602)) (q (w 0x2094451841501c2 0x9203fc38d0606 0x237c00e8009078e 0x71c05c8258804b) (w 0x9441a85230656 0x1d841258009078e 0x22c33f88df010a 0x1d741f088a2804b))))) (q (q (q (q (w 0x6c00a82e10606 0x22c04282810172 0x19b405c8014815f 0x22c46f8085015e) (w 0x71c41a85230656 0x5600e8009078e 0x2be122893300e1 0x190c02681f90bc1)) (q (w 0x19d436286e90d42 0x2be24c80af01c3 0x9c00d822b04d2 0x137c469839d10ae) (w 0x80c25c845709b2 0x13cc27b85390a12 0x1c46f80850116 0x9a4057801a81f3))) (q (q (w 0x9c1428857034e 0x21404584f3072e 0x21a4007847d000e 0x14e428488df078e) (w 0xf541ee8015003a 0x1de403840278012 0x138c173849901c2 0x20141ce801b09b6)) (q (w 0x237c0428539004e 0x21a400780070116 0x741ea83dd002a 0x1922013c3c70012) (w 0x19542d4863f0f76 0x146c24c827510ca 0x67412740af8972 0x18f2091c0bb1266)))) (q (q (q (w 0x48c34e86a90fd2 0x24cc31c41238176 0x4540db81230cda 0x1ee4171822b0226) (w 0x2bc26d84dd073a 0x6c1e380f908ba 0x21a400780270236 0x741ea83dd002a)) (q (w 0x21404588df0012 0x3e626e8792815f 0x3e2091c5190e92 0x195403840f989b6) (w 0x106407c851b04ea 0x1c05782690246 0x46c00d84b9078e 0xf74434800f004e))) (q (q (w 0x21446f800907aa 0xa9c09140718116 0x1c407084190a3e 0x22c08d84b90036) (w 0x3c00388df010a 0xf541ee801510d2 0x560138009003a 0x22c00d80b9038d)) (q (w 0x54195807f010a 0xf541ee8869001e 0x92c1e38009004a 0x214074808b045e) (w 0x263b0867f11be 0x1642007c013001d 0x22009c3e30796 0x13bc004401589e2)))))))))) (q (q (q (w 0x2400a86f88013 0x561be800e8013 0x6e32284050db1 0x1314265833705ed) (w 0x960fe82bc803b 0x1972013c4ed0089 0x19fa038c2870bba 0x203433f407f84da)) (q (w 0x22e06587f0810b 0xe72057c4190e9d 0xbf40f240b989b6 0x3e61c6884e81c3) (w 0x14e2091c3c9031d 0x1ca433f413588fe 0xcb420683088273 0x4f610d867e8277))) (q (q (w 0x19fc12484770735 0x66e2918820831f 0x19fa078c37301e1 0xaac11a419f903e) (w 0x766138867e836f 0x19fa0bec17d0cfd 0x8a433f41e5844a 0x6060c0867e83fb)) (w 0x19fa0ffc2650cfd 0x8b433f420384d6 0x86e395867e8423 0xbfc17f0cfd))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19949194611137382822494212),(3,163),(4,2040039),(6,34155954870293305093595158),(7,14631420108),(9,436899197472710678),(10,1013429776953229513),(11,153933305790469),(12,34155733401252737667211269),(13,1013432518416449566),(14,500914421643819640010615308132436888911916),(18,96718751551107552250159121),(19,16711950437),(20,232759023920552554471440326663),(21,123158994124956),(24,5866771761404971090020),(26,113260906021007),(28,1148555906574942260),(29,1035941177416278183),(30,12885925952),(32,1261055727171215367),(34,16711950460),(35,31433842382079911780335633),(36,31435023117833409453539345),(37,12147957884),(39,7416311780993062330500),(43,716156463525970052),(47,16107151472),(49,720660057850888208),(50,4612140932571649646633),(52,1966192),(56,4685981958109330374687),(57,12147826821),(60,77077212143019243320066193),(61,16711688304),(62,1265581318641999894),(63,106115556941876),(65,11275640973),(66,103364831682612),(68,562985691509088278),(69,118210453299353),(70,87971199074436),(71,16644964464),(72,15033409632),(73,62870046294216368882516103),(74,119860593139845),(78,38386973832963681350393873),(79,28412155085388391460806675),(80,115462546981021),(81,633902378027459205012183679138),(82,14942159953224739758086),(83,900803498021822473),(84,1843324),(85,2398324448454548594696),(87,77076658808251026444042385),(89,77380144655275139454468148),(91,1148536116574019785),(92,2056388),(94,68623545472857121149529425114755809284),(96,77077913330981370321977396),(100,1835104),(102,37782769078483210838540293),(105,106115154288692),(106,72845898068465885713260701),(109,29319661219451688064376857),(112,968387732828315801),(115,5172564149018489470253818430251153),(117,3837386685925652897799),(120,37783101264002721272537105),(121,12147720216),(124,1761485),(126,42373645526096368761749254912433406097),(127,8855513638850856026253),(129,16711123040),(132,995397782834733202),(135,963857185367072791),(139,14765596806),(141,1153061707843297487),(142,14430044292),(143,8117436686677363105945),(144,37783101313559910500605981),(145,563003285842878534),(150,123617277219031559224901678),(151,8228238736214193266828),(152,1376296),(153,111225787599531549271793705),(154,77682855977753784281014464),(155,103366241058963),(156,104465886789684),(157,1148544363515273416),(158,12013690932),(159,436896446344929305),(165,10671562897),(168,9482513769126442344500),(174,77077913344508114605678737),(179,1441221704109490231),(180,255046176052570540550318596104),(182,139650259132566),(183,77077913330979720920457388),(184,15532901661179784798246),(185,34155733464316877956636703),(186,31435650401716857226207240),(187,89464348029149190027550728),(188,314470925933356879279032705049),(189,1585335794821341201),(190,95119098552372),(191,92919806599220),(192,95118292983860),(193,94569275629700),(197,1085473625552068770),(199,14765326388),(201,1008912431551160473),(202,9445881510652964102334),(205,9408961006404130816159),(206,10604224542),(207,12617965620),(208,1035923583082487942),(209,1035927981128999046),(211,16845807780),(212,26296830094017161244958745),(213,31433842382079911780335624),(214,16710934624),(215,77380144799411770892746909),(216,4685981958111478079561),(219,1153061707037728927),(220,29233489743258859057703015209929316687933861994518),(223,31132238211059700178690070),(225,1148550411701723343),(226,102266259734690),(227,16711942240),(229,9445881521099398168751),(230,864796143963750556),(234,9445881521099398504638),(236,103915459944500),(237,1794205),(241,2398355985748178894870),(242,103366039732276),(246,1441187619047596049),(247,122113314206249757130022941),(248,103372566488501108851007558),(249,1441220604597739537),(250,77077359874610465344946338),(254,11946721332),(255,106115557187636),(257,106115557072948),(258,572010485164466207),(259,71939277553794800009076881),(261,1253500),(262,16712081601),(264,12617809972),(265,12617924660),(266,9445881516150522241184),(269,103365435498548),(270,9408924951215812640820),(273,257520848090887012944982867976),(275,37783101282031964329943069),(280,1022571721747150195295640870967),(281,2398355982998929981462),(282,1153061707037786271),(283,170437120548886),(284,869298643609600052),(285,8855139775752836751401),(291,1130507972356915350),(292,14765432965),(308,851279847053607069),(311,9445881521098324426911),(315,7896071240446439505981),(316,1441220604597854239),(317,14905541226988472623148),(321,53171655395067583412431608611286155295),(324,983009019209995691254937231378),(325,1753174),(327,869299743725289634),(329,1148524020670759074),(338,1148522919883980959),(351,1585320400450560031),(353,869299743725363377),(360,9445602263833949544608),(361,77077913200374231879385247),(364,3579082725447514112020),(365,887298196832829572),(366,7342628397935618048132),(370,71115989949248703876587916558055432221),(371,815249400767201437),(380,571992890830938134),(391,99136086636478846428848196),(393,31435023117833409453539336),(394,106397573658627413568462856),(395,14362320982),(399,1884387),(400,15053020595190753755202),(401,123160135065756),(402,11437553330685045162015),(403,1008928926440464542),(405,2080894),(407,9445602259983846375440),(408,1144031963700273247),(409,936859236700397701),(410,17046683773),(413,105015844151461),(420,13577312604388730724400),(432,4169428084752130891798),(433,1585320401457242129),(435,89466598545441380863647761),(453,4685981958109330391088),(458,968373436022988947),(468,1589827299149684758),(469,38387195238940657437827097),(471,4685981958109330333737),(472,120410952949910),(474,1261055726500126728),(477,1010196854899879905402200621122),(478,29319661214948087363190792),(480,1144051210657726656),(481,53198639737299335484866695),(493,58488567378209363114513462012817031212),(498,62871559003799854209179781),(499,17614238573113873849913672600012554271),(506,15089828501747556081668),(512,9445818456958974943392),(521,72846082535908821832040607),(527,9371954918371362455710),(530,12987016787982040137801),(533,2535581007550171788198699187175453),(541,1153045214564843725),(545,1153054010859167904),(548,4685968447312595968073),(553,1148554809277931677),(556,62569327548896197049720968),(559,110513066672275),(569,136347026006057),(574,109963310858372),(579,1117020816129196073),(582,1080995317645164718),(584,272377942209160293484603949078),(587,309519165997544756919495245870),(588,1148555357825917087),(595,99135717629532080812924953),(596,1720444883556900943),(598,136905372795073),(599,13503584177088541343790),(600,311994441502579288907440308268),(605,1843419),(615,9408924973208125710498),(617,15436062822),(626,136905372541121),(639,1117016417478754424),(642,17114800353),(643,115462144229557),(647,572008833883758614),(649,77077322904563873509294233),(669,631424987049895369756034728126),(671,1261030437330010129),(672,14942340130748496445506),(673,1884262),(674,262470492037476332793191841836),(677,31435871731111196889497625),(678,314467903397401870129397424169),(679,11843318661460032880688),(680,14430052485),(687,3514649),(688,3547417),(689,140204444623080),(690,3800421132485601181704),(691,3547423),(694,3481897),(695,9408924968811890991249),(698,8265145769249180598430),(699,17114800321),(700,123705931047065),(701,1261048029516054545),(702,3547447),(708,3547457),(709,9798992004),(711,100617260572807),(713,3481929),(714,3514697),(716,10331000939525630533640),(718,819741999438700567),(719,1144051209583722609),(721,9150296695277598482455),(722,1052283189273656539128162230280),(727,3514721),(736,9408875428115404546150),(737,62569327476838052316414088),(740,3481969),(741,9445818456959444705440),(743,12987070839973862776861),(747,4685909891719199383577),(749,1157562001888608320),(751,42540468476322859470383818767812706438),(756,725163654659670032),(757,1153045213423935648),(762,67102393593621030745907342),(783,7268841412844082880644),(785,1860034479222349855),(792,995348850271772694),(807,1148550410023739551),(808,1148522921024938140),(809,1335348),(810,29319845718411576177057817),(811,69824827285535),(812,10738671751),(817,105565398671510),(824,103366375415972),(831,1474612),(844,140202833797270),(856,104465887043719),(858,67),(859,1015929),(860,121),(861,1148550411231920335),(865,4685936901222000156713),(889,77075699505508196780597405),(895,1080990367828746281),(902,1589840495034294366),(904,1265568126448885833),(905,118210789040263),(906,13208364209366676987945),(915,118209782268051),(918,563003285842878486),(919,1153045214363123871),(920,3468379737509561810952),(921,3579060201952221798408),(923,105016045478050),(924,3383639),(926,3383607),(927,61964864567030738534408327),(928,1261055728110739476),(929,108314513285254),(930,1157494381520658496),(931,1720444884228038718),(932,1153061708313116883),(936,140202162249881),(937,3383679),(939,16845971589),(945,9445881516150320775343),(946,1157494381789249600),(947,1148518522240098454),(948,436900847076171846),(952,53),(953,10201571352),(955,13208332683068834390054),(957,16711753897),(959,10330568524684251570193),(960,12617949331),(961,7933005284632488460420),(962,1802455),(963,13758963869),(964,1148522920622260386),(966,3383655),(970,13422796872),(971,1638472),(972,227052842434582),(974,14899929238),(975,1245208),(976,436899747228737567),(977,140204443664480),(978,14765596805),(979,4685981958111276752969),(980,3449161),(981,1040432131183157383),(982,31435650392705809278091272),(984,123709488029855),(985,436896997912944662),(986,12282405028),(988,14094500005),(989,1585329197751697481),(990,1148550411634614491),(992,77380661380303427321823394),(993,1585329197751713809),(996,13208364209366677250121),(997,34156139369260889183748144),(998,1157565308677881968),(1000,140202430685341),(1001,12148162733),(1002,108202661339699891323461673),(1004,9445881516150522241214),(1005,56829324605287432133439569433671221335),(1006,2629913),(1008,11437373174605322436639),(1014,1261048030589820950),(1015,1855551772463710237),(1020,137454121574547),(1022,110511657263237),(1024,110512261300377),(1025,1441187618913329169),(1026,1761476),(1027,1148518522441425049),(1028,89464347903039054343880729),(1032,9445881514501254660255),(1034,16711950529),(1036,963857191877664901),(1041,14430027926),(1042,118211594543254),(1043,702640713217318928),(1045,140204444623049),(1047,314470925970277389024216006687),(1048,1153045214363574432),(1055,1148524020133961863),(1058,77380661366797577248817318),(1059,9445881521095975510191),(1060,105565801275548),(1061,6715326495144419672197),(1062,7896021713497137275014),(1064,12214837302),(1065,123159933763740),(1068,963870386419851397),(1070,4685864843627962171423),(1071,140202162643094),(1072,1589827299619561545),(1073,1148524020133961878),(1074,1860034479021023257),(1075,9408924975956904779938),(1076,1638547),(1079,292768064666525718),(1082,819740898450972726),(1084,1035913683047817277),(1085,140204444549345),(1088,119860861976776),(1089,3800421132487614603289),(1090,16712081633),(1091,1585320401323122719),(1092,1441214007528095785),(1094,136904768757953),(1098,1261038134314082312),(1099,17046683769),(1101,1720413),(1102,16644022392),(1103,2031736),(1104,248),(1107,108312969494662),(1108,139654620758117),(1110,1441187618577842207),(1113,991332),(1114,15101255837),(1115,1035949974515990728),(1116,14093884482798926438455),(1117,572008834085142588),(1118,1860034478551121945),(1119,2031741),(1122,9445881507354093740240),(1125,16643981413),(1126,1802387),(1127,17114800369),(1128,8191322752610303459480),(1129,14094499972),(1130,123708011389064),(1132,11437553330685716389913),(1138,16712081609),(1140,968389381894381703),(1143,2031740),(1144,108312164221061),(1145,9408663734191356371094),(1147,31133418915280303409061913),(1148,1860056472676524126),(1150,1148550411231420573),(1151,16644833376),(1152,136354475253856),(1153,16107118704),(1154,9408924972110761615519),(1156,100617462005910),(1159,11806335077677747380245),(1161,1585329197751574557),(1164,10738671639),(1165,9445881516150320652447),(1166,8486511133003174191143),(1167,53199193144132843315757192),(1168,3210026233039891406868),(1171,9408956494009484279928),(1173,53171412006152339592386521244270780445),(1174,1441187618577834025),(1175,53198602834803988945272968),(1178,1585335794821341257),(1183,14765301893),(1184,34155954870289455863029782),(1186,14429757573),(1187,121509860581509),(1189,1605779)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743073,get4 s2743073 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743073 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x19fa10bc2170cfd 0x19c433f42198432 0x896134867e8443 0x19fa114c7b50cfd) (w 0x201c33f422b90c6 0x9163e9867e845b 0x19fa0e6c1cd0cfd 0x117c33f424b909a)) (q (w 0x946173867e849f 0x19fa129c6b10cfd 0x1d0c33f4255865e 0x976161867e84b3) (w 0x19fa12fc3950cfd 0x144c33f41938326 0x47e08f867e84cb 0x19fa133c9090cfd))) (q (q (w 0x5bc33f416d82da 0x9a6379867e82df 0x19fa135c7810cfd 0x104c33f426d8b32) (w 0xa16283867e84e3 0x19fa143c83f0cfd 0x12c33f428d8cc6 0x69e0d3867e8097)) (q (w 0x19fa039c0730cfd 0x4dc33f40f381e6 0x39e073867e826f 0x19fa07ec0fd0cfd) (w 0x92433f429188fa 0xf541ee800e8493 0xa5e022871c852b 0x41200ac3750029)))) (q (q (q (w 0xb240f34105877e 0x7060e082730ca2 0x892096c25b0259 0x1ff203cc0fd00f2) (w 0xe3405b40fd82c6 0x5260a481ae816f 0x13e3fe804f01e9 0xb1c29041af829a)) (q (w 0x216407a42258a32 0x1ae427d86de84b7 0x9ce36e869f0a56 0x8ca138c15504e1) (w 0x12a14cc18d017e 0x43c344429b89ce 0x14ac0e5410f8b3a 0xa8629487d88397))) (q (q (w 0xa32153c0051095 0x8a449f83a10c3e 0xf6c15f83e6855b 0x7fc082825e855f) (w 0x194c12c82db00fe 0x22e04588050f0a 0x33c07b80331045 0x4f609e81fc8067)) (q (w 0x1a4c32482050e35 0xac602a858a83ff 0x1bda019c0330115 0x13b4025408b8536) (w 0x544402408b8116 0xa2c045803309f6 0x22e44e804a8067 0x84a042c14d0109))))) (q (q (q (q (w 0x211c167414d89ba 0x10aa0a8c293038a 0xdcc0fd804b0926 0x18d430186f708e6) (w 0x864168815902be 0xcc042864b07da 0x15dc0c981310dd6 0x57e108816b04ca)) (q (w 0x42608c8109023d 0x15dc0af889d0ec9 0x4661098509056a 0x12cc380818d0921) (w 0x15d41cd411f8942 0x47c11284d5069a 0x5f413a86f70262 0x2fc0a882cf03a2))) (q (q (w 0x1a5410e852b0316 0xe8c042864b0e2e 0x5ac132814d0066 0x86427181190422) (w 0xa6c2bb8213042e 0x18cc1e881fe8233 0x138c142411f8dd2 0x24269414d8426)) (q (w 0x57e0c6882e82a3 0x13b4233868d0c8a 0x5440a6877b0262 0x47c195889d0066) (w 0x139c0cf804b0232 0x86c046416b8096 0x422046c26b02b2 0x20e0ac82110106)))) (q (q (q (w 0x84c1358219011a 0x92c109408d82d6 0xcc1d1865901ea 0x236042808d02c6) (w 0x196407d801f0b15 0x190c32b868a8213 0x18d41e8820482b3 0x139c0b5c6950c96)) (q (w 0xcc0ac86ee83f7 0x86404181fa82b3 0x5640c9826b0426 0x2340a684e5010a) (w 0x67c08c832b0232 0x86410940838096 0x20c0b1853505a2 0x9c2041c211011a))) (q (q (w 0x93c2c540858ca6 0x58c400865901fa 0x1cc32c8066811b 0x3f6046816311aa) (w 0x3f446a80590521 0x1cc1584059811a 0x16404688d510d2 0x192c1e887a080b3)) (q (w 0x57a046c6950c6a 0x13ec45f40fd88ce 0x5ac38f41198096 0x1642848158829b) (w 0x1bbc293890082b3 0x12c02c811902b2 0x58e02c819282b3 0xcc293829b0119)))))) (q (q (q (q (q (w 0x20c08c804b00fe 0x57c343408d82b2 0x130437f80630d92 0x57c1b6822282bf) (w 0x19c171832b010e 0xf1c127894b0dfe 0x96c0c7858b007e 0x64c098865901f6)) (q (w 0xe8c0ac83310596 0x130429b80090066 0x20c046811900b2 0x47c298814c8067) (w 0x20c025807f0066 0x2340ac811900b2 0x19a019c04b09ce 0x52c32c80fb00e6))) (q (q (w 0xcc04182cb035e 0x422019c1630232 0x13ec09c82cb0186 0x80c329828f0452) (w 0xa6c04580330106 0x12e02a81308067 0x82a02ac2170f55 0x1e6202cc03309de)) (q (w 0x2436d4067817e 0x10644a3812e8107 0x22e061828c810f 0x942046c4e701e5) (w 0xfe43d340c3800e 0x46629488c48213 0x22da08fc77b0261 0x51439f412f8012)))) (q (q (q (w 0x1600280308273 0x28a018c29d0395 0x122c25840a38a52 0x566004853a829b) (w 0x39a0afc3e902e9 0xcc15640118022 0x1e60a2807881cf 0x4c20b1c1bb0381)) (q (w 0x824098416b8902 0x5f60be813082eb 0x4c20c7c4830261 0x18409841938402) (w 0x17602e813080c3 0x4c2028c0510261 0x644098417f82fe 0x6be0d981308323))) (q (q (w 0x4c20cbc1970261 0x6940d14131836a 0x6860d281a08347 0x12120c1c1a50305) (w 0xf2444341a5834a 0x38e09480e28367 0x18ac32280050bf5 0x69c24c8268800b)) (q (w 0x2437e41a78302 0x168c39841b58e16 0x25a0e0c3e10816 0x15a016c09b005a) (w 0x15dc3504057818e 0xe442c7858a812f 0x68411f409b89c6 0x67c2c781cd1092))))) (q (q (q (q (w 0x13f2063c033042e 0x7ee10681cb834a 0x1ee20ffc17f0421 0x162a04dc2290136) (w 0x8a2100c2dd0e26 0x7e40df4203928a 0x860108804840b 0x1c9c12081df0341)) (q (w 0x3ea0efc21f01ae 0x4f42c5420980ba 0x12e025805d035e 0x5d403580510785) (w 0x4f60b5856280a3 0x1a5a0bac40d10a5 0x135a0d7c7031106 0x8361bc84b5090e))) (q (q (w 0x86e1e983fd087d 0x135210fc379001d 0xe62111c381093a 0xf5c1c084d5068a) (w 0x140c00780070316 0x1ef40ea819509b6 0x110c007418b8966 0x3a0cac4011062)) (q (w 0x52112c72f0812 0x56220843d07a6 0x37e0cb80df04cd 0x2640368077001d) (w 0x8d4007406d805a 0x4c203bc5290542 0xaba11ec23d0e6e 0x40403c4241926a)))) (q (q (q (w 0x140400741018822 0x100c29482a10a3a 0x1a8c01986108497 0x93e1f483628067) (w 0x94625082751021 0xde01d8037076d 0x41a01dc4eb0119 0x2202046c1410016)) (q (w 0x1d4c25441078a02 0xd7c1f7842d0b52 0x136c01b824684b7 0x3740cd851d0bbe) (w 0xde29180090556 0xda06ec0090395 0x69427b4037882e 0x2400581de8337))) (q (q (w 0xdec1c1800e8017 0x3c3de813a8397 0x46435d83850702 0x77e0c9891e8233) (w 0x3a123c3690a89 0x1c14942658762 0x71600381c484cf 0x2ca11cc0070471)) (q (w 0x1c3c440b3800e 0xa46003886684e3 0x872060c0070181 0x1c147421d800e) (w 0x9a60038268851f 0xa92149c007099d 0x1c39b429b800e 0xa9600387c0853b))))))) (q (q (q (q (q (q (w 0x3520fac00703e9 0x1c05140d5800e 0x1e600380788147 0x1e0a156c0070af1) (w 0x1c07342af800e 0x806003820081cf 0x69a11ec0070479 0x1c08041a7800e)) (q (w 0x119423586f0800f 0x5ae0b584fc8203 0x234c44082a710bd 0xa9e004813b071a) (w 0xb02158c8610859 0x52403b42b38a9e 0x14fa0a4c5290556 0x35215cc8030fba))) (q (q (w 0x356169864f052a 0x52215dc3d10ed1 0x63c27b41498816 0x1d4c1188746831f) (w 0x14cc0c742318946 0x1b407f81e6831f 0x17d40e2819303be 0x14403a81450536)) (q (w 0xddc0074051828a 0x3fe1b682b080eb 0x1eb206cc0d90b15 0x3a0efc3cd06ca) (w 0x110c39782250b96 0xac600486f083cf 0x20420c8c191047d 0x1b8a15ec52d053e)))) (q (q (q (w 0xe0410f427384e6 0x1d61bf8074843f 0x5600a85eb0449 0xf942c5805300d9) (w 0x8961e683ba80db 0x1b200ac1550029 0x384132406d80ea 0x85400740e18196)) (q (w 0x14a40a7872f0886 0x44608885c282ab 0x854221821b001d 0x6243bb42158a52) (w 0x5841c382148313 0x346068816c8437 0xb642af83cf05c9 0x1a1a132c0bb0e82))) (q (q (w 0xafe36486c50756 0x1b0a03ec07d0fd9 0x2fc4a042c184c6 0x8de39e82368587) (w 0x342164c3a90b9d 0x25c37740d18ee2 0x183c2f48062812f 0x18e0c6854d064a)) (q (w 0x17f40ab89190a1d 0x2408580630c26 0x15f41f5809d0502 0x1892031c8b90bca) (w 0x59a04ec54d0582 0x1624031809d10f2 0x18e00488b90bca 0x222421482610039))))) (q (q (q (q (w 0x22f42bf85a90b8a 0x9f424b81f9031a 0x7605d8361040a 0x108c112812d0565) (w 0x22ec066827a813b 0x150419083f5025a 0x48c0ef87310956 0x1341f5844904b6)) (q (w 0x23a2066c46905e6 0x162a091c58b055e 0x9a2029c05300b6 0x1ac17f820703ba) (w 0x14c09c8093001e 0x16e3b881450022 0x792035c77103b1 0x1dc40fe40938ee2))) (q (q (w 0x4e63b88180825b 0x8420abc7710425 0x1dc410b41678ee2 0x7663b882188303) (w 0x8a20eec7710441 0x1dc40cf41df8ee2 0x7963b88238833f 0x8b20fec7710455)) (q (w 0x1dc405942058ee2 0x8463b882448167 0xe20e6c7710399 0x1dc406040398ee2) (w 0x63b880008183 0x30a09fc771027d 0x1dc412940c38ee2 0x85e3b882548427)))) (q (q (q (w 0x96210cc7710439 0x1dc412e421d8ee2 0x8963b8825e8443 0x5ba0b6c77102d9) (w 0x1dc4134416f8ee2 0x8ae3b8826a8453 0xa12116c77104d9 0x1dc414342398ee2)) (q (w 0x94e3b8828c848b 0x3ca039c77100e5 0x1dc409b40f38ee2 0x34e3b880d2826f) (w 0x92203cc77100f1 0x1dc403f42498ee2 0x463b8801080ff 0x152042c7710109))) (q (q (w 0x1dc40bf40558ee2 0x39e3b880e682ff 0x26a0bec77102f9 0x1dc4025409b8ee2) (w 0x7fe3b881fe8097 0x31a045c7710115 0x1dc40d340c78ee2 0x37e3b880de834f)) (q (w 0xca101c7710405 0x1dc400340338ee2 0x9560558642800f 0x96636f88830da1) (w 0x1b7a081c1030e39 0x21240d040838106 0x9340c1813684b7 0x1e141128105037a)))))) (q (q (q (q (q (w 0x23c407088d2820b 0xe3440280f90196 0x3860bf812c8197 0x3842c580d704a5) (w 0x82206bc18101be 0x31410e858b022a 0xe3414a8825019e 0x3ca062c8050f0a)) (q (w 0x37e37b80cf89da 0xca09bc1ff0b15 0x5fc2c5420989d2 0xf040b588a0843b) (w 0x4ba0b5c8a10a12 0x472097c7850646 0x1fc11581370006 0x4de450816b023e))) (q (q (w 0x1e141e3870d0849 0x1e5c2a1812f07c2 0x5ac03d811f0012 0x22840e381371142) (w 0x4d427e41378516 0x228409ac50909f6 0x3ec08a8238844b 0x47409f80210c1e)) (q (w 0xe3409b839b044a 0x181c160860a8457 0x4fc30680f30c26 0x228403d8224849b) (w 0x82c160868684bb 0x189409f860f01a2 0x8ac12e869d0d92 0x2284004850900f6)))) (q (q (q (w 0xbe430540d1826e 0x45407d813f0c1a 0x2094056823904ae 0x47405082030042) (w 0xc341c681370736 0xc8c20f402181a2 0x802050c0cb0f0a 0x9340c080cb8406)) (q (w 0x24284812f0142 0x844508869026e 0xc340fd80d1061a 0x4dc450800901a2) (w 0x60400580ca8043 0x8601080c88017 0x28626085090781 0xca010c8a10042))) (q (q (w 0x8415a813f019e 0xa2c45081c7026e 0x1b1c17982ba8043 0x32e27686f10c56) (w 0x18c2027c143009d 0x3461d080f7015a 0x4563fe81150491 0x1c6208ec2110305)) (q (w 0x1f415f413791ca 0x1f6010822f0176 0x13432687110459 0x1c0c34b86d311ee) (w 0x4dc03e800907d6 0x240b5802101e6 0x8203ec6ad1142 0x1cc068406380c6))))) (q (q (q (q (w 0x77c2c7809b114e 0x1dcc43488510302 0x841f5822500c6 0x18e03e88a102d6) (w 0x1a1c34880cd0d1d 0x32a039c5d70d6a 0x17cc066409b87d6 0x24bc2fb85ff0bfa)) (q (w 0x9d411f81d703c2 0x2064011801f0572 0x95c0c180ad1176 0x30c0ab821102da) (w 0x1cc0c0809b03be 0x142403180e9026a 0x5ac01083eb0746 0xf403e88a10012))) (q (q (w 0x138c469401f80fa 0x7c03d88a080c7 0x47c0d886c6803f 0x7a039c0090de2) (w 0x1ca03dc8a10142 0x47c369407389da 0x1f40d8870280fb 0x7c01088ef0012)) (q (w 0x26c0bc87028137 0x7c47780f30012 0x73c01640a18042 0xb1414782c703ba) (w 0x23342c582130442 0x209c1ae83c70f4a 0x16a43e1842d0852 0x34c47c84fb034a)))) (q (q (q (w 0xfac381869709fa 0x23bc05080090982 0x1ec00f80210136 0xca04dc8bf005b) (w 0x5e426940a189da 0xad4050800900e6 0x23e43f7862a80e7 0xfac34686f101a6)) (q (w 0x26c004807309da 0x1ec00f8021005a 0x1b9427686ed003f 0x22cc37b401f803e) (w 0x8600f86f5110a 0x3d407d805d00ad 0x1762748020805b 0x82039c297003d))) (q (q (w 0x53c0164027804e 0x1ee08e812c805b 0x8602e88cb0041 0x17635580590c2d) (w 0x860108027003d 0x84c11f825b02ad 0x7a013c1810012 0x1adc039409b902a)) (q (w 0x2274065c4e700e7 0xad406b40cd80e6 0x35e022801e81a3 0x18ac378826300e1) (w 0x7c45a84ed0042 0x1c606680d70012 0x1e7413180ad05f1 0x22d4346801b0c56)))))))) (q (q (q (q (q (q (q (w 0x33406b84ed003e 0xebc378401b80e2 0x342038c0210d1a 0x6e066801b0016) (w 0x6c36c84ed0dc2 0x1bdc40a86a28037 0x32c00f801b09da 0x24038401b80e6)) (q (w 0x262038c6b90dee 0x1bc0b081cb00c2 0x9409281e90bf6 0x98c1fc80bf10ba) (w 0x12ec016862b0c8a 0x159c2c4801b055a 0x7c02287470bca 0x1ae437b80090de2))) (q (q (w 0x1842012c0210502 0x17942be802511b2 0xa0437880710e8e 0x8437b868d0012) (w 0x40c27686b90036 0x9600f84210d72 0x1ca016c0a100e5 0x15ea030c025007a)) (q (w 0x191411882170ab2 0x84363810905e6 0x1174276801b0176 0x1840c78533111a) (w 0x334016801f00e6 0x2403984d3004a 0x960398851019a 0x8437880fd0c89)))) (q (q (q (w 0x69400a84ed0036 0x14cc01084c1111a 0x334004801f00c2 0x1a3200ac02500e6) (w 0x108400a8695035a 0x191200ac6b9003e 0x8437886c70212 0x13b406680090036)) (q (w 0x6e03980cd023e 0x47c0b6886901b1 0x3340c0850901c2 0x77a00dc01b002a) (w 0x95c444858302e2 0x9d411f8185033e 0x7e40c084670716 0x134c00a801b0042))) (q (q (w 0x5603980cd0012 0x5401e809b0199 0x7fc031401580e6 0x7c41cf401b82ae) (w 0x10bc25082e3078e 0x1ea42d787c9061e 0x160c2c387390f1a 0x7e179836d0afe)) (q (w 0x188c490857f121d 0x2010c27f0caa 0x24842ac809f002e 0x2ec1f680210c46) (w 0x2941b48264802f 0xf7a010c1ef1256 0x3e406287850276 0xb614a8784804b))))) (q (q (q (q (w 0x7b201ec26110dd 0xe43fc406184fa 0xaa40c8406f8b16 0x8f40ee40718302) (w 0x8fc017827102fa 0x30c03781970486 0xbe038818101c2 0xb2037c015112d)) (q (w 0xa444a402d816e 0xfb400b86230ab2 0x15f42b081b8802f 0xa605d85b30b12) (w 0x13f2038c0150655 0x94145404b8096 0x9608f85050012 0x92429083230919))) (q (q (w 0x15c09380391092 0x3432283e10286 0x1a3436386f50586 0x32427680ad056a) (w 0x9426980090a0a 0x47c00d80fb01e6 0x2284038813d0012 0x36450804b01ee)) (q (w 0x234c42981a71101 0xe3409d82a70f72 0xe8424c82948037 0x343cf40258172) (w 0xe603e88a0801b 0x6a025c7cd09f5 0x108400dc0e90012 0x7240c981c480af)))) (q (q (q (w 0x4b40b3813103b2 0x144008858a80e7 0x8431b8007028a 0x5f40bf829b003e) (w 0x1c3c37c842100e6 0x5cc32687b301d6 0x1ad407f83e307c2 0x152c0c28313007e)) (q (w 0x1c0c17980490c0a 0x1b8405d80090202 0x12c1b6869700ae 0x34450813d023e) (w 0x1c43d1803900e2 0x47c3ca401f9142 0x6a01cc01f1142 0x340388421061a))) (q (q (w 0x7a00dc0391142 0x87200dc01b062e 0x17ec01f807300a2 0xc4c1f08185000a) (w 0x3fc3e8854b0092 0x4f4378864505e6 0x240808421061a 0x1608580bb06da)) (q (w 0x12024c4ed003d 0x1c409e805f09da 0xe435a80171142 0x16006801f0036) (w 0x12437882c90c55 0xe400f88a10012 0x6c002800d0176 0x2284038813d00be)))))) (q (q (q (q (q (w 0x1600f8851003e 0x1c400285050121 0x1c2002c01f1142 0x2418f82b5005e) (w 0x13ea002c0051142 0x5400288a10bb6 0x1600286a309da 0x1c400285771141)) (q (w 0x1c6c47288a8800b 0x3600a86fb0daa 0x6e03f814701a9 0x15443a881050245) (w 0x7e002838d005a 0xbe002827f0531 0x67c063811500f5 0x12609f80048073))) (q (q (w 0x1840f9824f0a89 0x2ec396808902f6 0x15842d9855f0b0e 0x34415889e8097) (w 0x1b402d858a801b 0x1ae4006806880a3 0xba40128818801b 0x604061807b04a6)) (q (w 0x343cb4025800a 0x8c0438818801b 0x1ec12982a90ec6 0x60429181df0186) (w 0x74c0494023800a 0x1202bc4d503a2 0x233c06f405f925a 0x1a620b812e80c3)))) (q (q (q (w 0x18603886b900c1 0x18e002806300f5 0x55c04081130281 0x106414d816f0452) (w 0x92404a813901ca 0x21a40ed80630006 0x1a5400b864a80c7 0x1b6002813f0d6a)) (q (w 0x4fc00b88830c8d 0x15943474073800a 0x1674036800900e6 0x1ad4006804d027e) (w 0x2448e406d800a 0x1b434586eb04aa 0x1b6002800d009a 0x5dc18a805f0a89))) (q (q (w 0x15b42c985870b66 0x15742af856108e2 0x22439681b50de2 0x2ec44187ed077a) (w 0x2144002813f009a 0x18a02fc009035e 0x3a4186813f0746 0x71c3754063800a)) (q (w 0x18435c806d00c6 0x1b2031c00d00e2 0x227a036c0610d72 0x1435a813f00be) (w 0x1b9c44186d680bf 0x1a2c375800900d2 0x1ae4031806d00be 0x184038800d061a))))) (q (q (q (q (w 0x7ac141405f800a 0x5dc13c81b30482 0xd942b685870b66 0x57c2ae855f0ac2) (w 0x1c7423883b501b6 0x1c2c37b86bd0c96 0x18e002813f009a 0x8c034c1cd004d)) (q (w 0x60407482b500c6 0x18e002813f0746 0x18e03188cf0dd5 0x227c036c023004d) (w 0x3a415a813f0746 0x1ce00280630556 0x1cc375803700d9 0x17c35c80630556))) (q (q (w 0xc3415a806101d2 0xde0028071001a 0x1c410488cf00b9 0x9d4422405f806e) (w 0x15640338865030a 0x1ccc25980ed05de 0x1aac32587010a56 0xe8c087869504b2)) (q (w 0x23dc3474061800a 0x220c26940638c76 0x240028063000a 0x14186804d00c2) (w 0xc340308009035e 0x214a030c005009a 0x6c0ea823509b6 0x1aac380852b053e)))) (q (q (q (w 0x1241d1869504b2 0x220c3524063800a 0x1ea033c0050d0a 0x4ac0b181a30006) (w 0x12dc018891b09ba 0x6c14982cf03ca 0x19c10c84ad053e 0x18403180090a46)) (q (w 0x1435c830d0092 0xc04b86ea8007 0x1c4006805f0d72 0x302001c015006e) (w 0x6e1c680d302ea 0x1aac005c00b0009 0x21a4071401b8036 0x914060852b0166))) (q (q (w 0xc600d86ab03fa 0x1a2011c0d30045 0x1ea024c0050302 0x1240fe80619032) (w 0x126002818101d2 0x9c06081290431 0x140c082ab0ece 0x6c01880230092)) (q (w 0xc02f80e90d72 0x341868071006e 0x6e06e87168007 0xc3400d80031205) (w 0xe0028003001a 0x5437d88851151 0x13ec243401b8006 0xf4c007811b0386))))))) (q (q (q (q (q (q (w 0x14a4145811907ae 0x98c0f14023800a 0x7dc05f827f0c6a 0x1c74301864b02b6) (w 0x55410f82150d2a 0x1425d85050436 0x179c0538168804f 0x1f8430481e702a6)) (q (w 0x1f5417985bd0afa 0x185c0048613031a 0xec01386110c16 0xc3400d85290046) (w 0x8e0028003001a 0x39c15284330429 0x60425d8211043e 0x1c407987730a52))) (q (q (w 0x1aba011c0030046 0x9e00a861b00b2 0xc625982370a3d 0xcc28284e900b9) (w 0x8e0018023004e 0x23441eb81270495 0x1a642018119032a 0x13405540278a52)) (q (w 0xada019c005031a 0x161438a803784a2 0x20242b4856d0f1a 0x9dc0a985f903ee) (w 0xcc320845303ce 0x1b643708461031a 0xad436f86890106 0xc3407480270a52)))) (q (q (q (w 0x6a43254033800a 0x144418151000a 0x204411b85588093 0x14a438084b301da) (w 0x133421d40598176 0xadc13a851f00ee 0x17f42af81f70b0e 0x79c43c815301da)) (q (w 0x23f402c800910f6 0x220c08180490816 0x14a402684210176 0xd1c0834049800a) (w 0x128425785190e92 0x5418687c90312 0x2e41374059800a 0xadc253827505c6))) (q (q (w 0x16f42dd85890b2a 0x102c14485bf00b2 0x1f2202cc00503ee 0x157c3c68587006e) (w 0x17bc0fb80590ab2 0x79c43a862102a6 0x159408780b111fa 0x1a3434a80090d1e)) (q (w 0x1ae401380330092 0x14a402680e9061a 0x8c00680050d6a 0x88a019c0030036) (w 0x46c106403783d2 0x6540b284ff041e 0x22d405187b10232 0x12600285050a52))))) (q (q (q (q (w 0x23cc01a808d0341 0x6f40a482ab036e 0xa94325856f0376 0x70405680b509fe) (w 0x121c17985650386 0x14a4026830d0e02 0xd600285050302 0x6640d5803703e9)) (q (w 0x136426d87db030a 0x147c0ea800f07c2 0x12cc0c085290542 0x180a01bc0050f7a) (w 0x1ac0ae809306ce 0x1437b847107b2 0xadc0f4805680b3 0x14a402c863504c6))) (q (q (w 0x108408185050302 0x15e3de821f0966 0x88c19d829d03b9 0xa8c1388057124e) (w 0x15b42c3803704ea 0x15642ae855f0e72 0x241432580b5076a 0x12436f80350966)) (q (w 0x141435c86f708e2 0x8c02680e9061a 0x6c29482b5001a 0xce00280330006) (w 0x141434a82590e01 0x156201ac005061a 0x12741da89270062 0x62c32584d504ce)))) (q (q (q (w 0xaf4148821f0176 0x12cc3de86950d56 0x9cc35c80350012 0x134074830d004e) (w 0x6c00a80050a52 0xcc0118003001a 0x2142018060804f 0x1ae435581fd0182)) (q (w 0x140c080e90a0a 0x8c01980270036 0x14940cd401b8006 0x23c011c0050012) (w 0x3400d830d0e36 0x167c001c0150006 0x5415a806f0e3e 0x181c44d8226801b))) (q (q (w 0xb400f80f30c22 0x1b4200dc005071a 0x6c013c00501ba 0xd240a6401b8982) (w 0x8cc2e481870266 0x9fc0448585007a 0x124c0fc80bf115a 0x672016c005002a)) (q (w 0xbe00281f9005e 0xbc323802d0de1 0x18ac07885fa805b 0x13c276800503f2) (w 0x1174079802d0296 0xa2c06f800909fa 0x44408b402f8192 0x1e400882ff00a6)))))) (q (q (q (q (q (w 0x3c20c8145040e 0x1e7a018c1db0f0e 0x33c346402f805e 0x1ae4013801b005e) (w 0x6e00680030982 0x1164008805b01c9 0x1d40078419015e 0x1e00381450f0e)) (q (w 0xa42bf89130179 0x1c31b80130042 0x1ad4387864d0c0a 0xd840c683a301d2) (w 0x7e40df827d04ea 0x10c002813f0176 0x3ac02381ab007e 0x2ec0fc818d0a96))) (q (q (w 0x243818005027e 0x2401640138e3a 0x1f2a010c005027e 0xa604e8065048e) (w 0x125c0fc85fb0bfe 0x1c010402d800a 0x6fc13a83a301d2 0x1409f80bb03f2)) (q (w 0x8ec014862a800f 0x125c090802d000e 0x11c0d5827d007e 0x6341b081bf003a) (w 0x22435a81f90982 0x1409f80bb0e5a 0x4fc025877e800f 0xccc028401d800a)))) (q (q (q (w 0xc403a801106aa 0x3c00e85fd028a 0x18b40ed87870b82 0x191c37884930242) (w 0x22fc0048007036a 0x5c00686b90026 0x1ad400d8003027e 0xac2003c797000a)) (q (w 0x14239846d08ce 0x140c08038801f 0x562008c0f30ee6 0x1d5c138802b064e) (w 0x1ec10888a7022a 0x22c0cf8055003e 0x2430b81df040a 0x1c401d80270022))) (q (q (w 0xc260801b0302 0x1bea008c005056a 0x2272009c015019e 0x1ae400980f30a0a) (w 0x4fc37640118022 0x1c34b4013800a 0x5e3768003001e 0x60400dc02500d1)) (q (w 0x3a415a871d002e 0x3400983a30d72 0x5e36980050022 0x5c007800710a1) (w 0x1e00b80910006 0xe8c00d88bf002d 0x4407482b5027e 0x140038181001a))))) (q (q (q (w 0x5c3ca80170122 0x22fc006c0a9000f 0x3c2828334801f 0x1e00a800d000e) (w 0x23bc00481af0025 0x26002800701e6 0x36002813f11fd 0x6408686bd0001)) (q (w 0x3bc3dd84e90162 0x16b4444804101da 0x7e42d285850aba 0x14003804d0006) (w 0x600686f90dda 0x36c2ae822d0c99 0x14026836d0b4a 0x2c37086f90dda))) (q (q (w 0xc00480f30002 0x130406e88bf000e 0x140018007061a 0x11401183348003) (w 0xc3400180150982 0x64508001000e 0x1a8c279874509f5 0x15dc00a80011142)) (q (w 0x711142 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h58 h59 h64 h74 h92 h106 h108 h114 h123 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743073 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1214,Z2413,Z3914⟩,⟨Z346,Z1560,Z2691,Z4046⟩,⟨Z648,Z1800,(R u121 Z3143 121),Z4151⟩,⟨Z926,Z2051,Z3615,Z926⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1280 121),Z2435,Z3945⟩,⟨(R u65 Z446 65),Z1591,Z2806,Z4070⟩,⟨Z724,(R u37 (R Z1888 u5 5) 37),(R Z3263 u123 123),(R Z4167 u126 126)⟩,⟨Z985,(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),Z3721,Z985⟩⟩,⟨⟨Z149,(R (R Z1390 u92 92) u123 123),(R Z2486 u108 108),Z3971⟩,⟨Z539,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2859,(R Z4099 u126 126)⟩,⟨Z776,(R u101 Z1935 101),Z3323,Z776⟩,⟨(R u85 Z1066 85),(R u101 Z2316 101),Z3823,(R u85 Z1066 85)⟩⟩,⟨⟨Z184,Z1515,Z2650,Z4004⟩,⟨Z559,(R u101 (R u65 Z1704 65) 101),(R u121 Z2943 121),(R Z4131 u126 126)⟩,⟨Z821,Z2019,Z3439,Z821⟩,⟨(R u85 Z1167 85),Z2382,Z3883,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1220,Z2417,Z3919⟩,⟨(R Z378 u16 16),Z1566,(R u37 (R u21 Z2710 21) 37),Z4055⟩,⟨(R Z670 u69 69),Z1814,Z3211,Z4155⟩,⟨Z943,Z2058,Z3619,Z943⟩⟩,⟨⟨(R u1 Z89 1),(R (R (R Z1338 u74 74) u92 92) u122 122),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3952⟩,⟨Z471,Z1597,Z2823,Z4075⟩,⟨Z757,(R u101 Z1892 101),Z3298,Z757⟩,⟨(R Z1011 u28 28),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3758,(R Z1011 u28 28)⟩⟩,⟨⟨Z159,(R u85 Z1475 85),Z2613,Z3977⟩,⟨Z544,Z1646,(R Z2884 u64 64),Z4107⟩,⟨Z807,(R u37 Z1961 37),Z3333,Z807⟩,⟨(R u85 Z1104 85),Z2332,Z3829,(R u85 Z1104 85)⟩⟩,⟨⟨Z284,Z1532,Z2657,(R Z4013 u126 126)⟩,⟨Z565,(R u106 Z1753 106),(R u58 (R u57 Z2948 57) 58),Z4137⟩,⟨(R u21 (R u1 Z842 1) 21),Z2025,Z3508,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1182,Z2387,Z3896,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1225,Z2424,(R Z3932 u114 114)⟩,⟨Z400,Z1582,(R u101 (R u85 Z2746 85) 101),Z4059⟩,⟨Z706,(R Z1842 u44 44),(R (R Z3236 u59 59) u64 64),(R Z4159 u126 126)⟩,⟨Z967,(R u121 (R u106 Z2100 106) 121),Z3654,Z967⟩⟩,⟨⟨(R u65 Z117 65),Z1358,Z2464,Z3956⟩,⟨Z516,Z1601,Z2832,Z4079⟩,⟨Z767,(R u101 Z1898 101),Z3308,Z767⟩,⟨Z1027,(R (R Z2219 u108 108) u123 123),Z3763,Z1027⟩⟩,⟨⟨Z173,(R u85 Z1487 85),(R Z2619 u59 59),Z3982⟩,⟨Z548,(R Z1655 u92 92),Z2906,Z4111⟩,⟨Z811,(R u101 Z1988 101),Z3341,Z811⟩,⟨(R u85 Z1109 85),Z2345,Z3858,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z323 u5 5),Z1543,Z2663,Z4022⟩,⟨Z596,Z1770,(R u58 (R u57 Z2955 57) 58),(R Z4141 u114 114)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2030,Z3515,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1193,Z2391,Z3903,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1268 121),Z2428,(R Z3938 u126 126)⟩,⟨Z404,Z1586,Z2768,Z4064⟩,⟨(R Z718 u74 74),Z1860,(R Z3258 u123 123),(R Z4163 u126 126)⟩,⟨Z980,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3668,Z980⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2477,Z3963⟩,⟨Z521,(R (R Z1628 u28 28) u64 64),Z2849,Z4090⟩,⟨Z772,(R u37 Z1910 37),(R Z3314 u126 126),Z772⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2304 101),Z3789,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z178,Z1503,(R Z2642 u123 123),Z3993⟩,⟨Z555,(R u37 (R u1 Z1672 1) 37),(R u121 Z2939 121),(R Z4125 u114 114)⟩,⟨Z815,(R u101 Z1998 101),Z3432,Z815⟩,⟨(R u85 Z1157 85),(R u106 Z2368 106),Z3874,(R u85 Z1157 85)⟩⟩,⟨⟨Z334,Z1556,Z2678,Z4030⟩,⟨(R (R Z616 u92 92) u108 108),Z1785,(R (R (R Z3100 u92 92) u122 122) u123 123),(R (R Z4146 u114 114) u126 126)⟩,⟨Z898,Z2045,Z3575,Z898⟩,⟨Z1200,Z2401,Z3908,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1216,Z2414,Z3915⟩,⟨(R Z349 u69 69),Z1561,Z2693,(R Z4048 u126 126)⟩,⟨Z656,Z1808,(R u121 Z3144 121),(R Z4152 u126 126)⟩,⟨(R Z932 u114 114),Z2052,Z3616,(R Z932 u114 114)⟩⟩,⟨⟨(R u65 Z67 65),Z1288,Z2437,Z3948⟩,⟨(R Z455 u74 74),Z1592,Z2811,(R Z4071 u114 114)⟩,⟨(R Z747 u16 16),(R u101 Z1889 101),Z3295,(R Z747 u16 16)⟩,⟨Z986,Z2170,Z3722,Z986⟩⟩,⟨⟨Z155,(R (R Z1391 u92 92) u123 123),(R Z2487 u108 108),Z3972⟩,⟨Z541,Z1634,(R Z2880 u64 64),(R Z4100 u126 126)⟩,⟨Z804,(R u101 Z1936 101),Z3325,Z804⟩,⟨(R u85 Z1069 85),(R u101 Z2317 101),Z3825,(R u85 Z1069 85)⟩⟩,⟨⟨Z185,Z1516,Z2651,Z4008⟩,⟨Z560,Z1712,(R u121 Z2944 121),Z4132⟩,⟨Z822,Z2020,Z3460,Z822⟩,⟨(R u85 Z1168 85),Z2383,Z3884,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1222,Z2418,Z3924⟩,⟨Z391,Z1571,(R u37 (R u21 Z2716 21) 37),Z4056⟩,⟨Z671,Z1817,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4156⟩,⟨Z944,Z2061,Z3620,Z944⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1339 u74 74) u122 122),(R (R Z2459 u16 16) u64 64),(R Z3953 u114 114)⟩,⟨(R Z484 u42 42),Z1598,Z2824,Z4076⟩,⟨Z759,(R u101 Z1894 101),Z3299,Z759⟩,⟨(R Z1014 u28 28),(R (R Z2195 u44 44) u59 59),Z3760,(R Z1014 u28 28)⟩⟩,⟨⟨Z160,(R u85 Z1478 85),(R (R Z2615 u49 49) u59 59),Z3978⟩,⟨Z545,Z1648,(R Z2885 u64 64),Z4108⟩,⟨Z808,(R u101 Z1985 101),Z3335,Z808⟩,⟨(R u85 Z1106 85),Z2333,Z3830,(R u85 Z1106 85)⟩⟩,⟨⟨Z287,Z1537,Z2659,(R Z4014 u126 126)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u106 Z1756 106),(R u58 (R u57 Z2950 57) 58),Z4138⟩,⟨(R u85 (R u65 Z862 65) 85),Z2026,Z3510,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1187,Z2388,Z3897,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1228,Z2425,Z3933⟩,⟨Z401,Z1583,Z2764,Z4061⟩,⟨Z707,(R Z1843 u44 44),(R (R Z3237 u59 59) u61 61),Z4160⟩,⟨Z968,(R u121 Z2102 121),Z3656,Z968⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1362 u25 25) u28 28),Z2465,Z3957⟩,⟨Z518,Z1603,Z2837,Z4080⟩,⟨Z768,(R u101 Z1901 101),Z3309,Z768⟩,⟨Z1031,(R (R Z2220 u108 108) u123 123),Z3764,Z1031⟩⟩,⟨⟨Z174,(R u85 Z1488 85),Z2623,Z3984⟩,⟨Z550,Z1656,Z2907,(R Z4112 u126 126)⟩,⟨Z812,(R u101 Z1995 101),Z3388,Z812⟩,⟨(R u85 Z1111 85),(R u106 Z2356 106),Z3860,(R u85 Z1111 85)⟩⟩,⟨⟨(R Z326 u5 5),(R Z1550 u126 126),Z2665,Z4024⟩,⟨(R (R Z613 u74 74) u108 108),Z1773,Z3052,(R Z4143 u114 114)⟩,⟨Z883,Z2031,Z3524,Z883⟩,⟨Z1196,Z2392,Z3904,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z1271 121),Z2429,Z3939⟩,⟨Z405,Z1587,Z2771,Z4066⟩,⟨(R Z719 u74 74),(R Z1866 u108 108),(R Z3259 u123 123),Z4164⟩,⟨Z981,(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),Z3670,Z981⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1366 u28 28) u59 59),(R Z2482 u108 108),Z3965⟩,⟨Z522,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2851,Z4096⟩,⟨Z773,(R u101 Z1932 101),(R Z3316 u126 126),Z773⟩,⟨(R u85 Z1060 85),(R u101 Z2307 101),Z3791,(R u85 Z1060 85)⟩⟩,⟨⟨Z180,Z1504,(R Z2646 u123 123),Z3994⟩,⟨Z556,(R u101 (R u65 Z1692 65) 101),(R u121 Z2940 121),Z4126⟩,⟨Z816,Z2009,Z3434,Z816⟩,⟨(R u85 Z1158 85),Z2370,Z3875,(R u85 Z1158 85)⟩⟩,⟨⟨Z335,Z1557,Z2681,(R Z4032 u126 126)⟩,⟨(R (R (R Z617 u74 74) u92 92) u108 108),Z1791,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),(R Z4147 u114 114)⟩,⟨Z899,Z2046,Z3578,Z899⟩,⟨Z1201,Z2409,(R Z3910 u114 114),Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1217,Z2415,(R Z3916 u126 126)⟩,⟨(R Z352 u69 69),Z1562,(R Z2696 u114 114),Z4050⟩,⟨(R Z668 u69 69),Z1809,(R Z3155 u126 126),Z4153⟩,⟨Z936,Z2054,Z3617,Z936⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1336 u92 92) u122 122),(R (R Z2456 u44 44) u64 64),Z3949⟩,⟨Z460,Z1595,Z2812,Z4072⟩,⟨(R Z749 u16 16),(R u101 Z1890 101),Z3296,(R Z749 u16 16)⟩,⟨Z989,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3724,Z989⟩⟩,⟨⟨Z156,(R (R Z1392 u92 92) u123 123),(R Z2537 u114 114),(R Z3973 u114 114)⟩,⟨Z542,Z1636,(R Z2881 u64 64),Z4105⟩,⟨Z805,(R u101 Z1937 101),Z3327,Z805⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2325,Z3826,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z187,Z1527,Z2653,Z4010⟩,⟨Z562,Z1728,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4133 u114 114)⟩,⟨Z824,Z2022,Z3465,Z824⟩,⟨(R u85 Z1170 85),Z2385,Z3886,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1223,Z2420,Z3925⟩,⟨Z392,Z1572,(R u101 (R u85 Z2742 85) 101),(R Z4057 u114 114)⟩,⟨Z690,Z1818,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4157⟩,⟨Z945,(R u121 (R u106 Z2093 106) 121),Z3645,Z945⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R Z1340 u74 74) u92 92) u122 122),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3954⟩,⟨Z512,Z1599,Z2829,(R Z4077 u126 126)⟩,⟨Z762,(R u101 Z1895 101),Z3300,Z762⟩,⟨(R Z1015 u28 28),(R (R Z2196 u41 41) u59 59),Z3761,(R Z1015 u28 28)⟩⟩,⟨⟨Z161,(R u85 Z1481 85),(R (R Z2616 u49 49) u59 59),(R Z3979 u126 126)⟩,⟨Z546,(R Z1653 u92 92),Z2891,Z4109⟩,⟨Z809,(R u101 Z1986 101),Z3337,Z809⟩,⟨(R u85 Z1107 85),Z2343,Z3832,(R u85 Z1107 85)⟩⟩,⟨⟨Z288,Z1538,Z2660,Z4019⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z1761 u114 114),(R u58 (R u57 Z2951 57) 58),(R Z4139 u126 126)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2028,Z3512,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1190,Z2389,Z3899,Z1190⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1230,Z2426,Z3936⟩,⟨Z402,Z1584,Z2765,Z4062⟩,⟨Z713,(R Z1844 u44 44),Z3240,Z4161⟩,⟨Z969,(R u121 Z2106 121),Z3658,Z969⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2475,Z3958⟩,⟨Z519,Z1606,Z2840,(R Z4087 u114 114)⟩,⟨Z769,(R u101 (R Z1904 u69 69) 101),Z3310,Z769⟩,⟨(R Z1036 u92 92),(R (R Z2221 u108 108) u123 123),Z3784,(R Z1036 u92 92)⟩⟩,⟨⟨Z175,Z1496,Z2630,Z3988⟩,⟨Z551,(R Z1657 u92 92),Z2909,Z4113⟩,⟨Z813,(R u101 Z1996 101),Z3399,Z813⟩,⟨(R u21 Z1143 21),(R u106 Z2362 106),Z3861,(R u21 Z1143 21)⟩⟩,⟨⟨Z331,Z1553,Z2666,Z4025⟩,⟨(R (R (R Z614 u74 74) u92 92) u108 108),Z1774,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R Z4144 u114 114)⟩,⟨Z895,Z2042,Z3525,Z895⟩,⟨Z1197,Z2394,Z3905,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 Z1274 121),Z2430,Z3940⟩,⟨(R u1 Z408 1),Z1588,Z2795,Z4067⟩,⟨(R Z720 u74 74),(R Z1868 u108 108),(R Z3260 u123 123),(R Z4165 u126 126)⟩,⟨Z982,(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),Z3716,Z982⟩⟩,⟨⟨Z139,Z1384,(R Z2484 u108 108),Z3966⟩,⟨Z528,(R (R Z1630 u16 16) u64 64),Z2852,Z4097⟩,⟨Z774,(R u101 Z1933 101),Z3321,Z774⟩,⟨(R u85 Z1062 85),(R u101 Z2310 101),Z3792,(R u85 Z1062 85)⟩⟩,⟨⟨Z181,Z1512,Z2647,(R Z4001 u114 114)⟩,⟨Z557,(R u101 (R u65 Z1698 65) 101),(R u121 Z2941 121),Z4129⟩,⟨Z818,Z2011,Z3436,Z818⟩,⟨(R u85 Z1159 85),(R u106 Z2373 106),Z3880,(R u85 Z1159 85)⟩⟩,⟨⟨Z336,Z1558,Z2682,Z4037⟩,⟨Z645,Z1796,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z4148⟩,⟨Z920,Z2048,Z3579,Z920⟩,⟨Z1202,Z2411,Z3911,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1219,Z2416,Z3918⟩,⟨Z353,Z1563,(R Z2697 u114 114),Z4053⟩,⟨(R Z669 u69 69),Z1810,(R (R Z3182 u61 61) u64 64),Z4154⟩,⟨Z941,Z2057,Z3618,Z941⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1337 u74 74) u92 92) u122 122),(R (R Z2457 u16 16) u44 44),Z3951⟩,⟨Z470,Z1596,Z2813,Z4074⟩,⟨Z756,(R u101 Z1891 101),Z3297,Z756⟩,⟨Z996,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3756,Z996⟩⟩,⟨⟨Z158,(R Z1393 u123 123),Z2560,Z3974⟩,⟨Z543,Z1642,Z2882,(R Z4106 u114 114)⟩,⟨Z806,Z1958,Z3328,Z806⟩,⟨(R u85 Z1103 85),Z2329,Z3828,(R u85 Z1103 85)⟩⟩,⟨⟨Z190,Z1529,Z2654,Z4012⟩,⟨Z564,(R u106 Z1749 106),(R u58 (R u57 Z2947 57) 58),Z4134⟩,⟨Z827,Z2023,Z3467,Z827⟩,⟨Z1180,Z2386,Z3895,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1224,Z2421,Z3928⟩,⟨Z395,Z1580,(R u101 (R u85 Z2745 85) 101),Z4058⟩,⟨Z705,(R Z1839 u44 44),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z4158 u126 126)⟩,⟨Z956,(R u121 (R u106 Z2096 106) 121),Z3652,Z956⟩⟩,⟨⟨(R u65 Z116 65),Z1341,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3955⟩,⟨Z515,Z1600,Z2830,Z4078⟩,⟨Z763,(R u101 Z1896 101),Z3307,Z763⟩,⟨Z1018,(R (R Z2217 u108 108) u123 123),Z3762,Z1018⟩⟩,⟨⟨Z172,(R u85 Z1482 85),(R (R Z2618 u49 49) u59 59),Z3980⟩,⟨Z547,(R Z1654 u92 92),Z2892,Z4110⟩,⟨Z810,(R u101 Z1987 101),Z3339,Z810⟩,⟨(R u85 Z1108 85),Z2344,Z3854,(R u85 Z1108 85)⟩⟩,⟨⟨Z300,Z1540,Z2662,Z4021⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1765,(R u58 (R u57 Z2953 57) 58),Z4140⟩,⟨(R u85 (R u65 Z873 65) 85),Z2029,Z3514,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1191,Z2390,Z3902,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1265 121),Z2427,Z3937⟩,⟨Z403,Z1585,Z2767,(R Z4063 u126 126)⟩,⟨Z717,Z1847,Z3247,Z4162⟩,⟨Z970,(R u106 Z2148 106),Z3665,Z970⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2476,(R Z3959 u126 126)⟩,⟨Z520,(R (R Z1627 u16 16) u28 28),Z2841,(R Z4088 u114 114)⟩,⟨Z771,(R u37 Z1907 37),(R Z3311 u126 126),Z771⟩,⟨(R Z1040 u92 92),(R Z2222 u123 123),Z3787,(R Z1040 u92 92)⟩⟩,⟨⟨Z176,Z1500,(R Z2641 u123 123),Z3992⟩,⟨Z554,(R Z1658 u92 92),Z2910,Z4124⟩,⟨Z814,(R u101 Z1997 101),Z3417,Z814⟩,⟨(R u85 Z1156 85),(R u106 Z2366 106),Z3863,(R u85 Z1156 85)⟩⟩,⟨⟨Z333,Z1554,Z2667,(R Z4026 u114 114)⟩,⟨(R (R (R Z615 u74 74) u92 92) u108 108),Z1782,(R (R (R Z3099 u108 108) u122 122) u123 123),(R Z4145 u114 114)⟩,⟨Z896,Z2044,Z3572,Z896⟩,⟨Z1199,Z2399,Z3906,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1277 121),Z2432,Z3942⟩,⟨(R u1 Z411 1),Z1589,(R (R Z2804 u114 114) u126 126),Z4069⟩,⟨(R Z723 u74 74),(R Z1869 u108 108),(R Z3262 u123 123),Z4166⟩,⟨Z983,(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3719,Z983⟩⟩,⟨⟨Z141,(R (R Z1389 u92 92) u123 123),Z2485,Z3969⟩,⟨Z531,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2855,Z4098⟩,⟨Z775,(R u101 Z1934 101),Z3322,Z775⟩,⟨(R u85 Z1065 85),(R u101 Z2311 101),Z3821,(R u85 Z1065 85)⟩⟩,⟨⟨Z182,Z1514,Z2648,(R Z4002 u114 114)⟩,⟨Z558,(R u101 (R u65 Z1703 65) 101),(R u121 Z2942 121),Z4130⟩,⟨Z820,Z2016,Z3437,Z820⟩,⟨(R u85 Z1166 85),(R Z2379 u126 126),Z3881,(R u85 Z1166 85)⟩⟩,⟨⟨Z344,Z1559,Z2690,(R Z4042 u114 114)⟩,⟨Z647,Z1798,(R (R (R Z3104 u92 92) u108 108) u122 122),Z4150⟩,⟨Z923,Z2050,Z3614,Z923⟩,⟨Z1213,Z2412,Z3912,Z1213⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
