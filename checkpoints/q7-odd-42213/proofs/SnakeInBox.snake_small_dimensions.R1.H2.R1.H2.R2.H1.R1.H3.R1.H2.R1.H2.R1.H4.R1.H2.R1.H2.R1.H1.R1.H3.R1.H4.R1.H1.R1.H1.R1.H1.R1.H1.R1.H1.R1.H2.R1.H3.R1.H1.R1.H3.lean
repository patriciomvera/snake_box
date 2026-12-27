import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2712254 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 57349) (lf 57349)) (lf 1433773) (lf 118211393167559) (lf 56631493189671)) (node (node (lf 112710479126669) (lf 126456722931776) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766673) (lf 6375989263) (lf 16040911055)) (node (lf 118209782145159) (lf 12819341499) (lf 999917878962077846) (lf 17114710206)) (node (lf 55528088969221) (lf 17114341567) (lf 53332690034775) (lf 3211569))) (node (node (node (lf 9463472261) (lf 1572928) (lf 9463472261) (lf 9463472261)) (lf 15906250925) (lf 468418346611163204) (lf 66527500755045)) (node (node (lf 26940249612297) (lf 125358687682646) (lf 26940249612297) (lf 26940249612297)) (lf 33538661834773) (lf 12396644407632502292552) (lf 1007715)) (node (lf 51129237069845) (lf 68723839311901) (lf 1794139) (lf 3211529)) (node (lf 1026919682631049348) (lf 292768064666468384) (lf 140202833862863) (lf 3277119))) (node (node (node (lf 4765048839) (lf 123155772080156) (lf 4765048839) (lf 4765048839)) (lf 7449600047) (lf 181425459019852) (lf 15638257865)) (node (lf 5570224147) (lf 34088551858198) (lf 14027399313) (lf 1745077)) (node (lf 12819112091) (lf 139101174472885) (lf 51133398294557) (lf 3227927)) (node (lf 100616656707719) (lf 55530505183301) (lf 436900847076114464) (lf 3162443))) (node (node (node (lf 40134926016521) (lf 138550545711156) (lf 40134926016521) (lf 40134926016521)) (lf 35737416622097) (lf 15906513101) (lf 1639378441399271468)) (node (lf 99516339626117) (lf 136901614297257) (lf 50583239688212) (lf 68727664902236)) (node (lf 1297089471455658000) (lf 69823216705591) (lf 123709890977949) (lf 3227941)) (node (lf 216195324652584968) (lf 954875284611965060) (lf 55531981545509) (lf 3293535)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 118210990497927) (lf 468430992672604198)) (node (node (lf 774704907479523460) (lf 116561655005256) (lf 774704907479523460) (lf 774704907479523460)) (lf 12953460905) (lf 16040730831) (lf 140203773452495)) (node (lf 1270064576834265106) (lf 1548349) (lf 136903762043093) (lf 3162371)) (node (lf 10773132750418941878276) (lf 12819292335) (lf 69825498701903) (lf 3162419))) (node (node (node (lf 10000375941) (lf 1835104) (lf 10000375941) (lf 10000375941)) (lf 12684992653) (lf 468418346611146760) (lf 66527500754985)) (node (node (lf 2951695242168969052172) (lf 138553498501216) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 32988906012692) (lf 14027448521) (lf 811059)) (node (lf 51131384602653) (lf 68723570745373) (lf 6376087635) (lf 3178765)) (node (lf 56628003282983) (lf 106115691389105) (lf 14967070935) (lf 3178821))) (node (node (node (lf 13355786375) (lf 138548935098396) (lf 13355786375) (lf 13355786375)) (lf 12819243183) (lf 14631420108) (lf 128108608430249)) (node (lf 1220629) (lf 105015777091735) (lf 5704933395) (lf 8523849851)) (node (lf 14966546583) (lf 103915996946589) (lf 53332555767837) (lf 3162395)) (node (lf 127005875364007) (lf 55530236715013) (lf 1013431976714764496) (lf 3293515))) (node (node (node (lf 92918464454791) (lf 116560447045686) (lf 92918464454791) (lf 92918464454791)) (lf 35737416572945) (lf 15906611405) (lf 16980484301)) (node (lf 1237015) (lf 864792845495992488) (lf 52232641470487) (lf 68726725247036)) (node (lf 15100813469) (lf 11732696719620923932726) (lf 139103322218709) (lf 3211559)) (node (lf 468400752277356552) (lf 1630279) (lf 486445941139456068) (lf 3195235)))) (node (node (node (node (lf 1089541) (lf 1179664) (lf 1089541) (lf 1089541)) (lf 4094009381) (lf 1035941177416278150) (lf 131407143297191)) (node (node (lf 1216014783430647814) (lf 138551887888456) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 3959857203) (lf 16040714383) (lf 16040960177)) (node (lf 120407060603027) (lf 33539064504349) (lf 123709622493385) (lf 3227907)) (node (lf 95119098552453) (lf 9371810785588751548590) (lf 12913288357932669026382) (lf 3178813))) (node (node (node (lf 13221798021) (lf 2064508) (lf 13221798021) (lf 13221798021)) (lf 1433647) (lf 7969930299079227113608) (lf 57731139051561)) (node (node (lf 7674638256168252850312) (lf 138553901154406) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 103916265447589) (lf 14027448465) (lf 2040037)) (node (lf 3394471143134332141580) (lf 95509714830349899516968988) (lf 14967087323) (lf 3211535)) (node (lf 56628540203047) (lf 7121298999747529801888) (lf 17114587351) (lf 3293509))) (node (node (node (lf 13355901063) (lf 109962437656616) (lf 13355901063) (lf 13355901063)) (lf 16040452263) (lf 7315529805) (lf 16712016073)) (node (lf 29139004465157) (lf 104465954168982) (lf 1744981) (lf 8523833403)) (node (lf 999903581619536014) (lf 9298023808194401632412) (lf 68725718556749) (lf 3326235)) (node (lf 1035927981531652230) (lf 11953940561512800755716) (lf 1013431976446263456) (lf 3293521))) (node (node (node (lf 110510650499205) (lf 126456051843126) (lf 110510650499205) (lf 110510650499205)) (lf 97318524493969) (lf 1695823) (lf 1957999)) (node (lf 1252047976952643590) (lf 1531963) (lf 51682885648406) (lf 69826438225983)) (node (lf 106113677893777) (lf 106115691405495) (lf 139103322218653) (lf 3326247)) (node (lf 8560081976655523119240) (lf 56630687899719) (lf 486445941139210276) (lf 3211625)))) (node (node (node (node (lf 1409392645) (lf 1277980) (lf 1409392645) (lf 1409392645)) (lf 7315365933) (lf 57729259987013) (lf 127558852591782)) (node (node (lf 11745222791) (lf 126458065109076) (lf 11745222791) (lf 11745222791)) (lf 3959840787) (lf 53331750412305) (lf 1071986469257216176)) (node (lf 981886983818403986) (lf 35738221977629) (lf 1117015867454570708) (lf 3318163)) (node (lf 125905424130181) (lf 35738356162593) (lf 15101321435) (lf 3326269))) (node (node (node (lf 2617319431) (lf 105563585773596) (lf 2617319431) (lf 2617319431)) (lf 4228243495) (lf 8560262142083443753096) (lf 15638257893)) (node (lf 3422724115) (lf 34638307680279) (lf 15101206733) (lf 2072789)) (node (lf 8117414157133615939724) (lf 103916399665309) (lf 53332555817045) (lf 3277077)) (node (lf 10847144912193109417990) (lf 869299194036617376) (lf 53332690051105) (lf 3227975))) (node (node (node (lf 22541129293831) (lf 100067638165556) (lf 22541129293831) (lf 22541129293831)) (lf 8781505959783715618958) (lf 7315628109) (lf 1941613)) (node (lf 10182836931262867980292) (lf 101717107974313) (lf 51132995510293) (lf 68727732019293)) (node (lf 53328528777233) (lf 69823350956091) (lf 105180088500219139439820828) (lf 3293473)) (node (lf 26940786663433) (lf 117111478853765) (lf 1876069) (lf 3277149))) (node (node (node (lf 9887797121271134789636) (lf 116561118134336) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879702673) (lf 6375989319) (lf 1648386740300070990)) (node (lf 118209782145171) (lf 4228341811) (lf 122060287959238) (lf 69826371108926)) (node (lf 29140078370853) (lf 12953575607) (lf 8265136760400524181660) (lf 3260715)) (node (lf 385069) (lf 56630687883271) (lf 61029942616135) (lf 3342701))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (lf 1532077) (lf 127007486189767) (lf 61029808136231)) (node (node (lf 95118293049477) (lf 136352327729216) (lf 95118293049477) (lf 95118293049477)) (lf 12953460909) (lf 7449731087) (lf 16040911023)) (node (lf 1270046982634954770) (lf 12685107355) (lf 122060220711062) (lf 17114579134)) (node (lf 29140078338053) (lf 12819325111) (lf 69825498701915) (lf 3244337))) (node (node (node (lf 10000343173) (lf 1638472) (lf 10000343173) (lf 10000343173)) (lf 12684992677) (lf 360328107062231048) (lf 57731273498697)) (node (node (lf 1771031555610981269512) (lf 126458199326806) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 29140480991253) (lf 12396576851988690042896) (lf 1007699)) (node (lf 51131384569883) (lf 33538661785629) (lf 6376104027) (lf 3227913)) (node (lf 1368103) (lf 35738289045536) (lf 15101321423) (lf 3309887))) (node (node (node (lf 9597689991) (lf 125354795368476) (lf 9597689991) (lf 9597689991)) (lf 7449468943) (lf 1695949) (lf 15638257833)) (node (lf 3025491222364862709779) (lf 30239925518358) (lf 15101206673) (lf 2039929)) (node (lf 14966595739) (lf 106115557073053) (lf 68725718605853) (lf 3277079)) (node (lf 127005875314855) (lf 42336097181701) (lf 53332622934048) (lf 3195211))) (node (node (node (lf 9740061023700435124228) (lf 139650057355316) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 35737416605737) (lf 14832738501) (lf 16980484325)) (node (lf 117108525670533) (lf 106115288703145) (lf 990910679573102740) (lf 68727664902204)) (node (lf 1297089473536073756) (lf 69823216672815) (lf 121510733455517) (lf 3309861)) (node (lf 468400752277372964) (lf 1026932878649892996) (lf 59930430971973) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3277179) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 127007083520135) (lf 495453140528185382)) (node (node (lf 918820095555379332) (lf 117661166649416) (lf 918820095555379332) (lf 918820095555379332)) (lf 11879653521) (lf 14966972615) (lf 140203773452463)) (node (lf 10537361555) (lf 35738222026805) (lf 123709622509769) (lf 3187075)) (node (lf 10773348923201055662084) (lf 140200551833775) (lf 69825364451415) (lf 3227955))) (node (node (node (lf 11074117765) (lf 1867876) (lf 11074117765) (lf 11074117765)) (lf 15906349229) (lf 114912455598217) (lf 57731273269289)) (node (node (lf 97316511015049) (lf 126459138850916) (lf 97316511015049) (lf 97316511015049)) (lf 29140413874196) (lf 114912858284177) (lf 679987)) (node (lf 33537050976269) (lf 95507501207548606221221916) (lf 8255168603) (lf 3244301)) (node (lf 30239321546759) (lf 106115557171377) (lf 17114587355) (lf 3195205))) (node (node (node (lf 11208351879) (lf 139648446742556) (lf 11208351879) (lf 11208351879)) (lf 16040468655) (lf 1679437) (lf 15638241481)) (node (lf 29139004465171) (lf 101717107859607) (lf 6107619411) (lf 8389615707)) (node (lf 999887088542466190) (lf 139100905971869) (lf 68725987057741) (lf 3195163)) (node (lf 127005875298439) (lf 55531042086981) (lf 8302034753247350751392) (lf 3342667))) (node (node (node (lf 110510650499207) (lf 117659958689846) (lf 110510650499207) (lf 110510650499207)) (lf 11215841098488869093392) (lf 14832738445) (lf 16980484269)) (node (lf 47832446984211) (lf 1116998273120780468) (lf 47834326425623) (lf 139104060407996)) (node (lf 12953329809) (lf 11732696719620923932718) (lf 123709890928797) (lf 3227943)) (node (lf 97318121824421) (lf 47834058006599) (lf 486445941139456036) (lf 3228003)))) (node (node (node (node (lf 1409359877) (lf 117657408552976) (lf 1409359877) (lf 1409359877)) (lf 3020201997) (lf 1035945575865442438) (lf 130857454854342)) (node (node (lf 9731956871) (lf 117661971955796) (lf 9731956871) (lf 9731956871)) (lf 3557187603) (lf 8781650092566125265038) (lf 15906709713)) (node (lf 120409073885339) (lf 68723570860085) (lf 136903762026697) (lf 3252619)) (node (lf 125905692598437) (lf 1581121) (lf 12913288357382577635406) (lf 3244349))) (node (node (node (lf 7231862348606289805445) (lf 2080894) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719399) (lf 8560226109437932765320) (lf 66527500509225)) (node (node (lf 7674638256168252833928) (lf 139653412798566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 846777897163456660) (lf 123709085556937) (lf 2040021)) (node (lf 6936696433977169445004) (lf 106115557187765) (lf 14832853147) (lf 3244303)) (node (lf 56628540137479) (lf 869299194305118384) (lf 17114587343) (lf 3342661))) (node (node (node (lf 13356032135) (lf 125355600674856) (lf 13356032135) (lf 13356032135)) (lf 12819226767) (lf 6241755205) (lf 16712016041)) (node (lf 46731190509573) (lf 101167352037526) (lf 51132995625029) (lf 8255135803)) (node (lf 999903581216882830) (lf 9298010295745849426076) (lf 51132995575837) (lf 3178785)) (node (lf 1384489) (lf 11953940565911115702276) (lf 1013430876934635680) (lf 3342673))) (node (node (node (lf 110512261111941) (lf 138550679928886) (lf 110512261111941) (lf 110512261111941)) (lf 11879702697) (lf 5436465223) (lf 69826438291535)) (node (lf 1252047979033059334) (lf 4228358203) (lf 47834259308566) (lf 69827176546398)) (node (lf 123705863938193) (lf 12953575611) (lf 121510330736797) (lf 3162411)) (node (lf 8560118005452542083208) (lf 47833655336967) (lf 1062977070777794724) (lf 3178861)))) (node (node (node (node (lf 2483200005) (lf 1376296) (lf 2483200005) (lf 2483200005)) (lf 11879686309) (lf 40136939708425) (lf 1071984270166769830)) (node (node (lf 13892706439) (lf 138552693194836) (lf 13892706439) (lf 13892706439)) (lf 11289668611578937106450) (lf 53331750395977) (lf 130857723101360)) (node (lf 1286173) (lf 68723839311925) (lf 1117012018962530504) (lf 3326211)) (node (lf 99517413499013) (lf 35738221944865) (lf 123710025162959) (lf 3162431))) (node (node (node (lf 4764803079) (lf 109961632350236) (lf 4764803079) (lf 4764803079)) (lf 3154436111) (lf 647245) (lf 128108608659657)) (node (lf 5570207763) (lf 30239992635415) (lf 14027432081) (lf 2072757)) (node (lf 8117414155484147122316) (lf 139100906021021) (lf 68725987057755) (lf 3293461)) (node (lf 100617059377319) (lf 869298094524989600) (lf 53332689952801) (lf 3260743))) (node (node (node (lf 40133315338247) (lf 123157382692916) (lf 40133315338247) (lf 40133315338247)) (lf 1450033) (lf 6241755149) (lf 68726792429645)) (node (lf 10182981046450943836164) (lf 136901614297269) (lf 50583239802948) (lf 68727732019261)) (node (lf 53330676293661) (lf 35738356211759) (lf 105181121531399715726917660) (lf 3326241)) (node (lf 57727649128487) (lf 125907571875973) (lf 57731139264549) (lf 3342685))) (node (node (node (lf 86321394720901) (lf 117660629778496) (lf 86321394720901) (lf 86321394720901)) (lf 106114751766697) (lf 7449731143) (lf 1648378493358686254)) (node (lf 12282159239) (lf 4228341787) (lf 999917878962077846) (lf 572024230268092478)) (node (lf 55528357437477) (lf 140200686117047) (lf 9298167940976811344028) (lf 3309867)) (node (lf 483373) (lf 12027664488512367419398) (lf 57731273252903) (lf 3211631))))) (node (node (node (node (node (lf 155655) (lf 3162491) (lf 155655) (lf 155655)) (lf 1532079) (lf 113812943986823) (lf 495453140528414790)) (node (node (lf 112710479093893) (lf 138551351017536) (lf 112710479093893) (lf 112710479093893)) (lf 11879686289) (lf 4058707078566841466894) (lf 17114718415)) (node (lf 1270064574820999186) (lf 12819325083) (lf 123709622509781) (lf 140203706269886)) (node (lf 55528894341157) (lf 140200551866551) (lf 53332690001999) (lf 3260721))) (node (node (node (lf 11074084997) (lf 1736788) (lf 11074084997) (lf 11074084997)) (lf 11611185293) (lf 468414498119122952) (lf 57731273498665)) (node (node (lf 2951623176328392572936) (lf 125359358771296) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 33538661720085) (lf 12396644407632502292496) (lf 1007667)) (node (lf 33537319477269) (lf 68723570810925) (lf 8255152219) (lf 3293449)) (node (lf 30239724216359) (lf 35738154827808) (lf 17114603743) (lf 3326271))) (node (node (node (lf 10134560903) (lf 126454307012636) (lf 10134560903) (lf 10134560903)) (lf 4058562945784431820814) (lf 1794253) (lf 136904835915977)) (node (lf 10134659219) (lf 34088551759894) (lf 5839167571) (lf 16711884985)) (node (lf 12819112087) (lf 139101174472877) (lf 53332555767885) (lf 3293463)) (node (lf 127004935774343) (lf 55531042054213) (lf 53332622835744) (lf 3244363))) (node (node (node (lf 9740205138888510980100) (lf 105565330604086) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 26941055115281) (lf 15906480325) (lf 15906676941)) (node (lf 117110136348821) (lf 136902151184565) (lf 1761367) (lf 68727664771132)) (node (lf 10805813393) (lf 11732417495893935570990) (lf 139103053766813) (lf 3326245)) (node (lf 468396903785332744) (lf 1026937276696404100) (lf 57731139018789) (lf 3342687)))) (node (node (node (node (lf 1204359) (lf 3309947) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 127008023109831) (lf 495452590436827174)) (node (node (lf 918828891648401540) (lf 125357748158536) (lf 918828891648401540) (lf 918828891648401540)) (lf 12953460881) (lf 16040714439) (lf 1144045712428351662)) (node (lf 12550643867) (lf 35738222026781) (lf 136904298930391) (lf 3195139)) (node (lf 10773348927599370608644) (lf 17114325175) (lf 69825364418639) (lf 3309875))) (node (node (node (lf 13221601413) (lf 1884262) (lf 13221601413) (lf 13221601413)) (lf 15906218125) (lf 119311039013001) (lf 66527500738633)) (node (node (lf 7674566190327676371080) (lf 138553766936676) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 270245118056103956) (lf 15101206735) (lf 67076786634802)) (node (lf 51131384569877) (lf 95509714830349899919622172) (lf 6376087579) (lf 3260685)) (node (lf 56628540153895) (lf 106115557171361) (lf 140202699579599) (lf 3227973))) (node (node (node (lf 13355835527) (lf 100066832859176) (lf 13355835527) (lf 13355835527)) (lf 12819226791) (lf 5436448837) (lf 15638241449)) (node (lf 46731190509587) (lf 855785096552431766) (lf 5839151123) (lf 8389615675)) (node (lf 999903581619568790) (lf 139100905906333) (lf 53332555702301) (lf 3277083)) (node (lf 819750800968704134) (lf 55531042021381) (lf 1013431976714764448) (lf 3178833))) (node (node (node (lf 110512261111943) (lf 123157516910646) (lf 110512261111943) (lf 110512261111943)) (lf 11215908654132681342992) (lf 15906480269) (lf 15906480301)) (node (lf 47832446984199) (lf 1116994424628740264) (lf 52232641372183) (lf 2089087)) (node (lf 15100813457) (lf 11732696719620923899950) (lf 139103322218701) (lf 3260711)) (node (lf 101716168335525) (lf 56630151028807) (lf 468429893160960036) (lf 3309923)))) (node (node (node (node (lf 2483101701) (lf 125353990062096) (lf 2483101701) (lf 2483101701)) (lf 7315234853) (lf 1646665) (lf 130857454854310)) (node (node (lf 11745239183) (lf 123159530176596) (lf 11745239183) (lf 11745239183)) (lf 3959873587) (lf 1712209) (lf 130857723298000)) (node (lf 12550627475) (lf 68723570860061) (lf 136904298930377) (lf 3260675)) (node (lf 99517145063557) (lf 35738356260913) (lf 123710025195735) (lf 3277117))) (node (node (node (lf 1105927) (lf 98966515908636) (lf 1105927) (lf 1105927)) (lf 4228259887) (lf 8560262138234951729288) (lf 13282196222757368004648)) (node (node (lf 1204243) (lf 139654889193596) (lf 1204243) (lf 1204243)) (lf 1499191) (lf 14027432137) (lf 2039989)) (node (lf 8117288054694580748428) (lf 106115557187741) (lf 122060556427418) (lf 3178773)) (node (lf 10846928735012546469894) (lf 869299194305118368) (lf 1843297) (lf 3162439))) (node (node (node (lf 7305658333200028598407) (lf 126455112319016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040583343) (lf 7315497029) (lf 15638012073)) (node (lf 46732801187861) (lf 104465886920854) (lf 51132995624981) (lf 13946306041455445753914)) (node (lf 1318945) (lf 1564735) (lf 68725718556701) (lf 3211553)) (node (lf 26940786663461) (lf 117111747322053) (lf 6913040483) (lf 3178845))) (node (node (node (lf 110512261177481) (lf 139650191573046) (lf 110512261177481) (lf 110512261177481)) (lf 106114751783057) (lf 6376005711) (lf 69826438291503)) (node (lf 12282159251) (lf 4094124083) (lf 51682885550102) (lf 69827176546366)) (node (lf 123708011454621) (lf 140200686117051) (lf 139103053652125) (lf 3195179)) (node (lf 8560118009301034123400) (lf 56629748359175) (lf 1892455) (lf 3244397)))) (node (node (node (node (lf 4630683653) (lf 1474612) (lf 4630683653) (lf 4630683653)) (lf 12685025453) (lf 57729796874309) (lf 130857387475110)) (node (node (lf 927837190414786694) (lf 139652204838996) (lf 927837190414786694) (lf 927837190414786694)) (lf 1482805) (lf 53331750395921) (lf 130857454665904)) (node (lf 33537319477275) (lf 35738221912093) (lf 1117015867454570696) (lf 3350935)) (node (lf 125906229502117) (lf 35738289143856) (lf 140202833862871) (lf 3211583))) (node (node (node (lf 2617434119) (lf 116558702215196) (lf 2617434119) (lf 2617434119)) (lf 7449468967) (lf 745549) (lf 128108608659625)) (node (lf 1812127763) (lf 34638307581975) (lf 15101206729) (lf 1876181)) (node (lf 8117414157133615890572) (lf 106115557138605) (lf 53332555816989) (lf 3326229)) (node (lf 96218610196615) (lf 1613893) (lf 53332555735073) (lf 3293511))) (node (node (node (lf 40134925950983) (lf 125356405981236) (lf 40134925950983) (lf 40134925950983)) (lf 35737416622121) (lf 14027432133) (lf 68726792429613)) (node (lf 99516339626131) (lf 106115288719529) (lf 50583239802900) (lf 68727731888189)) (node (lf 53330676293649) (lf 69823350956087) (lf 123709890978005) (lf 3178789)) (node (lf 26940786647049) (lf 125908377247941) (lf 59930162520133) (lf 3211615))) (node (node (node (lf 95117487743109) (lf 123158187999296) (lf 95117487743109) (lf 95117487743109)) (lf 97318390276241) (lf 5302181903) (lf 1648386740299874350)) (node (lf 14429642887) (lf 8254906427) (lf 122060287959190) (lf 140203773386943)) (node (lf 29139809902597) (lf 12953575599) (lf 9298167940976408625308) (lf 3326251)) (node (lf 483375) (lf 12027736546106405347334) (lf 61029808365639) (lf 3285391))))) (node (node (node (node (node (lf 141838207991812) (lf 3187075) (lf 141838207991812) (lf 141838207991812)) (lf 12483674284) (lf 127008023060679) (lf 495453140528414758)) (node (node (lf 112711552966797) (lf 139650862661696) (lf 112711552966797) (lf 112711552966797)) (lf 106114751733905) (lf 14027448519) (lf 17114718383)) (node (lf 1270064576834273307) (lf 104466222637210) (lf 119311441764553) (lf 140203706269886)) (node (lf 55528894275589) (lf 17114325179) (lf 69825498701911) (lf 3326257))) (node (node (node (lf 13221568645) (lf 1753174) (lf 13221568645) (lf 13221568645)) (lf 15906218149) (lf 468418346611163144) (lf 66527500755017)) (node (node (lf 2951695233922430500872) (lf 126458870415456) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 32988906012708) (lf 123709085573321) (lf 811091)) (node (lf 51129505521685) (lf 68723570810909) (lf 6241869851) (lf 3326217)) (node (lf 25841275035655) (lf 106115691421857) (lf 140202699612375) (lf 3350935))) (node (node (node (lf 11208302727) (lf 136349911810076) (lf 11208302727) (lf 11208302727)) (lf 11879702695) (lf 1794255) (lf 136904835915945)) (node (lf 84672462880915) (lf 105015777091751) (lf 6107603027) (lf 136904768684216)) (node (lf 14966595735) (lf 139101174472861) (lf 68725987057749) (lf 3326231)) (node (lf 100617059360903) (lf 46734143692805) (lf 53332488618016) (lf 3260747))) (node (node (node (lf 9740205152082650513412) (lf 109963377180726) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 35737416605713) (lf 13758931085) (lf 15906676909)) (node (lf 810733704834072708) (lf 136902151184553) (lf 52232641470535) (lf 563017030879117372)) (node (lf 12953329821) (lf 96114251527134608856891438) (lf 123709890928845) (lf 3162407)) (node (lf 468400752277372936) (lf 1026937276964839556) (lf 59930162274341) (lf 3162467)))) (node (node (node (node (lf 9798992004) (lf 3342715) (lf 9798992004) (lf 9798992004)) (lf 7315267629) (lf 963883583378350214) (lf 128108608413863)) (node (node (lf 918828892453707908) (lf 126457259802696) (lf 918828892453707908) (lf 918828892453707908)) (lf 3691421747) (lf 13893165199) (lf 16040960209)) (node (lf 14698127515) (lf 68723839311931) (lf 136903762043081) (lf 3219847)) (node (lf 99517413531813) (lf 17114325167) (lf 12913153249393756520526) (lf 3326259))) (node (node (node (lf 13221666949) (lf 2031736) (lf 13221666949) (lf 13221666949)) (lf 8707709976289488437388) (lf 8560262142083443769540) (lf 66527500738601)) (node (node (lf 7674638256168252850316) (lf 139653278580836) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 32988905898004) (lf 123709085573265) (lf 2072825)) (node (lf 2213753419977885646860) (lf 95509714816837451367415836) (lf 4501428942933745877018) (lf 3326221)) (node (lf 56627600613383) (lf 106115557105825) (lf 14967038159) (lf 3260741))) (node (node (node (lf 11208417415) (lf 105564391079976) (lf 11208417415) (lf 11208417415)) (lf 11745419407) (lf 6241787981) (lf 128108474212521)) (node (lf 46732801122323) (lf 104465954168998) (lf 6107586579) (lf 8523833435)) (node (lf 999903581619568782) (lf 9298023808194401697964) (lf 68725987057693) (lf 3293467)) (node (lf 1035923583082487942) (lf 11953868503918762827780) (lf 1013431976714698912) (lf 3211601))) (node (node (node (lf 92918464454789) (lf 125356540198966) (lf 92918464454789) (lf 92918464454789)) (lf 106114751783081) (lf 8707854109071898083468) (lf 1135037413527748780)) (node (lf 1252030384766599174) (lf 1116998273120764072) (lf 51682885648454) (lf 69827243532351)) (node (lf 15101075617) (lf 11732696719070832541742) (lf 123709890863261) (lf 3309863)) (node (lf 8560118009301034123428) (lf 43435608825863) (lf 486444291670442020) (lf 3342691)))) (node (node (node (node (lf 4630585349) (lf 126453501706256) (lf 4630585349) (lf 4630585349)) (lf 4094009357) (lf 44535120453701) (lf 1071984270166769830)) (node (node (lf 13892722831) (lf 125358553464916) (lf 13892722831) (lf 13892722831)) (lf 3691405331) (lf 53331750412361) (lf 130857723297968)) (node (lf 14698373275) (lf 35738221977645) (lf 1008925627905638600) (lf 3293443)) (node (lf 125906229469349) (lf 35738356260897) (lf 140202833862875) (lf 3309885))) (node (node (node (lf 1543577607) (lf 100066027552796) (lf 1543577607) (lf 1543577607)) (lf 7449485359) (lf 8560262142083443769480) (lf 13282128667113555558440)) (node (lf 1543675923) (lf 34638307680295) (lf 114912724066449) (lf 2072805)) (node (lf 8117414157133615939732) (lf 139101174472891) (lf 1810525) (lf 3227925)) (node (lf 10847144907794660253702) (lf 869299194305052832) (lf 53332690051153) (lf 3211591))) (node (node (node (lf 1122313) (lf 139649252048936) (lf 1122313) (lf 1122313)) (lf 16040452239) (lf 5167947789) (lf 136904835670185)) (node (lf 46732801122309) (lf 106115288719541) (lf 46734814781461) (lf 2072701)) (node (lf 35736342732817) (lf 35738356244535) (lf 68725718491165) (lf 3244321)) (node (lf 22542605918217) (lf 125907840344261) (lf 194620404039779) (lf 3244381))) (node (node (node (lf 900812293645844612) (lf 109964048269376) (lf 900812293645844612) (lf 900812293645844612)) (lf 12953460911) (lf 7449747535) (lf 69826438094895)) (node (lf 14429642899) (lf 8254890043) (lf 122610110881991) (lf 69827176415294)) (node (lf 1351717) (lf 106115691372719) (lf 9298167940976811344076) (lf 3244331)) (node (lf 8560118009301034107016) (lf 56630687948871) (lf 61029942616163) (lf 3309933)))) (node (node (node (node (lf 4630814725) (lf 1490998) (lf 4630814725) (lf 4630814725)) (lf 11879686285) (lf 44535120437257) (lf 1908841)) (node (node (lf 1187857) (lf 123159664394326) (lf 1187857) (lf 1187857)) (lf 33538661834789) (lf 53331750363153) (lf 129757943038128)) (node (lf 33537051025429) (lf 68723839311917) (lf 1117015867454554312) (lf 3178761)) (node (lf 810742502202318980) (lf 35738289143840) (lf 15101321431) (lf 3244351))) (node (node (node (lf 4764917767) (lf 117658213859356) (lf 4764917767) (lf 4764917767)) (lf 4228243471) (lf 745551) (lf 16712016103)) (node (lf 3422740499) (lf 34088551858214) (lf 123709085524113) (lf 1876149)) (node (lf 10805797015) (lf 106115557138589) (lf 68725718605909) (lf 3211543)) (node (lf 127005338443943) (lf 46734412161093) (lf 53332622934096) (lf 3342663))) (node (node (node (lf 40134925950981) (lf 126455917625396) (lf 40134925950981) (lf 40134925950981)) (lf 26941189333009) (lf 14832771277) (lf 1639370194458083372)) (node (lf 117108525670547) (lf 136902151184567) (lf 46734747664404) (lf 68726792364093)) (node (lf 1297071879269613584) (lf 69823350956079) (lf 139103322218715) (lf 3195173)) (node (lf 57727112224777) (lf 117111747289221) (lf 59930162520101) (lf 3244383))) (node (node (node (lf 95118293082253) (lf 125357211287616) (lf 95118293082253) (lf 95118293082253)) (lf 11879686313) (lf 7449862223) (lf 17114718439)) (node (lf 14429905047) (lf 4501284810151336230938) (lf 118761685827734) (lf 17114710238)) (node (lf 55528894308389) (lf 140200686117039) (lf 1826911) (lf 3178801)) (node (lf 163831125229612) (lf 12027736550504854511622) (lf 61029808365607) (lf 3309935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ba45bc3f109dd 0xaca45cc3f70b0a 0x22ee070819b0692 0x22f607081950565) (w 0x13c245fc6c90ded 0x89409948c1898a 0x1a8c26d48c38446 0x81a463c6e1118b)) (q (w 0x1bda1bac37506fe 0xfc427a48c98d46 0x1c0412882d49197 0xcec1a682070716) (w 0x69415f48cd8dd6 0x1ddc0c581ff06c6 0x1c4438587130eba 0x272467c0070e12))) (q (q (w 0x1a9416048d184ae 0x168c2cc844891a7 0x235e35584f091ab 0xb0246cc0df001d) (w 0x131426e48db851e 0x166c20084fa91bb 0x93416381d091bf 0x1db63fe876c858f)) (q (w 0x2386454816f1109 0xdce1b9837d040d 0x20a2471c5d50c09 0x239641788230a2a) (w 0x962473c4c509dd 0x20243e142598d0e 0x23ae1c7820691d3 0x17b232bc6570d8d)))) (q (q (q (w 0xe3416848ed8d4e 0x193e327882a91df 0x207c40d82dd1041 0x23ce20384fe91e3) (w 0x206c41082e7105d 0x23de35186f291eb 0xb8c41048f989de 0x102428048fb9036)) (q (w 0x1bda47ec5b10a03 0x20243a548ff86ba 0x240639f80ee8e97 0x3c2481c6510d8d) (w 0x9ec10349058e7e 0x8fc11d82be920f 0x24261ea84e28477 0x1baa485c28f0555))) (q (q (w 0x1c643a2490d8cc6 0x1dec3f187c88e33 0x81a3a2c1ff0882 0x243e19b83450d0e) (w 0x23e2488c1c105a5 0xeca241c47d0906 0x102400748f98512 0x24561aa82d09227)) (q (w 0x1df60ff871d0ef9 0xe8a48bc6a90bd9 0x200c3a0491986aa 0x158c2b984488e83) (w 0x10d422e84369237 0x1d1e38e8746923b 0x15d448fc6690dd5 0x248e0dd82cc9243))))) (q (q (q (q (w 0x20c21c2c385040d 0xa240fb49258a8e 0x24a632c86ea924f 0x1bda495c4c509bd) (w 0x15b42e4492d8d9e 0x24c62b28448925f 0x7fa499c6ab09bd 0x1234346477b8ef6)) (q (w 0x19ac13f869e926b 0x7dc1138696926f 0xa240fa49398caa 0xc64154493b8caa) (w 0x153c19386e4927b 0x250614782a8927f 0x1b924a1c5731211 0xd7415f49458d92))) (q (q (w 0x252618d8944928f 0x252e1ea84b50871 0x1b924a6c327054d 0x1aac154494f8d4a) (w 0x254e1aa82be92a3 0x1fea4aac58709dd 0x19ec4abc44111d2 0x256e1de842092b3)) (q (w 0x20424aec15d0b89 0x200c388495f80c2 0x258e003877712c3 0x110400389610f89) (w 0x259632c86e292c3 0x24024b3c01f03c9 0x1c3e003870d0e1e 0x1f12480c28f054d)))) (q (q (q (w 0x1a842f549699006 0x25b61e284da92d7 0x14d24b7c4c512a9 0xafa4b8c10f0aca) (w 0xd341034973851e 0x15d4498433b8676 0x25de0bf85ec92eb 0x5440a583050721)) (q (w 0x1c6e38e871a8723 0x1c7626d86a70bd1 0x3a4bcc223040d 0x78a4bdc0e101ba) (w 0xd744b9497d82fe 0x152406a84dc92ff 0x1b8432c86949303 0xfa44aa49838d92))) (q (q (w 0x26163598825098a 0x11224c3c6a5057d 0x151c4a249898cd2 0x26360d189469317) (w 0x17b24c7c31b0dc9 0xed24c8c17f0c62 0x81c16f899386e2 0x91c1448283039a)) (q (w 0x1b8418486590d2e 0x184430780530dca 0x151c4a488210d92 0x1abc41886b5103a) (w 0x183e35988251066 0x3544cac1671031 0x2524410860f09c2 0x20744158547078a)))))) (q (q (q (q (q (w 0x1abc35a86b11062 0x261441384071046 0x183e35988251066 0x261641385b10dfd) (w 0x13bc4c24997898a 0x1acc412899707d2 0x184430786ff0afe 0x121c33684488c1f)) (q (w 0x1a524c2c69d0d2e 0x19bc4cbc69d0442 0xd0c1b949998d2a 0x266e0b383bb0772) (w 0x263a4cec6c90dc1 0x1a4cfc6c90a8e 0x1372388c7130e22 0xf1427047138d56))) (q (q (w 0x93412383b29343 0x1c4e38982aa9347 0x26961268247076d 0x19ba4d3c37905a1) (w 0x26a634b869d08c2 0x10924d5c10d0299 0x3a416249ad878a 0x26c63be8800935f)) (q (w 0x26ce43783c510cd 0x81a4dac4550dc1 0xf1c44649b7837e 0x258c0ff49b9879a) (w 0x26ee35282a892c7 0xafa3bbc77703fd 0x1a8c37049bd8d52 0x1a9437049bf89ba)))) (q (q (q (w 0x270e35085e89383 0x81a3e2c7c50881 0xce410349c58666 0x1a8c37243398692) (w 0x14d24e4c4db138f 0xaaa4e5c5ab021e 0x1fc11749cd9266 0x274635286f6939f)) (q (w 0x1a4e9c54509b5 0x170a384c70b0e12 0xdec380470b8a92 0x275e07484f493ab) (w 0x11224ecc57f0b85 0x131427949db821e 0x19ec1ac89b093bb 0x277e37986f70482))) (q (q (w 0xb0a4f0c28f0585 0x170a4f1c4f30d56 0xc6c4b249e58b0e 0x279e085813692cb) (w 0x1d224f4c94f0551 0x1b2449f4749900e 0x257624f895c93d7 0x27b606f810b018d)) (q (w 0x4da4f7c3870e0d 0x35415449f1821e 0x151c37249f3864e 0x27de13483a493eb) (w 0x23a622088e90fb9 0xc0c1a749f98b26 0xd3e127809c8607 0x27124fdc6a309dd))))) (q (q (q (q (w 0x169437f49c5867a 0x20cc30788290c22 0x53424789da8c23 0x172a4edc8d502a2) (w 0xef427149fd8b3e 0x28062aa86e493ff 0x1aa42f54a03864e 0x155446e4a058556)) (q (w 0x1a742308696940f 0x13cc353860488c3 0x282e13b83b89413 0x1372506c0950161) (w 0xddc1034a0f8aaa 0x1fc09e4a1186e2 0x28562ca84f89427 0x1c0a50bc0f909fd))) (q (q (w 0x286e1bd8a198b3a 0x287619a8343040d 0x81a50fc5a50e05 0xa0c1dd4a218506) (w 0x1eae40487aa9447 0x1d12500c6c91401 0x1822512c6730cea 0x12f421c4a278d4e)) (q (w 0x28ae28a89029453 0x2872516c63f0d8d 0x28be1dc83bb06ee 0x9dc1038a1d1325) (w 0x27124c9ca2f0506 0xcf45114a2f84ee 0x15b425985d2867b 0xeec14183729447)))) (q (q (q (w 0x167c2e84a31876a 0x12b42cd85d09467 0x28de12383b8946b 0xed41dd828106e5) (w 0xdc41bb8a209473 0x13ca510c3b50776 0x4341834a3b944e 0x28fe1bd82ce947b)) (q (w 0xaca520c50509f9 0x184a011c023004a 0x43409b4a438ce2 0x18cc314888e948b) (w 0x29261f884f2948f 0x282a525c0490c31 0x19fc37f4a0b86ea 0x1c6e38d8006949b))) (q (q (w 0x10a2527c6390c31 0x28dc1674a5180c2 0x72c1694a3786ee 0xee41bb89c494a7) (w 0xfc43054a558776 0x296604a815094af 0xe1252dc0930161 0x94416743858716)) (q (w 0x297e2ea860694bb 0x542530c59d09f9 0x298e1c482cd049e 0xfc4532c5d50c11) (w 0x29a61bd82d094cf 0x29ae25e8641086d 0x29b60b783730771 0x81a537c3f113b9))))))) (q (q (q (q (q (q (w 0x28de1a28337146e 0x29c61a28337040d 0x283a521c3e91485 0x8141a94a7381aa) (w 0x1b2437a42058402 0x29ae2058a6a86a7 0xb0453ac3550e05 0x25a43d64a778d4a)) (q (w 0x28824b4c3d10882 0x1c0a52aca55145e 0x22b253cc207070e 0x234253dc891078a) (w 0x12c1a748d18922 0x237e28588de869f 0x23f2534c2d714d1 0x188c53348fd81fa))) (q (q (w 0x24e613f893894cf 0x28e24edc16913b5 0x16342414a3982d6 0x1c5e38b80068907) (w 0x1a386c70d000d 0x1dcc0ff40078e2a 0x1dce3ba81fe8e2b 0xa6a0ffc77903fd)) (q (w 0x1e3414d47758f16 0x1e263c4829a8ef3 0x110214dc78f0535 0x1f0c220478b8f82) (w 0x1e3e3e384408f1b 0x11023e0c7c90881 0x1fac2eb44418f96 0x1f1e3f785d68f87)))) (q (q (q (w 0x175a3e4c7e90bad 0x1f9c2eb47cb8fda 0x1f9e40586d48baf 0x1b523f4c80f0da9) (w 0x201436a47eb901a 0x1e6e403879a8dab 0x1ed23b3c8070ecd 0x201c38a47b5900e)) (q (w 0x1e2640387888e2b 0x175a3c5c8070f15 0x201c36a45d7900e 0x1d7e404875e8dab) (w 0x1dca386c8090e19 0x20243c647739012 0x1f2640487c88f1b 0x1cda391c8030e45))) (q (q (w 0x200c3b047379006 0x1dae401876a8ec3 0x1ee23d6c8030f59 0x200c3ba47b99006) (w 0x1f0e40187c28eeb 0x1cb23d7c7fd0f5d 0x1ff43c2472d8ffa 0x1eee3fe87ba8f0b)) (q (w 0x7fa003c7fd000d 0x1ff43c741ff8ffa 0x1c963f187248f1f 0x1d3a39dc7e30e75) (w 0x1f8c3ac474f8fc6 0x1ec63f187b08eb3 0x1f423dec7e30f79 0x1f8c3f047d18fc6))))) (q (q (q (q (w 0x1c5e3f187168fc3 0x1e923e0c7e30f81 0x1e9c3b247a58f4e 0x1d463d387508ecb) (w 0x1c9a3b8c7a70ee1 0x1e9c39e47278f4e 0x1e663d387988e7b 0x1d6a397c7a70e5d)) (q (w 0x1e9c3c3475b8f4e 0xa6e3d3829a8f0f 0x17c23d3c17f1409 0x245c15347e382fe) (w 0xf6400747ed82fe 0x18cc317888c8fdf 0xa4c14889628ffb 0x12f41ed84389007))) (q (q (w 0x70c30c48058c96 0x199425c8694900f 0x202e1c282d09013 0x1722406c4550e89) (w 0xddc1dc480f895a 0x281633886f486ef 0x29f62f586a10dc1 0x29fe26484c712c1)) (q (w 0x1a9c15981770bd9 0x2a0627084db0192 0xaa2541c57f0a05 0x6bc4b14a859266) (w 0x68c0f14a878352 0xa0413a82069513 0xa062c1892c84eb 0x297a496c0bd0209)))) (q (q (q (w 0x16a44b84a8b835a 0x2a3607b80c692e3 0x2052547c0dd0216 0x1c3a14a9182d6) (w 0x2a5622a84e09527 0x269a54bc2970581 0x1ab254cc2d701fe 0x14e426d4a9b8bba)) (q (w 0x2a7e2c185c2953b 0x6e40f14aa18a72 0x2a962d887029547 0xdb2553c5371251) (w 0x21d21b4c36903fa 0xb021b6c3790702 0x7fc3ca4aa98d56 0x1c0a197c32f1557))) (q (q (w 0x2abe2d88aad8702 0x23a29ec53d153d 0x6ac161408f88ce 0x1ec03880b2953f) (w 0x296e0358a5a9563 0x1402559c381076d 0x151c2e3450181fa 0x2ade3c8832a956b)) (q (w 0xdac55cc1ff0f41 0x1ab255ec2f31577 0x1b343724abf852a 0x3a561c3151583) (w 0x1bd2562c0f701fa 0x1be2563c235046e 0x2aca564c235046e 0x1fcc3304ab382ce)))))) (q (q (q (q (q (w 0x83c2288acb8f16 0x8cc4c38ac6959b 0x1c543bf4987846a 0x17c2568c26d159f) (w 0x1e2c3e64ad3803a 0x13e256ac4a30f9b 0x83c3304ad7880e 0xf3c38d87b295b3)) (q (w 0x141c27e43cf803a 0x2b761c6870295b7 0x2b7e17c87750eed 0x1c0a570c67b0de9) (w 0x1aa43044ae386f6 0x8d411982c495cb 0x2ba611a82be95cf 0x1ab2575c7750d59))) (q (q (w 0x8343744aed8baa 0x196c1e5871c95df 0x2bce1878ac095e3 0x196c22689c30dc1) (w 0x2bde2ef86ac95eb 0x297a57cc03f0c11 0x17aa57dc2370466 0xf2c53f4afd8baa)) (q (w 0x181257fc4dd09c2 0x2c0e23c8b0188fe 0x2a9257cc03d15f1 0x2c1e4328b05871a) (w 0x1a72584c2fd06d5 0x17542f44b0b8cfe 0x2b4e0c08ad2961b 0x2c3e22984590be1)))) (q (q (q (w 0xdca588c0ff05a9 0x1df43fc4b138cd6 0x1bda56ccad9162b 0x17a258bc3590da2) (w 0x19fc3824b1988b2 0x2c7620386129637 0x2c8633f8b1f8c82 0x10ca591c5d515f1)) (q (w 0x19742f84b258982 0x171423b86f2964f 0x8343714b298b12 0xd641cf4b2b8cba) (w 0x2bde36c8af6965b 0x21d2597c9c30dc5 0xc400748758b62 0x2cc636f85f08063))) (q (q (w 0x2cae32e896b1655 0x2bba599c01b03c9 0x141c4794aef841e 0x1134228871c91e7) (w 0x2cd62f386e88e3b 0x1bd259bc5890ded 0x1a1437f4b398da2 0x25c25880ae9677)) (q (w 0x1a042068492967b 0x124e2d780970962 0x231a59fc10505fd 0x197a5a0c44d08a2) (w 0x8645a1c7c10fee 0x2d1e400867a968b 0x2d2603f866b045d 0x1a7a5a5c31f12c5))))) (q (q (q (q (w 0x1b92589c3b71626 0x19fc30a4b4d8d96 0xc3c5964b4f8c82 0x974131877a965b) (w 0x2d4e1af83a296a3 0x2d5634181c90c29 0xdba5abc36f073d 0x126c2e3436f8f42)) (q (w 0x2d6e28f84fc96b3 0x13fa5aec35b0745 0x1c0a5afc4090202 0x2c5c3a24b61870a) (w 0x47e08f852e96c7 0x1c0a5b2c4c709b5 0xdd43804b6786ea 0x17542f64b698506))) (q (q (w 0x2db622886e096d7 0x2dbe146816b076d 0xa34260816b1625 0x2a2c23d86089627) (w 0x2dc60d685d50c4a 0x2dce320867f08c1 0x2b5a5bac67f16d2 0x12d42244ad78a0e)) (q (w 0x178c3704b778952 0x1bfc12a8a7896f3 0xd7445f4b7b8e06 0x2c9e0bd8b2696fb) (w 0x170a5bfc1a703cd 0xe3c3814b818a9e 0x2e1619086e49707 0x160c3e04b878a9e)))) (q (q (q (w 0x2e2e37b8b898b12 0x1f125aec25d16b9 0x251a5c6c5890b06 0x125c2e24b8f8d4a) (w 0x2a762638a9c9723 0x170a5acc54516b1 0x3fc4774b938a8e 0x2e5e1c083b2972b)) (q (w 0x81a5ccc49d0b8d 0x21ca5cdc28304ee 0xc244e44b9d8a8e 0x10042244a819502) (w 0x2e8636586e0973f 0x2e8e20085af09f1 0x2e9648e83e70869 0x7325d3c0f7001d))) (q (q (w 0x2ea630c861304a2 0x2eae21b8027085d 0x13ea5d6c3e7085d 0x40427d49af935e) (w 0x1b2437944098812 0x81c1c38700975f 0x26625d8c28504f2 0xe3c3804bb38d0a)) (q (w 0x2ec434e4bb58d0e 0x108423c85c49763 0xc7c1d24bb7892e 0x2eee2f184da9773) (w 0x2c025decafb0745 0x196c2f44b0187da 0x17545804bbf8782 0x2f0e1f684209783)))))))) (q (q (q (q (q (q (q (w 0xfea581cb030b89 0x1ec43fb4bc58082 0x745e3c65f07a2 0x2d925e4c4dd0432) (w 0xf2c4634bcb8bc6 0x7440f84bcd8cb6 0xd6c0d882be979f 0x2f4e0d982c297a3)) (q (w 0x2f5623b84730c09 0x1fec33e4b039606 0x2c401080ae97af 0x2f660dd82ce8043) (w 0x13e25edc3c51391 0x8540c44bdd8b4e 0x1c1c338860697bf 0x18525f0c6e50d42))) (q (q (w 0x184637686130c22 0x15ea5f1c31b0dc5 0x197a222c57d088a 0x15f638a857b8fe6) (w 0x1c2a5f2c5131205 0x129c2e84be782b6 0x2725f5c5a317d3 0x16640a6814b04a6)) (q (w 0x122c2094253888e 0x28de51b8a2097db 0x292a5b4c67f16d1 0x199434f4a4b808e) (w 0x2fc633586ea97df 0x13fc27e848b0821 0xcf41ba83b497e7 0x2144313885497eb)))) (q (q (q (w 0x1c243d483d097ef 0x2fee03f80b297f3 0x22da5fec3430761 0x3a416681a3144e) (w 0x1852513c8cb06aa 0x1102307c6130c1e 0x29725ffc4970e7a 0x68c5334a5d84aa)) (q (w 0x300e02781ce9803 0x275451f82d114ba 0x68c16649d586f6 0xcd413a899a947f) (w 0x301610a8aca866b 0x145a242c4830909 0x1f1228bc6c70d66 0x28e20c4c1890ec2))) (q (q (w 0x92c50e4335866a 0x59c1c083b50e0a 0xf142f64a399336 0x302613b83b2980f) (w 0x4d2605c4bd0d3d 0xe920a4c1470292 0x1742606c31f15de 0x30462858c0f897a)) (q (w 0x304e291852909b9 0xb0a60ac6c90d59 0xc845004c17835a 0x306e19089449833) (w 0x54260ec6870e09 0x172212bc70504ae 0x138a60fc4bd0a16 0x173a071c0e307b2))))) (q (q (q (q (w 0x12f42e543d98986 0x308e20186129843 0xa3c3564c258d12 0x30561478c14984f) (w 0x1a14614c5a10e09 0x30b606a893c9857 0xd1c3754c2f851e 0x30ce2d287049863)) (q (w 0x30d634285b30e09 0x19a45d6cbab1759 0x30de60584bd0a16 0x13fa61cc35d0739) (w 0xe7a61dc4fd0916 0x1e041354c3d86ba 0x30fe13483a28f03 0x2982620c1750b9d))) (q (q (w 0x14427e4c4381fa 0x143c27f4c4589f2 0x13c27f4c47809e 0x312625c85d289ff) (w 0x1acc3588a4b1749 0x292e00486450816 0x18425d2c1690b99 0x161c5be46118cfe)) (q (w 0x313619382a89897 0x3132280c59f0a01 0xd044864c4d851e 0x3146124869a989f) (w 0x14d2629c5a30b95 0x101c30d4c558b2a 0x316632986c698af 0x316e2b781690b95)))) (q (q (q (w 0xa9a62ec35d0581 0x311c30c4c5f8636 0x311e32284071752 0x318625d80810165) (w 0x1e4a631c4a90d39 0x100c21b4c658e6e 0x31a60ad839e98cf 0x136a635c41109f1)) (q (w 0x70c0f94c6d8a8e 0x31c633385f298df 0x2cea639c1c305a5 0x8940cf4b3b8b42) (w 0x31e08880c6833f 0x68c088c38d05a9 0xc6c1cf4c758c12 0x2eac23283e698ef))) (q (q (w 0x12b45d94c79885e 0x235c1614bb38886 0xce41c38a3c91af 0xa1413c8c7b840e) (w 0xd5c05b896298fb 0x31fe15f8bd10586 0x104a483c26f120d 0x10bc21c848d0092)) (q (w 0x116429184409903 0x186e33f861a9907 0x32161b083630e89 0x1814304823d0369) (w 0x33c06b871a990f 0x322e2a389c89913 0x46262ac55f18a9 0x12cc2244c8d860a)))))) (q (q (q (q (q (w 0xe143804c8f894e 0x6c38d8c829923 0xa9c37282a90dc6 0x200e40182a89927) (w 0x1c3a64ac3250dc9 0xabc1478293003e 0x201a64bc4d90552 0x2a7c0c54c998c7a)) (q (w 0x1ddc38b876101da 0x8543744c9b8ef6 0x13ca64ec325054e 0x327e07682c30082) (w 0x1faa650c47307f9 0x13143564ca38f82 0x2e060ad8b80994b 0x329e0dd83890599))) (q (q (w 0x13c2654c407149d 0xd545524cab91ee 0x32be33f8700995b 0x7ba658c4550841) (w 0x15fc3824cb3831e 0x161c3794cb58ce2 0x151c46e4cb78d92 0x32ee32f86e29973)) (q (w 0x32f61e2862d1501 0x16fa65fc67f1351 0x5544ec4cc1882e 0xcf450589c493b3) (w 0x12342074a0b97ea 0x330e4038bf58c2a 0x318a662c3091565 0x5c41db4c638d0a)))) (q (q (q (w 0x331e2a384dc82e3 0x1e52664c3091251 0x1e5619683d10f5e 0x1ab24ffc0c913fd) (w 0x14442e94ccb8d9e 0x12542e24ccd897a 0x184631f8610999f 0x3242553c309154d)) (q (w 0x1a7a668c66b0cfe 0x2482669c6690972 0x142c2804cd5868e 0x29963108a648a03) (w 0x2c8a66bc62114bd 0x188457e4b238c42 0x2f362a88bcc99b3 0x2a2a52ac2d714a9))) (q (q (w 0x82c5954a8b8c4a 0x2bc62a88af09657 0x2bd238ec44f0e39 0x15445a04af5889e) (w 0x18a431788aa9683 0x2054310881699b7 0x337e0bf890a99bb 0x338629c85450881)) (q (w 0x2fda4bbc5d512ed 0x257c4114bf7948e 0x338e310897692bf 0x1fb44b68aa70fc5) (w 0x2be44b14aa78c5a 0xa9c11a82f3016e 0x25cc16181e30556 0xa9a672c1ad051e))))) (q (q (q (q (w 0xa3c67281e3041a 0x2bec0f14ce5835a 0x339400982aa99cf 0x6b431281e5051e) (w 0x33a60bf8ce58baa 0x1c6c675c7c70d59 0xfcc1f880eb0572 0x33b627784f1117e)) (q (w 0x136c26283c5078e 0x61c1554cef898a 0x33ce262896c99e3 0x299a67ac4650dd5) (w 0x12f428d4cf7835a 0xafa67cc5cd0b9e 0x181a67dc2f305ea 0x8dc11a89bd937a))) (q (q (w 0x33fe1f8860499fb 0x15b42244d018baa 0x14442e44d038abe 0x5d42e94d05897a) (w 0x341e25e85110ad6 0x1642684c62f10ad 0x136a685c78d0fba 0x2fe4686c4410a7e)) (q (w 0xa5c1614d0f8e36 0x26d426d4d1181d6 0x745a54d138aa2 0x2d2e26e84db0dca) (w 0x3456384873501b1 0xfac4738475084d 0x3466105818c9a2f 0x63268dc2650949)))) (q (q (q (w 0x1a2c3834d1d8eba 0x17a410a86609a3f 0x3452690c6a70bda 0x140a691c0eb01da) (w 0x15bc2e74d258b3a 0x16842e74d278972 0xc7c3724d29894e 0xafc01e80f09a57)) (q (w 0x162c3794d2d8582 0x5b40a54d2f8d9e 0x34ce46986f49a63 0x1d1269ac7bf07f9) (w 0x108269bc58b0b1a 0x113c2e14d398c5a 0x125c3a24d3b8b8a 0x20bc28488269a7b))) (q (q (w 0x1c5c3b781b68a13 0x18ee31d8b1c9a7f 0x350656a82670e89 0x20926a1c6af1061) (w 0x1852284c6c30a12 0x11026a2c1c30c7a 0x86c34c4d479912 0x1c2438f4d49844e)) (q (w 0x62c38b87629a97 0x1ddc3b581b49a9b 0x353e2c686f8836b 0x1ab457f85251945) (w 0x328e2c386f895ff 0x301a6a8c6ad0fce 0x12d434a4d538baa 0x11cc4b04d558cd2))))))) (q (q (q (q (q (q (w 0xe941ab8b509aaf 0xfac2104d59873e 0x23ec47c4d5b892e 0x181a6aec3931036) (w 0x25ca6afc2c30d52 0x13f26b0c1b106c6 0x198c34f4d6381f2 0x4ec0a1813c9acb)) (q (w 0x33d62318cf49acf 0x1c026b4c17f0555 0x940f7490f921e 0x8ac09e4d6b83ea) (w 0x1f542ac4d6d845a 0x6c6a645598f16 0xeda6a6c2a70552 0x25ca110c22b0442))) (q (q (w 0x32143a28353047a 0xc9418985510a7e 0x137c15285f09adf 0x13ba6b8c3c50c5a) (w 0x1f1a6b9c58d07d6 0x35d61f883f31912 0xa9a1b7c1ff06dd 0x2dc68a4d77830a)) (q (w 0x16142c087c49af3 0x35f611b867a9af7 0x27a26bfc2e105a1 0x25826c0c55501aa) (w 0x34c0668d83877e 0xfac2628a0709b6 0x1aa44c84d8587e6 0x5fc38949918556)))) (q (q (q (w 0x36262c388be9b0f 0xff26c5c6390c29 0xafa6c6c7c50f72 0x6b415f4d8f8bfe) (w 0x1b242c38cee9b23 0x364e0d681e699df 0x25f26c8c28f1b21 0x300c1684d95835a)) (q (w 0x1c6c69a4c03859e 0x365e3be8b469a6b 0x275e16a83e913ad 0x13c26ccc4cd0d59) (w 0x1c3c2794d9b81d6 0x367e4e882be9b3b 0x36862868515081d 0x368e3b482110ee5))) (q (q (w 0xb126d2c53709b5 0x8642f54da789da 0xc5c3be4da98422 0x232445b4dab8616) (w 0x36563128d949b5b 0x36be1488293150d 0x36c60d68ae5128d 0x36ce187831f0e89)) (q (w 0x24126dac3c512ed 0x36de14b89058e1a 0x1926dcc17d03d1 0x3b451d4d4b9a96) (w 0x1d843bb4a3b87f2 0x1b2c29f86e09b77 0x287e1c68a1e9b7b 0x2b960d68ae5057d))))) (q (q (q (q (w 0x367a6dfc0cf0e1d 0x6b41ae8db11b4e 0x13fe02984fe9b4f 0x1b8a6e0c177054d) (w 0x1c5c3b74dc38d92 0x371e29d8a249b8b 0x33fa6e4c17f054d 0x16fa6e5c8b70d4e)) (q (w 0x131426d4dcd8b0e 0x13602684109b9f 0x32f26e8c3c509bd 0x2f7c2f44dd38a8e) (w 0xa441534dd58bda 0x162433986f29baf 0x376e29f8b649bb3 0x162c2774ddd878a))) (q (q (w 0x7926efc3f10996 0x98c0f44de18c06 0x1f342524de382f6 0x27b607a89ec8f9b) (w 0x37960c083cd0bd9 0x379e0d783f914c9 0x27f26f4c3591671 0xbcc1a949fd8a16)) (q (w 0x1ddc0d587109bd7 0x1b2c29186e09bdb 0x1b3418986e29bdf 0x37ce2f382a69be3) (w 0xb426fac3090dd5 0x4c3884df785b2 0x37ee1de892a9bf3 0x41a6fec2dd0771)))) (q (q (q (w 0x1dcc3b44dff85f6 0xd643bd4e01836e 0xde46fe4e0386be 0x38164ab8d7c9bfb) (w 0x1102703c4c51a25 0x15c46184e0988f6 0x383610582a69c17 0x181a707c3c50fd9)) (q (w 0x152c5cc4e118d42 0x384e07687109733 0x28ea70ac1d512e5 0x9043034a3b8366) (w 0x16c458d4e178472 0x25cc0ea82a69c33 0x3876147839d1c37 0x2642549ca931a59))) (q (q (w 0x23b24c8c17f078a 0x30fa476c96d078a 0x1aac4c04c3f82ba 0xa942f64e1f985a) (w 0x38864b689a10d4e 0x388e1aa81a312e5 0x79a712c0d70e21 0x389e1fe803b0082)) (q (w 0x38a61d2831d1c05 0x13bc715c03f1af1 0x2772716c4c51182 0x1ee406c8e27016e) (w 0x38be22087c50e7a 0x38c6009818103d1 0x7a2719cd8d09e5 0x4941ce4e35803e)))))) (q (q (q (q (q (w 0x2fe426d4e378746 0x38ee1fc84f29c73 0x11041e8852316c9 0xdc4ee4e3d8f66) (w 0x12c12781ce9c7f 0x380c6a74e4182a2 0x390e1e889690f62 0x2c661e58b1909b5)) (q (w 0x34363d983d11a19 0x2eba722c5250d59 0x16342778e4788f6 0x1e3c3ec855a9c93) (w 0x123c04984129c97 0x1462726c4330162 0x393e21a8433097a 0x13ba728c43f0ab5))) (q (q (w 0x16941ec4e539942 0x16941c687049cab 0x35f459c4e578cfe 0x1bd272cce030b1a) (w 0x11046be8b190d42 0x2c643c64e5b9002 0x19ec17f87fb0d52 0x1df40828b390da2)) (q (w 0x2d3272dce5b0ea2 0x396c6854e5d8a7e 0x11cc29c87c49cb7 0x17142778d3b0b86) (w 0x1c742e34e5f898a 0x37741fe4e6199c2 0x2ec2731c7bf0882 0x2ec625e86410cfe)))) (q (q (q (w 0x136a732c65d0dc5 0x34444b04e678796 0x168c2244e69835a 0x20dc53488389cd7) (w 0x287c4434e6d9096 0x1de2737c87d10ca 0x43c6474e7185f2 0x5bc2d2814d0b9e)) (q (w 0x7a411981b8991f 0x15bc2244e7383ca 0x1e2a73bc5611ceb 0xd541a94e7988f2) (w 0x39f602081e49cf7 0x39fe0ba857119f1 0x12fc6b2c64b1ac9 0x1fcc3668cba9d03))) (q (q (w 0x14fc3c587451d07 0x3a1e36686e29d0b 0x6340f381f90371 0x39ca744ce731a32) (w 0x170a745c4410ee2 0x24b417f4e8d99c2 0x3a4612d83b69d1f 0x1bd2749c45509b5)) (q (w 0x1fac3564e9586ba 0x11041df8d349d2f 0xd746d382c50356 0x131427984790b16) (w 0x364c68c81e49b4f 0x1c5c69a8763035a 0x79468c81e69d33 0x5c20d8bf89a33))))) (q (q (q (q (w 0x3a762d28cf89d37 0x2c5c5a88e290745 0x3a7e18c82ae9c53 0x2aac1964ea182fe) (w 0x3a8e10c86609557 0x11ec3a24ea5855e 0x1c5c3bc4ea7975e 0x1b2470384409d53)) (q (w 0x39ca755c58b0b1a 0x1dcc23f87690c0a 0x7940f482330e8a 0x3abe1a383b69d5b) (w 0x3ac618b8185055d 0x1bdc37c85251c11 0x393a704c7171c06 0x3ad602b8eb38c82))) (q (q (w 0x2ebc45f82411d4d 0x3ade35d88309d4f 0x3aee29f8eb9903a 0x3a9c732c31f1cc9) (w 0x208458b8eb70d92 0x137c22984ef103a 0xff275ec4c509ba 0x1c6c3dc80bf15da)) (q (w 0x1b2423d84410f8a 0x3af2576c03f175e 0x3aee26284dd1d76 0x3ac75eca1f103d) (w 0x20640b48e9c9d7f 0x20cc35d8831140e 0x1344361881d1052 0x137475d853709ca)))) (q (q (q (w 0xe046474e9d898a 0x208c41488191066 0x281c29f8aed1d77 0x23040748e9d1d72) (w 0x1374229853709de 0x131426f83c5079a 0xff42fe86ac95db 0x3a7621f85251a5e)) (q (w 0x38a4744815700c9 0x3a744b4855b07ee 0x1ed43b287270fae 0x1ecc3d887ad0ece) (w 0x2fe41e880bf0f52 0x1c9e277803f08a6 0x1ab468c87650f8d 0x1c3c30e80bf0346))) (q (q (w 0x1d9e2928d2f0ce2 0x1f143ae876b1d11 0xfc441687670f16 0x114c39383eb0836) (w 0x1c9e277803f07d2 0x2fe42928d170f89 0x3ac47f87111d36 0x13bc01f84530e4e)) (q (w 0x2042393c8c1098a 0x7a412d82691d02 0xf1c00b801f1046 0x20ac41488310e4e) (w 0x78c30181b88e4f 0x1b8c22082150ee2 0x7e4131831f08f6 0x3a9c5d78b7d0d92))))))))) (q (q (q (q (q (q (q (q (w 0x114c58b87270a7e 0x230426284ef007e 0x1d9e35b88308e4f 0x395c41647b59056) (w 0x25a407583f7103e 0x3a223ebc03f17f2 0x1d943b8871b01d6 0xfac20d83f10882)) (q (w 0x11223ebc03f0fae 0xf643328e298b2e 0x5cc325869f1a52 0x96c1348811097e) (w 0x5c00f882303d2 0x14fc40c87d7078e 0x1c9c41987b5140e 0x114c29b84ef1182))) (q (q (w 0x20a426284dd09be 0x33b474444bf9056 0x1b244b4841b07e2 0x1c9e22087710eca) (w 0x5c00f8de11b19 0x2ebc23d8727078e 0x14dc62788310a7e 0x1314277803f08a6)) (q (w 0x1c9e415881d1182 0x5bc647851b0b99 0x281c40c85a50702 0x1c9c41986bb1062) (w 0x207441484bf1042 0x3a427284d10d86 0x137429b84df1182 0x1adc42e44bf898a)))) (q (q (q (w 0x1c64077451b90c2 0x1f5e0c681e28e4f 0x2fe2430c30f1d0d 0x3a6c1f881ad12ce) (w 0xf1c1f5896092cf 0x12fe57684be989f 0x3ada576c71b1c11 0x151c75c4c8f8a8e)) (q (w 0xfdc0d4874499db 0x378617b86ac9a53 0x25a43a3800301dd 0x382629c845319c2) (w 0x12fa71ac0171c69 0x12fe26284dd19da 0xb42740c1cb0c31 0x154c4b04e899422))) (q (q (w 0x2cca2a9c0d30a82 0x3b0615e8b338026 0x7a2761c0d30e1d 0x2d42762c0130036) (w 0x1b5c75c47278e4e 0xe146b6869a9d8f 0x5cc1ec82d50dfa 0x207c40c88110986)) (q (w 0x9a40d188291066 0x6c76281e504b6 0x14dc0648e2d0026 0x2dc76188c101d2) (w 0x230426284ef007e 0x20440b98e548dfb 0x395641488331032 0x3952764c6410c35))))) (q (q (q (q (w 0x155475b4e5584d2 0x180c15e8e8a9d97 0x14fc5d788bf08f6 0x79401f88310aa2) (w 0x38b4009801b0d76 0x13bc14e88c1097e 0x1c3a745cecb098a 0x3b362778ecb807e)) (q (w 0x10fc367867b0df5 0x3b461df84409d9f 0x2b0c19482410eed 0x28065008baf117e) (w 0x3b3646084c51d99 0x20c2769c25f0eed 0xaf47674a019402 0xfc468c8c4f034a))) (q (q (w 0x1c6c40083c5077e 0x13bc01f87170ec6 0x280268cc8c1098a 0xfc6bc87110d76) (w 0x2dc26d84ef003a 0xa7425f84c51182 0xc5c1574a019d16 0xe544e84e8b82f2)) (q (w 0x7c15582af03d2 0x24344154ed5802e 0xaa40bf8ed78612 0x3b5457682930556) (w 0xfc26f84531d16 0x207446084c509de 0x35c6df4ed98a6e 0x36fc76c84dc9b7f)))) (q (q (q (w 0x230426284ef007e 0x3b545764ed9903a 0x2bb626f8e8b08a6 0x1ddc5a883171871) (w 0x137a76dc7110e2e 0x69476d80d71daa 0x2c5c76c80eb12fe 0xfc500881d1042)) (q (w 0x3b5646084c509de 0x3b660bc820d055d 0x1bdc23d86cf0881 0x83c0f44edb8df2) (w 0xe543be8eda9dbb 0x11ec7254edf84ba 0x3b8637b86f90d9e 0x106c1f881b903cd))) (q (q (w 0x1ddc3d8876b07a2 0x3b7c770835f1c06 0x3b3a76fcb17185a 0x233c62781fd06c2) (w 0x5e44008bf912ce 0x3ac485871b02fe 0x2304277803f051e 0x131426e84df08a6)) (q (w 0x313c6ba8cca92cf 0x33c26283c5077e 0x3b8623d867a9d9f 0x1b4415f86fb035a) (w 0x1bee0fe8361052a 0x1314277841b1a31 0x3b8e500881c9a33 0x3a960bf8ea50f4d)))))) (q (q (q (q (q (w 0x313c1a385411031 0x3a9441583d1121a 0xfc38d87b30ff2 0x14dc36b88c109de) (w 0x131426e84df08a6 0x3b9e35b882a9dcb 0x3ba614982ab02fe 0x5f41e68ed7055d)) (q (w 0x14dc26f8ee91dca 0x259a76bc4c509ba 0x39ca4b3c90b02fa 0x3364411882d1d6a) (w 0x1344361817f12da 0x5fc2f883bd09b2 0x15c41a3890d1056 0x33c06b870d0ed2))) (q (q (w 0x35440c8e0b0cb2 0x3b961b983b49d6b 0x35b475a82b505da 0x5d470583470ae2) (w 0x3b5c06480d51032 0xfc1f484e50d86 0x35b646084c509de 0x3ad620d83f11ce5)) (q (w 0x7a476bc0a91a95 0x3bae10682171dd3 0xa9a553c3c5154d 0x1ddc04881791dd6) (w 0x34d46c8836306c2 0x3b3c1e8843b089a 0x1c443998c890f66 0x3bb614780cf01ae)))) (q (q (q (w 0x3bbe1478179119d 0x3b8c76a8a011ad9 0xaac1498ecc9403 0x131426f817f079a) (w 0x3b560bf8eee9adb 0x2212500ca011051 0x2304277803f1dbe 0x131426e84df08a6)) (q (w 0xc4c7534edf8552 0xaa476f8eef8a7e 0x5fc0bc8ecd0526 0x137c22984ef02fa) (w 0x3a9a76fc4c509ba 0x2bb4442853f064a 0xaac15782930522 0x2304277803f1dbe))) (q (q (w 0x131426e84df08a6 0xaa477788309d4f 0x137c22984ef0526 0xcb276fc4c509ba) (w 0x180c6948baf0a82 0x1c543b587911ce6 0xa441198ed90eee 0xaac15781e503d2)) (q (w 0x13bc01f817d002e 0x137426f84531182 0x5e476f4eef898a 0x3bbc76682930556) (w 0xfc6df8ea70726 0x3a9e46084c509de 0x22fc19283630eed 0x3b5415388311dbf))))) (q (q (q (q (w 0x322438888010df6 0xa3c075896701ae 0xfc5008ee31d4e 0x280626288c109de) (w 0x1f02753c0b71d85 0x27443798e7108f6 0x22e47394e718d4a 0x1cfc3a1878d0eda)) (q (w 0x3b8e3b58e729d87 0x3bc60f287771a52 0x2a742a28ec301dd 0x4c00e801b09b6) (w 0x13bc01f8ea71c5a 0x3a9e46080b7098a 0x3464239844d0945 0x1f4c26d85bf02b2))) (q (q (w 0x35e438d85490e16 0x2dc26284ef007e 0x381268ccea71182 0x6b42a286f908f6) (w 0x79426d8a9d057a 0x4c00e801b1d8a 0x230425f8ea71a32 0x346650084c509de)) (q (w 0x381645c88b712d1 0x3a9e36882f30ded 0x79c701823d0df1 0x1e6420d8ac9065a) (w 0x33846c687c10e8a 0x3a9c2a385450a72 0xfac72187949d87 0x38147538ec308f6)))) (q (q (q (w 0x5e476682930552 0x2304277803f02fa 0x151429c84df1302 0x131426e85471ada) (w 0x2bb47778ecc8f2b 0x13743ca82ab0526 0x230426284ef007e 0x1314277803f1b7e)) (q (w 0x8340f147959182 0x2bb61ae82bd065a 0x25cc37c81a51dc1 0xa9c76f8aed1b22) (w 0x20043c986fb1daa 0x259c06b8c890e22 0x26043ca828f01d6 0x1314277803f1a32))) (q (q (w 0x26ca37dca011182 0x334446647958d6e 0x1adc45788431156 0x19fc30947958f2a) (w 0x22ba500c63912cf 0x2bb643788a5143e 0x12b4668c4b90891 0xfc0be870e9a33)) (q (w 0x5c39381e89adb 0x35b415582911d96 0x1e544184727807e 0xfc462785410a7e) (w 0x5f40bf8bf9082a 0x19823cac4530a6e 0x2fe43d38da90dbe 0x1c343fc87691d6a))))))) (q (q (q (q (q (q (w 0x137426f84530e36 0x230426284ef007e 0x35b615586a9055e 0x1e442a0853f0659) (w 0x3b6411987151de2 0x35b400b81e503d2 0x1e5415582af0522 0x137c22980e90e4e)) (q (w 0x1314277803f09ba 0xfac1e847959182 0x1f543ec878b0f5e 0x1f2a3ecc4530ab6) (w 0xfac1f88d6d8f82 0x1ea41fb85d69c87 0x1ab472183d112d2 0x3b0e22987d90dba))) (q (q (w 0x79c03284a10151 0x20c435b8aec9d9b 0x3b862628ec30a7e 0xfac72187c11d2d) (w 0x1b543e586ac9d2f 0x25a43d487b107ee 0x15041888e9707a2 0xaa40bf8ee114e6)) (q (w 0x1e5400182930556 0x13bc26e84df08a6 0x1b5637d84bf098a 0x1f123cacea30fd9) (w 0x3b4a770c5510a7e 0x15c4421426584ca 0x192c2f94ed3914a 0x352c0f24eef8cc6)))) (q (q (q (w 0x1c443bb82650466 0x375e1898dd69de7 0x3bd636683150dcd 0x208440e8a69103d) (w 0x394621d8e5094d3 0x128477bc0a504d9 0x3b5e76b81e69df3 0x3bee5438ef303c5)) (q (w 0x834356860103c5 0x3bec192832d0fd2 0x394277ec7110f26 0x25dc3f68d350dbe) (w 0x35c06a84d90fc6 0x1b5277fcc890fb6 0x1314277803f1b7e 0x2dc3874f019182))) (q (q (w 0x1314277803f1e07 0x1bf426d4f059182 0x1b5437d8f05003a 0x3bda37ecf01098a) (w 0x1dc40dc4f0783ba 0x3c261f583f10882 0x3ae42a8853f1d76 0x136c11985371042)) (q (w 0x7400d8ec503ca 0x1bec78280d30026 0x13bc01f80e90daa 0x1bf478088c1098a) (w 0x313c3e58e448dab 0x137426f817f08a6 0xfc4262828f1216 0x39160eb84288dfb))))) (q (q (q (q (w 0xd5c2278f0192e6 0x1ab429287e90ab6 0xa3c262817f1aea 0x1dda782c4d90fb6) (w 0x3c360f18f0b834a 0xd6c0d2823b0489 0x313c3698c9b16a2 0x35d426d86ad077e)) (q (w 0xfc433c86fd1e0a 0x200438b84c507d6 0x5fc1478c2d0e36 0x114c5fc4f0582f2) (w 0x31fa787c4dd09be 0x394471c4f11835a 0xbdc3f44e398876 0x78a78ac5251e27))) (q (q (w 0x5f44854f17834a 0x1bf47874f1981ae 0x3c6438b84c519be 0x3b478c8f049e37) (w 0x2d447864f0581d6 0xa3c15383170616 0x1ba474984409e3b 0xa947828e5d1dc2)) (q (w 0x1c4438d84c51e3a 0x3b478d8f190e2e 0x25ca749c3eb01d6 0xbf47804f0583ae) (w 0x14942ad87e9089e 0x3c0606a87db09b2 0x6944b9823503cd 0xefc22086d31936)))) (q (q (q (w 0x5e478084db0836 0x1b4e1f5828f098a 0x136c106841b03d1 0xa9c17b8f15065a) (w 0x35414784c50da6 0x3b4676884da8da7 0x1ab43698ee10d96 0x1e4c262828f1aea)) (q (w 0x2c3c75146d387d6 0x25b470787e31dc2 0x3a4c369817f078a 0x1c6c3fc84c507d6) (w 0x3b478d8f190e22 0x1f6c71c46d381d6 0x1e47664e0f8e36 0x116c2278ed69c73))) (q (q (w 0x1f4c11d8e399c72 0x1c84388872b0e36 0x24471c4e938e1a 0x1cac38d87d31d26) (w 0x1c3439087110e66 0x3be2390cd35035a 0x113c77b4e3980f2 0x7740488e3908b6)) (q (w 0x1c6c3e9872119fa 0x6b43c187330e56 0x1c443ab81631a6a 0x3a4e11f80908e43) (w 0x115c76b8cfd1e0d 0x1c8426d8bf9089a 0xa3c0bc8f1102c6 0x3a4c0d687830eae)))))) (q (q (q (q (q (w 0x3547078d351b22 0x1c863888733098a 0x3a8e1068cfb1de5 0x6b439081e3054e) (w 0x13141478e0f1a6a 0x76477b472181aa 0x7f467d8ecd9dd2 0x3bac03c832d1df3)) (q (w 0x32840b183cb08fa 0xa9c78e84db1a6a 0x1c840bf8eff19ca 0x1efc38b84c5051e) (w 0x1e0c3ab872b0e36 0x1c8606a87110f26 0xe7417e835b0eed 0x5843e582690d5a))) (q (q (w 0xc6c0bc8d591e22 0x3c063ab828f1e3a 0x1e43668f0b1dad 0x1f2c21d847d0d5a) (w 0x1efc38b8d351942 0x3c2e388872b0e36 0x136c78fc4550dd1 0x343e3888ee11a1e)) (q (w 0x25cc790c2350eed 0x3c2c35681d50d9a 0xa9468783f70f96 0x1c44262828f02f2) (w 0x3c2a791c0d50e2e 0xc4c1928ef31df6 0x3c040b18f23054e 0x1d5c38b84c5051e)))) (q (q (q (w 0x3ba2785c0d50e22 0xc4c0b1847d1de6 0x327469a8ca100f2 0x33945e682a71e3a) (w 0x1c84785817f1dfe 0x1d5c78d80d50da6 0x1c4438b87bf0e56 0x3ac1478f190e36)) (q (w 0x154c4b646d381da 0xaec12287768e43 0x1ab215cc2950572 0x1b9a77fc2bf05fa) (w 0x78c36585e7023e 0x13bc69a81ad1cd2 0x69477a87769cd3 0x7a40f3817b0bce))) (q (q (w 0x208c759882c9e17 0x39a41fb8f0b00ae 0xfa427284d10d86 0x3b4075871109de) (w 0x136c1de8af11182 0x39a62628e2d0aaa 0x131427786d31d71 0x3ace37d86d51182)) (q (w 0x33ec15f82fb0261 0x352c0508265052a 0x115c69a8e99035a 0x1c4426c8bf90876) (w 0x3974365811e8143 0x1f5a08fc555098a 0x389c68781ad0652 0x36145fc80a10876))))) (q (q (q (q (w 0x3acc2aa84db023e 0x13bc36984bf1c5a 0x1c6c3df86fb098a 0x3b407587170ec6) (w 0x1c82050c6d51182 0x39a4098c4c507d6 0x38b446080eb01da 0xafa17dc4c509de)) (q (w 0x8d42f387219382 0x2d445688ef3034a 0x2b0c17d8aef04ca 0x4c4759855509b6) (w 0x38b438887170142 0x1b4c25f80ed01d6 0x1b5446084c509de 0x346c3be40a18df6))) (q (q (w 0x1e3435687cf0d9a 0x3b8429f87c30882 0xfac214844f1d66 0x69400e84db1d8a) (w 0x4c0f282bb035a 0x1b4c25f80a10036 0x1b5446086fb09de 0x14dc72a4131898a)) (q (w 0xbec75d882085f7 0x34c074813105f7 0x7426d85371d8a 0x13bc36984bf0142) (w 0x131436a86fb1182 0x129413483308263 0x149c3cc87d105fe 0x2b6456687f90fee)))) (q (q (q (w 0x3a3a198c20f0cc2 0x398c36f87450ea2 0xfac21483311bba 0xbec10784c509b6) (w 0x37945698b0f0d42 0x6b415d85370262 0x79426d81a5057a 0x7400d8ec501a6)) (q (w 0x1b4c25f80a10026 0x230407480ed09de 0x28637d84c50daa 0xaa2098ccc109b5) (w 0x313c1498e971bc2 0x137c15dc4c51c86 0x14e42a28ce11912 0x4c417dc3eb098a))) (q (q (w 0x131446084ef007e 0xcc42a381308663 0x3542098c4c509de 0x1ebc18583970bae) (w 0xf4415485c50f52 0xa4c45c847308f6 0xfc3938e090006 0x14e446084c509de)) (q (w 0x3c6a198c4d90a8a 0x2304198803f01d6 0x136409884c509de 0x2fe474d8db88663) (w 0x1ab470287ca8a4f 0x5e43cc832d05ee 0xaa415587b30f62 0x1b4e001829307a2)))))))) (q (q (q (q (q (q (q (w 0x79414882331de1 0x5f478c8ed90556 0x1b4c5fc8e9b0a4e 0xfc4c084d90662) (w 0x4c446084c509de 0xe72198c5450a72 0x3c740f382a5057a 0x397c0ae870f1a96)) (q (w 0x2dc06b87170e22 0x230426284ef007e 0xa9c70a870e8a4f 0x397c148830b0732) (w 0x35c38b871116a2 0x1314277803f016e 0x137c09888c10a4e 0x1712293c4c50662))) (q (q (w 0x1e40eb80a702be 0xbf40fd82a712e6 0xa3c35687e91e2a 0x11cc23e87cb1e06) (w 0x1d5c39587171172 0x13bc01f80b70e22 0x3c5417e8e1a88fb 0x3c0c14786ad0fd2)) (q (w 0x338445c847d0f96 0x35c64487170a4e 0x151419884df016e 0x13bc01f89810a72) (w 0x21da198c8c1098a 0x16cc224447d9dde 0x4dc0a685650a4f 0xd1c1db8b9b021a)))) (q (q (q (w 0x1b4e457884310fe 0x35c5fc844d0b7d 0xcc426e84db016e 0x230426284ef007e) (w 0xcc637d80a10262 0x3224239844d1a19 0x137426d85bf01ae 0xfc09883310a8e)) (q (w 0x1bec26288c109de 0x3adc28d41318142 0xcc609880a10a8e 0x170c00e815b1c59) (w 0x3c0a28dc4c509b6 0x352a36ac03f003a 0x113474c85c102b2 0x1b546608bf90876))) (q (q (w 0x13bc00e803f1c5a 0x131446080b709b6 0xcc409884bf0142 0xcc673688348263) (w 0x136c277801d1c55 0x3a9236ac4c51182 0xf34149871b0ff2 0xaac2a285470e4f)) (q (w 0x1ebe0bf84dd09be 0x1c5c3888f1d0e1d 0x230426284ef007e 0x13643ca87e28faf) (w 0x1ebc64487f90a8a 0x131427788c1007e 0x20d61c08cae8f2b 0x33ec1324acd911e))))) (q (q (q (q (w 0x3b244164cc183c6 0x15944f84acd959a 0x2b344258cd50892 0x29ec76488b08acb) (w 0x33040d18565116a 0x17040aa815f1042 0x34d4650830908e2 0x3b2c1478ce5054e)) (q (w 0xfa44c085d90df6 0x1d5c64487bf0192 0x35c06787d70e22 0x13bc460803f0f5e) (w 0x1e5426d896d02fe 0x159609884c50142 0x3bec22083131cb9 0x16fc32e84731942))) (q (q (w 0x151c5e68a7d12da 0x322406787bf0aca 0x13bc01f87af01ae 0x284262817f1182) (w 0x170675c85658262 0x16fc1e6811f1aad 0x151c5e684db0daa 0x2dc277803f0b82)) (q (w 0x4c405084c51182 0xaea050c565097e 0x2b74437413187e6 0xefc1f98c4e8577) (w 0x159601d8e7c897f 0x17062bf8add103d 0x28237dc03703c9 0xf437d47958b82)))) (q (q (q (w 0x20ca2b2c56509e6 0x9a40b046fb8f2a 0xa94701839d073e 0x5a467c479582f2) (w 0x1f5e41488190f5f 0x29ee2208b0f1ccd 0x1c9a566c6631861 0x137426f82ab161e)) (q (w 0x163453d472782fe 0x1c9c64486fb0b16 0x13143da817f0aca 0xac0cf46fb8142) (w 0x5e419182ae8057 0x320c149871a833f 0x137c3d382ab079a 0x3672393c17f09ba))) (q (q (w 0xf341498a7b88f2 0x131426f82ab0e4e 0xa4477d472782fe 0x13cc07587089983) (w 0x114c2ad87d90faa 0x1f6607580c28fab 0x1ab423f860b0f95 0x1f9c37e8441034a)) (q (w 0x3c3c38d8ed51936 0x48c3ec80070e2e 0x304c64f8f190622 0x137c229828f0552) (w 0x242c0bc84c509ba 0x4c407584f28dfb 0x161c6bd89690e22 0x114c37e87d50b0a)))))) (q (q (q (q (q (w 0x3c6426e84df1826 0x4c6262828f193e 0x383c1ab8f05084d 0x16443f4847908ea) (w 0x1ab43ca852b0fca 0x3c740bc8f110f8e 0x1c4438b8c8901aa 0x4c406787090ea6)) (q (w 0x3c64262828f193e 0xb0c0d68d348dfb 0x182c120867c8f2b 0x1f2c3eac1ad1b22) (w 0x14ac71e86ad1aea 0x1314147843f087a 0xbf43f447e79002 0x25cc30587c70d5a))) (q (q (w 0x3c4c3564ce5851e 0x6b40eb87c7054e 0x11fc707842719ca 0xa3c2c8847908ea) (w 0x3543f38d0d8fca 0x131406787171912 0xd8436882fe9a37 0xa3c0bc82a5119e)) (q (w 0x3644378860a919f 0x2447754d4b835a 0x1ab417b832d03f2 0xa9c6a5cd4b0f8e) (w 0x11041df844d119e 0x3bb42c5858d020a 0x131414781631a36 0x1e443a98c8901aa)))) (q (q (q (w 0x1cc4003874d0e12 0x343268dc0cf0e1a 0x33c64480d5098a 0x6b43778cea9a1b) (w 0x352a675c2c30582 0xa9c67584ed0842 0x34340b18105119e 0x148c2ad8e51089e)) (q (w 0x35437e8d1b09b6 0x1e443a98c890fb6 0x1cc4003874d0e12 0x28409880cf0e1a) (w 0x13141478c9f1e32 0x7541ce41058df6 0x19e42798ce5057a 0x5e41528f1107fa))) (q (q (w 0x20043df87171e3a 0x136c1df85810b0e 0x35ec644858519c2 0x3c6409880cf0e22) (w 0x19e6262828f193e 0x21fa37ec4ed0f29 0xe04369447d88fa 0x11f435b88af1522)) (q (w 0x20d4458447d81d2 0x29c23e88b5110a 0x25cc0bb81d703aa 0xbdc17e8091054e) (w 0x1f1c35687e903fa 0x1bf427987d5051e 0xefc22684570cf2 0x338422584db077a))))) (q (q (q (q (w 0x16142c385811af6 0x1c444008731020a 0x3540678c890e1a 0x3c6405081310192) (w 0x1bec262828f193e 0x3ba40ec8e38820b 0x1ca42508eeb00f2 0x69404887090efe)) (q (w 0xf2c386873102fe 0x1c243a98163078a 0x5fc751897c8263 0x7643e9813083b3) (w 0x1e47664131878a 0x4c423a84811dd6 0xf2c0b181d9034a 0x322406a817f078a))) (q (q (w 0x1c243bf87530e52 0x148c2ad4131819e 0x4c426d41d9961e 0x3540bf84c503b2) (w 0x399a098cc890fb6 0x4c42c28d7b19c2 0x322438b87111e3a 0x5fc48582a7019e)) (q (w 0xa3c78c8c9f020a 0x41605084c50df6 0x5f474587090af5 0x4c61548293055e) (w 0x1d1402e8b5116fd 0x1c520ecc9690f82 0x197c0f387f304ba 0x11e42798037007a)))) (q (q (q (w 0xa44371813103b2 0xabc154817d0d4a 0x3672098c31b1d16 0x13141498bf9189e) (w 0x1644512860a83b3 0x1d143e187dd0352 0x109a17bc7c50f1a 0x1f1c1e8860b03ae)) (q (w 0x75c12242fd8f66 0x6a430541dd83ba 0x109c1e887a90bae 0x1e943be836903ba) (w 0x120423f858d05fa 0x3b0c35682f708ea 0xaa40bc83130dba 0x151c53981d90556))) (q (q (w 0x304c26e85510262 0x1292098c4c509be 0x69c21381e704be 0x1d141f9805d0f9e) (w 0x32ea0ecc9690f1a 0x109c1e887b10fee 0x11e423a84f3006e 0x1a94148829f03b2)) (q (w 0x1f2a0eec56502f2 0x109c30583d10f62 0x11d423f8037007a 0x3b0c0ec86ad09e6) (w 0x77415483130dba 0x29cc098856502f2 0x304c26e85510a8e 0x3ab2098c4c509be))))))) (q (q (q (q (q (q (w 0xa4419282331de2 0xabc0f281e90d52 0x40be80170556 0x137c60985510262) (w 0x13ca098c4c509ba 0x11545fc870f1d6a 0xa8435284d90dce 0xa8c2b2870d0ed2)) (q (w 0x76606780d7098a 0x15943888a7b1dc1 0x77606780d7098a 0x131415181d909b6) (w 0x115432f41d98262 0x327423ec6e9053f 0x1ab22adc7f90636 0x13cc25f8d750a56))) (q (q (w 0x131406780d70e1e 0x175e33f8d8a8af7 0xa941898efd1a69 0x10f43878d0f09e6) (w 0x156c2bd83d10876 0x29cc64487b31d56 0x13140ec80cf01ae 0x1c0a2bdc13109b2)) (q (w 0x1ba233cc82106da 0x1ec43fb86d38cbe 0x13cc01b842707a2 0x35c685847908ea) (w 0x1594152817909b2 0x251472e8f1f098a 0x13642bd8565054a 0x2840828131098a)))) (q (q (q (w 0x1ba422a8b428df7 0xa9437d85850b02 0x13642bd856502f2 0x131405081050262) (w 0x11e407784f28af7 0x322400384410e86 0x1e06780d7098a 0x1bee2a8825d1d09)) (q (w 0x1bec1ce8e030b21 0x151c3e0878d0fba 0x2d5a37dc5510a46 0x7fc3ac87a102c2) (w 0x1f0c3fa46fd8ef6 0x1b3474386ad0cbe 0x182c134825d0dfa 0x13cc01b803d03ce))) (q (q (w 0x1bec23c847f0b1a 0x1bee2a88547098a 0x1f742c886c91975 0x151c3e0878d0fee) (w 0x2cfa398c5510a46 0x19e4419477f86d2 0x1c37d87310b1a 0x15440ee8179054a)) (q (w 0x7642bd84db0a46 0x29cc050857f0262 0x3302098c4c5020a 0x175466c86ad0cba) (w 0x10fc29584f31a6a 0x774003870f12da 0x159439380d7019e 0x1314098817f15e2))))) (q (q (q (q (w 0xbf2003c1050142 0x3ac23a847f0e36 0x3b0c35684f305ee 0x15440bc83130dba) (w 0x242c60982a90a8e 0x3c6453984dd09be 0x4c6262828f193e 0x3b5a0ecc1ad0c15)) (q (w 0x326c0d28973046a 0x1ca4147817900f2 0x1b7415341dd8e12 0x1f1c35686cd03ba) (w 0x1084780816303b2 0x11e423a848108fe 0x151c26c85511dc2 0x1c4438b8c8914e6))) (q (q (w 0x4c406787090ea6 0x3c64262828f193e 0x33c38b87e683bb 0x4c46448eab1e32) (w 0xbde262828f193e 0xc4c1328f170ef5 0x3274374815f054a 0x164422684550b8e)) (q (w 0xbf63f2828f0882 0xa3c15381790da5 0x8d40f1457b8876 0xc943bd81a512e6) (w 0x1ab4366857b054a 0x11e423f81d90f8e 0x136c2ad82f705fa 0x1fe4755875303ba)))) (q (q (q (w 0x322438487170e22 0x29cc0508131019e 0xa3c64f8f19020a 0x25ca098c007098a) (w 0x1dec0d2897d046a 0x33c18983250e2e 0x4c40bf890b054e 0x1c1478f19193e)) (q (w 0x20a2003c4c5020a 0x1db4739410599f2 0x7760038eb88263 0x229217bc0cd0aa5) (w 0x3ac54b42fd8d6e 0x7c00b81e48aa7 0x1c122adcd110e36 0x182433886a912a6))) (q (q (w 0x1c6a2bdc1ad03b2 0x154c6d382c50356 0x49c1cf467986ba 0x2934416412d825a) (w 0x1bee14a8efe8da7 0x2e42a98b090d59 0x742ad871b034a 0xb5c40f455b8f4a)) (q (w 0x1ca63668abe8e4f 0x1cf452480b701b1 0x1cc600e844112d2 0x20a23b6cae3103d) (w 0x1afc415479182de 0x1c3e9c81d0f2b 0x11e468547d583a6 0x9a437e47dd89e6)))))) (q (q (q (q (q (w 0x1840b046fd84ba 0x233e1ad877a8fcf 0x13ca4a9c25f15a9 0x389c53dc1e7006e) (w 0x69c09285c712a6 0x5ec2f387450dd2 0x1ee43888de70aca 0x2b0c2c285811af6)) (q (w 0x159475486ac92a7 0x14ac6f785e70bba 0x3a453488329523 0x2a44685847909e6) (w 0x74c050800712a6 0x25b457880d3019a 0x2b0c26284db0faa 0x267414d8a9a92a7))) (q (q (w 0x2b0c4a986c91d56 0x1c05084c509b6 0x254e06687d503a6 0x1d12534cda90655) (w 0x1974548cd2919ce 0x1b3453486e90bce 0x13cc6c685d50d5a 0x36400280b70172)) (q (w 0x35ec22087370f32 0x31b41e683c50796 0x1c26285850b02 0x254c3ea81d30142) (w 0x2afe6948ce6952f 0x13cc23c8a911b19 0x179c32e85651af2 0x397437286e90d9a)))) (q (q (q (w 0x2bc40e980070142 0x131426d83cd12da 0x1b345344a918faa 0x1ab405c8d149613) (w 0x37bc2f385dd0aca 0x2c243704b578a56 0x1cec2f085e70f2e 0x2dc78180d90aca)) (q (w 0x2d5c685847909e6 0x74c05080071522 0xf345788a9712a6 0x2a5e3ea84c509b6) (w 0x177406c80b90d59 0x1b24755899d0e7a 0x131426d83cd152e 0x1f540e980070142))) (q (q (w 0x254e26284dd12a6 0x342a54bc26d1545 0x7f477b4aa38a46 0x1d5c3c4807902c6) (w 0x1cdc57b872d0f0a 0x15940f387350e72 0x3c0c01e803701b2 0x11d424084f3016e)) (q (w 0x1e2632e8aa308f2 0x1d2c3b9879f0efd 0x8cc73987690ed6 0x379459986a90baa) (w 0x4009801b1c62 0x1b6432e87890006 0x28429184c5165e 0x1f542a385550aa2))))) (q (q (q (w 0x254c26c81d3000e 0x1e2605b87dc8eff 0x15440508523098a 0x2c260e989530a8e) (w 0x3c1c01e803703cd 0xcac0b184f303fa 0x11e423a848100f2 0x1cb43c287970eae)) (q (w 0x1ce439d87370f16 0x2c2406c8d150e6a 0x1b7c56985f102f6 0x28429184c50efe) (w 0x1f542a385550aa2 0x254c26c81d3000e 0x8f411c83528e5b 0x1b2456381e30eff))) (q (q (w 0x39cc0308a971613 0x2a5e597865d15ee 0xcac0fe82f315c1 0x2a5c36f85f102f6) (w 0x13cc35685d51b1a 0x1b2400280b70172 0x39ca54bc7c10ffe 0x4c00d8de50baa)) (q (w 0x2a5c570c0d90002 0x1dc439e87990f0e 0x1314396858d1d56 0x15542a880a10a46) (w 0x13640e980070faa 0x72d92a6 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,50779349004302458756177961),(16,7674638256168252850309),(17,846777897163235461),(21,98967322140813),(24,108312969494662),(38,1035941177416278159),(71,887303695062114436),(80,50779349004306307181355049),(99,986374640124461203),(113,8117540287063193264261),(130,74961592161385315866771552),(136,140200014823574),(143,37782400260718419656286229),(150,418870503634346005),(152,992859347341563968786670878726),(164,8228238735114278961292),(184,7121298999746992775313),(196,222852783928990245327164710916),(207,238715522013962260),(218,17531416839961858464342022),(236,4058752127206894788649),(238,50779459761337440662102057),(255,220455974060076),(258,1135011022027219100),(272,1067459227310989472),(285,30239925592079),(297,68010157747887788702957702),(299,9408839381174497575062),(300,9408695258289840373902),(306,1783457341564592145),(314,106115355779217),(320,69825498669118),(333,15089697890763104739346),(335,1639370194458026028),(348,980481758603432138102689423374),(349,1148543264204030006),(355,1035932930072174726),(379,3431477246561202905094),(381,171522917990568800625094639678160122585094),(382,139103254118496),(385,9298023808193998979227),(407,37478951172067865758367772),(408,47153641555681391724101660),(410,106115221397649),(412,103915996954781),(413,139100905914525),(414,869295895300382880),(423,113260906021007),(425,69827377872958),(436,1432213955031851062),(438,106115690905654),(439,4648863265240792809516),(441,12953575596),(442,140200686117036),(443,7121271975400449630368),(450,140200551833772),(456,628940642424331266672850813070),(487,25390246441303524251942918),(492,1013431976714305681),(516,8191327264457543311495),(544,224306412503116),(546,1135030266232471708),(560,130857454641328),(574,110016861721360227189096492),(577,69824827482127),(578,38387453479846891496267846),(585,127008023109777),(607,27204041057644087159070738),(639,118761685573767),(640,123709488177287),(644,136903760986196),(651,9187523506980571906232),(653,240188780772717486579781107733),(659,140202699604172),(670,572010485097168925),(681,47832917008403),(684,29017651170518961356374044),(685,4560673912694392422201056499906984671342403590),(690,3837314625581896466439),(701,77077211823232327721869353),(702,4021840609816753848364),(736,17113538614),(747,140203236565158),(775,1121527164670107745),(776,17114800359),(781,1148545463832068262),(797,1071983720276877513),(807,128106594902116),(811,1121515067961442473),(828,172880724286826282951706006767200196804612),(873,17114579046),(874,28413151353713248478396437),(893,441397847418920998),(894,20937288205884716693054849181219627036),(900,213856219611140),(901,436900846605959197),(902,216055242866692),(903,243207025469734916),(904,218254266122244),(905,414377898519330836),(906,213858904293420),(907,222652312633348),(908,3318039),(909,224851335888900),(910,468429892288651341),(912,4612172457768839995430),(913,3252489),(914,3318025),(915,106115288703030),(916,563003834994483255),(918,2535600813381247291310272325951509),(919,3350797),(920,140212952347006249076664966660132163518485),(923,3252501),(925,3318037),(926,3350805),(928,3252503),(930,3320765255823988736044),(931,3350807),(932,3186971),(933,3219739),(935,3318043),(936,3350811),(940,3318049),(941,3350817),(943,3219749),(944,3252517),(946,3350821),(947,1876092),(949,3252519),(950,140202632290358),(952,3350823),(953,216057927548972),(954,14646976032994075500562),(955,217707194990636),(956,14905230450026009223186),(957,222105241501740),(958,224854020571180),(959,69827377356839),(960,14462468055461750177808),(962,3285297),(963,3350833),(964,2555821323262962288069097570869267),(965,213861052039244),(966,216060075294796),(967,220458121805900),(968,12953329760),(970,1482852),(972,3350845),(973,3187007),(978,3350847),(979,3984965149811403989012),(981,3219781),(982,3252549),(983,74961702850860256048349341),(984,3318085),(986,1015908),(988,3252551),(989,3285319),(990,3318087),(992,222657145061452),(993,218259904036963),(994,217709342736460),(995,224307217989731),(996,216060880781411),(997,222108194734179),(998,3542180230654153293840),(1000,3318097),(1001,819252),(1002,4464580495180378578985),(1003,74961592161385315866247196),(1004,26297162090371741957390355),(1006,311989907624873326180309762070),(1008,3318111),(1009,3984965149812410720297),(1011,87046201115900767813992457),(1012,15053110685878018850874),(1013,14905536733288342437946),(1014,3837377668281373466665),(1015,959377234770149510),(1022,1026930674324283433),(1025,18135842856281024290144260),(1026,8449622214435878797445),(1027,1044962120432017577),(1028,1071984270032773325),(1029,1148519072331563158),(1030,32946549349750620708782124),(1031,1013431976714764495),(1050,17114652865),(1072,68726725025851),(1082,1004420926618452022),(1115,463922444504809545),(1116,463924093772251215),(1117,828761848849604741),(1118,6936804533563372576901),(1119,69827377741886),(1120,51682885672982),(1121,6383316631413488566420),(1122,67626139820100),(1123,563009333223923780),(1124,69825297276990),(1125,463922444504735766),(1126,77078356115904377541337238),(1127,14905261980171605827628),(1128,131401304367238),(1129,67624126308374),(1130,15101321420),(1131,423386197419933718),(1132,959353042293014660),(1133,34088551882774),(1134,50583374045204),(1135,1013428127551529110),(1136,1134995625105686592),(1137,495453140528439366),(1138,119305065463880),(1139,51682885673030),(1140,192970331111500),(1141,140200551858348),(1142,3837377681477190885412),(1143,140200082071702),(1144,101709120978984),(1145,1040449725718405270),(1146,101712879157288),(1147,69826371108947),(1148,869299194305118377),(1149,101716972797992),(1150,1148536666665328775),(1151,572024229194113079),(1152,32989040255012),(1153,136903694819512),(1154,387322213545590788),(1155,106115355779241),(1156,8117540287063462060180),(1157,30240126828564),(1158,139103590645948),(1159,1148557006153957565),(1160,828762948092739719),(1161,968384434159108228),(1162,101167351906367),(1163,468429891147554852),(1164,105007722922016),(1165,121510330744989),(1166,8560262140434176327816),(1167,139102986543292),(1168,139101979771037),(1169,7010591510958125162646),(1170,138544975421525),(1171,8560158546095726952584),(1172,139102986403949),(1173,47834460618772),(1174,1270064574820999191),(1175,9335065933273479381197),(1176,1139532215585702045),(1177,46733808001044),(1178,1144045712428294318),(1179,1139538263033618601),(1180,8781555503777529012360),(1181,7416460413525734768776),(1182,292763116192899092),(1183,563017030140600349),(1184,32989040254996),(1185,7969952819276588228756),(1186,69827377725500),(1187,571992890495352870),(1188,572025878327337013),(1189,8560262144832491298952),(1190,562979093835186205),(1191,68725651243059),(1192,45633759518740),(1193,2535600813381431767769754219495465),(1194,572010484829143110),(1195,201766424133708),(1196,4095636601008770613294),(1197,887266306565939270),(1198,436900845800923153),(1199,109960826789897),(1200,3320765255821304053764),(1201,2140029502323630850052),(1202,1067421839351357493),(1203,140203303690438),(1204,30226466255621554296102916),(1205,554002134774620196),(1206,454914145604223049),(1207,572010484829167686),(1208,139102919516317),(1209,34088551882790),(1210,139103053660317),(1211,3837386693623106936873),(1212,103916332499109),(1213,99516339626118),(1214,3837377660034230853670),(1215,571992890495377446),(1216,436895898602479645),(1217,8781695128557029662812),(1218,8781695134059420057773),(1219,69822679752751),(1220,139104127500494),(1221,572025878663045180),(1222,752170961121763378),(1223,563017029805154357),(1224,3726625148993387438100),(1225,869295895434494109),(1226,12953329692),(1227,130857454665901),(1228,9298230997419579539660),(1229,106115221553309),(1230,69827377856604),(1231,4686035998007666155573),(1232,454914145604149268),(1233,869298094524981415),(1234,869298093920936096),(1235,106115221610646),(1236,9298230997419579277484),(1237,8191210155471317213334),(1238,3837377677628094857224),(1239,67103352950434537419497510),(1240,201764276387884),(1241,8412616117598292582454),(1242,563017029805252677),(1243,1040433780048076967),(1244,1026930671908069381),(1245,67623992074260),(1246,4058752127206357917734),(1247,563009333223923732),(1248,68726725247027),(1249,554002134774620228),(1250,106115557138606),(1251,68725651431484),(1252,563000536661000252),(1253,140202498285725),(1254,382843355278901268),(1255,71333560125763489279221905),(1256,69825297104947),(1257,436895898602676292),(1258,9408875411621388148904),(1259,7342659925882056720471),(1260,122606351818844),(1261,8301953676907440742550),(1262,47834460635158),(1263,38387896237737305700835372),(1264,30240126844950),(1265,391851654179504150),(1266,572010485164728352),(1267,8117414157133615890579),(1268,563000534983155732),(1269,572025878662783005),(1270,117110270566547),(1271,140203706269883),(1272,8117553784115428565140),(1273,562996686222671901),(1274,563017030140862524),(1275,292766963879641105),(1276,4649007398023202455628),(1277,67626274054214),(1278,8302025743298780012704),(1279,990910679572062229),(1280,140203236565190),(1281,563017029335293981),(1282,131400163344446),(1283,562997787881611284),(1284,4058752127208035762198),(1285,1148524020201070752),(1286,7674638264415596716168),(1287,562996688168656916),(1288,106115691372716),(1289,66497856833787026402869393),(1290,1013430327178879174),(1291,972895730301067411),(1292,140202833797310),(1293,1148541614467588279),(1294,106115557081245),(1295,17114603703),(1296,869298094525046944),(1297,9335065929974206242976),(1298,38387490413869084560539692),(1299,3732416484562157569832648654241855),(1300,8560302678878136598664),(1301,136904298799288),(1302,136904701575352),(1303,106115557138609),(1304,106115490054304),(1305,1013428677844271264),(1306,1013428677844263072),(1307,1139516820946346144),(1308,1148539963723677853),(1309,468430991934283783),(1310,104466222637213),(1311,855785096552300583),(1312,1013431976379195542),(1313,127558851878983),(1314,8117414171977224265876),(1315,1035937873579024425),(1316,463918595878494230),(1317,1121523315305422983),(1318,17114652894),(1319,127008962560166),(1320,3837283095438514528273),(1321,1040432681274491015),(1322,106115154485408),(1323,4058752127208035786790),(1324,8191210148874247389329),(1325,7674750854956036792455),(1326,131403989049519),(1327,495453140528439334),(1328,1148541614534877334),(1329,8191183131675536392342),(1330,544992186539229222),(1331,463926292795432998),(1332,6409498956811092008436259306766364),(1333,8523409190730717003911),(1334,1013416031379914924),(1335,463918596079820822),(1336,139101174472878),(1337,562996688168853533),(1338,17114579007),(1339,1148539959025000470),(1340,140202632134828),(1341,257517825333517021816880939015),(1342,4612172464368527310884),(1343,3136320334185749331972),(1344,455616642962511951453179519044),(1345,118210788769887),(1346,382843355748802580),(1347,31131979875570177766735876),(1348,752158315597078564),(1349,495452590638030889),(1350,118207835963539),(1351,118209647976595),(1352,20771641863220689041569824366211072021),(1353,25994192765705135744663556),(1354,490942942623146004),(1356,118210453495989),(1357,4501496501875354673202),(1358,53332421550148),(1359,247725470047715335),(1360,572010485097603104),(1361,4649011904372078657612),(1362,17114521790),(1363,626434233611070915574023757865),(1364,45633893752854),(1365,37479061866046405432672284),(1366,17114579137),(1367,17114521793),(1368,62871559003799854209179781),(1369,1148524020469465245),(1370,563003285440167968),(1371,117268165960611931365933084),(1372,175375997321260),(1373,4648867771589467684908),(1374,4648867771589669011500),(1375,1159778963442092909080234852192434948856422436),(1376,68725651243067),(1377,68725651234845),(1378,14429642884),(1379,69827176046639),(1380,69825296998447),(1381,4575283472122610548780),(1382,1139536614571647133),(1383,167679415926828),(1384,2361444477154332344336),(1385,3984965149810598518789),(1386,3320778767723590647824),(1387,1040453574143418569),(1388,37480722140567033904218156),(1389,999917329072070806),(1390,17114579127),(1391,19042574141505591390339090),(1392,400217923974498900989919239969935930335250),(1393,140202632290487),(1394,3837386676580274069545),(1395,30239858483222),(1396,247725470584791078),(1397,982961267046021349965711179794),(1398,1026889990984695862),(1399,68725651152941),(1400,563007134804648013),(1401,68725651284027),(1402,563007134804615245),(1403,37782953708079925550268453),(1404,468430992672219143),(1405,468430992873758767),(1406,486445941273698340),(1407,11510708177673530382704159784512483238466725920772),(1408,3837386691975651647561),(1409,3837386691975785865248),(1410,17114521783),(1411,1148536115364888630),(1412,4686036001853406519332),(1413,1148545463832150192),(1414,486445941273698372),(1415,468429892825489444),(1416,118210252169382),(1417,9335097446924455215249),(1418,200664764760108),(1419,69825297129531),(1420,3837377684775725842509),(1421,140203236507838),(1422,1071984270166909129),(1423,130857387614409),(1424,140203236450505),(1425,544992186538844167),(1426,8560194582591139094664),(1427,4612154448318535409705),(1428,572024229395554336),(1429,563007134804353069),(1430,572025876515348512),(1431,4612172464368527114300),(1432,37782769240639187515318308),(1433,468396903785209861),(1434,4612140932571918204965),(1435,572024229395554366),(1436,69826370846779),(1437,17114603727),(1438,932341890627543180),(1439,5719941592802475300182913255178258),(1440,68725181653069),(1441,4021840617514677665836),(1442,4021840617514677665853),(1443,1837529677708247086),(1444,76471494859125663271723153),(1445,20771662115917615945649282286008549382),(1446,68725651497020),(1447,140203236335782),(1448,1819489987478298665),(1449,571992890025566240),(1450,127558852468911),(1451,11419141317887865305293433012803064655960275591172),(1452,436895898267099168),(1453,74961665957369359715860630),(1454,292764215503298592),(1455,972895730502393991),(1456,140202632208556),(1457,314465183056012789434441646124),(1458,50583642480708),(1459,140202632290476),(1460,140203236270257),(1461,468430992873914404),(1462,563017029805285453),(1463,106115624304785),(1464,463926292258414633),(1465,1148544912331448496),(1466,1148544912331448513),(1467,14631444681),(1468,4612235515313066311749),(1469,17114579116),(1470,572025878461554743),(1472,563003286044024861),(1473,17114579119),(1474,563017029805154333),(1475,563017030140698653),(1476,1824027674583752780),(1477,14942434723934132338750),(1478,1783495277937418316),(1479,572024777003687974),(1480,436900846203641888),(1481,563003286044188704),(1482,140202162454711),(1483,1148524020469530800),(1484,563003284902903825),(1485,12953534641),(1486,9297978721614351212598),(1487,981902929958609095),(1488,68726725247067),(1489,118761685901513),(1490,1013431976714764445),(1491,118207634522244),(1492,8560329690579020873862),(1493,8560262142083443769477),(1494,574473094970082798742581878982),(1495,69827377872990),(1496,1148544913673625745),(1497,9408974512256620175567),(1498,2089135),(1499,3837359659931050475552),(1500,562985690770808864),(1501,4021863141561068068946),(1502,31435871794158843363450912),(1503,4612154448320548937801),(1504,3837386693624919089225),(1505,3837386682078973206596),(1506,12027664488512367419431),(1507,32946918275626545650696196),(1508,2211030262614319319231187575676989),(1509,4021863141561068118101),(1510,68726255427661),(1511,4706088535477877643381044008779910),(1512,463906499438460975),(1513,463901001544548359),(1514,468430992672694351),(1515,1765480330611507246),(1516,855785096552505513),(1517,4612140932572992053308),(1518,1148538315999994054),(1519,10773389459995748507652),(1520,5172564151737207253092909745405990),(1521,563017030878896181),(1522,136903493492920),(1523,436900846606229533),(1524,8302034751047723458720),(1525,1013428677307343008),(1526,1035950524204638342),(1527,1044961021591658672),(1528,139102986404013),(1529,8486475169636828758150),(1530,70126220897290830721892486),(1531,1035937876733272169),(1532,30225949719762040749342724),(1533,62870636653085369849487496),(1534,58337681387912967379746973),(1535,10219933115482406223945),(1536,752157769398411337),(1537,8486358059002946240680),(1538,4575283472122610548773),(1539,3837377684775725768740),(1540,869299194305118383),(1541,1062977070509400240),(1542,563000535318634528),(1543,1013431976446206112),(1544,1013431976379097248),(1545,52232909922324),(1546,4686035998557220560949),(1547,463901001544704022),(1548,572025877857574941),(1549,572025878327336989),(1550,140202632265903),(1551,1013431976714756297),(1552,8302034753247350694048),(1553,1071984270166843593),(1554,1148545463832142025),(1555,549493036112338997),(1556,1148548761964372158),(1557,140202833731774),(1558,382841706011574301),(1559,382841706145816605),(1560,1139540462862344349),(1561,140203706294462),(1562,17114456254),(1563,5132024102819174754963721633185968),(1564,571992890830938160),(1565,118761685901462),(1566,571992890830938144),(1567,436884902143926289),(1568,8302034753246813757597),(1569,1148541614534877319),(1570,122060287959175),(1571,9187518998432269648040),(1572,1013430876934611104),(1573,4686035998007800373303),(1574,562980193548083220),(1576,1071986467646464175),(1577,8302025743848535875744),(1578,1139534415481462938),(1579,8781695141207319584934),(1580,136903694680233),(1581,8302034751047790600349),(1582,571992890495352854),(1583,562985691106394148),(1584,7563957791726800871560),(1585,1148545462221480112),(1586,2597141),(1587,70126220906302428560302216),(1588,436884902144081949),(1589,69521425955105635424600198),(1590,563003285440184388),(1591,70126220762173494038659208),(1592,1044961020786090148),(1593,1040432681274646678),(1594,77075773184360713206644806),(1595,562985691710398496),(1596,586853704731496090487578239174),(1597,1148517422460141725),(1598,1148517422661345425),(1599,2089249138005804045390101610545156),(1600,591805464962424588981524570308),(1601,1837528577726980174),(1602,38386715538020300621275180),(1603,727940178971584252433408524294),(1604,1842018980395655174),(1605,563003285440069692),(1606,981889732597473426),(1607,99512312635477),(1608,140203705950380),(1609,2535603286540910613948541442342918),(1610,563017029805056045),(1611,28110661563314022130049030),(1612,1040457421293019305),(1613,16617114660564635238629881849370001412),(1614,563000534513369133),(1615,391858251249369095),(1616,12027736547755672788998),(1617,572017632325853246),(1618,549493036448129074),(1619,828762948495548566),(1620,1040457422434017446),(1621,572017632124526614),(1622,17114521663),(1623,17114652862),(1624,4021858626415561875526),(1625,70124486754715918436475046),(1626,140200484135007),(1627,572025879535558743),(1628,563003285574426644),(1630,455616642962588512646844817481),(1631,77078319204407881946759340),(1633,574474001590606476477851811974),(1634,1148524019664003133),(1635,563003285440184340),(1636,139102985756733),(1637,572011034853392434),(1638,1013430876733251744),(1639,114905475432480),(1640,123709689569486),(1641,1139538264174731440),(1642,139101979811997),(1643,544996034964398118),(1644,544994935452770340),(1645,1035953266741813289),(1646,8486529173794392449040),(1647,454893802491289620),(1648,1837521980522930254),(1649,4464575992129231691817),(1652,463926290647785513),(1654,53332555767860),(1655,314474552489432276285918879799),(1656,454892702778163205),(1657,454914145738465353),(1658,139101979844796),(1659,3800484190580187258921),(1660,74961702850860256048349344),(1661,33539064520742),(1662,3837386668333064380454),(1663,4058752127208774099017),(1664,4058752127208975425609),(1665,139103322218702),(1666,1013431976714739913),(1667,1013427027637182621),(1668,9371702663459204046949),(1669,4649011904371877331020),(1672,47832447107091),(1673,563017029335531597),(1674,1918587496001439842308),(1675,3837314627233714348040),(1676,15101280465),(1678,14315123789751604518916),(1679,1148544913472209071),(1680,110016824845891427021455428),(1681,26296165952668867930267652),(1682,1148541614467629206),(1683,1013431975707672733),(1685,563017029805154349),(1686,10256777048639016419346),(1687,69826371084375),(1688,8302034716959037333646),(1689,572017629976780822),(1690,30830486416546749686530052),(1691,38386900045993434027507756),(1692,4464566973385440542788),(1693,53332622811168),(1694,240187571441019956135555612716),(1695,30829305680793252013326340),(1696,1825617434191872281639170223775790),(1697,2039932),(1698,1071983720276615337),(1699,27203967239144242988359686),(1700,1071984268623061157),(1702,247606143699950350403966746630),(1703,572017631654699070),(1705,3837386693624247951396),(1706,1139541563179376841),(1708,14905261978522136944672),(1709,3837359664329499680836),(1710,869299194305093672),(1711,4058752127205888016406),(1712,572013781216305199),(1713,999917878961954963),(1714,1139536613766406320),(1715,8228238752157111845004),(1716,454892702778335252),(1717,8560118009301034123397),(1718,3763586205431351590988),(1719,314474552341826793549437788213),(1720,299614134230816775455837233205),(1721,572004986935435337),(1723,454896551270432813),(1724,1918587497101152796676),(1725,1783478785128718412),(1726,1648378493358686257),(1727,1121500773102198934),(1728,562996686692458525),(1729,222854899623056136557652131844),(1731,3726656680787848798228),(1732,572025878663061566),(1734,30830929165428868883472390),(1735,4095641109555126394930),(1736,463904850171043881),(1737,3837386668332997222408),(1738,3800484172986658979881),(1739,4095636594410358423596),(1740,549493036447842323),(1741,423386199232012307),(1743,572008833883758630),(1744,9187491977934352736390),(1745,1328595429071634469),(1746,121501739794500),(1748,468429893160902701),(1749,1842007985816510510),(1750,4685936917166730846270),(1751,31131795439656287464644612),(1752,38387232159441056772317225),(1753,37782252628212986168188974),(1754,31435871794169839217975337),(1755,3173087706696638316548),(1757,161082346160172),(1758,68726725238869),(1759,3136189716049103593478),(1760,90713736257586),(1761,69827377856572),(1762,162179173105668),(1763,2576175538225075449395465706487852),(1764,454896551270432809),(1765,4058752127208505663561),(1766,572010485164728400),(1767,50583374045252),(1768,454910297112125460),(1769,455616642962588512647180361801),(1770,722988418740655753939327975428),(1771,68723436593188),(1772,572024229798355023),(1773,68725584339012),(1774,563005484866117705),(1775,572013783632502857),(1777,3837377666631099293704),(1778,3837377684775725506565),(1780,69826370871355),(1781,572025879535263803),(1782,143617668984422448746939432964),(1783,68726725271643),(1784,68726724976693),(1785,4021845109568224796722),(1786,139104060407869),(1787,855784546662424726),(1788,1787940598146211846),(1789,108307734503444),(1790,869295345208991904),(1791,1270064577169817627),(1792,30829748429675369062522886),(1793,1819524072808636460),(1795,563017029469773901),(1797,1139540463197888669),(1798,270245118056210477),(1800,554003234286264358),(1801,14647106637931078631428),(1803,468430992672546863),(1804,140203236450494),(1806,2398355985748178935849),(1807,436895897461628957),(1808,257522056942888122233301475381),(1809,105014568083509),(1810,14647097629632178044934),(1812,1148541615004565708),(1815,77831357261185869416809557770142315871913926390358020),(1816,3837377657284981858309),(1817,2069028635076703945660931598630918),(1818,468412297619251205),(1819,292768063861006357),(1821,463918595878076423),(1823,391859901523107847),(1824,69521425837986203972141206),(1825,30226798351064124178899015),(1826,31435023117832311015792677),(1827,572025878461669447),(1828,572025877991931983),(1829,37480242601799905253621788),(1830,38552277361872608571644550915801882760),(1831,614088385079247602024996962440),(1832,12839492374438441771036),(1833,807167736690847856388574085126),(1835,140203236532407),(1836,67133437463520789185177407016944410668),(1837,42788241224567475544499296963469074238724731139003534442770956306),(1838,68725584339004),(1839,14610258207224705490976),(1840,1010190507854859483463891394592),(1841,8275532634131037903363990971015174),(1842,563017030409134125),(1845,123710025187532),(1847,864760404130660406),(1848,2576098779594782961546606078746642),(1850,1013431426824650909),(1851,123709890871453),(1852,1751952487889862727),(1853,105011884302446),(1855,626472621581253276056335949981),(1856,1044962120432017543),(1857,117270416639039205540323372),(1859,68726724984891),(1860,869295895434592406),(1861,292763115857453076),(1862,15052980064993600454688),(1864,869299194304921649),(1865,1216014784571498502),(1866,572024230267854903),(1869,30225949715258441121996806),(1870,54168616924539339162553746534389137414),(1871,292763115253374996),(1872,3726535066004918345748),(1875,69825297096763),(1877,15053115190025522962517),(1879,9334921800490532733085),(1880,454899300049461268),(1883,1482876),(1884,1015860),(1886,17114603574),(1887,1148541605876260883),(1888,31434395847454166983286789),(1890,468400752277233669),(1891,2072628),(1892,1148544912062988454),(1893,319785261900906500),(1895,21103259213192929372145870189560504326),(1896,123313828206972439588618313),(1897,9335079443514820132892),(1899,1159747652645032722915952963726920701702094852),(1901,15053115172981817532478),(1902,4021858607171692167176),(1903,980486899120903332527761449013),(1904,1783494178157273166),(1905,982955827027280926587477884934),(1906,869298094524956832),(1907,2072676),(1909,1159747652645296404145227591727190370659909636),(1911,1139536613296603300),(1913,17281424422311224789912552945005674500),(1914,563009333223710749),(1916,125063569395507956642302972698951241643517684426132921265061675012),(1917,17282053211673979174780475922614108164),(1921,243207025671061508),(1924,1825632288867770111421064421892102),(1926,980479945325401194999694303268),(1927,247613700556333164107648778244),(1930,15053110685878018875453),(1932,382836208453361669),(1935,563000536124137532),(1936,1783460090947706924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2712254,get4 s2712254 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2712254 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab414c8abf0ef5 0x17542f586d90cba 0x2afe36c8a9a952f 0xed255bc715156d) (w 0x1c9c1b68791067e 0x3a4198881d1042 0x284551847909e6 0x151c2aa84c50aa2)) (q (w 0xcc60e9800712a6 0x13cc37185e7152d 0x1ab414c80bf14d2 0x37ac3bd4b7f8baa) (w 0x6e40f18b2b1afa 0x1ab437185e11612 0x363427980bf157e 0x1ffc364800516fe))) (q (q (w 0xbd414d4b2b8f82 0x17842f386ad0dc6 0x1e64595871b0aca 0x16343648eab0ee2) (w 0x137c1e683c50662 0x148c2aa85510e5a 0x1c05084c512a6 0x19214dc7d503a6)) (q (w 0x297c0f38241187e 0x38bc3be80050352 0x1cdc5a8831f01b2 0x2bcc1e68a910e46) (w 0x35ec22087c112da 0x16042a38c6d1972 0x1c05084c50b0a 0xcc60e987d515e2)))) (q (q (q (w 0x2d4423c81a714f5 0x1cd439d878b0e2a 0x26720d3c0d91a2a 0x2e43c486c91536) (w 0xf3418f8b57034e 0x237426d8af31522 0x2bc400380a1098a 0x1cb619881d30faa)) (q (w 0x68c4198111103d 0x29ee5a8895383c6 0x9a43bb80651dc5 0x29ec392895304ba) (w 0x1a84371830f063e 0x1c961e283cd0bd6 0x1bf41d281550209 0x178435686cd0dba))) (q (q (w 0x2afc471872502f6 0x11fc27980e9017e 0x13440028aa308f2 0x15fc36184c509ca) (w 0xcc40e98af10142 0x1f5414d872d0a6e 0x1bf674386fc8e4b 0xc3c36e8aeb0eed)) (q (w 0x17842f3825d0dfa 0xdc2b28de303ce 0x11e4279870f007a 0x13141e687251a16) (w 0xcc43ea8af1000e 0x28414d872d0a46 0x2bdc2f446dd83a6 0x3c2237ec5d5152e))))) (q (q (q (q (w 0x1c960f1839d0472 0x2b823c4c5230f11 0x1d0a4a9c7370ed6 0x345407780130262) (w 0x2b7c1cf41318aca 0x2cbc1348af702c2 0xdc0fe830f03ce 0x5ec68a81a7007a)) (q (w 0x13cc47181310036 0x1d5c770847908fe 0x1b7426f878912a6 0x1f545788007098a) (w 0xa6c39685230662 0x3632098c1d30142 0x1b7600287c1152e 0x2fc55f8db30dc5))) (q (q (w 0x1b2458486dd09e6 0x2fc5128e328dbb 0x380c35686f50532 0xf1436e817b0bc2) (w 0x16343e086c9098a 0x28429187d515e2 0x1c9214cc00503a6 0x197436f8d371cb2)) (q (w 0x1f043ff85f11612 0x1b76291858d1b1a 0x8f40f387e70745 0x1bd4187874516a2) (w 0x5ec57b8e03165e 0x13cc37e8d8d0dba 0xa6426f80b70172 0x1b2419884c5000a)))) (q (q (q (w 0x1f54578858d0f82 0x3aac3ad872d0a46 0x74c14d80a10262 0x1b8c18787748533) (w 0x15942f085e70d5a 0x254c26f83cd0e22 0x163436487c50532 0x131439685230262)) (q (w 0x1f5457880070142 0x1dda098c1d30536 0x1c4471b81e30472 0x179c32e85651de6) (w 0x136c37480cd01a6 0xc845618a0712da 0x1f5426281310aaa 0xbcc37341318536))) (q (q (w 0x1e942ad836b0bba 0x3634731852b0b16 0x34442a981a5035a 0x25b426e8af1000a) (w 0x13143ea813109b6 0xa660e980a108f2 0xb140bd8f2103cd 0x6ac2b2803b052a)) (q (w 0x36468a8737193e 0xf3469184f30532 0x1c26284dd09b6 0xa663ea813103a6) (w 0x2c9c14dcc851a15 0x6b423c8d8d078a 0x3ac688855309e6 0x4c457884c5000a)))))) (q (q (q (q (q (w 0x28429185470faa 0x3bcc15c433183a6 0x177432e8abf0e52 0x1e477c42b98e22) (w 0x1cac3718eeb0656 0x1a8438887930f06 0x13cc0b182b90bd6 0x11e423a848108fe)) (q (w 0x159438887571dc2 0x4c457880a1098a 0xcc40e980070a8e 0x1f541e283cd0532) (w 0xafc35286e28573 0x6940b18ed7046a 0x1e453484750902 0x1d5c3c98ee10eee))) (q (q (w 0x2bc405087110e56 0xcc40e980070a8e 0x5ec1e283cd0532 0xae42f087290bce) (w 0x156e26281310faa 0x13cc16284790535 0x5ec2ad80ed0356 0x4c457884c50572)) (q (w 0xa6429185470faa 0x396a15cc1d30142 0x74c05084c50536 0x156e3ea813115e2) (w 0x1d64052c1630149 0x9b236ec77b15a2 0x1d243c28753014a 0x1b7417f892d0e9a)))) (q (q (q (w 0x11d424084f3057a 0x2ccc0d2855b08f2 0x345400980191c62 0x197436f86a90baa) (w 0x17c42f685650db2 0x2842918547000e 0x137c14c833103a6 0x1f5409884c50572)) (q (w 0x13cc73c8734814b 0x29400d8d2301b2 0x148c19882b909be 0x1c05084c50532) (w 0x1f540988af103a6 0x9b67798f0c814b 0x1c442ee865d0e52 0x9b6388826c8533))) (q (q (w 0x9b435083290dcd 0x159414c8ef50bd6 0x179c6f787c48573 0xae438880a115e2) (w 0x136c50780cd01a6 0x74c052855512da 0x1b7609887d5098a 0x1c82373c5550dd1)) (q (w 0x4940958ed7046a 0x1b7423a84810dce 0x2843888777034a 0x179c2f0872902f6) (w 0x283c06680d30572 0x131426d81d312da 0x1f5409880a50aaa 0x1b744e08c9e8dbb))))) (q (q (q (q (w 0x33406982b90bce 0x1554507896d09b6 0x1f5409884c5014a 0xc8459a82b8814b) (w 0x136c39680cd01a6 0x4c426284dd12da 0xa6215cc0a50faa 0x9b214cc5e70aca)) (q (w 0x1a84371830f063e 0x912136c5650bd6 0x120423f81a506b6 0x1c5c770877716a2) (w 0x19e43ee44818e22 0x1784394848101da 0xf1414c826d02f6 0x4c457884c5079a))) (q (q (w 0x148c2a380a50faa 0xae419881d30142 0x1d2c59f877284db 0xaf41cf81610eaa) (w 0x9a42ad847909e6 0x34547188b3304ba 0x17b42b286a90baa 0x148c2a380a5000e)) (q (w 0xcc42aa81d30142 0x4c4262826d09be 0x1b7c3ea865d0db2 0xa540d342998572) (w 0x197414c801b15ee 0x148c0528af1000e 0xcc42aa81d30142 0x131413684df0572)))) (q (q (q (w 0x69a098c7d50262 0x2cbc569830f063e 0xcc413684df0262 0x131415c85230aaa) (w 0x2bc40e980070142 0x772003c0a50faa 0x137a003c00703a6 0x3af441940a185ee)) (q (w 0x4c60b683d8814b 0x10c20d3c0071035 0x1a1c4e241dd80ea 0x20cc1c087051aba) (w 0x9b62bf80071042 0x37f214cc38d059d 0xccc48342b98512 0x1e441c083b9076a))) (q (q (w 0xcc647d88211066 0x2062199c3e909e5 0x23c465c80d51472 0x15fc0038831103a) (w 0x327c6a3443184da 0x31b465c828f0796 0x12062628831103a 0x20822adc5810b0a)) (q (w 0x10c6136855b0862 0x349c34285610891 0x29cc40c8829020a 0x20743c883810e0a) (w 0x131427284d11062 0x10c4136857f0d86 0x327a136c8211066 0x156e6448431851e))))))) (q (q (q (q (q (q (w 0x19e6144833d14d9 0xee41dd834306e9 0x32e441846dd8512 0x59c0b788408dfb) (w 0x9b613687948e43 0x1c1455986871439 0x35440c83810512 0x15fc0d3881d0e4b)) (q (w 0xdd2136c26d1066 0x1cae1da83bb04f6 0x9b6262826d09b9 0x31c2396cc9d1a99) (w 0x109a3a1c64d0326 0x9b4410474b806e 0x1e1648383b084db 0x69c36b87251d71))) (q (q (w 0x9b426284dd0afe 0x241c1dc426d9066 0x1cac1a2833706ea 0xed41b889068e4b) (w 0x241c1bb472b8776 0xdde395833714e2 0x1bfa136c26d1041 0x1cae2e786eb0d1e)) (q (w 0x202c103813f060d 0x156e262855a8f13 0xe8c38880ed15cd 0x1dea3d2c35b0aa6) (w 0xa3c39647d5981a 0x207418d8431019e 0x1c40f88310902 0x131446e85810b0a)))) (q (q (q (w 0x1f5657987d48903 0x19643528dc10be5 0x1e943ea47dd8dca 0x1fac32e86e88f4b) (w 0x18043bd87310d5a 0xd6c1ab8397036e 0x1414b85531a22 0x1f0439b876b01b2)) (q (w 0x742c085851af6 0x1ec019473182b6 0x1fae2f3818a8fcf 0x1f541d28235073d) (w 0x348c39884f28fab 0x24b618d86e88e63 0x234a4a9c85910e6 0x234e70386e9072e))) (q (q (w 0x207c3d2815b0e61 0x16146bd87c11062 0x131426d801d0b02 0x28e61e587948e63) (w 0x1c51c8add0e61 0x237426284db0afe 0x234a398c29d04da 0x234e26284db08aa)) (q (w 0x120251cc6a5054d 0x20c2240c26d0e62 0x1202398c81d131e 0x69a240c57f15ba) (w 0x1204419498f85b2 0x345c5d888228903 0x1f540ab881100c6 0x1c7c3508605105a))))) (q (q (q (q (w 0xc8438487170dca 0x1f5669180ed1052 0x10438a835b0589 0x29a606c8d150e6a) (w 0x1774300877d0f8d 0x154c68886ad06b6 0x1f843d24a7b8172 0x348c2c888d30fbe)) (q (w 0x10ec00e86e90642 0x131426d8455087a 0x13cc05b87d48b23 0x9b4003847908fe) (w 0x237426284db003a 0x13cc53d8a688f4b 0x397469583211a46 0x1e94685852b1bde))) (q (q (w 0x7414e8481103e 0x2bcc46e84c509b6 0x21ba3d2c83304da 0x1e941e585910d7e) (w 0x237414e848104da 0x1e9641884c509b6 0x17cc302863d10e1 0x342c437847908fe)) (q (w 0x1a8415381770bce 0x19643728e5d0d4a 0x213442c89530636 0x136c1de8481000e) (w 0x1f56262826d0f4a 0x327415385e71a99 0x10c4147892d0636 0x131426d84dd019e)))) (q (q (q (w 0x1e9400387d5103a 0x24b42c847d584da 0x12043ea845512a6 0x9b43d284db09ba) (w 0x82c1ce4591898a 0x6da3d2c2a71a9a 0xc5c3bd47d58c02 0x164441847df8616)) (q (w 0xacc1158c0a8b23 0x19545b0818f04fe 0x20cc415896d1046 0x15fc0d386bf1052) (w 0x131446e80c90902 0x37ca2c8c591131e 0x2074352892d0636 0x9b426d884d8e62))) (q (q (w 0x20b2469c4c50b22 0x5dc30285f30c7a 0x1964153847908fe 0x1a84496831b1a16) (w 0x1cc440e882b0d4a 0x9b426d83bd0902 0x234c0d38591098a 0x1154496881c8903)) (q (w 0x9b426284db0902 0x1fe432f44818b22 0x120429587308c7b 0x1b92136c59104da) (w 0x14ae2f384819472 0x10ba136c26d1061 0x1aec13645918caa 0x254e1f984f291a7)))))) (q (q (q (q (q (w 0x3b9a12bc38f04ad 0x20742ad84410796 0x207c26d85850b02 0x2072534c4c509ba) (w 0x1eba53dc81901aa 0x15fc36184e509a2 0x29a44148a7b0ae2 0x9b426288d309ba)) (q (w 0xe3e1c78d1e84db 0x1baa3d7c0ed12a5 0xcec33589211262 0xe2c42083850d0a) (w 0x15fc56e826c8717 0x234e647826d9066 0x20a44a9c1690209 0x139426887d694d3))) (q (q (w 0x9b429b857f0d86 0x1f5c2aa88308faf 0x1f5e46986bb04da 0x2072469c16914f5) (w 0xcec39547d78fae 0x1b7616e86dc8e57 0x2a46139827f040d 0x1c442a98dff0fb1)) (q (w 0x156c15584df003e 0x1d442628431051e 0x161467085c1152f 0x148c2a485451af6) (w 0x170641487d704da 0xa4c154830b15fd 0x137c1e685d50e22 0x2a8e08682069537)))) (q (q (q (w 0x412561cc8909bd 0x62a569c5b50afe 0x5a45694adf8eba 0x1b0c27284d11032) (w 0x2b4e13685c10a6e 0x207c41081750db9 0x5bc73746dd9032 0x1702570ccf90b6a)) (q (w 0x254c40c40a5814a 0x84c10580a68b83 0x1f563ea86ac92a7 0x1d7435685e10315) (w 0x1f6438d87090fd2 0x7c18881230646 0x155448582a909be 0x10c41478ad301aa))) (q (q (w 0x1c26287d7014a 0x81a052c26d0a46 0x321a136c3890706 0x29441947d78baa) (w 0x1e160868784814b 0x3b2a3f4c0e91181 0x2dc26d84ef003a 0x33b426288c111ba)) (q (w 0x9ec5fe4ad3814a 0x3a4478837b1016 0x230453d881f02aa 0x69c0038cb91726) (w 0x9ec3c44ae7853a 0x1e261bd83b304de 0x1e241a287e91015 0x20c4392881f1062))))) (q (q (q (q (w 0x1c4108ae711e2 0x1c960528ad3034e 0x13bc01f8dbf1971 0x23723c4c8c1098a) (w 0x1314277803f1b7e 0x2a6c3274ae79182 0x105c4118d8d085e 0x3384644892b077a)) (q (w 0x171472f849508e6 0x134436184e50a32 0x131427783e90b6a 0x10d2327c5450a72) (w 0x2a6e1de80750caa 0x208a17dc3c505f5 0xbee49582fb1536 0x193c0ae88111b7e))) (q (q (w 0x139428c81a715ce 0xfa42da84d10d86 0x230426284ef007e 0x29456987250f12) (w 0x2e4c0aa8a0a8e4b 0x20744108eb911f6 0x16444114789800e 0x69c2df8495082e)) (q (w 0x134436184e50a32 0x136c1de83e90b6a 0x28f44834591898a 0x151c4188347076e) (w 0x13bc40c81670b22 0x20843c483811302 0x13722c8c1a7098a 0x207464784c50a36)))) (q (q (q (w 0x208a28dc0a50b22 0x125420b881103ba 0x170c2df83bd02ba 0x139428c84c509b6) (w 0xfa42da84d10d86 0xe3c19d813683bb 0x247422485ab021e 0x20b4411864900ea)) (q (w 0x338423888b907d6 0x146426280c90ab6 0x16d426886c309ca 0x151c418853707d2) (w 0x5540ae881105f6 0x20640ee85470c9e 0x13bc1f4851b1c3e 0x1c942c888c101da))) (q (q (w 0x139426881a70a32 0x16d405286c3098a 0xbee33588cc83bb 0x1c6c2f08f150d59) (w 0x105e2d58526871f 0xaac1548cf1071d 0x26402a438f89be 0xfc6df4055837a)) (q (w 0x9c419d409989de 0x12dc04080b3027a 0x3b247118cae837b 0x2ac41f38e4c84e3) (w 0x146e4cb838487cf 0x1c0d383311039 0x2bec1d0433183ba 0x3a4477881e8743)))))))) (q (q (q (q (q (q (q (w 0x2062293c0a51182 0x1b2c297459192f6 0x20744c7881e8c9f 0xfdc36945278a4e) (w 0x1c4437484550f8a 0x1b540698321023e 0x131427784dd09b6 0x14dc2aa85c0823f)) (q (w 0x1b0c27284d1023e 0x23042d280ed01d6 0xcc429381dd1052 0x47e40e8eb7014a) (w 0x1a72198c25b1231 0x282293c4bd0caa 0x150426283eb097e 0x170600f8f0e8143))) (q (q (w 0x3c3a392c1dd1051 0x7c25f86e30bce 0xabc26f86a50526 0x1e2672e84c50552) (w 0x1374155838f0b81 0xc5c6bb45c189be 0x3534185877a9233 0x1b7606a86dc923b)) (q (w 0x14dc27285a515c1 0x1b0c26284d109ba 0x47c39281a70dba 0x43448383b68dbb) (w 0x28426e497b943a 0x206453d8a730b82 0x16940a6825712f6 0x3ac3c8838109de)))) (q (q (q (w 0x10c441088c101d2 0x29426286dd051e 0x1c9408f829d03ba 0x11541e845c1834e) (w 0x136c426892d097e 0x397436b829d098a 0x36fc3c446dd8636 0x2622426c03f0636)) (q (w 0xbea4bdc5a10b2e 0x25ec38149898ae2 0x15c44668989070a 0xa7440f8a7b1062) (w 0x13bc42680e90e4a 0x170405288c1098a 0x181c41648cd823e 0xb5433881a30386))) (q (q (w 0xbec35483851922 0x13741c78ee692f7 0x192430d438f9062 0x1f141fb882d0386) (w 0xabc411801f0e22 0x206418c85410142 0x20c475f838f12f6 0x3a40d38725103e)) (q (w 0x13bc426803f07d2 0x114c29b80a51182 0x131446684df09ba 0x4122a0c11f0b82) (w 0x139426886dd0a6e 0x5a42d281dd0d86 0x1c941478c2d1032 0xfc06b8c890f66))))) (q (q (q (q (w 0x150407584c509de 0x29408f85c11182 0x15c412b872a83bb 0x169407481dd1062) (w 0xa3c616881902d2 0x47c2e088c10e4a 0xe3a0eec0a50a82 0x3ac0ee82a90636)) (q (w 0x13bc01f8541051e 0x29426285c11182 0x29c0b040a5823e 0x19fc13f8696823f) (w 0xc6464b41dd8c86 0x2960528832871f 0x81a2a0c5491095 0x1706118833b148a))) (q (q (w 0x154c30dc239036d 0x4944a246499a22 0x161c2a38b930daa 0x1b56052881d1d6e) (w 0x1b5636a8cb91d71 0x69c41487910cf1 0x19e640e88210daa 0x19e440e800711f5)) (q (w 0x1bbc1b187d48cf3 0x1f2a36ac2c10586 0xbe455f86ad0bfa 0x1b243798ea71d0e) (w 0x1b760b7837685f3 0x1c9617b871b1da1 0x1c92395ce430d59 0x6da392c0d3019a)))) (q (q (q (w 0x1dc45a347d5847a 0x8f4020884d836e 0x13cc69982c50c06 0x2941ae858d098a) (w 0x4c21248cd800e 0x360a47dc3c709be 0x8f4426497b878e 0x1be46cf847b0c06)) (q (w 0x13bc01f800706ba 0x213605288c1098a 0x22ec19c826d17b1 0x161c41448bd917a) (w 0x2e43bc4989814a 0x2bcc4ce85dd0d5a 0x1b2400e84d912d2 0x22f440c47798f82))) (q (q (w 0x136c2aa88bd801e 0x16342c584c50ef2 0x291650388bc9417 0x19e470381a71416) (w 0x3ec07a80a50d92 0x1c9445e4a0b903e 0x69c50583f3148a 0x1314279858d0b16)) (q (w 0x207c07d80f5014a 0x2f7a392c81f131e 0x17542f685e90036 0x1de4505c82b105a) (w 0x16342c58007098a 0x3aac3b286c91c0e 0x31cc35f80a50cf2 0x22f23bcc1a7131e)))))) (q (q (q (q (q (w 0xfe438d80b51222 0x1afc415882d079a 0x1de426f8a0718e6 0x13142798eab034e) (w 0x207c4c78725014a 0x1de4524882c8ef3 0x1c9440f898f18e6 0x3a392c4c5034e)) (q (w 0x82c1d2477981ea 0x1c963928eb6917b 0x20ac4168b230fad 0x2940038eab0ee2) (w 0x3a463986bf09da 0x69c40f898f0e4a 0x35f461c47259d6e 0x282c2f885f50dbe))) (q (q (w 0x6c26d86bf1056 0xd4c00384c5003a 0x154c755871b0eca 0x1ffc46680ed06ba) (w 0x162c3648e070f82 0x29433c87250b1a 0x1e561e687948faf 0x3aac38d87d709be)) (q (w 0x2941ae8553098a 0x1c9433c88cd01da 0x20ac0cb8eee8faf 0x208c22083cb1223) (w 0xef400e897b0e36 0x1b402a83909417 0x1124007809b080a 0x1084087810b1046)))) (q (q (q (w 0x112c2278011026e 0x392c69181690696 0x136c29b82f71032 0xe4c37684c51416) (w 0x162c2c3857f034e 0x154c15a89890b1a 0x3b427680e906ba 0x23343eb8831014a)) (q (w 0x244202ac7250cf2 0x1104411871b079a 0x137c1de845312f6 0x1f5c418805511ba) (w 0xd742a988cd01da 0x69c33c84c50e4a 0x156052858d0b16 0x263c0e080fb05a5))) (q (q (w 0x324503881f0b22 0x20b464c882a8137 0x26e04d8eb685ef 0x154c07687950e35) (w 0x110404d835d119a 0x32446e84df08a6 0x69c33c84c500aa 0x156052858d0b16)) (q (w 0xd7c3a08ee11695 0x2c5c36488bf01de 0x230426284ef007e 0x90433d409b814a) (w 0x1b2429f872a81df 0x2dc04d4391898a 0x26e46084c509be 0x207c416898f18e5))))) (q (q (q (q (w 0x1c963e38cca880b 0x3a40d383f10809 0x15446084c509de 0x2ebc23d809a880b) (w 0x26e05284c509de 0x3ada395c5d51631 0x26e33c80550136 0x1e5605b84d91695)) (q (w 0x17f435680bf1ce1 0x1e5446e853f1b1a 0x2ebc703835f08f6 0xfc58b86c9117e) (w 0x19e446084c509de 0x1542028eb7014a 0x19e402a884d0136 0x29a453d4055903a))) (q (q (w 0x31ba04dc29d09a2 0x1cc727882d0062 0x13cc00783e907f2 0xd427280e901ea) (w 0x85415340318caa 0x19e67018352880b 0x1e5637a8d7d0739 0x15fc36184e50135)) (q (w 0x137c05280550b0e 0x20823ebc537098a 0x136a466c8310dba 0x173a3ebc4c50fae) (w 0x8540c54911895a 0x263e18d82af0dc6 0x281e13689ab040d 0x1e1650e87850299)))) (q (q (q (w 0x12942134a0b86f2 0x13cc097803702ae 0x25ec25f81090426 0xabc14982910316) (w 0x1c2628319185a 0x1f3c26c858700aa 0x1d943c7874d0f1a 0x16342c584530882)) (q (w 0x4261e283c7014a 0x34dc097cac70739 0xe42252ceb11c06 0xe461e284bf0526) (w 0x1e1225fc2891335 0x20840b4837914c6 0x263c27980e91032 0x15fc1e383c50722))) (q (q (w 0x29cc3648e070b16 0x13647558765098a 0x208c01887888f0b 0x15436184d10636) (w 0xc626280e909e6 0x29cc41084bf1031 0x136401884c500aa 0x1c05280550f0a)) (q (w 0x85400f87ea8063 0x1e1618d86e3055e 0x298c40c8a0b1041 0x1314539857f0062) (w 0x3aac3b284d90f0a 0x29402a87d70d92 0x5a441c4031800e 0x29cc018816f0f13))))))) (q (q (q (q (q (q (w 0x1d9426c8785098a 0x1f5c05286c91d56 0x161c414800700aa 0x5a44c94031814a) (w 0x20a440c88210f1f 0x161c14e80310e62 0x29453986c90dae 0x23c2018c4c500aa)) (q (w 0x1d9402a80070f0a 0x1f5c05286c91d56 0x1cc441047eb8062 0xc416e87eb09b2) (w 0xa7405286d70d92 0xf42018c7d700aa 0x1a94148801f094a 0x42418c8c2d055e))) (q (q (w 0x1ea43e084d900aa 0x162c2c684530f16 0x23c44664109814a 0x114c72581091052) (w 0x16342c58587000e 0x129601887d7014a 0x237453d85710135 0x15fc14e86c309ca)) (q (w 0x20c405285871052 0x207c0188055094a 0x114c0848e4a8063 0x2942c6858b0b0e) (w 0xc601881a68137 0x33c06b87111dc1 0xd92084c4df09b6 0x1d843ce82f90f0a)))) (q (q (q (w 0x14fc770878d0f82 0x9043648e0709b2 0xfc5d7847b0212 0x258a17cc4c509de) (w 0x325475380cf01ae 0x90417c894509ba 0x23042778baf007e 0x1c26286c9117e)) (q (w 0xbe60188055014a 0x1314460809909bd 0xe3a252c03100aa 0x248446a438f807e) (w 0x325c0b48309020a 0x139426888311032 0xfc2da85370d86 0x13142778055071e))) (q (q (w 0xae2082c0311182 0xb7436e85b511c2 0x129417c81051042 0x380c51286f8820b) (w 0xae418b8c968573 0xfc1fb84530f82 0xfa41f882f68573 0xbde1e284c509de)) (q (w 0x171437c8397192d 0xae46c6847308f6 0x114c58b88290a72 0x230426284ef007e) (w 0x248c53888f88573 0x22a443e82dd06f2 0xb744cd438f81d2 0x1cc641d88770512))))) (q (q (q (q (w 0x198c63c8155199d 0x20646188655146e 0x1cc441085371062 0x13bc1f4838f0a92) (w 0xbe415c88c1098a 0x139428c80a505ee 0x129408284d10d86 0x208416e80550062)) (q (w 0x15425282f70572 0x207c0528031020a 0xc404c88c0820b 0x15408284c509ba) (w 0x266254868c8063 0x381c084853f0721 0x4162628d730d92 0x35da018c031034d))) (q (q (w 0x320c35687c71ae2 0x8e437783610ee6 0xb0c16087690ee2 0x131427683f10daa) (w 0x10820d3c58d051e 0x25ec22082b9889e 0x13cc47d80eb0e36 0x13142188007034e)) (q (w 0x16342c580550062 0x18041fe41a7814a 0x1dbc37787bd0d5a 0x13b436a82c30582) (w 0x47c1d142f78b1a 0xbe61ae89870476 0xe3e3d283171239 0x19c17c81b70e56)))) (q (q (q (w 0x116c3ab871f0ed2 0x1c243868717089e 0x42406b8e4b0e22 0x30b41ae897f09be) (w 0x35bc64b4391851e 0x16342c583910136 0x69c17b84f301d6 0x1c052828f0862)) (q (w 0x26e01884c500aa 0xa3c3648d6f1925 0x114c00f89608723 0x19ea252c4df0556) (w 0x392c76d8d2f06c6 0x1f5437c44ed9002 0x834706466392e6 0xd8474987770152))) (q (q (w 0x10a4031866306c6 0x58c276844f08b6 0x1ccc3ab871f0ed2 0x156c38887090e1a) (w 0xa3c00384df01ae 0x4141f88d73109a 0x10c447380a1014a 0x15446080eb098a)) (q (w 0x1c6c39240638062 0x18c1e383c512f6 0xa3c0528d7307e2 0x3ac47384c50862) (w 0x18e01880551182 0x1c443bb83631db5 0x3a9c00f82110e36 0x114c64b82ab0153)))))) (q (q (q (q (q (w 0x39fc53d410589b2 0x20c4252816389a2 0x26c07588210722 0x16340d382f709e6) (w 0x1b0c272857f0b16 0xa3c14e80a5000e 0x15401884c50862 0x11ec084409b8b6a)) (q (w 0x112c46a4109975e 0x39444188e4b02c6 0x1efc3ed8e9d0212 0x139426f80d50ab6) (w 0x10c4147829d0d86 0x41447385b5098a 0x2304031882101d6 0x16d404d88e7109a))) (q (q (w 0x2942628431051e 0x262404dc03100aa 0x14e454b87c4820b 0x2840318ce10a8a) (w 0x29426284311ae6 0x15446080eb11ce 0x114c05440638062 0xa3c26f82ab0552)) (q (w 0x85c10680a68143 0x2a44a982a68153 0xd842e2877702be 0x3b6c239848306c6) (w 0x239c147854519c2 0x1c7c03388290eae 0x35c2ad87110e12 0x3ac03180a101aa)))) (q (q (q (w 0x414473884d1182 0x131421880070136 0x18e0188055014a 0xa3c1ae82f9071d) (w 0x20840b188308137 0x115c226809b1052 0x25ec22080670796 0x161c2c5858d1d56)) (q (w 0x1c36184e50afe 0x35426d80a5053a 0x1c443ab87170ab6 0x10c406b87090e3e) (w 0x131403184dd019e 0x3b7a003c0550062 0x26e45f894506c2 0x16646b3846d0891))) (q (q (w 0x15c470583470b46 0x208453d883102c6 0x332a050c0c91052 0x32841e884410baa) (w 0x2842df8473089a 0x239c4268ecf0136 0x1c443d987bf000e 0x137406780d70ab6)) (q (w 0x1b0c272806309b6 0x1314218828f053a 0x1e0188055014a 0x1862018c3610eed) (w 0x195a02ac64717ea 0x1c41740638a2a 0x28610c8ab68137 0x151c4f240a58482))))) (q (q (q (q (w 0x4162bf87e88153 0x1ba2084c6830c29 0x168c48841638642 0x85e2d58448834f) (w 0x2a0217bc4510841 0x15fc45b42f98a8e 0xe462a38cee871f 0x34d2227c4c51ba1)) (q (w 0xd7450244578082 0x207435a809a88b7 0x29b411183ba8907 0x95419d44a582de) (w 0x156e2b88ba489db 0x198e33283d70be5 0x15e236ac3871521 0x1a1c4d447258a62))) (q (q (w 0x17b2398ca1d0686 0x175435684df0546 0x1dc61e28483098a 0x11023c2c28f18b9) (w 0x1f1e29f85511586 0x1f1c3eac58d16f9 0x1f1e1e284c501da 0x185a097c35f025d)) (q (w 0x3ac3d247d78ce2 0xc6c1ae878501da 0x7c54247a5851e 0xa9c2f3892c8fb7) (w 0xa3c2a3831b1916 0x1fae0ae84a28fd3 0x2304161847908ad 0x1cb222bc4c509e6)))) (q (q (q (w 0x213626284f307f2 0x1b92396c0ed0e59 0x1fa440f47c78f8e 0x109401c86088fd3) (w 0x235612381d0919b 0x23762a8853f0e89 0x1e92470c2391579 0x1e96364831b0f8e)) (q (w 0x16fa3e3c3871355 0xe2416a48e79ca6 0x23ee25a869e8713 0x31cc0e180fb00a9) (w 0x20cc3648771105a 0x1c27288e51056 0x1ac40318c5905c2 0x15604d85b505c2))) (q (q (w 0x207c41087a50f09 0x39d23b8c48303a6 0x1e962e885d30b32 0x239440c84bd17d6) (w 0x13143b88a731046 0x1542da8483000e 0x8a409a40559066 0x137c5bd80c9026e)) (q (w 0x11241e28561021e 0x16946938bb31056 0x20b41f489668453 0x2f3a3b8ca4909e6) (w 0xf840ee8009004e 0x2a443a181930cce 0x77612b87c714f2 0x8a40ee80e90ee1))))))))) (q (q (q (q (q (q (q (q (w 0x349c32984d1082a 0x120c50f8a731032 0x7762d2809b098a 0x77441188e5181d) (w 0x1542d285b5000e 0x77628a8c0e80ab 0x131453981691031 0x15641880550906)) (q (w 0x145a114c6470d8d 0x194c17084e5082a 0x41438142578136 0x267c419838d11de) (w 0x120c003825711ca 0x26c17086530d8e 0x20a2082c0551042 0x213212bc4830fd2))) (q (q (w 0xc6c4f480cf051e 0x27a4067882d0e5a 0x20a42a3881f051e 0x95c241831b03a6) (w 0x145e308883284af 0x95c414881f1896 0x208408280550136 0x155440c40559062)) (q (w 0xb9c67984bf020b 0x1541738c5884af 0x1c12b88e50136 0x35ea12bc09b00aa) (w 0x29ec26e44bf8ed6 0xa7426282891336 0xb9c24182570a8e 0x329202ac09b00aa)))) (q (q (q (w 0x1ac44154257851e 0x20c402a809b0907 0xfe41fb896080ab 0x5a42d281dc8e5b) (w 0x1fa60d989628ee3 0x137a3ebc3e90fad 0x21361558f0f003e 0x14e408387490eb9)) (q (w 0x30c18b830b0316 0xaac26e800301d6 0x2604147884d0552 0xc5c0c54749898a) (w 0x62a477c2a90556 0x15d40de49539b76 0x15d61ab88ce837b 0x1b72467c26d05a9))) (q (q (w 0x84455546dd85ba 0x258e24f842692c3 0x15604d86af00a9 0x212a04dc6af0135) (w 0x368c0db496781aa 0x263e0768e3a9313 0x17aa4d5c49f14a1 0x300a502c5d502fe)) (q (w 0x1e9a4d1c2cf1346 0xdd2505c2af1992 0x1a0434e4a458cd6 0xedc51e8b9a94c7) (w 0x2a0607684f094d3 0x1a5a54bc6af105d 0x2da433f8caf148a 0x206c3178ee6948b))))) (q (q (q (q (w 0x19ac33886969537 0xedc1aa83730df2 0x260440c834702ce 0xeda555c4c50b0e) (w 0x1a0c1b98abf94e2 0x1e4425e8527126e 0x2aae1448aab1052 0x2aaa561c34506e5)) (q (w 0x20b44118a9b0c3e 0x20ca555c09b152e 0x187c4168aab148a 0x32243df4aab8136) (w 0x239e26284dd11ce 0x22ba569c90703e9 0x1a2c30a4ae19a12 0x2b9e317882a8d17))) (q (q (w 0x2a6e54b8a9b0135 0x2072555caab1d8d 0x18b477343418682 0x2a5c04d8aab15d7) (w 0xaa409187d88137 0x131406a84dd109a 0x18847734123851e 0x26e04d8a97000e)) (q (w 0x36d23ecc0d51281 0x12f46b2462b8c56 0x242c2f2892a909b 0x26c4104aab800e) (w 0x81c4db868a8137 0x26de2548a628d17 0x14d2506c2791419 0x1a046114a638226)))) (q (q (q (w 0x2bfe51e820695f7 0x2812584c38d176a 0x189457e4a058c4a 0xd343438c9095fb) (w 0x105c56e4b198676 0x2c9e06a82ae882f 0x28fa032c15d00c9 0x1f5a51fc1e304da)) (q (w 0xd645124b2b8346 0x23aa597c6f70de6 0x24a42f448eb870e 0x260442149298a6e) (w 0x9b41684b33914a 0x2cfe24c85c4966b 0x2ea25a3c7170fbd 0x37140dc4b4b87d2))) (q (q (w 0x2d5e14887448373 0xa9a5bfc1c90711 0x1740f34ba582f2 0x23e016808e9763) (w 0x198a5e7c2d918e5 0x18944bb46638c96 0x2bee3208afa92ef 0x364a56cc20f15b1)) (q (w 0xb741bb4bd98c52 0x2f7e31781e286ef 0x33f2426c84d186d 0x143244bf58362) (w 0x2ce61b08b388c93 0x34020dec0750379 0xec74d4bfd8c46 0x308e1938d80981f)))))) (q (q (q (q (q (w 0x184a398c3470e61 0x320434a4487890e 0x30de57e83bd0cb2 0x1a1463186d50e09) (w 0x9b452c8a068dab 0x313e087814c94b3 0x30f262cc15b1031 0x5a42e74c6d82b6)) (q (w 0x218e4b3886298e3 0x259e42f80d51089 0x59403a81bd07cd 0xfe430641bd8982) (w 0x21421f3c70f007a 0x188442a48518ffa 0x20b242accdb10a6 0x31e640d8c738c52))) (q (q (w 0x214a640cae71035 0x21463fe88510c5a 0x36fc429c3971375 0x11ec2e286f30df2) (w 0x13c44aa803f08e6 0x36324ddc4c50b0e 0xfc47385450a72 0x25544dd84c509e2)) (q (w 0x1be2473c4c50b0e 0x161c4aa8d9f1656 0x314e2538c529377 0x239c643c35d1375) (w 0x239e003861f098a 0x16ac54889850d15 0x19fc52683870c26 0x1c30f8833195e)))) (q (q (q (w 0x27721c3ca9b152e 0x233c40380e907d2 0x1a2e003861f0386 0x201e45786211165) (w 0x112415786691be9 0x2c6458445e58bca 0x14dc2f28b3305f6 0x1c6df892b09ba)) (q (w 0x16ac1c68c35056a 0x13c4277803f01d2 0x2a5c2628add0afe 0x2174310885e85f7) (w 0x337414581bc8bcb 0x8cc1d1815d037b 0x1c5c2ba89731a7e 0x259c06780d71232))) (q (q (w 0x2aac218828f0192 0x1884438888f114e 0x131426884e50c5a 0x179454d81d30c3e) (w 0x217654b809b000e 0x84c22680a70379 0xa9c0338bf90416 0x1f7c38f84db0122)) (q (w 0x1c246708733123a 0x35c64487110e2e 0x1d245e880c9019e 0x22e4218828f111a) (w 0x22944378b330c4e 0x139417d885d1156 0x74c30f84c509a2 0xe1c2f288071536))))) (q (q (q (q (w 0x24654b809b000e 0x1c0dec6211059 0x31c44214213952e 0x223409184bd1da6) (w 0x22ac57686270862 0x201c26285a50426 0xe1c2f280910b6a 0x20a2048ca97000e)) (q (w 0x1c31685f511ce 0x25541f486188247 0x187c262885b0427 0x229217dc1c3000e) (w 0x70c17d81230426 0x48e003861f098a 0xf2c26d8c830bdd 0x1bd415284410d42))) (q (q (w 0x30e469786f91a9e 0x322469f8987047a 0x2aac218855301ae 0x239c436835d12fe) (w 0x1c31685f5098a 0x2164643885a85f7 0x2294643886e870f 0x187c262838705f6)) (q (w 0x2a6c0e98123000e 0x48e54b809b0122 0x187c25e89370d15 0x208c54b8a9b000e) (w 0x48c54b80070c5a 0x15c40b485c085f7 0x32406b8a7b1a7e 0x25fc55584310aa6)))) (q (q (q (w 0x74c262881f06ba 0x24dc54b809b1536 0x2a5c003861f097a 0x48c2fa88231536) (w 0x24417d80070c5a 0x6f4415881d152e 0x1adc4158a97000e 0x26e2fc84ee8123)) (q (w 0x242091c1bd1055 0x188444740918d76 0x189c45541bd8c5a 0x282a0dec1bd111a) (w 0x61c40142fb82fe 0x1a721c3ceb1055e 0x9745a944318d06 0x179604b81508b83))) (q (q (w 0x89c0d045a38b46 0x81a2f7c1ef1ad6 0x70c66142498492 0x1cce56c85ea8d17) (w 0xd5433889d70c2d 0x84c35188c90de6 0x64463742138b0e 0x3d400782c904da)) (q (w 0xc743bd474981f6 0x1b3c2974807861a 0x1dea297c58b0996 0x245a367c3110646) (w 0x21660c38cf10792 0xaa242dc2930185 0x2cac655485d8522 0x223e06f89e690bf))))))) (q (q (q (q (q (q (w 0x22ce18b88bd055d 0x112245ec3371735 0x23244dd48e79446 0x10427a49178b0e) (w 0x209248ec0ed0586 0x259e04889378d72 0x24821eec3dd0891 0x68c16749859632)) (q (w 0xa9c0bc87769377 0x279e26584f093af 0x282e384873501b5 0x2a46505801b054d) (w 0x13c254dc4cd1b35 0x2aae5058f03099a 0x25ca56ec05d03c9 0x2b2576c363034a))) (q (q (w 0x12242244b098126 0x3b454f4b2b88ba 0x1fb44ff82ae953f 0x34438b49ff82fe) (w 0x3722367c6cf0196 0x3446784b33851e 0xabc14983ce96a7 0x96604a8258879f)) (q (w 0x336260bc28f182d 0x1a9c2774c6f82fe 0xd141ba890e990f 0x323e60082ce921f) (w 0x1f8a289c5130cad 0x165c52647e3877a 0x30d61c08c349923 0x372a649c4b90d35)))) (q (q (q (w 0x282264bc57f0ce2 0x3140734a09996a 0x144425985c8818b 0x32961b0877a81cf) (w 0x171a655c8071ab1 0x32aa2a6c49b0a9a 0x2dc433e4b5d96ba 0x2d52655c7fb1516)) (q (w 0x19044db4cb58c82 0x32e6667869a936f 0x204213cc279040d 0x282a0acc81902b2) (w 0x6b46af4cbb9536 0x330e3388bfc9983 0x5fc6e483cf0fd9 0xc7413183a4879f))) (q (q (w 0x333e33886989997 0x2324077c0ef0de5 0xfc6c64cdd8d46 0x2502672c4ef09e2) (w 0x282a094c129024e 0x2a444a04ce78036 0x33ae0758e129523 0x299c3c6823d17ad)) (q (w 0x5c1e94bd797fa 0x1dca676c4270842 0x12ac6334cef86ae 0x1b5632a86d498cf) (w 0x35043b9849d0f01 0x2a461478a908f03 0x21fa3b7c7bd0edd 0x208a3dec8810c42))))) (q (q (q (q (w 0x385a67cc82d0c4e 0x1242174cfd8d52 0x3ec16a40498872 0x33360b78ccc9a03) (w 0x2f4a554caa91491 0x15d43bb871719d6 0x1a8467f4d0986ae 0xc1e1b8830699ff)) (q (w 0x184c30a8053081d 0x34060e58d009a17 0x34360e182d9059d 0x9aa687c0b71415) (w 0xd8437b4acf959e 0x14cc2bb4d178da2 0x167428584f88aef 0x347e1bd8cae9a37))) (q (q (w 0x13e2694c2c90e05 0x5744fb4d338a0a 0xebc52e869a93ef 0x19a437583ad14e2) (w 0xebe3408612875b 0xb4252ec0ff1481 0xb7c4d34d3581fe 0x25464a884dc9a8f)) (q (w 0x78a6a5c2df0d8d 0x6946f64d4f802a 0x3b842a18a0a9aa3 0x172a6abc7110f8a) (w 0x321a2e5c5990aba 0x297a643cbd508ea 0x14c0e64a5f8362 0x29b26acc6150c26)))) (q (q (q (w 0x357619e8a31145e 0x188e1e286231619 0x14d409f84fd104d 0x357e2af85cd12ce) (w 0x2fc26b2cc450821 0x9d455f4345868a 0xd3c16a4275812a 0xde407f815104ea)) (q (w 0x165462a8447022e 0x165c571427582de 0x259c13a8826957f 0x2fc6048882684eb) (w 0x24426b7c40109f1 0x248c5384d718b36 0x2c321d3c2dd074e 0x2fc449b4923878a))) (q (q (w 0x166c2858d6e961b 0x358c5d5800e9adf 0x142c25384010812 0x361c41544a78b36) (w 0x1aec40e8a7b1036 0x15c429b86dd126e 0x20ac17d881c9aeb 0x24dc53d82fb9036)) (q (w 0x35d435d8a9710a2 0x214417d4d778dba 0x1b746ba86bb152e 0x11b46b8844885f7) (w 0x5d417d80c9027a 0x35d46bb83471c16 0x23217dcb0d04ea 0x23609c81370052)))))) (q (q (q (q (q (w 0x62a17dc6b705f5 0x166c5f446bb8646 0x12cc1d646dd8a16 0xbec285856d1446) (w 0x35bc22443ad961a 0x2c3417d83ad0967 0x16546af427584ea 0x167c0b78c1085f7)) (q (w 0x21462b189ca875b 0x272e344840d0c25 0x1f5e5d787d709dd 0x34da511c2631771) (w 0x1dda5dcc31f061e 0x175a5f4cc0d15e6 0x2e92029ca0100a6 0x32ec5554ba5864a))) (q (q (w 0x304629d84409557 0x21a265dc26115a9 0x323a6afc86b0122 0x30041694c8f86f2) (w 0x1a944b285f29803 0xc6c15782a902ee 0x24435c88949ae3 0x249e32989269aeb)) (q (w 0x29fc3db86fb0ee5 0x83c0f146fb87f6 0x1dca6bbc17b15fa 0x2be43fd82c3052a) (w 0x1bee00386fb0cfa 0x24026bdcb01116d 0x148c2774d838636 0x114c15c4d858996)))) (q (q (q (w 0x362e22c85588573 0x1bfa474c8e90b1d 0x2f545e14d938b3a 0x2f5600e8dae9787) (w 0x2a4a6cdc67311d1 0x367614780cf01ae 0x1c1a6d1c4790e89 0x3892248c1510922)) (q (w 0xfd43054da7819e 0x132426e4db38366 0x10446994db5819e 0x36ee4e384dc9b73) (w 0x2f163038bc50c09 0x18a5d0c53b1741 0x1674520406385ce 0x370622f85cc9b7f))) (q (q (w 0x36e22e6c55d0b99 0x4426dcc4470b2a 0x1a9c494411181fe 0x24a66e8830909c2) (w 0x2a0a6e2c0ff14b1 0x37bc2774a8381d2 0x16546224de18996 0x379e35184f29bc7)) (q (w 0xc04100837f06a1 0x1b84351896c86a3 0x32f62aa8cbc9bd7 0x30b661680d51265) (w 0xe862ea8e170741 0x2ef62ea8e171779 0x2eb2035c06b1611 0xab2584c6450806))))) (q (q (q (q (w 0x253c6e442ad929e 0x192425f8a9a929f 0x126c2a585c6897f 0xebe20683ae9bdb) (w 0x31222c9c5930b7d 0x83c1d24c498ace 0xc4c6a84def8432 0x170c23a84a29be7)) (q (w 0x89404744a38b8e 0x4d4181813c811f 0xc0e2ca84fc844b 0x171a6fac3211879) (w 0x23ea6fec5471682 0x95410348fb8cda 0x2b1656284fc9bff 0x37fa114c2e70451))) (q (q (w 0xc0434f869d0456 0x1a5413b868c8457 0x381650e83b69bff 0x195a704c2951aa1) (w 0x19c45d74e0d8a1e 0x37fe6ff869e9c1f 0x351a4d7c3e9135d 0x1a0c4d44d4781fe)) (q (w 0x53a1a1ca1d0686 0x9dc50e414f821e 0x266c0b38e139462 0x145432286c69c2b) (w 0x2ebc52184ee9c37 0x2fbe25a8bee9487 0x2f72711c37105a9 0x3fc2814bdd9aca)))) (q (q (q (w 0x10ac35e83e29acb 0x103a1f1c4e308ba 0xb0a207ca0100a6 0x10ae35584c91aa2) (w 0x2b2c33086771629 0x11762f485ed042a 0x25a22f6caf917a5 0x270c37b4b15803a)) (q (w 0x2f4e14681709387 0x16b634285ad0dfd 0x6341e3801b09bd 0x274e1df89d29c4b) (w 0x1bda1d7c639075d 0x11ec21040ef81de 0x389e2c484970de6 0x1084214803b07fd))) (q (q (w 0x37160b28dc49c57 0x38b62c484970b7d 0xbcc37080a5175d 0x29636488bf128a) (w 0x17c208ac1151519 0x385c37a4a8d8422 0x380c56483a29c5f 0x38c610683a29593)) (q (w 0x30fa057c4bb015d 0x119c1f04e3386ba 0x11cc643402d805a 0xc0410e824888cf) (w 0x3a9c12089b08493 0x162c69788bf01de 0x102c74049b18d92 0x34be07f88f2990f)))))))) (q (q (q (q (q (q (w 0x2092019c0e10065 0x27cc41d4e3797e2 0x11ba444c8891122 0x14fc327402b8056) (w 0x70c3eb464f898e 0x13bc5d785f9105a 0x17e600384c50c3e 0x1bda71cc20f0739)) (q (w 0x1fcc3c5835308fe 0xc6c3648e390cbe 0xc6c6e185510a7e 0x38e618d86c90dca) (w 0x8dc23f852312b1 0x11641ce86f70dea 0xc6c4a286c917c6 0x15742b384489c77))) (q (q (w 0x8d422887449c7b 0x2bcc1d2839f0dd2 0xbcc0504e43981a 0xec01c89e28143) (w 0xff43b7861a8073 0x1e5422c89568edf 0x148c36489450dc6 0x22fc23f86c90dca)) (q (w 0x5cc1ec479586a6 0x171429d8d3c82e7 0xb0a1eccd3b0b86 0xbda30dc2c10c36) (w 0xae438b899d0786 0xbde33a8a250ef6 0xc7c1ce820f0dc5 0xa546c787288787)))) (q (q (q (w 0x2aa42c582f709d2 0x28ec1f888bf0aa6 0x22dc26582f692af 0x255c1b086f11536) (w 0x108217bc3f11476 0x1f0423b865f0792 0x26742288cb092af 0x1d2c38844518572)) (q (w 0x13343a2895708ee 0x2ebc27a84ef0996 0x1df43bb8d370ff2 0x9045d744ef8ef6) (w 0x29724abc8bf0e97 0x5b42d149e38b3e 0x39e2b380e682db 0x2fba2d1c2e7124d))) (q (q (w 0x18b44d649278c96 0x12462d98490935b 0x1dba115c2490455 0x59452c42498082) (w 0x29663128d768edf 0x350252ec4431611 0x241c6594aa99976 0x70c68683711422)) (q (w 0x241e048883086e3 0x2fe2508cdfb1ae1 0x155426d86e908aa 0x2842584c32101a6) (w 0x24b2508c0070c3e 0xc6c1de84d90fba 0x207c60a881c8fbb 0x2fbe26280911062))))) (q (q (q (q (w 0x148460ac58d0f19 0x1b2422485f91c0e 0x2fbc64c88310806 0x18dc3f887c90122) (w 0x1afc2fa85d903a6 0x32c63318007082a 0x20cc5268c251c51 0x1c30f86631962)) (q (w 0x17e47038c14984b 0x20c441986c917de 0x162c2fc4c158122 0x20c44198c1517de) (w 0x7ac2eb4bef8122 0x187c6128bef1616 0x18dc3f887c9097a 0x176420a800703a6))) (q (q (w 0xb520f5c6bf0bea 0xd4c4ee835501d2 0x198a5f7c8310c6f 0xc1a015c6650056) (w 0x137260aca1d0226 0x173a58ac4db162a 0x2072390c5b50e42 0x173c3c488d31422)) (q (w 0xd4a3c4c4bd0e42 0x187c5214c25922a 0x1e22521c4c5000e 0x162c58a85370aaa) (w 0x176420a8a430afe 0x131472486c91c0e 0x14dc2aa87208f13 0x13142bf858b162a)))) (q (q (q (w 0x2443c488309487 0x2f245b247898d7e 0x10f429f8e5d1b7a 0x218c26e4b65898a) (w 0x218c33f869490c7 0x199401585370ade 0x1afc57d844907ae 0x12f4003861f098a)) (q (w 0x20ca015c78903d6 0xae3c4802b1922 0x7ae2b0859918e1 0x15547038e491629) (w 0x24441888190d92 0x176420a83d7898a 0x1ca451247898a42 0xd7474a83c30bee))) (q (q (w 0x381c2cc87211042 0x1584418882d0d92 0x24400387890236 0x148401584bd098a) (w 0x31022fbc833103e 0x1afc40e47218ac2 0x1c8440c8a730f13 0x2c22390c597097a)) (q (w 0x131450780cd131e 0x218c0f5881890c7 0x176441684bd082a 0xac2fb87211042) (w 0x207c0488831098a 0x5546d285ce83d7 0x18a442745f78746 0x17cc1de85f71102)))))) (q (q (q (q (q (w 0x302c12d827f0436 0x1c0c1aa83850cce 0x12f430f8abf0b2e 0x10541eb88328bef) (w 0x7ac2fb85210bb2 0xf5e00384c50056 0x277400780e9018d 0x33c644872d006a)) (q (w 0x392440e844101ae 0x24ac70380c90d7e 0x148426288330d92 0x20c41eb83bd07b6) (w 0x131401581eb0bee 0x281a063c0070122 0x313a1edc599194e 0x38e42fc83550afe))) (q (q (w 0xf6c16c88f1103a 0xf6e0038629056a 0x1cc2fcc06d0ef1 0x3a44ee83e90866) (w 0x31c3a1883307b6 0x12f430f83d702d2 0x20c426285f70bb2 0x1c048802b03d6)) (q (w 0x20b400386291036 0x2ee474140c78056 0x19e433a878b144a 0x19646e141eb8f82) (w 0x26e04d8bae87af 0x20821edc385059d 0xa2440f881d1b06 0x17de331819702ee)))) (q (q (q (w 0x249c4198c630891 0x19e606380070c3e 0x20cc22485a10da9 0x241c06386790bee) (w 0x383c29345a19036 0x12f420a82891486 0xd741e181ea8a4f 0x206c293882116fa)) (q (w 0x381c724881f105a 0x13142d086c916ca 0x241c01585d9082a 0x149e015800718e6) (w 0x1a1410d86630891 0x12f433389971816 0x20cc2d2861f16c2 0x31e0038527018e))) (q (q (w 0x317c4ee86a907cd 0x35c067821507f2 0x28445f186f11912 0x208440e81eb1c72) (w 0x392415a809b0882 0x10542ec8b651c0e 0x131400385270d7e 0x20b448380c70d92)) (q (w 0x26c672402b8056 0x381c724802b1486 0x1c06386c916ca 0x176425e8415098a) (w 0x2f2c5b2402b920e 0x31e003853f1b7a 0x7ae003802b0245 0x38ec5f1865d1c05))))) (q (q (q (q (w 0x436480d90437 0x20cc4108737000a 0x310477087c11b1a 0x23042bf8479149a) (w 0x7ac2fa84bd13ba 0xac4158bcd018e 0x105440c80911062 0x1b2410d43e78a6e)) (q (w 0xe8c121811e8437 0xd7474a8d7d0cf6 0x2f3c0098019103e 0x208410d881d01b2) (w 0x1f3c3fd8c410942 0x1f0439b875b0afe 0x3b842208ce50f1a 0x13142da86c91c92))) (q (q (w 0x31c0f585f5097a 0x20c4015882b179a 0x14dc20a88190122 0x661f380b701d2) (w 0x38fa08fc5a51499 0x58405380670076 0x2b1c1a983a30486 0xc7c5dc80791c06)) (q (w 0x178c6208dc31042 0x3b844958723079a 0x74c25e85370032 0x1d6c39787c10d92) (w 0x17d4672857f0882 0x31c3c687cf0942 0x3924015882b179a 0x20c40f5811f1066)))) (q (q (w 0x20642da84c50122 0x267200cc007082a 0x155400c40679776 0x20ac08f883300ce) (w 0x1c26280911062 0x1c64081eb0056 0x2da458540198056 0x324468c89968057)) (q (w 0x1c0a033c61f0cfe 0x165c0f881f7058e 0xf840048449004e 0x64c34f84ad0972) (w 0x6f413f86670e86 0x19e30f806717ee 0x1c00c84d111d6 0x3cc5a50e06))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,66527433515093),(12,1013420425197838421),(16,7674638256168252850309),(17,846777897163235461),(21,1148545463832150209),(22,116561655931021),(24,14610393298168948572204),(25,59244043621148172366184581),(28,391843405627465735),(36,8560262142083443753095),(38,1035941177416278159),(41,140203236565127),(42,92915712581717),(49,1121520015763841193),(50,653661659850430338636724617220),(51,77077322990138862961893481),(53,7674750846158937096327),(60,1148541608158486613),(70,544755279439118145865691381904),(71,108312969576589),(72,16979255381),(76,9372022476213258363054),(77,38388006931717495716503634),(80,32945590051500394952376348),(82,38388006882171850487922716),(84,4686035998007800537120),(87,7563957791725995540620),(98,810733704968315012),(99,4612231004015917965384),(113,8117540287063193264261),(115,1013431976244912329),(119,13503588686185123004494),(130,85770296336469),(132,127558852403366),(136,140202162446502),(138,118210050556051),(143,17114652897),(145,126459139006569),(148,418865005472260125),(150,418870503634346005),(151,572024227247915055),(152,123709958094993),(164,8228238735114278961292),(167,8191340761509778399374),(172,85771571437601),(177,563009333223759901),(182,1013423728363749521),(184,7121298999746992775313),(185,1013431976714281105),(196,222852783928990245327164710916),(207,238715522013962260),(211,123709823770784),(218,17531416839961858464342022),(220,30829600855720029130375172),(236,4058752127206894788649),(238,1121520017173192864),(255,220455974060076),(258,1135011022027219100),(265,70126220757660545743331415),(267,140202699505868),(272,1067459227310989472),(274,5111711971772587458231506138464396),(276,1121523315305357481),(277,127557309030589),(285,30239925592079),(292,30830486416546752706707495),(297,68010157747887788702957702),(299,4501446954583073415221),(300,9408695258289840373905),(306,1783457341564592145),(310,12819292332),(312,9408879919620000505909),(314,139103321989303),(316,102266461061265),(320,69825498669118),(332,140200082071718),(333,237713202851774116047855476780),(335,1639370194458026028),(342,4612100382582011887636),(348,468425493705203782),(349,1148543264204030006),(379,2576175538225112369901912153579564),(380,455616642962511951453515063364),(381,1139534415481471191),(382,139103254118496),(385,1013430327178879126),(387,869298094726373530),(407,37478951172067865758367772),(408,105015239254048),(409,109407246106646),(410,106115221397649),(412,103915996954781),(413,139100905914525),(414,869295895300382880),(416,139101174472756),(417,623991906020791995925701984413),(418,139102986444973),(423,113260906021007),(424,9408974489714014150812),(425,69827377872958),(436,1432213955031851062),(438,106115690905654),(439,4648863265240792809516),(440,70126220802706441380470953),(441,12953575596),(442,140200686117036),(443,1139516820879122592),(450,140200551833772),(451,30527775292244086690578438),(452,100617059352726),(453,631425893412187144059192344604),(455,1004359347591594057),(456,38388006895679902000422967),(464,31435871794158843229233184),(467,76471679385118693416771734),(470,123709488177345),(471,127008962699471),(481,563017027993190445),(487,2109620688057955812204622354128902),(491,130300651741244),(492,309514329740787404001386004512),(493,1148519072331563174),(494,1031444175731146949),(497,66498890031626076663390340),(514,490925348289396781),(516,8191327264457543311495),(519,9408879935014238273736),(523,17114431671),(533,210474894029341685010047090692),(536,1044962121103048879),(544,224306412503116),(546,1135030266232471708),(551,454911396825079828),(552,4686036001855420047430),(555,2069021206831636285093404989341700),(557,1076430138117726263),(558,21104009726730516808828613063193690170),(560,130857454641328),(563,468430991934496847),(574,110016861721360227189096492),(576,563000534983155748),(577,2039908),(578,38387453479846891496267846),(579,1071984270166859983),(584,1148531717184946326),(585,127008023109777),(593,101553347930352102320373776),(594,1013416031379914917),(595,8560302678328783478967),(601,1013429777355866313),(607,30831187460378296322424851),(630,1139542110183596189),(631,172884213794311043373052668386732539232300),(639,118761685573767),(640,123709488177287),(644,136903760986196),(649,1121513418694000809),(651,16711999614),(653,9408911461860494532791),(661,37782953708079374922121269),(663,572007736318550042),(670,572010485097168925),(672,9371648620262064889941),(678,436891499951816733),(681,47832917008403),(684,29017651170518961356374044),(685,1139534415682797725),(690,3837314625581896466439),(698,1819489987813892140),(699,9298167940976408625307),(701,77077211823232327721869353),(702,4021840609816753848364),(712,99515802632220),(713,866596112242166784197556568142),(721,1121502421430075528),(726,17114521807),(736,571992889958408224),(741,8302021240249244057760),(742,8302034752697594978464),(747,140203236565158),(754,8191286718314249896081),(758,3837386691972967055367),(759,586853704731351957705168593062),(764,7416415369281915658372),(775,1121527164670107745),(776,17114800359),(781,88859811125191751070040070),(785,486445391383535689),(789,3800484189480675614761),(795,453136229485999192878455889990),(797,1071983720276877513),(798,1837528578062385196),(804,10847144930335655264275),(807,563001636575420442),(811,1121515067961442473),(817,125907840344228),(837,70126220897290829648175238),(861,722987208338893936035987955716),(871,2250741493063529701382),(873,17114579046),(878,1013428127551529120),(883,563009332753956893),(893,6328060360181115262208229231664379880652867770237225066086404),(894,1134960438250479636),(900,213856219611140),(901,436900846605959197),(902,216055242866692),(903,243207025469734916),(904,218254266122244),(905,414377898519330836),(906,213858904293420),(907,222652312633348),(908,3318039),(909,224851335888900),(910,468429892288651341),(914,8265145769249046364316),(915,106115288703030),(916,563003834994483255),(917,3837386693624248025165),(920,77077581316609641717039261),(921,2515276312909971341079932716826660),(923,3252501),(925,3318037),(926,3350805),(928,3252503),(930,3320765255823988736044),(931,3350807),(932,70126220793698691430146184),(933,572025878461538351),(935,3318043),(936,3350811),(940,3318049),(943,3219749),(944,3252517),(946,3350821),(947,1876092),(949,3252519),(950,140202632290358),(951,8191178622027387027601),(952,1148554809278275741),(953,216057927548972),(954,14646976032994075500562),(955,217707194990636),(956,100615448477828),(957,222105241501740),(958,224854020571180),(959,69827377356839),(960,132044513823345022432336430204192733626408),(962,571992890495377430),(963,3350833),(964,1876020),(965,213861052039244),(966,216060075294796),(967,1013416031379972253),(968,12953329760),(970,4686036000755103023164),(972,3350845),(973,3187007),(978,8302007725051845279901),(979,3984965149811403989012),(981,3219781),(982,3252549),(983,391858252457369607),(984,3318085),(986,1015908),(988,3252551),(989,3285319),(990,8486529200182671515712),(992,222657145061452),(993,218259904036963),(994,217709342736460),(995,9408839379524223475862),(996,216060880781411),(997,222108194734179),(998,3542180230654153293840),(1000,3318097),(1001,819252),(1002,4686035992509705363511),(1003,574473999819390250738065793106),(1004,382838957366747165),(1005,3136216737647807332357),(1006,574473393843658247406673633301),(1007,1819489987679658030),(1008,3318111),(1009,7268503610982702424105),(1011,59243416400319521383055493),(1012,255033179546521786635035754500),(1013,831925025839625061987854589985),(1014,3837377668281373466665),(1015,959377234770149510),(1022,1026930674324283433),(1025,18135842856281024290144260),(1026,8449622214435878797445),(1027,1819489987679600669),(1028,1071984270032773325),(1029,1148519072331563158),(1030,32946549349750620708782124),(1031,1013431976714764495),(1050,17114652865),(1062,626467785877943291241995747504),(1064,140202431127709),(1065,4538191810746502094868),(1066,1035953269896061033),(1068,3837377671029682503685),(1069,3025504733163744821267),(1070,32989308690452),(1071,574473998380395573308752715798),(1072,68726725025851),(1082,1004420926618452022),(1092,76170148956014583069712434),(1095,8117526762517664342163),(1113,292763115857379348),(1115,463922444504809545),(1116,463924093772251215),(1117,828761848849604741),(1118,139101174472881),(1119,69827377741886),(1120,51682885672982),(1121,6383316631413488566420),(1122,67626139820100),(1123,563009333223923780),(1124,69825297276990),(1125,463922444504735766),(1126,31435871780652443064893447),(1127,100616858026134),(1128,131401304367238),(1129,1013408883010084885),(1130,1035927981732978822),(1131,423386197419933718),(1132,959353042293014660),(1133,34088551882774),(1134,37782363340203724858834988),(1135,1013428127551529110),(1136,4648867771589668995111),(1137,495453140528439366),(1138,119305065463880),(1139,76472860107361944447033504),(1140,3542202753600629358668),(1141,17114325164),(1142,3837377681477190885412),(1143,722987208486467894123423760388),(1144,101709120978984),(1145,1040449725718405270),(1146,101712879157288),(1147,69826371108947),(1148,869299194305118377),(1149,1044947826982125741),(1150,1148536666665328775),(1151,572024229194113079),(1152,32989040255012),(1153,136903694819512),(1154,387322213545590788),(1155,8322211925),(1156,8117540287063462060180),(1157,30240126828564),(1158,139103590645948),(1159,140204712665277),(1160,1013431976714690720),(1161,968384434159108228),(1162,101167351906367),(1163,70126220505421030774784055),(1164,454899300049502253),(1165,121510330744989),(1166,423386197420032007),(1167,139102986543292),(1168,139101979771037),(1169,3984965150914137202761),(1170,138544975421525),(1172,626429095676337548451893452820),(1173,47834460618772),(1174,563009333223759925),(1175,9335065933273479381197),(1176,1139532215585702045),(1177,46733808001044),(1178,1144045712428294318),(1179,2072660),(1180,8781555503777529012360),(1181,7416460413525734768776),(1182,292763116192899092),(1183,563017030140600349),(1184,32989040254996),(1185,7969952819276588228756),(1186,69827377725500),(1187,571992890495352870),(1188,572025878327337013),(1189,8560262144832491298952),(1190,562979093835186205),(1191,4612140932571314167849),(1192,414377898989232148),(1193,30225285519868054475153412),(1194,572010484829143110),(1195,69827377741871),(1196,4095636601008770613294),(1197,887266306565939270),(1198,436900845800923153),(1199,109960826789897),(1200,37479061866046405432614940),(1201,3837359656632313847816),(1202,1067421839351357493),(1203,2072663),(1204,30226466255621554296102916),(1205,554002134774620196),(1206,454914145604223049),(1207,572010484829167686),(1208,139102919516317),(1209,34088551882790),(1210,139103053660317),(1211,463926291520200745),(1212,103916332499109),(1213,27203967239142594794635270),(1214,3837377660034230853670),(1215,571992890495377446),(1216,436895898602479645),(1217,8781695128557029662812),(1218,1148557006959206557),(1219,69822679752751),(1220,252558206272996199300352745478),(1221,572025878663045180),(1222,752170961121763378),(1223,463918595878346759),(1224,3726625148993387438100),(1225,869295895434494109),(1226,12953329692),(1227,130857454665901),(1228,9298230997419579539660),(1229,106115221553309),(1230,69827377856604),(1231,4686035998007666155573),(1232,454914145604149268),(1233,69520355926840925075464360),(1234,869298093920936096),(1235,106115221610646),(1236,9298230997419579277484),(1237,3837359656632179826705),(1238,4464566976134219612168),(1239,67103352950364718431133734),(1240,314474552673895213422917165100),(1241,8412616117598292582454),(1242,563017029805252677),(1243,127007486189744),(1244,1026930671908069381),(1245,104465954168871),(1246,4058752127206357917734),(1247,563009333223923732),(1248,68726725247027),(1249,38387379737914290452594750),(1250,106115557138606),(1251,68725651431484),(1252,563000536661000252),(1253,1148545463832207567),(1254,382843355278901268),(1255,71333560125763489279221905),(1256,69825297104947),(1257,436895898602676297),(1258,9408875411621388148904),(1259,119685870012375052243550249),(1260,122606351818844),(1261,8301953676907440742550),(1262,47834460635158),(1263,38387896237737305700835372),(1264,30240126844950),(1265,123709488275639),(1266,572010485164728352),(1267,51683154124822),(1268,563000534983155732),(1269,572025878662783005),(1270,117110270566547),(1271,140203706269883),(1272,8117553784115428565140),(1273,562996686222671901),(1274,563017030140862524),(1275,436884902009708561),(1276,4649007398023202455628),(1277,67626274054214),(1278,8302025743298780012704),(1279,544758907138607916221928480809),(1280,140203236565190),(1281,563017029335293981),(1282,486445391383273513),(1283,67102135280663800793243798),(1284,631406847849362325410199158806),(1285,3099179116718851145732),(1286,936844940499099784),(1289,66497856833787026402869393),(1290,1013430327178879174),(1291,972895730301067411),(1292,140202833797310),(1293,1148541614467588279),(1294,106115557081245),(1295,17114603703),(1296,869298094525046944),(1297,562985690569449504),(1298,38387490413869084560539692),(1299,3732416484562157569832648654241855),(1300,8560302678878136598664),(1301,136904298799288),(1302,136904701575352),(1303,106115557138609),(1304,106115490054304),(1305,1013428677844271264),(1306,1013428677844263072),(1307,1139516820946346144),(1308,67623992074276),(1309,468430991934283783),(1310,104466222637213),(1311,455617249159622868925638058020),(1312,1013431976379195542),(1314,1148557008771539137),(1315,1035937873579024425),(1316,463918595878494230),(1317,1121523315305422983),(1318,17114652894),(1319,127008962560166),(1320,3837283095438514528273),(1321,1040432681274491015),(1322,106115154485408),(1323,4058752127208035786790),(1324,463926289976598566),(1325,7674750854956036792455),(1326,616563963442890313427863593161),(1327,4058752127208975163439),(1328,1148541614534877334),(1329,999920078253678749),(1330,544992186539229222),(1331,463926292795432998),(1332,869299194304921757),(1333,8523409190730717003911),(1334,1013416031379914924),(1335,463918596079820822),(1336,139101174472878),(1337,562996688168853533),(1338,17114579007),(1339,1148539959025000470),(1340,140202632134828),(1341,98966516178965),(1342,4612172464368527310884),(1343,3136320334185749331972),(1344,423386199232012295),(1345,118210788319255),(1346,382843355748802580),(1347,31131979875570177766735876),(1348,752158315597078564),(1349,495452590638030889),(1350,3984965149812410785837),(1351,118209647976595),(1352,25389656068923176257732614),(1353,25994192765705135744663556),(1354,490942942623146004),(1355,2072696),(1356,118210453495989),(1357,51682885427219),(1358,53332421550148),(1359,391843407506776071),(1360,572010485097603104),(1361,95669055627419),(1362,17114521790),(1363,626434233611070915574023757865),(1364,222853690697250034379781521457),(1365,28412966872730374338822148),(1366,17114579137),(1367,17114521793),(1368,62871559003799854209179781),(1369,1148524020469465245),(1370,563003285440167968),(1371,19345063877848428137775132),(1372,175375997321260),(1373,4648867771589467684908),(1374,4648867771589669011500),(1376,68725651243067),(1377,139101174489277),(1378,122060287959172),(1379,69827176046639),(1380,122106193677446371126640672),(1381,4575283472122610548780),(1382,1139536614571647133),(1383,2140043014223769698320),(1384,2361444477154332344336),(1385,70124818818631641123307656),(1386,3320778767723590647824),(1387,1040453574143418569),(1388,4575283464424686755886),(1389,999917329072070806),(1390,3837251552646923583495),(1391,14315123785353289572356),(1392,9371972902526926135401),(1393,140202632290487),(1394,3837386676580274069545),(1395,125352446599209),(1396,247725470584791078),(1397,139096341946441),(1398,571987392802971689),(1399,68725651152941),(1400,563007134804648013),(1401,68725651284027),(1402,563007134804615245),(1403,37782953708079925550268453),(1404,468430992672219143),(1406,486445391383175204),(1407,855787294971756701),(1408,3837386691975651647561),(1409,3837386691975785865248),(1410,17114521783),(1411,1148536115364888630),(1413,1148545463832150192),(1414,2072790),(1415,468429892825489444),(1416,118210252169382),(1417,9335097446924455215249),(1418,247615816471723975772100722760),(1419,69825297129531),(1420,1148557005885464733),(1421,140203236507838),(1422,1071984270166909129),(1423,130857387614409),(1424,140203236450505),(1425,544992186538844167),(1426,8560194582591139094664),(1427,382838957232390173),(1428,572024229395554336),(1429,131406270963909),(1430,572025876515348512),(1431,314473646016437503046470606892),(1432,37782769240639187515318308),(1433,454896551404675113),(1434,101167352086678),(1435,572024229395554366),(1436,69826370822199),(1437,17114603727),(1438,932341890627543180),(1439,436900846203306001),(1440,68725181653069),(1441,4021840617514677665836),(1442,4021840617514677665853),(1443,19647295310230786880356356),(1444,76471494859125663271723153),(1445,8560329681781988048967),(1446,68725651497020),(1447,140203236335782),(1448,1819489987478298665),(1449,454892702778236933),(1450,127558852468911),(1451,27203708975707367282163756),(1452,436895898267099168),(1453,74961665957369359715860630),(1454,14905261975772418277405),(1455,972895730502393991),(1456,140202632208556),(1457,314465183056012789434441646124),(1459,140202632290476),(1460,140203236270257),(1461,468430992873914404),(1462,563017029805285453),(1463,106115624304785),(1464,463926292258414633),(1465,1148544912331448496),(1466,1148544912331448513),(1467,14631444681),(1468,4612235515313066311749),(1469,17114579116),(1470,572025878461554743),(1471,127005875363990),(1472,563003286044024861),(1473,17114579119),(1474,563017029805154333),(1475,563017030140698653),(1476,1824027674583752780),(1477,14942434723934132338750),(1478,1783495277937418316),(1479,572024777003687974),(1480,436900846203641888),(1481,563003286044188704),(1482,140202162454711),(1483,1148524020469530800),(1484,563003284902903825),(1485,12953534641),(1486,9297978721614351212598),(1487,981902929958609095),(1488,68726725288027),(1489,118761685901513),(1490,562979093835259945),(1491,118207634522244),(1492,8560329690579020873862),(1493,8560262142083443769477),(1494,574473094970082798742581878982),(1495,69827377872990),(1496,3837251556495415623687),(1497,9408974512256620175567),(1498,2089135),(1499,3837359659931050475552),(1502,3837386693622905561120),(1503,4612154448320548937801),(1504,3837386693624919089225),(1505,3837386691974577856580),(1506,807170154911494033511581073480),(1507,32946918275626545650696196),(1510,68726255427661),(1511,1040432131384615062),(1512,463906499438460975),(1513,869299194304897169),(1514,255036504018761268568699232277),(1515,311992023466418580665611681865),(1516,4464575966839121977352),(1517,4612140932572992053308),(1518,631418941461512557183219908808),(1519,4464566955791106752548),(1520,5172564151737207253092909745405990),(1521,563017030878896181),(1522,136903493492920),(1523,436900846606229533),(1524,14610384306913283522592),(1525,1013428677307343008),(1526,1035950524204638342),(1527,623977094280970077937127301190),(1528,16980295765),(1529,8486475169636828758150),(1530,468430989786751023),(1532,30225949719762040749342724),(1533,62870636653085369849487496),(1534,495452590638293065),(1535,10219933115482406223945),(1536,55617339886200495465488457),(1537,8486358059002946240680),(1538,4575283472122610548773),(1539,3837377684775725768740),(1540,869299194305118383),(1541,1062977070509400240),(1542,563000535318634528),(1543,3689691127350883926025),(1544,15053106167432971141196),(1545,52232909922324),(1546,8080543201829485658269),(1547,463901001746030614),(1548,572025877857574941),(1549,572025878327336989),(1550,140202632265903),(1551,1013431976714756297),(1552,8302034753247350694048),(1553,68725181423645),(1554,6789226060328819728494),(1555,549493036112338997),(1556,1148548761964372158),(1557,140202833731774),(1558,382843356084346909),(1559,382841706145816605),(1560,1139540462862344349),(1561,140203706294462),(1562,17114456257),(1563,315820256189040086022491249484566974767140),(1564,571992890830938160),(1565,118761685901462),(1566,571992890830938144),(1567,436884902143926289),(1568,8302034753246813757597),(1569,1148541614534877319),(1570,122060287959175),(1571,9187518998432269648040),(1572,1013428677710028960),(1573,4686035998007800373303),(1574,562980193548083220),(1575,8191340761509778399382),(1576,1071986467646464175),(1577,8302025743848468717728),(1578,1139534415481462938),(1579,8781695141207319584934),(1580,85768417058849),(1581,8302034751047790600349),(1582,571992890495352854),(1583,562985691106394148),(1584,7563957791726800871560),(1585,1148545462221480112),(1586,2597141),(1587,70126220906301878401376392),(1588,436884902144081949),(1589,69521425955105635424600198),(1590,4685909879624235933725),(1591,4464598511229094764585),(1593,126451958226985),(1594,77075773184360713206644806),(1595,562985691710398496),(1596,126455112474729),(1597,1148517422460141725),(1598,1148517422661345425),(1599,2089249138005804045390101610545156),(1600,125355600846953),(1601,1837528577726980174),(1602,38386715538020300621275180),(1603,1044962120633344135),(1604,1842018980395655174),(1605,563003285440069692),(1606,981889732597473426),(1607,58337460022440346230906953),(1608,140203236532443),(1609,1071986468787429552),(1610,563017029805056045),(1611,8818548027131586863177),(1612,1040457421293019305),(1613,16617114660564635238629881849370001412),(1614,563000534513369133),(1615,391858251249369095),(1616,12027736547755672788998),(1617,572017632325853246),(1618,14905541203348301398060),(1620,1040457422434017446),(1621,118479379365666524575940649),(1622,17114521663),(1623,17114652862),(1626,127007083389103),(1627,572025879535558743),(1628,8781713125361339580448),(1630,455616642962588512646374957085),(1631,77078319204407881946759340),(1632,4058752127205888040982),(1633,1076416942569087049),(1634,1148524019664003133),(1635,563003285440184340),(1636,139102985756733),(1637,292758717542432797),(1638,1013430876733251777),(1639,1062977069368344687),(1640,123709689569486),(1641,1139538264174731440),(1642,139101979811997),(1643,544996034964398118),(1644,544994935452770340),(1645,1035953266741813289),(1646,13503588675189469765710),(1647,454893802491289620),(1648,1837521980522930254),(1649,4464575992129231691817),(1650,252568181091784311385539313736),(1651,3099219652963989602310),(1652,463926290647785513),(1653,1787976884513071108),(1654,802216581217963559589350285382),(1655,14499433610549794291756),(1656,454892702778163205),(1657,454914145738465353),(1658,139101979844796),(1659,3800484190580187258921),(1660,126457259958377),(1661,33539064520742),(1662,468430990323638319),(1663,4538394495273078022217),(1664,127006345191559),(1665,139103322218702),(1666,1013431976714739913),(1667,1013427027637182621),(1668,17115575176317557277088818839498670084),(1669,8781695141207252517064),(1670,1040435979809628329),(1671,3099179117818564100100),(1672,47832447107091),(1673,563017029335531597),(1674,1918587496001439842308),(1675,69825297080375),(1677,1148541614467653830),(1678,14315123789751604518916),(1679,140203236270263),(1680,110016824845891427021455428),(1681,26296165952668867930267652),(1682,1148541614467629206),(1683,1013431975707672733),(1684,1148539963186798743),(1685,563017029805154349),(1686,10256777048639016419346),(1687,1040449725718405303),(1688,8302034716959037333646),(1689,1013431976379195590),(1690,118210252177591),(1691,38386900045993434027507756),(1692,4464566973385440542788),(1695,30829305680793252013326340),(1697,2039932),(1698,1071983720276615337),(1699,136903627645111),(1700,1071984268623061157),(1701,1121523865061171383),(1702,247606143699950350403966746630),(1703,3837138962656239099909),(1704,17531453724441157293981700),(1705,3837386693624247951396),(1706,1139541563179376841),(1707,309513120224685469469543284740),(1708,8781695141205104771240),(1709,3837359664329499680836),(1710,1013416031379955872),(1711,1139528367697477686),(1712,572013781216305199),(1713,999917878961954963),(1714,122060220711095),(1715,8228238752157111845004),(1716,454892702778335252),(1717,8560118009301034123397),(1718,3763586205431351590988),(1719,123709488226505),(1721,572004986935435337),(1722,139103254085719),(1724,1918587497101152796676),(1725,31435871780660140451684425),(1727,1121500773102198934),(1728,562996686692458525),(1729,562985691240636452),(1730,51133398310982),(1731,3726656680787848798228),(1732,572025878663061566),(1733,32946770778245046251143196),(1736,463904850171043881),(1737,140203706294487),(1738,3800484172986658979881),(1739,4095636594410358423596),(1740,549493036447842323),(1741,314470321470442572765213671500),(1742,25995041347460474903633926),(1743,572008833883758630),(1744,9187491977934352736390),(1745,28715308972093318854197292),(1747,1787975784867209222),(1748,468429893160902701),(1749,1842007985816510510),(1750,4685936917166730846270),(1751,31131795439656287464644612),(1752,38387232159441056772317225),(1753,4058752127207096115207),(1754,50583239565331),(1755,3173087706696638316548),(1756,69521536649080877033783430),(1757,563000536660934676),(1758,68726725238869),(1759,1148541614467752086),(1760,8302034751047857709216),(1761,69827377856572),(1762,8191322743263783526545),(1763,2576175538225075449395465706487852),(1764,454896551270432809),(1765,4058752127208505663561),(1766,572010485164728400),(1767,50583374045252),(1768,454910297112125460),(1769,455616642962588512647180361801),(1770,722988418740655753939327975428),(1771,68723436593188),(1772,572024229798355023),(1773,68725584339012),(1774,563005484866117705),(1775,572013783632502857),(1776,563009333156831302),(1777,1013430327178879111),(1778,3837377684775725506565),(1779,67625804152854),(1780,69826370871355),(1781,4612172462718655832137),(1782,563003284903239712),(1783,59927746158624),(1784,68726724976693),(1785,2535452245765937192140834678652932),(1786,4686035980413466574877),(1787,855784546662424726),(1788,1787940598146211846),(1790,563003285440143392),(1791,76775497453693314849685697),(1792,30829748429675369062522886),(1793,1819524072808636460),(1794,7121298993149788815517),(1795,563017029469773901),(1796,16624611785777595736539140),(1797,1139540463197888669),(1798,1121514518205628585),(1800,554003234286264358),(1801,869295895031840925),(1802,12953518237),(1803,468430992672546863),(1804,140203236450494),(1805,1121523315909402808),(1806,2398355985748178935849),(1807,436895897461628957),(1808,257522056942888122233301475381),(1809,869297544701984918),(1810,722987209224468274106188791845),(1811,38387896246746154290192452),(1813,807168341448901064183173947460),(1814,572010485164662857),(1815,38387896273771601955930159),(1816,292768064733552672),(1817,4685909879623900274705),(1818,468412297619251205),(1819,16980295892),(1821,4686036000755103023157),(1822,123709890928846),(1824,69521425837986203972141206),(1825,309512818435974972918651650080),(1826,31435023117832311015792677),(1827,572025878461669447),(1828,572025877991931983),(1835,140203236532407),(1838,68725584339004),(1840,1010190507854859483463891394592),(1842,563017030409134125),(1845,123710025187532),(1851,123709890871453),(1853,105011884302446),(1860,869295895434592406),(1861,292763115857453076),(1862,15052980064993600454688),(1864,869299194304921649),(1866,572024230267854903),(1871,292763115253374996),(1872,3726535066004918345748),(1879,9334921800490532733085),(1880,454899300049461268),(1884,1015860),(1888,31434395847454166983286789),(1890,468400752277233669),(1891,2072628),(1901,15053115172981817532478),(1902,4021858607171692167176),(1904,1783494178157273166),(1906,869298094524956832),(1907,2072676),(1917,17282053211673979174780475922614108164),(1932,382836208453361669),(1935,563000536124137532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2712254 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18da053cd6d0d59 0x32646a283e90ce2 0x25ec644892a82c3 0x162c0b088670882) (w 0x13143eb8e071c92 0xa4c35280070c3e 0x71401a80911062 0xfa43388bee82c3)) (q (w 0x6f60488c991a8a 0x1f5c0f5c58b0f81 0x381c35687cb1ae6 0x6f443388730d92) (w 0x1314048883302c2 0x17642fa80070c3e 0x39240f54161838a 0x381c35687cb0fae))) (q (q (w 0x1c30f84c50d92 0x7142ec89070bea 0x6403c8161051e 0x1afc40e80791066) (w 0x1c319882282c3 0x5860b0881b0032 0x1c0dec62d1055 0x64411816103d7)) (q (w 0x86e00c882282c3 0x1fe44ce8c950cbd 0x35c0678c891aae 0x6f410d42438d92) (w 0x2fc4bd41bd800e 0x106429f89dd014e 0x381c262892b09ba 0x207a10dc0070c5a)))) (q (q (q (w 0x1c30f84e50d16 0x18cc40d81610032 0x208c26287af000e 0x1b2410d41618032) (w 0x20ca10dc4c51c92 0x38ec3c4407980f2 0x86c121881c858f 0x39242ec85f50d7e)) (q (w 0x5843648e07098a 0x644118079037a 0x189c41680911062 0x1e600c8823000e) (w 0xc946e182151201 0x22944bb88a682c3 0x1b2c29186e4837b 0x90e25684488437))) (q (q (w 0x22841f0c091112d 0x21c336846e87cf 0x2c006807687f3 0x21e403c887a8017) (w 0x2ba40f1400d9106 0x90423b8d968943 0x22fc5d785bf144a 0xbd417982c08a4f)) (q (w 0x162e16f899285eb 0x28ca22bc5fb08ad 0x22622d0c59f1b82 0x203a2fbc0910d72) (w 0x11e472346378b36 0x49409389448cdb 0x11dc23a8bae8cf3 0x8e4120860a88ef))))) (q (q (q (q (w 0x17362cc85cc8d17 0x1b5621784631759 0x14d2390c56b01c5 0x12fa391c10f0ac2) (w 0x27742fd824913a6 0x13140758d110aa6 0x32246b44249800e 0x12fe14784c51502)) (q (w 0x183a2fdcbd11a11 0x16ac381472d8cfe 0xe601b80388e5f 0x1d0e48086cf1215) (w 0xfc42c38a271b59 0x131c264897a8eb7 0x109a3d7c4e109ba 0x116453f47cb88f6))) (q (q (w 0x1f3e1e284e11ba2 0x1f5e29f85510f99 0x2efc2a886a712d9 0x32143a38d2c901f) (w 0x1aac26384c90882 0x8b4236866e909f 0x19746d48dc2845b 0x251408e80a488db)) (q (w 0x161c29d852f0b86 0x14be2c38956814b 0x218e1e08af50851 0x9e244bc3df09c5) (w 0x167c2e44279850a 0x172646e86e0850b 0x2932493c5471b9d 0x197c6de492b8b62)))) (q (q (q (w 0x29324abc7f90882 0x1ffc07749938afe 0x2843724a0f8f82 0x370a050c6c9133a) (w 0x8ba508c9451b16 0x16c456d4a27805a 0x119c2204a3381fe 0x2afe72185c69487)) (q (w 0x182a574c54f0642 0x16fa305c233046e 0x296a57ac54b16da 0x2eba52dc28d0982) (w 0x56c6914afb9712 0xd6c38a4b0993ba 0x2db661a840e96cb 0x193a5dcc1ad14b1))) (q (q (w 0x199434c411d823a 0x2ba60ad8ae88ccb 0x36c2462c8c50de9 0xd740d68629135e) (w 0x11e02381d0935f 0x39ea4c1c6711305 0x123c0264bbb8ce2 0xed451783b8809b)) (q (w 0x12860d284a0891f 0x228a4e2c9c51039 0x114c4da4a2f995e 0x6b45c786f488a7) (w 0xd8417f49b586ba 0x226a5c7c6d1052a 0x1ae41f0489b8a92 0x158e2b189f087c3)))))) (q (q (q (q (q (w 0x27c625d866908dd 0x2f2640e86bf10fd 0x266a5e5c2971c11 0xdcc2474bef9c26) (w 0xcf640e82e5067a 0x386c20382df1751 0x145403186451496 0x19161738e0c891f)) (q (w 0x24ec2d1824d12f1 0xeec180822b085a 0xb9c14486570772 0x24437e422b8ca2) (w 0x25e614f84e08dfb 0x1a5c34f82550131 0xeac1a140998752 0xea6359882484ab))) (q (q (w 0x344406b83611df5 0x6b43128cdf0dee 0x292c5a543ab82fe 0x2a041d5882d12de) (w 0x2e9441184c50b0e 0xa3c35788310d92 0x20b2525c81b103e 0x292c4138c4719d2)) (q (w 0x292e40f881b1046 0x37241848e911b29 0x18444168d9106aa 0x207c1478a4b1066) (w 0x8ac40d86511a96 0x2af2525c3a91046 0x364432e8dc90942 0xa3c0bf8625140a)))) (q (q (q (w 0x2814308882c940b 0x20cc115881b0726 0xdec1028c029697 0xb7c2c58a211a3e) (w 0x2ea45a5881e9753 0x2d2e115829d1066 0xeac4b78ca11b99 0x12fc5d28a810f7e)) (q (w 0x1b242a384c5051e 0xc2415643ab8b0e 0xb7c2c58a2114f6 0x151c5a583ab103e) (w 0x143c4138e371062 0x5fc1d484d11496 0x208c115881b0906 0x2062115c33d053a))) (q (q (w 0x122c224856f13e6 0x174c29885d90daa 0x120c412828f097a 0x7743288e371062) (w 0x11242348dfe855b 0x1bb415686dd091e 0x14c43288d4b103e 0x1acc0ee84bd0ba6)) (q (w 0x20c4502882a83bb 0xac35786b1105a 0x206c40f81dd1066 0x18c25e86511a96) (w 0xe4c414882311ca 0xae19e822b0d86 0x19ba0eeca251b2d 0x12d4216868f1272))))) (q (q (q (q (w 0x1b40d085a28457 0x51c6bf41a18012 0x1b40e8837b15c6 0x2fb42328432828f) (w 0x89c5b3866f0342 0x1a7412881470b46 0x1944144822b0bde 0x184435886570c8a)) (q (w 0x1cbc5bb414785ce 0x88c5cb41a186ea 0x1a7c21685a30342 0xa24328829d028e) (w 0x195c28986451c6e 0x2794419414785ce 0x38dc4188547028e 0x19144148825104e))) (q (q (w 0x55403182e70a26 0x28144ea881e80c7 0x1ac4308882b105a 0x38dc41880a91066) (w 0x209428788e5104e 0x1b0c1c98be51206 0x2652054c81b1046 0x20c4415817f129a)) (q (w 0x207c14786af0d62 0x18c40d80a905be 0xae01581551046 0xac031c6b51039) (w 0x2a62cc87228057 0x58445f8af51909 0x2fd412241478d92 0xd8c11d86750362)))) (q (q (q (w 0x6c61898ac08343 0x179c113c455178d 0x327424086e90457 0x27a435180d709b6) (w 0x8ee147854713ea 0x14dc36f87e309c5 0x7c2f38bc6848b 0x94648589bf09c2)) (q (w 0x236c16182390fd1 0x159c48442ad851e 0xdd66fe84a2867b 0x36621d5c5af1ac9) (w 0x11a4337442d8526 0x119619388188867 0x209a247c28311f5 0xeb400cc8250032))) (q (q (w 0x12fc2b38ccc897f 0x20fc03c883c897f 0x144e3258c0a89c7 0x2faa298ca551039) (w 0x64224816f0a22 0x162c2ae8ccc8b17 0x165460f458b8032 0x162e1d6858a8b33)) (q (w 0x226219ec5110679 0x162a2d1c8a300f2 0x2d0a25fc823097e 0x13742708453098e) (w 0x1b94389821902fe 0x2072229c6c9137e 0xd1c5b7458b9532 0x17be16e88f88ba7))))))) (q (q (q (q (q (q (w 0xaba1b2c79d06c9 0x19161928dc3042a 0x187c64083710245 0x2a6441342d785ae) (w 0x20743608825000e 0xdc435f82d686e3 0x2bd429342d7903a 0x25141948315014a)) (q (w 0x20f2052c54f0d92 0x140a1b8c5470a9e 0x17dc4514527973e 0x195e6ba889e8bef) (w 0x23c2347c16714d1 0x7c2648bf902fe 0x14dc38984e109ba 0x12d43348cf508de))) (q (q (w 0x16bc29346bf8896 0xd404486bf0892 0x388c08b81cf0012 0xad41c98203060e) (w 0x11ac045408981fe 0x5dc0e7822f0012 0x1bac29b871305aa 0x2245cd82070cd6)) (q (w 0x17bc4d180ff16de 0x2c3414e8a7b0d1e 0xb5c35c88250d1e 0xc1a044c82306f2) (w 0xecc5cd82d1027e 0x2c7471b408b946e 0x140a08bc6410d22 0x101c30c82cb0286)))) (q (q (q (w 0x1ae408b83b71c6e 0x45e04586410dd6 0x25f2101c8f709b9 0x80c42b88af15c2) (w 0xedc12d882514f6 0x140c2bf868f0286 0x186433881a30596 0xa7420386b9163a)) (q (w 0x22c32085ef0d6e 0xc1c08b88270a6e 0x3fc413408b92ce 0x15e4392853302a6) (w 0x1304643809d1262 0x123c375869f0d72 0x2e6c10389b70cd6 0x22432089670116))) (q (q (w 0x208c1bc82d7097e 0x20ac637882c8113 0x29ec389408b9036 0x206c415882502fe) (w 0x14dc34786b9053a 0x1adc1bc85ef05ae 0x1bac32c808a813b 0x1adc0448cb5013a)) (q (w 0xde416b88230bde 0x185c20388268113 0x190434181c912ce 0x22e538808b013b) (w 0xf3c56c81af03c5 0xabc22a829101aa 0x20b40bf87ed1b92 0x215440d882b1032))))) (q (q (q (q (w 0x1b5c411809d0116 0x29c411883470612 0x22e35b82d70112 0x6ec5698d6b0bf1) (w 0xb7432a8377074e 0x29c419b82770116 0x371a044c8230112 0x1dcc1b2408b8a96)) (q (w 0x45e2d58c4e813b 0x7ba0a1c48d1b41 0x9120a9c21d0446 0x5fc53e87a70192) (w 0x80e16f88208393 0x156a10ec31f0ef9 0x24441f42238b3e 0x14dc4a74245907a))) (q (q (w 0xb7e318827793fe 0x5542e3854f1329 0xcde18d87ec860f 0x368422184ad1331) (w 0x18fc358861306cb 0x280c40c4377945a 0x15bc0428148874f 0x2a40b484491a4e)) (q (w 0x207436483a6810b 0x15bc4b2846e8293 0x1124014802f0972 0x1e3c05480851042) (w 0xddc34088250292 0x1b2436b80090d66 0xd92004c6b5103a 0xccc30c40298286)))) (q (q (q (w 0x3a44128827098a 0x18fc35980090596 0x308c40c400981fe 0x5fc1938b26805f) (w 0x350c004881e810b 0x14401440098a2e 0x24680800e8053 0x1de2028c0f50592)) (q (w 0x28b401486190396 0x2440f80510d5e 0x26414863f0d62 0xddc3388c251061) (w 0x184441986af14a6 0x20c2004c8290012 0x18c410186af066e 0x20ac40e8825078a))) (q (q (w 0x1ad4359881b0d62 0x1e92014c00905c2 0x29741578a7b11a6 0xa44728823097a) (w 0x5fc35788310636 0x206c41588250406 0x207435986b10d86 0x2417088290d6a)) (q (w 0xa619c813c8013 0x9da004c009103d 0x32dc41340518636 0x183c33886111066) (w 0x18fc35788310012 0x351c4a488208287 0x2441285471066 0x1acc40f86b5103a)))))) (q (q (q (q (q (w 0x1abc41881430c22 0x50e71b88308013 0x5264ef83eb09dd 0x72e340840d0c2d) (w 0x8a2099c5770265 0xc6c4a042038a1a 0xb262c089e68453 0xcce224891b112d)) (q (w 0x21c09e81410275 0x191c396413b8ae6 0x3b41f984f48283 0x185c5958436866f) (w 0x312c4104365886a 0x504625883286ef 0x6c38b41418012 0xaa448c857501da))) (q (q (w 0x25cc1618d11054e 0xe4401540ed851e 0x2441386111066 0xe461d486af1062) (w 0xeea1d3ca7b089d 0x20ac1d381750686 0x20a435a82890d62 0xb9c35783a90056)) (q (w 0xb9e1c888270c8e 0x240212bc6c904ad 0x95e18d82570bb6 0x18d43f887c9184d) (w 0x47c41986c904ae 0x17d4361882100aa 0x2435a881d03a6 0xb9c41383a9098a)))) (q (q (q (w 0xea426881431052 0x95e01e8d9c80ab 0xd743c2897f0556 0x5044104343851e) (w 0x38dc418882705ce 0x15602a83a909a2 0x18520a0c9710891 0x20c4364898d08b6)) (q (w 0x207414786470d5e 0xb9e28b80090d6a 0xa3c1608257057d 0x1b0c47a8a2c84af) (w 0x2ad21c8c2e703a6 0x5540b58811093e 0xeec1848c8a874f 0x1ac441583c5074e))) (q (q (w 0xe4428788230512 0x1abc10188311052 0x23d402a83a91042 0x1560e986c305ce) (w 0x35643408cd10f49 0x9540548a6906fa 0x21431f881902ea 0x2415a86c311ea)) (q (w 0x176402a86d70726 0x2164148063145a 0x29ec0ba86c517dd 0x206c35a881d1322) (w 0x1b0c04288e500aa 0x350c1d484831052 0x2a60548448810b 0x214410831b00c5))))) (q (q (q (q (w 0x294440842039062 0x2df212ac4950986 0x5a412a85cf0afe 0x1b9429b85551032) (w 0x1b0c4728631078a 0xba212ac6c91052 0x2415a86c70d6a 0x95428b42e78c7e)) (q (w 0x206c004820305ce 0x1acc412882100aa 0x1ac44158831010a 0xb045e582c4810b) (w 0x21635780848407 0x387212ac6891851 0x14b417f42e78636 0xdf623f8d9712b2))) (q (q (w 0x23b21c8c3251be5 0x20ca1d3c6310a8e 0x5fc1d343bb8e5a 0x1ac441586af1062) (w 0x15435a881d1036 0xe9e04286b3104a 0xaa1f5c17f11d9 0xb9a1d3c821074e)) (q (w 0xd741dd43f386ba 0x18fc1d380850012 0xeee4b58be2810b 0x206a21bcbab174d) (w 0x21435a881d05ce 0x260048055074e 0x350a02ac30d0e89 0x13c1b240098012)))) (q (q (q (w 0xc8441f4085808a 0x11fc47442e790f6 0x21e4048887a86cb 0x113e1df8c84874f) (w 0x101619284050dc5 0x37d44a281270551 0x302a22dc321051e 0x24d412582010cde)) (q (w 0x92e25e8bad1332 0x13f2235c9491061 0xd5c5b2446f81ee 0x130e13c8020891f) (w 0x207219fc33f1039 0xe4c47a42e585ca 0x196c3e244ef8d86 0x34464f87111a9a))) (q (q (w 0x1ba435186cb0196 0xc9c64e86e51282 0x11cc4fd4517851e 0x11ce19385170dca) (w 0x381c37085e31629 0x115c1614527898a 0x277400e85270d4a 0x1c49386fd0492)) (q (w 0x2e6c55942498a8e 0x149e2d985e488af 0x315a265c4cb184d 0x19a40a0452d8c82) (w 0xee445e83b48283 0x14ce2f384e0876b 0x156e23b85890b7d 0x15de058802100ed)))))))) (q (q (q (q (q (q (q (w 0x11444fa8b451339 0x16242c186c90a8e 0x125c2db8a0e8af3 0x173e360881c8b57) (w 0x1c022edc4b9125d 0x2dea2f2c68718a2 0xc6c4f445ef8b62 0x111c2d38bdc8bf3)) (q (w 0x22cc5ab82a88c1f 0x18461cf83a5046a 0x1012309c53b0b85 0x39401446318d56) (w 0x232430189548053 0x82c51c40e59946 0xc5c6f783a517c6 0xd261a4881c8c6b))) (q (q (w 0x20720cdc19b1039 0x22ec40e418f831e 0xb6e16d881c8c7f 0x2072159c2b31039) (w 0x37440e40e181c2 0xb8e171881c81bb 0x20720cac1951039 0x65c40e42d985b2)) (q (w 0x6760ce881c832f 0xbb2177c29d05dd 0xa7417442ed853a 0xbae14e82ea85d3) (w 0x2072158c2b11039 0xce440e434b8696 0x8e011881c8673 0x2072102c29d0409)))) (q (q (q (w 0x31f440e4647951e 0x1a266e9881c8cdf 0x2072348cdf71039 0xa7453d46b58e4e) (w 0x16462c8881c8d7f 0x2072360cbcf1039 0x343440e46c598f6 0x1b8e6ae881c8dab)) (q (w 0x892062c29d0189 0xcc40e4225853a 0xa7614e88d28067 0x2072391ccbd1039) (w 0xa440e42f985f2 0xf344998cf08053 0x1bd41b288be8e4b 0x5bc37143658d92))) (q (q (w 0x1c9e3e384568dc7 0x1cb606b87db055d 0x145a3bcc179055d 0x11cc2df45178a9e) (w 0x11ce2a785170b0a 0x145e19c8a130d89 0x1c5a10ec30f0439 0x5ca3d3cd511762)) (q (w 0x380a0b9c5970ac2 0x56c3e08c691996 0x1f6e07188d88f93 0x1122073c59f01cd) (w 0x35bc520813f0a6a 0x142c2cf8c2101ce 0x4fe4a2883081cf 0x39c2ae85670965))))) (q (q (q (q (w 0x198c181844881cf 0x962858805004a 0xd4c45f85431b35 0x155c4a24303928a) (w 0xc0e19083030967 0x13d646b885f09e9 0x1d2400781530045 0x1b5407a80fb04da)) (q (w 0x8e0e182d90d82 0xd4a0a9c50b14c1 0x169c37f4535990a 0x78c1078dc28aaf) (w 0x207a2aec179064a 0x2a54128427584ea 0x17b44824251937e 0x159e35584c90586))) (q (q (w 0x3b72271c4e3108d 0x2cc4476466382f2 0x11544274749878a 0xcba3f1c4dd09c2) (w 0xd741cf878505ea 0x1fa622c865e85eb 0x1fc618d86e517c6 0xed61da8ac31461)) (q (w 0x2404402c48f15bd 0x322a40ec0d704ae 0x151c2fc831b0fba 0x8f412089728fbb) (w 0x20f635b88a08483 0xb1401f829701e1 0x6b43148ae5128e 0xd743bb8d970e82)))) (q (q (q (w 0x37c40bf87e8908f 0x20c23f4c1fb1bae 0x6742f948558d72 0x1cbc224419d8cce) (w 0x21e0438d668e5f 0x1c6a052c5870149 0x1ec59e48578076 0x160c309485f8cde)) (q (w 0x2e243a5828090f3 0x1fcc3fb8b430e2a 0x1d2e36f865f1c5a 0x2e0243dc2410de9) (w 0x1b2c2e38ae908ea 0x6d244bc54f0dca 0x8643a540418082 0x151c4ce8af505e6))) (q (q (w 0x6d636488bf13ea 0x1d2e3a288dd1699 0x22ee03d80e10279 0x255a45ec20b1201) (w 0x378c20848d388ea 0xe7a208c50d142a 0xfd46fc48d79c62 0x2d0422884c90852)) (q (w 0xa7c32f84e109b6 0x37a232fc627133a 0x23665a1857d08fe 0x23de56382331c21) (w 0x104600484470821 0x140a223c67506a5 0xf446d48f981f2 0x327440e48fb92e6)))))) (q (q (q (q (q (w 0x207618d85f9051e 0x24b40c587650c79 0x27d4351848113a6 0x17e406b831b0bb2) (w 0x18f63528c9c8bf3 0x17e618d89f50bf2 0x111401684630265 0x11166d387ae8267)) (q (w 0x201e1d18987100d 0x322a3c0c9870f01 0x151c18d892d0a56 0x24842f2833a8a57) (w 0x2f122f2c4b50cd2 0x13b437549038cfa 0x13b62b88d931432 0x2a32392c0d70e49))) (q (q (w 0x16ac71549098432 0x248c2f487b70d42 0x16ae2a28acb0f1a 0xfbc3308da70fe9) (w 0x125c35084210bd2 0x16ae2a285ab1c4e 0x137c18d84c71595 0x271c565492f950a)) (q (w 0x2b2a498c4c709aa 0x136c57b86ad0a4a 0x24bc15282a31262 0xffc4d642a3842a) (w 0x1edc6ea8001002a 0x131c220878d0eca 0x9221ffc6a7180e 0x1bf469188c10b0a)))) (q (q (q (w 0x18cc5d84249920e 0x23062b6891e8a4b 0x142c17d86dd11cd 0x1b762da8b0d0f22) (w 0x69e0b78569034d 0x206435f89290fb1 0x5d44884569878a 0x208c77385690ae2)) (q (w 0x38dc2cd88250dba 0xebc41648e7834e 0x239c31686271056 0x69c36e88231c6e) (w 0x239e315882a834f 0x208a0d3c1a7152d 0x244654b8aeb0dba 0x250448fc6bf1049))) (q (q (w 0x19a466a86eb0612 0x42441649298ada 0x1a4c1038923134a 0xd1c62081130cb2) (w 0x20ac2b481751c16 0x165462a83450d6e 0x1b7441184490abe 0x24dc5f88911034e)) (q (w 0x121a089c6b91252 0x44c76341a78912 0x122651a8448890f 0x20ba2b4c3c51055) (w 0x464698469380c6 0x2c42bb800b008a 0x4664b6882a808b 0x33ba2bbc56909c1))))) (q (q (q (q (w 0x186c46d876906b6 0x1b761478005016e 0x17ec15e84cd1491 0x1e0c0ab826a857b) (w 0x1e0e1b1887a8bf7 0x1c43dc5cf1049 0x187c0118c809223 0x2cba011c7891222)) (q (w 0x1eb4676492391b2 0x12123d6c7c50f9a 0x121623b86730b1a 0x1c3e6c7890245) (w 0x8c494c5cf104a 0x24be35e81228047 0x71e08081c70711 0x208a1c4c7490fd9))) (q (q (w 0x196c58f88e91bba 0xd4c4ce867108fe 0x24c64148079104e 0x20440bb8279139d) (w 0x2b1c11e8c3f03c6 0x1b046cb881b1902 0xc6c18780ff0cb2 0x26741a988190612)) (q (w 0x2e1c4fa8589104e 0x176436489310b0e 0xe0c45f82090bea 0xde4410835504da) (w 0x1dd405c84dc9263 0x1ddc51285290d5a 0x196c32e831b061e 0xd4c4ce89450cea)))) (q (q (q (w 0x24c441685d5117e 0xde441082b506aa 0x1e41b240b98d92 0x151c2a8853f1052) (w 0xb1a05cc3550172 0x3fc01242c78bea 0x129c6b18409001e 0x1722012c64b0a16)) (q (w 0x1fe432f440990c2 0xc3c36f821d0eee 0x86c2a88b428a53 0x208c2048529128a) (w 0x15fc3398675004a 0x209c1e186f70dea 0xb1c41686c900f2 0xc6c3c440259056))) (q (q (w 0x20ac012882913ea 0xde441083550172 0xc6c2e740258d92 0xde441086e50173) (w 0xb1e01288250d92 0x2082204c5f5125d 0x3a8401140b98172 0x55c096830304d6)) (q (w 0x2d0c2dc87870ab2 0x370c1ce84591906 0xb1c29180b9073e 0xd4c33a83c30ce6) (w 0xde44108355117e 0x2e601288250d92 0x9ae4108e3b0b9d 0xb1e415862d1045))))))) (q (q (q (q (q (q (w 0x9441280b904d5 0x2172012c37906aa 0x2e61878af309b2 0x96012838d1065) (w 0x9ae32084c11a91 0x10a4210801310ad 0x4c01d8d148607 0x206201dc4290842)) (q (w 0x151c4df43c38a92 0x14a607a82d48a47 0x32922acc35d1c75 0x21a22e4c36302c2) (w 0x226c424465f973a 0x4cc09e477586e2 0x16562ca8a628267 0x177c6ab898f0f85))) (q (q (w 0x2f8c4a28e5d0f8a 0x1b247038c271202 0x33c06b84c50636 0x1e1e18d89410faa) (w 0x206a0fbc1f71035 0x65c40d42898512 0x156e2ad884e832f 0x241a3eac01b03c1)) (q (w 0x2fec3624857924e 0x206a430ca0d0cde 0x2ccc45246538ca6 0x153c374489b90da) (w 0x7cc40d454f864e 0x249e49d881a83e7 0xcc6380833108c1 0x14b21ddc17f0775)))) (q (q (q (w 0x38843f649318d06 0x2a9c1e2899109aa 0xd64131877c89ab 0x17046d5839f074a) (w 0x24d623f8d969267 0x24e635289d11d2a 0x23ec49dc01b1a1d 0x209a46dc8db1293)) (q (w 0x18c4178b951252 0x80404981ce9253 0xe342d88dc502a2 0x25412380ae8127) (w 0x1c41285730052 0x11240408093104e 0xe3416a81170a4e 0x1f9a014c82f18f2))) (q (q (w 0x4f41ef80710562 0xccc48d84490a3a 0x2094428885f00f6 0x209c2c8800f000e) (w 0xa407f80fb01ea 0x20bc49482d918f2 0x5744088c5900c6 0xa60aa85b502b6)) (q (w 0x18c417807910f5 0x1c82038c0ff104e 0x1c4414407b8a22 0x390416a40718052) (w 0x16941c680710d22 0xa6014882902aa 0x320448840719cae 0xe3436a882f104e))))) (q (q (q (q (w 0x3fc01487890012 0x25662c88288127 0x209a057c0291cae 0x15cc41280071c32) (w 0x204429385170892 0x20a42c88c8102ba 0x45c08d8009105e 0xe346808b7f02aa)) (q (w 0x1b043c480af00e2 0x209a014c0290126 0x57441440238046 0xb440128eb880e3) (w 0x24e349802301fe 0x2b2057c59f0261 0x52c10f8c8d0016 0x167c04b88df008a))) (q (q (w 0x340c057400b895e 0x20bc01180ff02da 0x204404a809305b6 0x1122022c81902ae) (w 0x4c42b6855f0016 0x554022826d0706 0x20442cf80ff05b2 0x254011881902ae)) (q (w 0x2e04982db105e 0x20940058c191061 0x20cc011881913c6 0xb6c0148095105e) (w 0x276c6b2400b8126 0x281c041813d0ade 0x93c2c8800f0672 0x46c2cf81510096)))) (q (q (q (w 0x11607f82d50c8e 0x118c11780ab0065 0x112409e819b08d2 0xd2403f8591001e) (w 0x37140258097021e 0x191c08d8151029a 0x22fa019c0ff05aa 0x1b2441289f5072e)) (q (w 0x2044019857f0b9e 0x9402280711052 0x20bc011883302aa 0x2c014809305b6) (w 0x1fc035400b9d72 0x140c165861c8047 0xa62cd8681081a 0x1eba019c6b91abd))) (q (q (w 0x184a022c25711f6 0x21e45b1407f8436 0x1f3c31140939652 0x2b632a881a8157) (w 0x34841cf82a509bd 0x2b2c3fb85750be2 0x2a745ac8bb70f82 0x2be1478919078a)) (q (w 0x296a038c0711021 0xdfc60440f582d6 0x4c65c9890681f7 0x36e20b6ce07120d) (w 0xd345a4419b81ce 0x8be073884c843f 0x241a123c67514bd 0x8dc47b40c7818e)))))) (q (q (q (q (q (w 0xb2e2a387d68563 0x1212097c6c9025d 0x189c17b42db87ee 0xcce316886285ef) (w 0x9da1bfc43f1361 0x9ec40d41c98392 0x9f613e881a84f7 0x206a13fc27f1035)) (q (w 0x63c40d41918322 0x9be137881a831f 0x206a143c2871035 0x190c40d43838c9a) (w 0xb86170881a87bf 0x206a16ec2dd1035 0xa2c40d42e385c6 0x9ce139881a8517))) (q (q (w 0x206a03ac0751035 0x1a440d406f80de 0x1b6036881a80d3 0x206a0cac1951035) (w 0x6ec40d42d985b2 0x6fe0df881a8377 0x206a0e2c1c51035 0x64c40d41c38386)) (q (w 0x6660cc881a8327 0x206a039c0731035 0x70440d41ed83da 0x7be0f7881a8383) (w 0x206a0fac1f51035 0x74c0e641f183e2 0x73e0e981ce839b 0xbba03bc1d300ed)))) (q (q (q (w 0x74c17642ef83a6 0x74e0e982e885db 0x1be435089d308b9 0xf1447f88c9162e) (w 0x198c6e142e986ba 0xdcc34743f7864a 0x10fe0e18618881b 0x117605680751649)) (q (w 0x3ba231c6751c5d 0x9340e644699712 0x3645ff803a849b 0x322c0c080bb0642) (w 0x23b46ee89a112da 0x6065e68547078a 0x26821c4c3c50711 0x151c4768c8b054a))) (q (q (w 0xf5c2f94485878a 0x70c16e82cc87af 0x6ec50e44af86f2 0x3fc1bc82cd0762) (w 0xb741dc451785ba 0x1aac2b245278512 0x2b3a1e7c2a7079e 0x8f449c455f958e)) (q (w 0x159616082c5052a 0x171c23a821b157d 0x2e844ce89f88437 0x3a5473285648adb) (w 0x2ca2b2c6c906ba 0x1f603e827d00de 0x20b213ec2e30765 0x135c38945758012))))) (q (q (q (q (w 0x16460bf8ce309a6 0x81a2cdc27f03ed 0x62a2f8c27f04e6 0x1c54078875d0006) (w 0x1f7c18583170e32 0xb040d982a90556 0x184e14782bf04ae 0x18da30cc5471259)) (q (w 0xe0c34f461d8a1a 0x24dc41846438512 0xaa400d818a8c9b 0x1dcc18982911bae) (w 0x40416646558ebe 0x246c07142cd8382 0x146317805081c7 0x185a331c3191b01))) (q (q (w 0x742205c40b038a 0x23540f941d189fe 0x1e1c48344ff83ee 0x5e41318a3e8c2f) (w 0x10b406d46818412 0x1a46317897c8d1f 0x1a4e00f801d1215 0x13c2360c31310b9)) (q (w 0xaf223cc4f308f2 0xd7c22342b7856e 0x2ebc70b8da2857b 0x175451286f511c6) (w 0x6142f544478d92 0x16456844f18cba 0x35444be81e50bd7 0xc8c18887430196)))) (q (q (q (w 0x2ccc0bf8d690942 0x9f236ac28f16a6 0x1bd6144827d8702 0xf6c744804f039d) (w 0xecc07d82890506 0x3b1c454404f86f6 0x335c5ea8ea081f7 0x229c45281bd1b92)) (q (w 0xe2c10486b70632 0x229c6c8886d16c2 0x1c0c526867106aa 0x6f632b85a70aae) (w 0x35474f817f05f9 0x226a141c6b9112a 0x24844c286b70612 0x6f422482831082))) (q (q (w 0x195c2d6887d01f6 0x152438940fb9152 0x13a0dec17f01aa 0x6440f8404f85ba) (w 0x2dac5e18c048507 0x254217ec5d50c46 0x6ec167438b8a92 0x195e31786d487b7)) (q (w 0xc241a387d91095 0x6f435b88ae8dab 0xf7c0df81088e07 0x1c860d689bc8213) (w 0xe0c333827f0d3d 0xe0c0cb85f28e87 0x16746218c6a832f 0x15845cf8d1a8ebf))))))))) (q (q (q (q (q (q (q (q (w 0x15be2ce8c1f0ade 0x34cc382848d0ebd 0x349a246c59d0a0a 0x3a4692475f82ea) (w 0x6b42bd82c507d2 0x5d470247878b3a 0x2c2c23082428f9f 0x19fc64883df0512)) (q (w 0x1f9e2ce8a4c8faf 0x206e418802f1049 0x12262d085cd0911 0x12220b7c50502de) (w 0x173473544898a0a 0xa2408487ce8b43 0x31242d085d08b9b 0x21062d884fc8b43))) (q (q (w 0xb640e0810105a5 0x222c2fc88a08203 0x70600385470a56 0xb4e434800710d5) (w 0x2aa0e0c1c11125 0x17541e287251786 0x95c1478bd10c26 0x33c26c83028157)) (q (w 0x21761aa8256909b 0x207629585471039 0x21bc4d98a9d05f9 0x217e36b88710d6e) (w 0x21cc2fc852b10dd 0x1fd22fcc8670cbe 0x112232fc18b0ec2 0x32b430947f598c2)))) (q (q (q (w 0x184e14788ab17a2 0x1fd2431ccad04ad 0x205c02b89710516 0x16f417e8429108a) (w 0x16b436b81550a8a 0x218c4d047f5878a 0x184c1e28a9d0fea 0x1c35b815b02ba)) (q (w 0x124408b844882bb 0x19641de8196822f 0x112c582885e832f 0x219c4c2883a8923) (w 0x183c22484910c27 0x261420b44918b5a 0xce2488033048a 0x1b5c35b80af1055))) (q (q (w 0xcc413882302ba 0x1c361851f1c3e 0x3fc42040339d8e 0x1c40e8830815f) (w 0x2bc0e0883082bb 0x1b0c28f815d0bf2 0x2e52057c033000e 0x2c40f415d85b2)) (q (w 0x36f40cb882a8383 0x1c4fc8ddd1bb6 0x171c2e184751bfa 0x17ba0cbc8230a8e) (w 0x4ca20bc383033a 0x322c27083090192 0x4ce2a383bd005a 0x2f0c0c4c01b0311))))) (q (q (q (q (w 0x175460389a10cba 0xf145e68ddd1bd6 0x20b409984171056 0x65c0aa80951046) (w 0x209c37688310a8e 0x33e40038033015e 0xf645e087448067 0x37b403f8357100a)) (q (w 0x2f4418d8c770c6a 0x8a46c1801b051e 0xcc41240af8c4e 0xef420b40339042) (w 0xce0198828832f 0x13b21b3cab906cd 0x20c440c8b3b0282 0xcc50f881f185e))) (q (q (w 0x340c37541418286 0x31520a1c5ad0cd6 0x1a1c2248207060a 0x364c2d688c10286) (w 0x9450c41439432 0x124632f87f087b3 0x13b601983d90281 0x207c4a0885d1431)) (q (w 0xcc18d807909da 0xcc03c88270282 0x1122276ceb90283 0x289c20b45f9812e) (w 0x105e0c7827f0cce 0x5040aec15d103d 0xb0405e8d2c8c1f 0x1d2c3a0829505fe)))) (q (q (q (w 0x27245e186d91dc2 0x2f342ea862317ea 0xd54415839d078a 0x1e41a48a19082e) (w 0xe0c0ce40bd8412 0x271c4e48119077a 0x17bc05e88190aaa 0x1b7c0c48576817b)) (q (w 0x175431187491786 0x20ac1e28bcd1bba 0x46420b85ee8233 0x20b405e8309063e) (w 0x13b430781410066 0x19c2f740bd9046 0x1e44138033017a 0xce41088250066))) (q (q (w 0x20c440f890f009d 0x13c1ed8a1c80cf 0x23c440f881906f6 0x2abc01940bd8726) (w 0x46613a88308067 0x19e0338c230179 0x1c1a05ec90f0285 0x33e400341418ce2)) (q (w 0xce4128033104e 0x16b44b885e50891 0xa3c64e82508313 0x169c3358b60833b) (w 0x16b44ba84490dd6 0x207c41889851632 0x14ac3ee882a84a3 0x387c40c80ad04a2)))))) (q (q (q (q (q (w 0x94601988291042 0x206440e81891061 0xcc4108c2f09ca 0x27f2128c2511052) (w 0x16b46814275897a 0x308c73b881885ff 0x2b440f8831094e 0xd262ce8c1f05fe)) (q (w 0x21221bdc29d0451 0xd24617837b0ade 0x12f460f85d105fe 0xcc128850b0b3a) (w 0x240a128c8251042 0x1c41342ff9002 0x4c42a3821a8693 0x11544b44131920e))) (q (q (w 0x31c42b86191172 0x20c210dc907098a 0xc6c483837b907a 0x105410d882687b7) (w 0x86e31083db0e5a 0x22c429587dd1155 0xd24414821b0bee 0x86e1288033015a)) (q (w 0x86c1edc079104d 0x86e412882104a2 0x1b041548cfd06dd 0x105e0c7859a84a3) (w 0x11d44fc81971bb5 0x1bb46fe85c30b8e 0x21820cbc547000e 0x13b603884c100ea)))) (q (q (q (w 0x20ac0cb8155012a 0x1df43dc82fe832f 0x20b42ea8bbd17d2 0x170c2e38c0d08ea) (w 0x151c5798007082a 0x13b440c42ff8dda 0x65c17f815502b6 0x86c01988291d72)) (q (w 0x65e00388271042 0x17ba17fc21b1d8d 0x29dc5c244ed8e86 0x54c73b80e91032) (w 0x2b441884ed1766 0x167460f8537097a 0xcc10d82ff02ba 0x1b9a0a9c1971042))) (q (q (w 0x57636184e305ce 0x1f340038153104d 0x271c66341538436 0x7412441978a8e) (w 0x86e06388570dfa 0x20c20a9c1531049 0x7da173c8191846 0x254a17fc28700ea)) (q (w 0x250448586c1064a 0x13b6557815289c7 0x20a440c8cc50475 0x209c483881f1846) (w 0xa24019841509da 0xad403344ed82a6 0x105425f815309da 0x19e41281530066))))) (q (q (q (q (w 0x1a1c60e8461042d 0xd0463189c506a2 0x2b414486f5067e 0xce019815300ce) (w 0x70c30a40679256 0x4460e1811082a7 0xa2c34e84b11a15 0x1bfc2bf895d1026)) (q (w 0x19fc483889f1116 0x1f721a0c03307be 0x7ac411435187be 0xd040198351104e) (w 0x2d3a0f5c0671052 0x100c10b43418386 0x35541a0886b04e2 0x19fc48388310dfe))) (q (q (w 0x20aa10bc03307be 0x85c41483510a56 0x2084033803303d6 0x7ae3f383da80cf) (w 0x1122033c03300ce 0x85e33f85571396 0x20c42a389930b7d 0x20a45858a45092a)) (q (w 0x19c019828907be 0x19e01980670fae 0x9c60368073001d 0xffc19084970075) (w 0x25b44d08c8b0992 0x20ac31683c5101e 0x13942fa85471046 0x208475c8b210f12)))) (q (q (q (w 0xee414803300ce 0xa6616c81c30531 0x92669182c90491 0x86c0ad83210261) (w 0x86e0338eb88263 0x19c0198299103d 0x106458485c68533 0x58a164c007083a)) (q (w 0xb2444682490bc6 0x1c42b86fd1372 0x58e3c488270a8e 0x58c20a8131104d) (w 0x86c01d80670532 0x85a01dc8291042 0xa2433f83df08c2 0x1ba4184827c8263))) (q (q (w 0x1a5c41886590a8e 0x19fc1ef88291d8e 0x19c019803b0512 0x55409c815c8077) (w 0x1e4361800d0662 0xc0425c86950cb2 0x10cc657822d060a 0x11844cb86950be2)) (q (w 0x1e245d984490972 0x32443f38ec71062 0x19c019867f07be 0xcc01d87d70076) (w 0x236c2478734801b 0xce36e801b01b6 0xee3b586490e21 0x3642006c00d1049))))))) (q (q (q (q (q (q (w 0x369c401406794ea 0xa9c26c8e448273 0x58e36689f482bb 0x6c43bb421b8626) (w 0x207a116cdb50e22 0xd540a0424981fe 0x16740d682c51982 0x142c2ce84fd01d2)) (q (w 0x132435641418c52 0x353c0f3427d852e 0x35a42a283d08533 0x13246da829309be) (w 0x2732164c003019e 0xc060be80d71c6a 0xd54182caa5104d 0x2c1c4134331920e))) (q (q (w 0x14943844351920e 0x89c1b787f30472 0x2e430c8179053e 0x271c26d84810a56) (w 0x151c4f480d7019e 0xcc400686ed0636 0x18bc3e940b99052 0x8aa1ffc00d053f)) (q (w 0x2a746de8015083e 0x8e44fc81e303ce 0x37f42e1836f08ea 0x207c00585c7181a) (w 0x151c00686ed15e6 0xffc19880b909ca 0x1e24437422b8172 0x8e600682d30c5e)))) (q (q (q (w 0x34115829f0691 0xd9a05cc8290172 0x120435081791c2e 0xa94663422b8dca) (w 0x2a1c70b81e30d4e 0x86c115832506ce 0x8ae2a38db50602 0xa7e68f8b2110ed)) (q (w 0xc0657189d90a61 0x1bb443288751559 0x8ac70c882c86cf 0x3437680b906aa) (w 0x2abc440422b8662 0x18a4319829f0807 0x2e400683670456 0x207c18088208457))) (q (q (w 0x151c05c822b053f 0xb5c5e4422b8662 0xa9447081e085af 0x57c3748ba500b2) (w 0x5b46fe84550d4a 0x215c06b8da707a2 0x18cc2a38c230dfa 0x8e2180c0070c5e)) (q (w 0x1eac3ac830105ae 0xda43ce87a30f3e 0x8ac41380070c5e 0x2e4198800d0dda) (w 0x11fc0ec40b99052 0x338420f841b0b8a 0x36d41cb82c909be 0x241409c87a90992))))) (q (q (q (q (w 0x123c3bb877d18fe 0x6b401b81e302f2 0xd6c1ab8bd9182e 0x15f209cc28f1e32) (w 0x322c5d281d988aa 0xc6c147852b0c32 0x8e62478d1c8457 0xb262a3847d1915)) (q (w 0x37f42e188d30b8d 0x1df43f982c9072e 0x151c1ad8357091e 0x29646f286fa85af) (w 0x2a2c5b885d514ca 0x140324301835a 0x56c2f380d903d2 0xe9464586e91d8a))) (q (q (w 0x1cd438f85471b76 0x38d413e80d8800b 0x2a743658c130bba 0x171c23a87450ada) (w 0x1419083970b86 0xd6c1ab848f0e6a 0x1657885470302 0x8e2032c6290271)) (q (w 0xd6c1ab87731956 0x4e452c883c8273 0x6b40f1801500ca 0x28bc418862917b2) (w 0x341aa86ed120e 0xb5a032ccad0172 0xd5c1ad822b000a 0x68c12c4005800e)))) (q (q (q (w 0x20fc33781e30d8a 0x1ba40ad8813042a 0x82418f8c0d13ee 0x32b41aa8007000a) (w 0xd6c032822b0a8e 0x1600680b906ae 0x68c45185d71141 0x36405b82c308f2)) (q (w 0x25a41e887b30e7a 0x1a94351801d08aa 0x322c72e86e902b6 0xc7c6068d2b032e) (w 0x18a4319862f05ae 0x1942a3822b000a 0x341ab835b195a 0xdc48240058172))) (q (q (w 0x4e66da8f1900cb 0x18cc11d82a50339 0x278409c81e703c2 0x86c6da8ba51aa2) (w 0x4e62a38f19051e 0x1c543b28e250941 0x1b343f987f9044e 0x1ba44e38ec50d4a)) (q (w 0x36ec3728c8b0592 0x25e429142398a8e 0x16425142598a8e 0x49438487a71bfa) (w 0x1e4c1958259019a 0x1d943b087d10ff2 0x79c0c6875d0ec6 0xbcc2a388e103c6)))))) (q (q (q (q (q (w 0x3b1427042398472 0x128455d42d79c6a 0x1ba435286cd0bce 0xd6e2a386e51916) (w 0xda62a385330a45 0x106614b80b70585 0x106e1958c6501b1 0x15b44fc85e71539)) (q (w 0x49438585c708ea 0x78c1b484190836 0x2bc41ad82f311c2 0x151c16b81390472) (w 0x1840af85c68473 0xf44066835b883e 0x1e8c3d5870d0eb2 0x7a40d5836b0f3a))) (q (q (w 0x1ba422a821503c6 0x151c16b8dbb1916 0x164a066c1f903f6 0x8561e8843b1682) (w 0x1eac3ac87e106b6 0x231c1b5879d0f46 0xca410c81e91b7a 0x151c16b80cd0422)) (q (w 0x29f2066c1f903f6 0x8e4066817b0cba 0x7411340cd8a8e 0x151c0cb8c8b0dd2) (w 0x494051837483d3 0x1e4c12c832b0256 0x1d943b087d10ff2 0x151c0ef818d0ec6)))) (q (q (q (w 0x1382051c62f0c66 0x4ae2a38523044e 0xb0c26d82271381 0x4ac20c80650856) (w 0x2aec11f80a303c2 0xbcc09c854711c2 0x334319862f03d2 0x1fcc069825880cb)) (q (w 0x782051c715156e 0x1f5200bc01f002e 0x69400b84e10026 0x7a417980650146) (w 0x18bc31981390a8e 0x1e6c1b54017819a 0x1ba422a83d10f52 0x18cc2a386ed1916))) (q (q (w 0x85200fc00d0c5e 0x1e743d187ab0fc2 0x8646de88c706d6 0x13942a386ed003e) (w 0x7ec006862f0c66 0x74645401f83f2 0x744634065832e 0x7c03282190a46)) (q (w 0x1bb427280cd002e 0x151c00280b9001a 0x1c9c422401f8662 0x16fc2bf8b1b1102) (w 0x37f45a08155024a 0x2a7c1618bf901d2 0x89c1848d111382 0xd5437681e911c2))))) (q (q (q (q (w 0x18bc31986290a8e 0x1bf442b801d000e 0x1a9454f40a3801a 0x11e4279816d07fa) (w 0x1eac3dd8ceb07a2 0xdac3ce87a10f3e 0x7405181fb03f2 0x215c31486330c5e)) (q (w 0x209c00384c50dfa 0x1bb40028331003e 0x1641480b9001a 0x221200fc3551431) (w 0x209a051c8731436 0x1400fc079003e 0x286465785a2800b 0x70205cc00d0c52))) (q (q (w 0x1c18240cd8636 0x86c6da8d5081a7 0x2a1a092c54712e6 0xaec4be882d0e4a) (w 0x293437585371b6a 0xc2c18486b70cd6 0x4ae002800d073a 0x3b1a0b6c38d10e5)) (q (w 0x16c4475816d0256 0xdb41a8412b954a 0x2a94095818d8dda 0xe8c066839c8257) (w 0x77e1c68864819b 0x77a0f0c05d12f5 0x4ac06686ed06da 0x20b2066caa5000a)))) (q (q (q (w 0x1bfc52686710e42 0x932095c5b1001a 0x4aa0efc5d700a6 0x100a066c0cd000a) (w 0x3ae4495800d1b22 0x1c06688268257 0x1c2f78826819b 0x2a92066c0cd0412)) (q (w 0x1c413818d831a 0x89e2a3829e842b 0x4ae003812b104d 0x1b8211cc28f1749) (w 0x20b210cc6e50432 0x2f4410423f8fce 0x1db441040a38146 0x31cc06640bd8b3a))) (q (q (w 0x1adc448424d801a 0x1ff216bcb210587 0x3431982d71642 0xbce639800c85af) (w 0x32bc1c681df10dd 0xc16179800d0c5e 0x344c2be432b819a 0x1a9435583319382)) (q (w 0x68c0e682bf0462 0xd4615a85d700a6 0xd421adcae70019 0x20c467d8547063e) (w 0xd6c2eb86b70346 0x18bc002839d05e6 0xcac00680cd1052 0x25cc0d1861486a3)))))))) (q (q (q (q (q (q (q (w 0xcac066861f000a 0x1cba002c24d0cfe 0x21fc5ba8381186a 0x93400287890ffa) (w 0x34066862f06a2 0x1f9c0ef88a0800b 0x2e419582b5049a 0x334317800500f2)) (q (w 0x7646454005801a 0x21cc18d821b0c32 0x2c142ec886d0d6e 0x34002825d04c6) (w 0x125c4ab40b99d72 0xe6c6fe85c70946 0x1df43e887f30592 0x151c579877b0e2a))) (q (q (w 0x9741318829019b 0x1400682690bb2 0x1640f240b98172 0xa946d3882d150e) (w 0x1fcc12c82c901ae 0x36d43bb871515a2 0x340d8800515de 0x384441641d98a8e)) (q (w 0x792126c5470dca 0x344c26d82a5181e 0x384430586a7198e 0x8cc2a38db50c0e) (w 0x5c44404259846e 0xc2412c8817108a 0x8cc11b825f049a 0x308c002825b03b2)))) (q (q (q (w 0xe341b34171801a 0x176414f817182e2 0x20a405c818d0a8e 0x18ac0c488668173) (w 0x21c44378873106e 0xa441e587328313 0x5fc6e487ed0d52 0x6241c680d283b3)) (q (w 0x3ec75c800d1c3e 0x2e61c980b9001a 0x2d443e881c10945 0x2bcc2958bcd0302) (w 0x9741348547019a 0x1364157418984c6 0x2e40c488288383 0x1ab205cc005001a))) (q (q (w 0xa8441685d50b22 0x29f424087130db6 0x151c006817102fe 0x2e40c68829044e) (w 0x5c670f8ec68173 0xbcc00380b9104d 0x6362d880668173 0x22ac552885d19bd)) (q (w 0x6360068007031a 0x2e41a487671d72 0x8d41158aba8467 0x2bbc78c821b024a) (w 0xc04416422b8a8e 0x9740668bcd0302 0x8ac2a38aef04d2 0x936376800d000a))))) (q (q (q (q (w 0x1a9435582950661 0x2aec55e816284b3 0x6b45fa8259057e 0x25b20b1c54715de) (w 0x17541808de50ace 0x6b45fa8163179a 0x1bb42a3824d105a 0x20a4003800d000a)) (q (w 0x33205cc0b90466 0x151c577826904ba 0x2e617980b8819b 0x2052069c16d01a5) (w 0x1a6c30984bb09aa 0x155c224866916e6 0x1412d800d0b5a 0x2e470f80d30cfe))) (q (q (w 0x1d9c006800504d2 0x9ac44540d39d72 0x5c412284d5043e 0x3ae440988a1070a) (w 0x34c1698a2f1062 0x96c00682690ece 0x2e433f85f5000a 0x8541c980fb000e)) (q (w 0xe6c65c40d3801a 0x15fc2248e1d0cd2 0x3b1c37f855706aa 0x19fc12d85ad195e) (w 0x337c1ca825681f7 0x3ec41841639666 0x3406980b9000a 0xf9c0b18ec681f7)))) (q (q (q (w 0x3ec517883103be 0x1c05c85f5000a 0x3ee00680d3056a 0x3ec0958355195d) (w 0x34e41480d30172 0x16fc22484950cc9 0xebc58d857f0b4e 0x2e433f85470c72)) (q (w 0x77a07dc00504b6 0x34c41380fb071a 0x3ee05c8007001a 0x208a095caaf10fd) (w 0x29f432c86970c82 0x96c095848502fe 0x209c2a380b90cfe 0x3400280d30312))) (q (q (w 0x62411380fb000e 0x4ae0698005001a 0x19406c80b70405 0xe640ad839b032e) (w 0x1cdc3e881810946 0x2bcc3bb877b179a 0x2bbc134825d019a 0x8d456840658a8e)) (q (w 0x7543558cfb057e 0x23b44b68c8b1356 0x85a0b1c547078a 0x20844118b750c82) (w 0x209c07d882b02c6 0x4ac1158aef00ca 0x1400686ed0a8e 0x34e06980070172)))))) (q (q (q (q (q (w 0x5fc4a781c10fd9 0x34c41440fb8636 0x18bc16b837a81a7 0x2e4483812b801a) (w 0xc1406940b981a6 0x25cc11a8abc82c7 0x2bbc06681e907fe 0x1bb405c854702c6)) (q (w 0x34c0ed862f0c66 0x2e6414800d000a 0x2e42ce87670575 0x33605c8079104e) (w 0x22c42b7862b1121 0xc2418c81431092 0x3475c825d03b2 0x1f9c05c80cd000a))) (q (q (w 0x287c16940cd8172 0x209a066c0b9019a 0x28e05c80790146 0x34e45886b71155) (w 0x334314862f0256 0x2e403c800d0146 0x1adc0c68ec68147 0x2e43f388310146)) (q (w 0x18bc3f380d28147 0x3405c80a30c52 0x28e05c8079104e 0x207a066c6670a25) (w 0x34e05c80a307b2 0xe541f688dd17c1 0x1e1c2bd835506ae 0x98c12e882d035a)))) (q (q (q (w 0x3406980a30b3a 0x208a051c0b9000a 0x34c051882d0282 0x2e43f3800d0172) (w 0x28c314823e8147 0x2e41ed800d0172 0x28c05e88268147 0x1e1a05ec0b900f2)) (q (w 0x3405e882d003e 0x7e05c8079104e 0x2d9a05ec1eb0171 0x336c5238881019a) (w 0x167405e801f0c52 0x2e403c80a3104e 0x2094006800504b6 0x360bf83ce800b))) (q (q (w 0x7e11488db1b05 0x3a051c7b119d9 0x1a403781350216 0xa2c63085730102) (w 0x3dc010800e8173 0x45c258809701fa 0xa2c1aa80b90892 0x254038801f10a2)) (q (w 0x2bc064815502b6 0x208c41688310452 0x1435c84d1103e 0x861908896803f) (w 0x20a4002801f0b9d 0x56c010401f9042 0x13fc0c885ee8043 0x3dc175891300e6))))) (q (q (q (q (w 0x141c56d8c4509f2 0x14361801f015a 0x2154002401f955a 0x840198228812b) (w 0x207c019c8211b06 0x4c42fa84d1012a 0x27bc1038209000a 0x20a400f81090cfe)) (q (w 0x2562e78004803f 0x24bc002401f803e 0x2e65718820815f 0x2f60fd8b431be1) (w 0x31d42ea86bd1159 0x35941f486b91162 0x20b2066c00501fe 0x6c24885df18ea))) (q (q (w 0x375c36086cd1be2 0xe7c11a863506de 0xad4376831b074a 0x5441f480b902aa) (w 0x3fc1c68d65009a 0x14519801f019a 0x2e600f8111003e 0x175c16340af815e)) (q (w 0x2e40578ad70386 0x142e78005003e 0x1f9c0a2848c803f 0x7c0738dbf0912) (w 0x19c369401f800a 0x2e52033c01f103e 0x1b0c00f806705de 0x206200fc06715c6)))) (q (q (q (w 0x252033c8210042 0x1af4415401f803e 0x7e2d8801e812b 0x117c1f187db0189) (w 0x10d4217808500e6 0xf54283840711e6 0x227470f884a810b 0x150444e40af910e)) (q (w 0xe8c1588daa8173 0x3164598e03073e 0x1122066c5ff04f9 0x7c41940d38a42) (w 0x23bc352855e81ef 0xf1c1e283a304c2 0x38ac701830b0fbe 0x213406288b30c22))) (q (q (w 0x171c5ac8aa10882 0x23ec06681b6818b 0x1b4467d8b391a5a 0x8441968c8503fa) (w 0x336147890b1282 0x3a07ec35d0089 0x207c6e28d6300fa 0x111407e8165006a)) (q (w 0x125424f85b71022 0x16242bf84e5018a 0x2e343dc87611712 0x151c066407d96b2) (w 0x2a8422085c7109a 0x3abc41840c596b2 0x16dc02283550b92 0x59c28b881f018a))))))) (q (q (q (w 0x1e5c03e88210512 0x2e345c487410ed6 0x139436185890a3e 0x3dc5ac811b0b6a) (w 0x1f045648b6280fb 0x3bc1fa88cc818b 0x82c15386a50d52 0x22cc1d28c8909b2)) (q (w 0x11042e180c5062e 0x171424b87c10ffe 0x2502062cb591542 0x270a066c90b12c2) (w 0x19644158355078a 0xd1c618890d17a6 0x31441088111062 0x127c24b85370596))) (q (q (w 0x3dc03e85c50b86 0x2c62fc80b080fb 0x2c203ec07d1049 0x208a058c16518c2) (w 0xf0c2e3407d80fa 0x1c4c35d89508217 0x440c80d51342 0x1d8c08585b7088a)) (w 0x16245ac87c1171a 0x42e03e80f70b06 0x1f4085870b1031 0x3ec823104a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,17114497145),(3,66527433515093),(4,2040039),(5,100609676443681),(6,2109620688964945342841769637093417),(11,1405117108797430770078267520400983932847620137),(12,1013427578131259513),(15,17114521721),(16,68725986828317),(17,62871558990289055327068295),(18,105015642398841),(20,8523409190181364244663),(21,16711688264),(22,116561655931021),(23,85770296270901),(24,14610393298168948572204),(25,3894532159742129513322549462007848),(28,47832446869511),(29,119989651124386389173518340),(32,21460573363691889757585447),(34,227806962269929498546589327413),(35,1035927981531652233),(36,8560262142083443753095),(38,126457260597391),(39,9408875411621656584232),(40,534854476883409767271974215721),(41,140203236565127),(42,222852783929048801468572074013),(49,2039860),(50,2535558721304217527002089377898537),(51,105563586273377),(52,79723788034088),(53,7674750846158937096327),(54,110510113611816),(55,79723788017704),(56,123154966519841),(57,110510113595432),(58,110510650499112),(59,900795251014271017),(60,123703179010133),(61,1013427027636887685),(62,4361243011812521703610203819540512),(63,563003285842657312),(66,4706091022239727612371184883507240),(67,67405731934249298007662740),(68,9372085506265330950216),(69,314474553005990655443782287404),(70,544755279439118145865691381904),(71,108312969576589),(72,16979255381),(73,21104030036372685446239567487525290016),(74,1744996),(76,628944875140655631399462101177),(77,38388006931717495716503634),(78,2361467000100808409132),(80,314474552304838721562902642716),(81,1002762867582195164123008409670),(82,38388006895679900590964765),(83,302088200883787143912926838834),(84,123708884222109),(85,141574580194053829378644208263694851047430),(86,15638011944),(87,76774611829793104262340661),(88,8043717261627418091656),(92,9371900838335818244189),(94,37782621617138756137476149),(98,2576123540511852999325199676907552),(99,544985588530061384),(102,307028474695958181911736844308),(105,13826097243),(110,86321663205428),(112,86321663090740),(113,7969952819826344042629),(114,38387195238944507204976679),(115,123709488275657),(118,30528586971505176942649382),(119,13503588686185123004494),(122,110513871790215),(123,14429438073),(125,37782769240634789267415081),(126,2576093826626032073339847703978037),(128,968374534258720808),(130,85770296336469),(132,15503581224),(137,1139534413735321653),(138,118210050556051),(140,123708011151414),(142,37782400260717318534078493),(143,17114652897),(145,126459139006569),(146,2535541386516041477569866304397316),(148,418865005472260125),(150,418870503634346005),(151,572025876515356719),(153,41875225651923098187364681901077700693),(156,2535600811265590213491575981735977),(157,64382863919840119001161876),(159,138546988679228),(163,314474552489441285133971152949),(164,95044101807840116536703393396551173586330705983815724),(167,8191340761509778399374),(169,1071984270166646824),(172,85771571437601),(174,141572918638764309229574046302289931853845),(176,572025875844210733),(183,123709488275649),(185,1148541614735728785),(199,95118829191208),(201,125905692565544),(202,90718635196456),(204,125905155432488),(205,8486515704233505497222),(206,37782326446712278703579156),(207,238715522013962260),(208,4685941425712012869679),(211,127558852681935),(216,68725651234869),(218,38388006909196199044751433),(220,30829600855720029130375172),(221,100617059360808),(222,3726679198785985650717),(223,127005338427432),(225,127005875298344),(226,127004801294376),(227,118209782341767),(228,534854476883351222128501760041),(229,1044962121573064870),(230,819750800901324841),(231,1035923583015108649),(232,8486475169635620995239),(233,864792845494951977),(238,314470320990746151607964385324),(239,9408879935012694573097),(240,222854899623056136559195734025),(246,101716034101288),(247,8560118009300832780328),(248,8560081975006121230376),(249,8560118003803140194344),(250,8560118009300832550952),(251,8560118009300698333224),(255,220455974060076),(258,1135011021691519029),(265,70126220757660545743331415),(268,68727664771117),(269,563003285439995957),(270,1842040971433844782),(272,1067459227310989472),(273,1139534415280136349),(274,5111711971772292256281481385705525),(276,562985691240636436),(277,311998672410829972944395313193),(278,309512818251381413798393987076),(279,76473118393303623680966832),(284,562980193548214313),(285,37782510914153016134656053),(288,61026586763311),(289,123709689569484),(291,4685941425715099918383),(292,14429642806),(293,42208100607864899061415723891162710217),(296,20937876492335541792812127441509515284),(297,68010157747887788702957702),(298,1148544913673674942),(299,3173222820734921252885),(306,1783457341564592145),(310,12819292332),(311,106114751782952),(312,110510717607976),(313,11879702568),(314,1013430876867469472),(315,534854476883333206077973372969),(316,12483698833),(317,106114751766568),(318,549493036313665555),(319,11879686184),(320,69825498669118),(321,70124191570776442023223336),(322,1013430876934693072),(323,106114751537192),(324,12953460776),(325,11879456808),(332,468400752277372933),(333,237713202851774116047855476780),(334,1013398432549085205),(337,18112780208601387838662921077018501157),(342,255033179546553311831286497284),(344,572014334193311791),(345,846777896022474804),(347,2089303612808252278287980057387012),(348,468425493705203782),(350,572025879065534511),(353,125907504169032),(355,125357748330601),(358,7932955736791659372584),(364,101717106917416),(365,572025879065714767),(366,106115288719400),(367,534854476883319679885928472617),(368,136901614297128),(369,106115287646248),(370,136902151184436),(371,138548934778933),(372,172884047539392097623053199402131842932791),(373,1116998273120780341),(374,1116994424627699753),(375,1116998273119723561),(378,2576173048440578835925082298351638),(379,2576175541247685173355517024067628),(380,455599717226260582550557196340),(381,1139534415481471191),(382,2515276313514544994416929563811908),(383,70125113998062017532010536),(385,123616502338691271628070930),(387,869283247157944400),(407,37478951172067865758367772),(409,4612231009512804917256),(410,106115221397649),(411,423386198628032519),(412,103915527053364),(413,139100905914525),(414,1013427027905683604),(415,106115556941876),(416,1148544912062865448),(417,38386567995586860485615652),(418,139102986444973),(421,139100905775156),(423,113260906021007),(425,69827377872958),(434,38388006891177951707627582),(439,4648863265240792809516),(440,954848891298914397),(441,12953575596),(443,7084121750183130882103),(446,20272978535754455203817894705942085676),(447,38388006918200099294650412),(449,15638241320),(451,30527775292244086690578438),(452,309516445619280198076710854692),(453,3579051189256885346324),(455,1004359347591594057),(456,309503447969474753250602401796),(464,31435871794158843229233184),(467,1139528367697559616),(468,2039892),(469,118211393142967),(470,123709488177345),(471,127008962699471),(474,139101174431904),(477,37782916828106973918961705),(481,85768417288277),(491,70126147029229946549542972),(494,1031444175731146949),(495,15638257704),(496,139103522553943),(501,31435797966661147733434409),(505,4686035980413466746921),(507,38388006927186405009727496),(508,8117504253867792375965),(514,563017027187785773),(516,117106109390951),(517,8781695141206379520040),(518,106115489955997),(519,9408879935014238273736),(520,1121520016971981000),(523,8560118007649551155240),(524,30239120072723),(534,549493036447866899),(536,1044962121103048879),(539,574469468155712448460435415174),(543,1044962120432017448),(544,224306412503116),(546,119989282180510362326441990),(547,2576175536109455283082613892792364),(551,2576088874563385199977861585756204),(552,4686036001855420047430),(553,314474552304933305401481699348),(555,1148524020469547165),(557,4686035980413466746909),(558,905332389907144744),(561,4686022491058282971183),(562,85770296074293),(563,468430991934496847),(564,1002842053219675251196144762956),(565,1134976931260276789),(566,4686036001857030864941),(567,122060287959187),(569,37782510923150869070675997),(571,69827377635407),(577,2039908),(579,139103321989175),(580,123709488275616),(585,127008023109777),(594,1013416031379914917),(595,8560302678328783478967),(599,1040437629076815912),(601,572025877320663069),(607,123708011126856),(609,7674683292164526555269),(613,4501446956782230888501),(618,626434233721823439259586437161),(625,309515234996215998633901981700),(631,136902151184424),(632,4612154448320548741165),(634,70126220505419381507285014),(640,123709488177287),(644,136903760986196),(651,64986884071754269598130216),(653,9408911461860494532791),(657,563009333559468052),(658,4464440855001540378631),(659,869299193969377320),(660,104465886920851),(661,4612140935321771057205),(662,1071983719337238694),(663,572025878663061551),(666,314474552969038610054706028588),(670,572010485097168925),(678,436891499951816733),(679,563009333559205917),(681,47832917008403),(684,4686036000755102965813),(685,21104029974474172029588672571012210732),(686,38388006927186405009727526),(689,8080633274370245238932),(690,38388006918205595376345110),(692,125350030417989),(698,2039910),(700,2576175536109344584606522509172806),(702,4021840609816753848364),(709,118210453495860),(714,8302025745498272915613),(716,1013430877136019657),(720,1013428677710053536),(725,95044010263270186369496879459540368856171323561705493),(736,571992889958408224),(740,14905541237433698803765),(741,8302021240249244057760),(742,8523409178085595258920),(743,1744948),(745,1139516821348786321),(749,1139534415682797773),(757,158473856260901196308523589639),(758,3837386691972967055367),(759,17114521772),(760,12483698728),(765,980468157966578024442530897949),(779,4685864854623414050869),(781,88859811125191751070040070),(782,1121520017039089871),(785,486445391383535689),(789,3800484189480675614761),(792,563017029201076269),(794,562985691106353184),(795,1013430876934693071),(797,1071983720276877513),(798,563017579560869933),(799,828757449729155124),(801,1062975420101042216),(802,572025875709927444),(803,118208037281844),(804,10847144930335655264275),(806,1015892),(807,563001636575420442),(809,16712015912),(810,118781573913544846685339688),(811,36573732573906038142869533),(817,562996687028002845),(822,69827377619015),(828,572025874367619093),(832,455617248347758942659417579561),(836,455599717853449881056681992244),(837,468430990793498671),(839,5598247137599339362155264620011524),(840,4464566958540355608614),(841,37936842579973),(858,106115287662644),(863,85767611654165),(864,68723436593172),(871,2250741493063529701382),(874,628950011636358267000452472885),(881,123708011642932),(897,628950009164080207415518502941),(901,436900846605959197),(902,216055242866692),(903,243207025469734916),(904,218254266122244),(906,213858904293420),(907,222652312633348),(908,3318039),(909,224851335888900),(910,468429892288651341),(913,455599717853449874458806747165),(914,55531041890309),(916,563003834994483255),(917,3837386693624248025165),(920,77077581316609641717039261),(923,3252501),(925,3318037),(926,3350805),(928,3252503),(929,125908041441320),(930,3320765255823988736044),(931,3350807),(935,3318043),(936,3350811),(940,3318049),(941,455617247499208736162452267081),(943,1013431975707943069),(944,3252517),(947,1876092),(949,3252519),(951,8191178622027387027601),(952,1148554809278275741),(953,216057927548972),(954,1135023664799686749),(955,217707194990636),(956,270245117720600596),(957,222105241501740),(958,224854020571180),(959,69827377356839),(960,1416229364620517914509950446743378447099592744),(961,572024226576769071),(962,571992890495377430),(964,1876020),(965,213861052039244),(966,216060075294796),(967,1013416031379972253),(968,12953329760),(970,4686036000755103023164),(972,3350845),(978,8302007725051845279901),(982,17281992423875962987930555386316767248),(983,3394583758416736583686),(984,3318085),(986,1015908),(988,3252551),(990,8486529200182671515712),(992,222657145061452),(993,218259904036963),(994,217709342736460),(995,9408839379524223475862),(996,2576106207235092483328596299292701),(997,4095645602710534299656),(999,8301904132362797957277),(1000,3318097),(1003,1148544913673560104),(1004,382838957366747165),(1006,70126146709437536547643445),(1007,1819489987679658030),(1009,2576135918400793430707230954848276),(1012,13429792686745225437225),(1013,831925025839625061987854589985),(1014,3837377668281373466665),(1015,959377234770149510),(1027,1000293937535716012892723871773),(1028,1071984270032773325),(1029,1148519072331563158),(1030,32946549349750620708782124),(1037,138552693456949),(1050,17114652865),(1059,172883549220833401560516293576421726847017),(1062,1012666387638228292889693560853),(1063,314462765019928638537383469100),(1064,140202431127709),(1065,4538191810746502094868),(1066,1745020),(1068,3837377671029682503685),(1069,3025504733163744821267),(1092,76170148956014583069712434),(1095,8117526762517664342163),(1115,463922444504809545),(1117,66497856775238581174181940),(1118,270246217769164845),(1119,69827377741886),(1120,139103322087612),(1121,6383316631413488566420),(1122,4685968441264476553278),(1125,463922444504735766),(1127,100616858026134),(1128,131401304367238),(1131,35738289020960),(1132,2576135920818977133846715372519468),(1134,37782363340203724858834988),(1138,119305065463880),(1139,8412179215107318259753),(1140,3542202753600629358668),(1141,17114325164),(1144,101709120978984),(1146,101712879157288),(1148,999917328065290387),(1149,34088551882759),(1150,1148536666665328775),(1152,32989040255012),(1154,387322213545590788),(1155,8322211925),(1156,468429891147636781),(1157,30240126828564),(1158,139103590645948),(1162,101167351906367),(1163,70126220505421030774784055),(1164,454899300049502253),(1166,423386197420032007),(1167,116558701961237),(1169,21103969156959247079961815770043105324),(1170,138544975421525),(1171,7416460413525533196328),(1176,1040449724912885926),(1177,15090008645184774283296),(1178,4095636603756207259692),(1179,2072660),(1181,3099219652964123844614),(1182,292763116192899092),(1183,563017030140600349),(1184,32989040254996),(1185,7969952819276588228756),(1186,69827377725500),(1187,571992890495352870),(1188,207992666979528472166406479893),(1189,8560262144832491298952),(1191,4612140932571314167849),(1194,572010484829143110),(1195,123315045737117300424278060),(1196,4095636601008770613294),(1197,887266306565939270),(1199,109960826789897),(1201,3837359656632313847816),(1203,2072663),(1207,572010484829167686),(1208,139102919516317),(1209,34088551882790),(1210,139103053660317),(1211,463926291520200745),(1213,27203967239142594794635270),(1215,571992890495377446),(1216,436895898602479645),(1217,8560226068751102894172),(1219,69822679752751),(1220,252558206272996199300352745478),(1221,572025878663045180),(1224,3726625148993387438100),(1229,106115221553309),(1230,69827377856604),(1231,4686035998007666155573),(1235,106115221610646),(1236,9298230997419579277484),(1237,3837359656632179826705),(1239,4503229787092090940668270696914985),(1242,4685968447310448222249),(1243,127007486189744),(1245,104465954168871),(1250,106115557081140),(1251,68725651431484),(1256,69825297104947),(1259,119685870012375052243550249),(1264,30240126844950),(1265,123709488275639),(1266,572010485164728352),(1269,572025878662783005),(1270,117110270566547),(1271,140203706269883),(1272,9335043405928150999180),(1274,563017030140862524),(1275,436884902009708561),(1280,140203236565190),(1283,67102135280663800793243798),(1284,631406847849362325410199158806),(1285,3099179116718851145732),(1288,314474552452529779289507725340),(1291,972895730301067411),(1294,106115557081245),(1297,562985690569449504),(1298,38387490413869084560539692),(1299,584371778990724007074964283556),(1300,8560302678878136598664),(1301,136904298799288),(1307,1139516820946346144),(1309,468430991934283783),(1310,104466222637213),(1313,123314270987379752888311884),(1316,463918595878494230),(1319,127008962560166),(1323,4058752127208035786790),(1330,544992186539229222),(1331,463926292795432998),(1333,8523409190730717003911),(1334,1013416031379914924),(1335,463918596079820822),(1337,562996688168853533),(1340,140202632134828),(1343,3136320334185749331972),(1345,118210788319255),(1346,382843355748802580),(1347,31131979875570177766735876),(1348,752158315597078564),(1352,25389656068923176257732614),(1353,25994192765705135744663556),(1355,2072696),(1357,51682885427219),(1359,391843407506776071),(1360,572010485097603104),(1361,95669055627419),(1364,222853690697250034379781521457),(1365,28412966872730374338822148),(1368,62871559003799854209179781),(1369,1148524020469465245),(1378,122060287959172),(1379,69827176046639),(1381,4575283472122610548780),(1382,1139536614571647133),(1384,2361444477154332344336),(1386,3320778767723590647824),(1387,1040453574143418569),(1389,999917329072070806),(1390,3837251552646923583495),(1393,140202632290487),(1395,125352446599209),(1398,571987392802971689),(1401,68725651284027),(1402,563017030140936269),(1403,37782953708079925550268453),(1404,468430992672219143),(1405,14942434725584272367692),(1406,486445391383175204),(1407,855787294971756701),(1408,3837386691975651647561),(1409,3837386691975785865248),(1413,1148545463832150192),(1415,468429892825489444),(1416,118210252169382),(1417,9335097446924455215249),(1419,69825297129531),(1421,140203236507838),(1425,544992186538844167),(1428,572024229395554336),(1430,572025876515348512),(1431,314473646016437503046470606892),(1433,454896551404675113),(1434,101167352086678),(1435,572024229395554366),(1436,69826370822199),(1439,436900846203306001),(1441,4021840617514677665836),(1443,19647295310230786880356356),(1448,1819489987478298665),(1449,454892702778236933),(1450,127558852468911),(1452,436895898267099168),(1453,74961665957369359715860630),(1454,14905261975772418277405),(1455,972895730502393991),(1456,140202632208556),(1457,314465183056012789434441646124),(1460,140203236270257),(1461,468430992873914404),(1462,9408879935014238224577),(1468,4612235515313066311749),(1470,572025878461554743),(1473,17114579119),(1476,1824027674583752780),(1477,14942434723934132338750),(1479,571990141984759834),(1480,436900846203641888),(1484,563003284902903825),(1485,12953534641),(1487,981902929958609095),(1489,118761685901513),(1490,562979093835259945),(1494,574473094970082798742581878982),(1495,69827377872990),(1497,9408974512256620175567),(1498,2089135),(1499,3837359659931050475552),(1500,463926290647719977),(1501,131404458352765),(1502,3837386693622905561120),(1503,4612154448320548937801),(1505,3837386691974577856580),(1506,807170154911494033511581073480),(1510,68726255427661),(1512,463906499438460975),(1515,311992023466418580665611681865),(1516,4464575966839121977352),(1517,4612140932572992053308),(1519,4464566955791106752548),(1521,563017030878896181),(1523,436900846606229533),(1529,8486475169636828758150),(1534,495452590638293065),(1536,55617339886200495465488457),(1539,3837377684775725768740),(1544,15053106167432971141196),(1546,8080543201829485658269),(1549,572025878327336989),(1553,68725181423645),(1557,140202833731774),(1558,382843356084346909),(1561,140203706294462),(1563,315820256189040086022491249484566974767140),(1564,571992890830938160),(1565,118761685901462),(1566,571992890830938144),(1567,436884902143926289),(1573,4686035998007800373303),(1574,562980193548083220),(1577,8302025743848468717728),(1580,85768417058849),(1581,8302034751047790600349),(1582,571992890495352854),(1583,562985691106394148),(1584,7563957791726800871560),(1587,70126220906301878401376392),(1588,436884902144081949),(1590,4685909879624235933725),(1595,562985691710398496),(1599,2089249138005804045390101610545156),(1602,38386715538020300621275180),(1603,1044962120633344135),(1604,1842018980395655174),(1607,58337460022440346230906953),(1609,1071986468787429552),(1610,563017029805056045),(1611,8818548027131586863177),(1613,16617114660564635238629881849370001412),(1614,563000534513369133),(1620,1040457422434017446),(1623,17114652862),(1627,572025879535558743),(1631,77078319204407881946759340),(1633,1076416942569087049),(1634,1148524019664003133),(1636,139102985756733),(1637,292758717542432797),(1639,1062977069368344687),(1641,1139538264174731440),(1642,139101979811997),(1643,544996034964398118),(1644,544994935452770340),(1645,1035953266741813289),(1646,13503588675189469765710),(1647,454893802491289620),(1648,1837521980522930254),(1650,252568181091784311385539313736),(1651,3099219652963989602310),(1652,463926290647785513),(1653,1787976884513071108),(1654,802216581217963559589350285382),(1657,454914145738465353),(1659,3800484190580187258921),(1661,33539064520742),(1663,4538394495273078022217),(1665,139103322218702),(1666,1013431976714739913),(1667,1013427027637182621),(1673,563017029335531597),(1675,69825297080375),(1683,1013431975707672733),(1684,1148539963186798743),(1685,563017029805154349),(1686,10256777048639016419346),(1687,1040449725718405303),(1690,118210252177591),(1691,38386900045993434027507756),(1692,4464566973385440542788),(1695,30829305680793252013326340),(1697,2039932),(1702,247606143699950350403966746630),(1704,17531453724441157293981700),(1705,3837386693624247951396),(1707,309513120224685469469543284740),(1709,3837359664329499680836),(1712,572013781216305199),(1714,122060220711095),(1716,454892702778335252),(1724,1918587497101152796676),(1725,31435871780660140451684425),(1729,562985691240636452),(1730,51133398310982),(1731,3726656680787848798228),(1732,572025878663061566),(1736,463904850171043881),(1739,4095636594410358423596),(1742,25995041347460474903633926),(1743,572008833883758630),(1747,1787975784867209222),(1751,31131795439656287464644612),(1752,38387232159441056772317225),(1753,4058752127207096115207),(1754,50583239565331),(1755,3173087706696638316548),(1761,69827377856572),(1764,454896551270432809),(1765,4058752127208505663561),(1766,572010485164728400),(1768,454910297112125460),(1771,68723436593188),(1772,572024229798355023),(1774,563005484866117705),(1775,572013783632502857),(1776,563009333156831302),(1779,67625804152854),(1782,563003284903239712),(1784,68726724976693),(1786,4686035980413466574877),(1790,563003285440143392),(1792,30829748429675369062522886),(1793,1819524072808636460),(1800,554003234286264358),(1802,12953518237),(1806,2398355985748178935849),(1811,38387896246746154290192452),(1813,807168341448901064183173947460),(1814,572010485164662857),(1817,4685909879623900274705),(1821,4686036000755103023157),(1822,123709890928846),(1828,572025877991931983),(1838,68725584339004),(1840,1010190507854859483463891394592),(1842,563017030409134125),(1851,123709890871453),(1860,869295895434592406),(1861,292763115857453076),(1862,15052980064993600454688),(1872,3726535066004918345748),(1880,454899300049461268),(1888,31434395847454166983286789),(1890,468400752277233669),(1891,2072628),(1901,15053115172981817532478),(1906,869298094524956832),(1907,2072676),(1917,17282053211673979174780475922614108164),(1932,382836208453361669),(1935,563000536124137532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2712254 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x318405884b10891 0x26244a0410b8516 0x1be412b80ab0482 0xd0c4bf835d007a) (w 0xf658b828f18ba 0x109c00783e9142d 0x42c02b806900de 0x16f42dc803d103e)) (q (w 0x25c403884e502aa 0x2ae2da899f1062 0x12ec46783bd07f1 0x25d422481c3084a) (w 0x285c61d8bf307d2 0x15c034806f001e 0x3f440f82490216 0x20c44b880ab1c5a))) (q (q (w 0x1b0c4cf851f00e2 0x3dc0aa85b509ca 0x84419640ab80fa 0x1e6442689411216) (w 0xd8c12086f88223 0xf1426b80a6822f 0x32241818db3077e 0x3fc744412b851e)) (q (w 0xde41d8813184f6 0x20840aa88f1103e 0x43c66a8448826b 0x33840648471026e) (w 0x345c08b8111019a 0x151c4188347026a 0x55429b85bd0b72 0x4fa088c8210236)))) (q (q (q (w 0xeda09bc309068e 0x38b40aa804506aa 0x4dc09a8289027f 0x3dc05588210222) (w 0x1c32055c07d09ca 0x95c39f84e10d26 0x36d414788fb1a5a 0x2ae05588228223)) (q (w 0x151c68b81170199 0x2ac41241178b72 0x1bcc42986f88157 0xb9c51b8820826b) (w 0x55462c88f1103e 0x44209bc07d0156 0x20ec1ae803d0b72 0x13941c9815b015e))) (q (q (w 0x4dc055807d003e 0x4dc0948818807b 0x113a057c07d0156 0x11427084c70646) (w 0x38b406a89810fb2 0x213a094c8771072 0xc2409f4141877e 0x1afc0ac8941050e)) (q (w 0x3dc05781291046 0x4dc055807d09ca 0x1d9a01ec825007a 0xf430f82c70fba) (w 0x2ae1aa811080fb 0xb1a03ec07d1041 0x6642f940af8ece 0x59c2bf8133158a))))) (q (q (q (q (w 0x147c163862d036a 0x151c4ce86591046 0x3dc03e80af0dae 0xf430f85b50d86) (w 0x4a64f5881880fb 0xf403e80f7015e 0x2134745403d904a 0x16e44998ce080fb)) (q (w 0x1f467040af8b12 0x151429c8673144a 0x1a940ae8e1080fb 0x1be43798135072e) (w 0x31458b85bd00fa 0x784213407d815e 0x3cc06141338842 0x8f4352852512f6))) (q (q (w 0x3bc66e8e2b0e8a 0x1edc0838e8b026a 0x1d1c42687ff16a2 0x33843e0878d0ea2) (w 0x16f458b85450a72 0x216a061c0af018a 0x1d3c38880f3020e 0xf1c269805d0e32)) (q (w 0x1084213877b0eee 0x3a2c09a847b0cee 0xe5c6d389d681e7 0x3b6c1f786a506be) (w 0x136442684211c4e 0x2c5c2de80c301e6 0x14e42a280af018a 0x1740d781e48187)))) (q (q (q (w 0x16ac48487ec81e7 0x14e42a383c51322 0x20ac5668820820f 0x14dc03e81359062) (w 0x30c09a41378a8e 0x14dc2a38107026e 0x267c3da40c38236 0x20441bc85d2826b)) (q (w 0x4de24f88311042 0x13ec1f485790266 0x36d42bf858301fe 0x16fa099c3eb1c5a) (w 0x4d409981b5026e 0x207c28f80c307d6 0xf42da86c301ee 0xf0c061c82309ca))) (q (q (w 0x308c38188b48267 0x3b9c17341359096 0xf4061813307d6 0x308c161888c8267) (w 0x30c099883b037a 0x16f43e540c3807a 0x1be40eb80c512b2 0x25fc057834300fa)) (q (w 0x139407b8aed06ba 0x151429c80c3007a 0x23ec53f80a680fb 0x1b441b08b291b22) (w 0x3c6414780cd022e 0x2bb42a285390a8e 0x1b5448688ae814f 0x31645a888709aa)))))) (q (q (q (q (q (w 0x5e438d81ab15b9 0x151429c8c8519c2 0x1746d38756822f 0x125c5db842902be) (w 0x95c26c89ab022e 0x3c6408380a7019e 0x151c03e80c5014f 0xf400f84e50a6e)) (q (w 0x3f203ec11b0186 0x31627280f71c5a 0x1b0c45a82ed0769 0x49207bc887056a) (w 0x3dc11c822b002e 0x7c272888702ce 0x6ac67d40179e32 0x3de4a080cd0f5e))) (q (q (w 0x1bc4377812b0881 0x3f671685bf0b06 0x8b41c8803f13c1 0x25140b081b50af2) (w 0x208419a8810820f 0xefc07e411785da 0x45c07ec9ab093e 0x139436180f704ae)) (q (w 0x2bb47168db5056a 0x3c64083811b002e 0x5c57683eb1b6a 0x30c01e807d018a) (w 0x387447d8b46802f 0x156a03ecaed06ba 0x334322852308aa 0x1f457684e109ba)))) (q (q (q (w 0x208a062cf191b6a 0x1adc4214017802e 0x152429c80af05d2 0x1dd41b88549014e) (w 0x30c00f84e50172 0x1382053c017007a 0x3540cf89810282 0x2b4409c40b99c5a)) (q (w 0x3f435b884902c2 0xfac4218361018a 0x3c646da807d0172 0x4d4716804515da) (w 0x30c00f84e5014e 0x2232022c017007a 0x20ec44481bd0d6e 0x30c1478017008a))) (q (q (w 0xf4c7134017807a 0x1fdc0be8b430f62 0xc4c3f48dd71b92 0x1b240fd82911be2) (w 0x42a022c53b0a96 0x8dc6cb40a782ca 0x30e1d4882e8173 0x289c2f940c58a8e)) (q (w 0x33613f86670326 0x31654b80c51061 0x3563638d2909f9 0x20a207bc5990821) (w 0x12e414240c5818a 0x3de30e80f70892 0x1122034c069001d 0x3f62ed82fb0c6e))))) (q (q (q (q (w 0x41e32984ef0d8d 0x1de2085c9251049 0xd1c2064117864a 0x59c28b4125868a) (w 0x4ce16e878e8257 0x3da082c1051049 0x14dc062882f0a1a 0xb74098812a818b)) (q (w 0x236551808c81ef 0x1dda039c0730505 0x3a098c313064a 0x27b45af8ba301c6) (w 0x1346b240e38a0e 0x334c5cf822e809b 0x54209ac50b05f6 0x24544e8404d809a))) (q (q (w 0x32c0688a92826f 0x9ec7724139851e 0x13209fc99b02ce 0xac40f3404d81fe) (w 0xbc28441418352 0x208414481071336 0x20bc6a184e511ea 0x7bc02381f6805f)) (q (w 0x20ac3158824808f 0xbc35986b10aea 0x20a2017c82f0056 0x19d404e410782de) (w 0xbe01788208287 0x51641986af08d5 0x57648f8ea11031 0xbc41780c50289)))) (q (q (q (w 0x20c418d8bda828b 0x208c358882b0d5e 0x31401786b3104a 0x9fc039402f905e) (w 0x11bc0e881d3001e 0x16c447e8bb501aa 0x105401580090bde 0x51428786510d8e)) (q (w 0xec2017c82f005e 0x1682039c167143a 0x1f3a062c4bd0a22 0x70c10940d58862) (w 0x58e4ac8bae828b 0x1ee03d89ed001d 0x266c09f826f1439 0x5b61148906827f))) (q (q (w 0xaaa0abc1571be9 0x207a0b8c2a70d9e 0x11220bec8331bea 0x80402341818956) (w 0x62615a84a514da 0x146a034c06f00d1 0x1fb2037cc2b0d0a 0x256c2f9418d986e)) (q (w 0x1d0c0c98667092a 0x1ac4417419187e2 0x16042c28bd68327 0x67e6618c32832f) (w 0x20bc3588cf31055 0xbc41389070a8e 0x120c41741ab8186 0x6244d3881e835f))))))) (q (q (q (q (q (q (w 0x20841448a6f01d2 0x194c061882711ea 0xbc0d58829105a 0x7c20c4c82f0012) (w 0x94c461834f0086 0x17c408781730296 0x2e0c3e3844914f2 0x1afc2d28bb31a4e)) (q (w 0x5b441980c9053a 0x62432980910c2e 0x209c0c98a6f01d2 0xbc0d58829105a) (w 0x10e061882f0012 0x10c40f82e11801 0x64c4158a6f01d2 0x209c0618009105a))) (q (q (w 0x239a021c82f005e 0x30c41785750326 0x262c41440438086 0x10c01588210636) (w 0x209c0618907105e 0xa743d2410f805e 0x308c40f82291032 0x145412582e10886)) (q (w 0x20cc0878a2b097a 0x241c04884d10012 0x208401788270186 0x10c41186510056) (w 0x2460d785d9105e 0x43e2e187eb0b7d 0x20840d7852b120d 0x30c41780430056)))) (q (q (q (w 0x20a40a5c02f104e 0x29cc3b8881882db 0x208c262809102da 0x30c483882f0086) (w 0x632048c02f104e 0x20bc3288009005e 0x239425e862502fe 0x6bc048814b1052)) (q (w 0x20b441188210636 0x209c06189070012 0x20bc021802b005e 0x10bc0248412805f) (w 0x1262288b888087 0x2092048c0ff095d 0x232a00bc02f002e 0x181a061c3f11412))) (q (q (w 0xd4a020c6050082 0x2740a5c8bf126a 0x1d14345835282db 0x377c2288645144a) (w 0x1b041f8862705b6 0x121c4184173805e 0x13ac21241198232 0x1a4c00a86ad0c36)) (q (w 0xa3c27187c30002 0x2504098876b1216 0x103c2458a008313 0x19ec2c18534831b) (w 0x1b246f68b2901de 0x6ae23b80ee8327 0x6be192865d1b85 0x79a0dacdd702d9))))) (q (q (q (q (w 0x6de3648ac70efe 0x35634e8bbb01a9 0x111a0e0c7311565 0x5d424441d1899e) (w 0x7562cf804c83a7 0x14f45c48b910f81 0xf0423441d78a9a 0x1b244b184290cda)) (q (w 0x389c71541d9893e 0x1c4406086ad0bc2 0x127c0ec805b0c36 0x20ac0c9885902be) (w 0x1dac3dc87591002 0x4c43bd877d0d7a 0x1b043648c4d0f06 0x242c4a0828f10aa))) (q (q (w 0x207c017801f1066 0x20b441388210122 0x74c62688188183 0x207c06088290232) (w 0x20b441388210122 0xedc1aa814a8183 0x1b24173878302ea 0x20a408c81130d82)) (q (w 0x10540608825007a 0x207c4a083090512 0x2084048801f1066 0x306017882d104e) (w 0xc00080f10c35 0x1d043b0876b0316 0x20c436487830262 0x20cc48586b71282)))) (q (q (q (w 0xa3c0178827003e 0xb1c3168113903e 0x24401784150182 0x30641688271042) (w 0x52e4a082111215 0x2084048881f0182 0x232060c827105a 0xe8c0aa80711182)) (q (w 0x261c4ba827f0516 0x38040e581ef0462 0xc2c0d181771032 0x24f441888fb0612) (w 0x25044bf890b05d6 0xad4147855906ba 0xe4c41683df0d86 0x236017801f1066))) (q (q (w 0x5a0c5c15b03ad 0x76e20a81d78d72 0x1a9c5428cc90bd1 0x1adc4158dd1078a) (w 0x72c68189e3104a 0x20a20f0c3df0386 0x2c420edc1e103b6 0x7a601781e1804a)) (q (w 0x70c0f481db1061 0x236416808d103e 0x44c0e181e90ecd 0x30404682c70c5a) (w 0x20b4413802f082a 0x3ac432287b4811b 0x7c41980c1011a 0x20a2046c02f104e)))))) (q (q (q (q (q (w 0x306418811903ae 0x380420c4113882a 0x764009805b01b6 0x1d64400819302be) (w 0x16e3bd877d0e76 0x6c4189854b06f9 0x16c1b08b391a2e 0x2344f586bd1056)) (q (w 0x44c3648783051e 0x207c017801f1066 0x20b441388210122 0x209c410810709a2) (w 0x23ec1aa85cc80b7 0x1c5c2e4897283af 0x33c06b81d71a7e 0x209401e891f1052))) (q (q (w 0x44c364878300b6 0x20cc40f808d082a 0x209c4108091003e 0x24d202dc02f105a) (w 0x81c1a988bf05e2 0x28742e680cd06aa 0x1af401e891f1052 0x2341ef84150f06)) (q (w 0x1b240848091103e 0x20cc41686b71062 0xb1c0178827003e 0x208420a802f00b6) (w 0x10540b080c080b7 0x24440f801f1066 0x58441840c1805e 0x16c06082c70d6e)))) (q (q (q (w 0x10544108091103e 0x209c00f8833105a 0xd7412b405b805e 0x72c2ca84488123) (w 0x81c048881f0386 0xcec46086eb0cd6 0x247c41485710212 0x105435c8825007a)) (q (w 0x20cc046882d07be 0xbc02d8827003e 0x207c0e18b10811b 0x20c471d855906aa) (w 0x7c419882d011a 0x16e017805b104e 0x23618b88bd1871 0xccc2c685870535))) (q (q (w 0xec01c833711f6 0x6240c3877706fe 0x1e0c48586c11282 0x356a01cc02f0d92) (w 0x24746cb8a0b0d26 0x11cc65b8a9b1a2e 0x1e0c14780070b0e 0x108201dc02f0d92)) (q (w 0x2bdc2f38baf09ce 0x1a7c4158671092a 0x370c32c86bd0d2e 0x20b41ef89451202) (w 0x1c41289671062 0x306147802f00b6 0x3542b1813b0485 0xc9c1db881906e6))))) (q (q (q (q (w 0x20a43c880c10612 0xf7c01c80c90076 0xa244b38831105a 0x16c0178007104a) (w 0x70c1bc82ce8073 0xee410881f11e2 0x13ac27481ab0845 0x1a4c00a86ad0c36)) (q (w 0x1ddc64d87c30002 0x1fec147890b0d82 0x1e0c32a87690c92 0x4c21140c18d92) (w 0x33ac33684770d26 0x345c27a80ef0eee 0x12ca066c6c90f06 0x17341db88190612))) (q (q (w 0xd4c69b83550512 0x19ec41487911672 0x304066858d0b0e 0x18b43c186550ff6) (w 0x20c41ef86c90072 0x20b401d882112ce 0x20a201cc02f00b6 0x1f5c24a8221060e)) (q (w 0x2c2c1c08697197e 0x20c41ef867f16da 0x1394410828912ce 0x30602d8415105a) (w 0x30441981610071 0x259c418882d0076 0x18b40a4403980b6 0xee364857d1a6e)))) (q (q (q (w 0x209401d81af0129 0x70c109882900f2 0x4bc40f835908b2 0x156471d89451b86) (w 0x20c418d882d07be 0xbc02d803912ce 0xcc08f88288183 0xe4c4b38831105a)) (q (w 0x14268805b0072 0x33601780c11066 0x35633f83df02a5 0x20ac475818d1635) (w 0x360c06681850412 0x30441980d5103e 0x13944b388310072 0xe620a882d00b6))) (q (q (w 0x10544148855002d 0x208408c80390c4e 0x2bea02dc827005e 0x10a44f086030936) (w 0x54060c0f1084a 0x189c00180010d26 0x74438b40cd805e 0x17542f68bbf0d5a)) (q (w 0x1dec39f80cd09c6 0xa3c48586c10ee6 0xbc31386c91ac2 0x1a4c00980c0819b) (w 0xe01786270006 0x17fc3008049175d 0x1b2420c80bb0d5a 0x4e0178627051e)))))))) (q (q (q (q (q (q (q (w 0x4c06d80010005 0x35840ff877b0e72 0x2524160400193d6 0xe14783611bae) (w 0xc3b9873f0001 0x5c4f584d1019a 0x7c4198d61082a 0xbc01c8627104e)) (q (w 0x19cc46e84448007 0x20941aa835311f6 0xc240e98175076e 0x31344a087771032) (w 0x7c4198d610d82 0x19cc4ab4013805e 0xfd46d98b2308a2 0x33c06b8da7055a))) (q (q (w 0x1ddc3be816f104a 0x189c00f88331ac2 0x367449d4049805e 0x2e3c16088fb0242) (w 0xd840d883131bae 0xc41480130092 0xa24413801f1066 0xe4147805b1042)) (q (w 0x4ac40c4003805e 0xa2400f883313d6 0x4e017881f1042 0x18dc224868d1925) (w 0x14140cd85370cb2 0x209410289451b86 0x206417383b3064e 0x17d400988290266)))) (q (q (q (w 0xbc00f88330072 0x23c416686d70512 0xc410881f06f2 0x15a2001c82700b6) (w 0x2c5a009cc2d0d6e 0x1f9422287770b1e 0x2ec210830307ea 0x1c7422c8a850462)) (q (w 0xc2419d843d0e56 0x19645e186eb0546 0x175431183c5180e 0x206435b85711056) (w 0x209401e88290026 0x20cc20a883110aa 0x189c0018827003e 0x24ea009c02f0072))) (q (q (w 0x8a448088fb0122 0xc6c1ae878508b6 0x1d142dc8b2c807b 0x1b246ec853b16c6) (w 0x2464f188288093 0xf146038b010545 0x397459788d90baa 0x207c0248091104a)) (q (w 0x25145f18459007a 0x4c15e86c90636 0x20cc01c86270006 0xe0178827003e) (w 0x13c2009c0f91d11 0x9c1eb40c18baa 0x20ac1c1819903ee 0xb34009800f0182))))) (q (q (q (q (w 0x58440f88f106f2 0x2084144805b064a 0x7c41980390c4e 0xc104802f104e) (w 0x20ac0c28d528027 0xc35c88250d6e 0x9e01780390c4e 0x16bc2d483dd0059)) (q (w 0x7b41128a070be6 0x2c4416888190376 0xe0c07f8155024e 0x83c064882b074a) (w 0x6bc01285370cb2 0x20c44a28dc30c8a 0xc5c046881f004e 0xc10480130726))) (q (q (w 0x1054413801f1066 0xbdc29a4003805e 0x377c1f8845105b6 0x149a009c02f0c4e) (w 0x23c41bc875b0f22 0x1c3268013103e 0xbc01c86270006 0x331454840139042)) (q (w 0x67c41440279032 0x9c19384731a9a 0x28ec1c080c301d6 0xc003864d051e) (w 0xa2401780390c4e 0x30c07482d0804f 0x9c40f88f106f2 0x189c00180131066)))) (q (q (q (w 0x4e410802f0072 0x1ea467684950c85 0x370c3c5882b0cb2 0xb6c0d784511bbe) (w 0x4c192882107e2 0xe431380070c9a 0x355a013c003005e 0xae435086a31af6)) (q (w 0x3ac64e84050306 0xa3c51d814b1202 0xc94017862707e2 0x207c478880a805b) (w 0xe0406180e9005a 0x4c10480271066 0x189c003864d1042 0x4e001802f0072))) (q (q (w 0xe7454887110bf5 0x31fc15b855318ee 0x2f441148d830036 0x189c003828f1476) (w 0x2842013c31b005e 0x1f040248e03025a 0x377c4a282bd02e6 0x1c1f882db08a2)) (q (w 0x16e18d802f0c4e 0x126c2a58f1f0841 0x1c04a8824811b 0xe431380030187) (w 0x339c15440cd805e 0x1aac2668b2318be 0x3340cb88b71196 0xc6c1f88021011a)))))) (q (q (q (q (q (w 0x1c326801300b6 0xe4001802f0c4e 0x11243388808811b 0x2d842bf85971b96) (w 0x1c02066c3830322 0x3344158bfd0ce2 0x20cc04688291856 0x9c40f802500b6)) (q (w 0x189c00180070c9a 0x9e009802f0072 0x16e364863112a9 0x16ec2de89c7116d) (w 0x21440538057084e 0x19c038805b1066 0xe4c41283f10b6a 0x193401386350636))) (q (q (w 0xc01c8627000e 0x284202bc02f0026 0xb6c6ef81730cf2 0xc6c0178627000e) (w 0xb46f38404811b 0x3992016c3f1051e 0x33445b882b0d46 0x945b08c2b0afe)) (q (w 0x234419802d103e 0x82431a80571052 0x1c3268013004e 0xbc01c86270006) (w 0x20ac26a89368007 0xbc00186330d6e 0x1af400b40139062 0xbc0018633082a)))) (q (q (q (w 0x1cd40db8714804f 0x7450580db00ba 0xa9c15787ed0526 0xbc319817f1bae) (w 0x57c03081d8803b 0x1dec3aa87fb0326 0x375c4f58aed0ee6 0xb6017863302fe)) (q (w 0xbc563877f0d21 0xb40b680398d92 0x9c415817f1bae 0x4c001801f1066) (w 0x152c2be4027805e 0x2514097801d06b2 0x9c18d879517c6 0x105400b89eb09a2))) (q (q (w 0x4c36480030c66 0x76017801f1066 0x1b0c15a82ed1c29 0xbc36b800305ce) (w 0x293c27b87a4804f 0x11240d184b90ebe 0x2e6c4af8c1503ce 0x2d543e7825b051a)) (q (w 0x5d4013881f06f2 0x18e435e882505ce 0x18cc20a882b075e 0x4c36b802f0006) (w 0xb600e8829105a 0x14140e9846505bd 0xe2441240578006 0x18cc016817f00ae))))) (q (q (q (q (w 0x20a4009802f0006 0x34d440f401d803a 0xc6c3ca83f306aa 0x1b0c00e882105de) (w 0x7c41980130006 0x18ac773401d805e 0xc00e86b9104a 0x2f62016c8271062)) (q (w 0xec412d828d12be 0x59c00089410612 0xd541b085c90e32 0x1b0c15a8d9105da) (w 0x27ac40c801d082a 0x7c4198003005a 0x6c2000c02f104e 0x1160178633008a))) (q (q (w 0x15fc5d78143117d 0x7c4198167009a 0x208440f83790bea 0x27ac40c8001008a) (w 0xb400e8003082a 0xbc413801f1066 0x209c26881071042 0xde40ea40019042)) (q (w 0x20a40ba8027103e 0x441280171036 0xc31984151042 0x209c00e85f5005e) (w 0x248a000c02d0dae 0x244412862b1cba 0x251440f84590092 0xc6c15e803d17c6)))) (q (q (q (w 0x1b2400e80030002 0x209c00f8833005a 0x68c0f04001805e 0x4c11c855d103e) (w 0x209c00f88330002 0x601780030c66 0x385440c86570129 0x209436182b505da)) (q (w 0xc3198001000e 0x2009c821005e 0xbc00186330186 0x5fc01c81b4802f) (w 0x1c3268013002e 0xc000802f0c66 0x17402f81b88027 0xfdc11c855d0526))) (q (q (w 0x1b24009840503f2 0x193441088351066 0xc3198001000e 0xea009c82d005e) (w 0x2514097835908b2 0x2c200bc7951b86 0x27bc261827900ee 0x18e42d981a7012e)) (q (w 0x594415840f00a6 0x1474428881100a2 0x1b0c2da806713ee 0xe4c41284e5082a) (w 0x1c32680130636 0x401780030c66 0x77a00ec82d0cfe 0x18e4256825500de))))))) (q (q (q (q (q (q (w 0x946574027881e 0x9c4158b33103e 0x139420a801d1052 0x1934009831b105a) (w 0xbc0018633000e 0x26ec2ae401d8002 0xfcc00b8355103e 0xbbc00e88330f2a)) (q (w 0x1b0c00983930636 0x18cc00080070c9a 0x1dea009c02f0006 0x18cc003852f008a) (w 0x5043a24017805e 0x11443d680bd00c2 0x111a00ec02f0c66 0x5c00e817f1bae))) (q (q (w 0x377c16d84510f82 0xfc40178633000e 0x33b46f08a42802f 0xfc401780070afa) (w 0x28a00ec77d0f66 0x1fa45a187f708ce 0x6c46f882b91b0a 0xfc40178633000e)) (q (w 0x1a9c1c78704804f 0xfc452b86090ce2 0x2b8c64b8700805b 0xe0401681ad103e) (w 0xbc00186330002 0x1843d6402d8026 0x5c06083f700b6 0x1c6ef82db08a2)))) (q (q (q (w 0x5e1f8802f0c66 0xee12e868b0739 0x2004372867d19fd 0x743be843b0572) (w 0xfc40178633004e 0xf246d7401d802e 0x744bb8a671b92 0x3b143878a48803b)) (q (w 0x98c07986ab0526 0x5e408b8239174a 0x208418d803b003a 0xfc400b8833005a) (w 0x4003864d0026 0x601780030c66 0x2cfa001c075014d 0x4e3ef87451712))) (q (q (w 0x16bc2d480850891 0x59c1da401795ae 0x9e25b8180803b 0x7d2016c67307f5) (w 0x27b403982710376 0x3a01dc2dd06f2 0x384437940459562 0x112026c6750352)) (q (w 0x1160b5828d01ea 0x11201dc2890075 0x152c60840458982 0x161423385c480a7) (w 0x16e31e8c9480af 0x144419e8c530151 0xf54224405d8ad6 0x172021c0430b2e))))) (q (q (q (q (w 0x2ecc71e405d82d2 0x17e05686bd1a0a 0x18bc66d8d2f10dd 0x22fc6eb809c80c3) (w 0x210c2bf817f0072 0x1be07f80e315b6 0x2743bd865b1715 0x5fc01c81c91bae)) (q (w 0x141c364806f10de 0x2032030c02f00c2 0x37644bb8afd0502 0x6bc6eb816d013a) (w 0x1be364817f0072 0x54447c804511a1 0x321c3388baf0afe 0x59c07f84070c76))) (q (q (w 0x32022c64b06f2 0x18bc1dd894f08b2 0x32039c31b005e 0x18bc0bf894f161e) (w 0x28f422b400d805e 0x2094331881880ef 0x208c1d6882101ce 0x10dc27d40858002)) (q (w 0x316c13a8561173e 0x167c280808502d2 0x441184bd0a16 0x441180ad010b) (w 0x152c2318048811b 0x48c2ea89450182 0x25435e8017105a 0x208c05689f5104a)))) (q (q (q (w 0x7c41986c90002 0x2460468829005e 0xbc00f81291065 0x1ab405d8a90812f) (w 0x48c2ea89410bda 0x25435e8017105a 0x207c147823b104a 0x2b404b811b01ee)) (q (w 0x20cc36480011046 0x234414802f003e 0x34a048c0911042 0x1a6422384b50952) (w 0x1b8433886590cb6 0x37643dc8053178a 0x91c2ea81310efa 0x5c40f882d0246))) (q (q (w 0x20cc36480ad01ee 0xc940178827003e 0xa2419388190626 0x1af404a831b1042) (w 0x14e41480011046 0x193c0af849903b9 0x2e242e185bf175e 0x25e38a87530ef6)) (q (w 0x32a41a7814f0891 0xfc306409d875e 0x27441682ad0366 0x57c2bf86f1013e) (w 0x37f457a882b0d4e 0x25c2258bcd1a26 0xd543a9874d0206 0x444116871503fe)))))) (q (q (q (q (q (w 0x67406b80cf0f06 0x208c0b380f7103e 0x7c41986c90002 0xc6c4108313064a) (w 0x42c41283271032 0x20a404880530dae 0xfe0178827011a 0x250468184a7103d)) (q (w 0x88c2cf891f01fa 0x4411850b01ce 0x18dc460844880a7 0x23617d85710676) (w 0x23440c831900a5 0x142c09a882104e6 0x441180ad0232 0x247c1c540539062))) (q (q (w 0x206435c808d904a 0x101c21f40919052 0x2c0c3788e8c813b 0x20ac09185d50082) (w 0x27435b882d0efa 0x99c130839f06b2 0x1c461e83a5103e 0x25c441280031022)) (q (w 0x7c41980910d72 0x441180ad005e 0xfc02988291062 0x6140184041904e) (w 0x24040d087110272 0x250406880cb0bda 0x5c41681230baa 0x7c41980950d7a)))) (q (q (q (w 0x208c056802f104e 0x2064046828f0002 0x22440f80531052 0xfc41880411042) (w 0xbc0008827003e 0xdcc33580988063 0x4fc22483b7136e 0x33541a3897102ce)) (q (w 0xbc413801f0062 0xa240008823015a 0xfc41880411042 0x335c0168a648063) (w 0x2d413881f10346 0x1ddc0bb87b70e22 0x2d4c0d081710ee6 0x20b409185d50bda))) (q (q (w 0x209c00f8833002e 0x441180ad005e 0x5e147882b0512 0x126424e884f1301) (w 0x5c41285490b8e 0x20cc589881102b2 0xc440298829015a 0xc2441186b70646)) (q (w 0xc644108089103e 0xfc41880311032 0xbc0008827003e 0xb6056809c802f) (w 0x2c0c3be8e610e89 0x20ac09185d5177a 0x1adc416802f104a 0x20cc550881f005a))))) (q (q (q (q (w 0x1ae4412802f003e 0x4a016c0011046 0x4441d1854504c2 0x1c4550802d06ba) (w 0x209401883170616 0x20cc4b880031022 0x20c400b86b9003e 0x14c41480011046)) (q (w 0x4e0178827007e 0x207c1db85370155 0xa240448167024a 0xc2400f80131042) (w 0x5c35c88250062 0x209c01f80011062 0x29ac3f74013805e 0x144405682711452))) (q (q (w 0x70c0128528802f 0x319c4a58448805b 0x55440885cb00ea 0x1bb4056817d02ae) (w 0xb440f8511097a 0x208c2728019002e 0x4c4b388310002 0x1e44062402d805e)) (q (w 0x206406f805c8063 0x5c0188821005a 0x4c272802f0032 0x5e00088231052) (w 0x14dc1848167111d 0x373400788251522 0x19b423b801112de 0x17244108d970e2e)))) (q (q (q (w 0x2a6c0b0891d1a2e 0x51440f828f1896 0x32dc37b86710816 0x161c49f88190a5e) (w 0x208c05686c9002e 0x259c41885f50002 0xd0441140118026 0x246401940178002)) (q (w 0x207c41a828f1042 0x25408f8829002e 0x44419800509a2 0xbc2fa89671062) (w 0x49c59640118026 0x5e2a184470d82 0x17401a80c9070d 0x196c00b881900f6))) (q (q (w 0xc6c097894517c6 0x139400c84bf1042 0x175427880011046 0xbc03c864d0d92) (w 0xc6c22d8a90802f 0xa3c2f680311042 0x1b242168017103e 0x2542ea80790c9a)) (q (w 0x139441480190812 0x5e01780011046 0x20cc02f8bb30085 0x144435c86bd002e) (w 0xbc4148019097a 0x208c056801309ca 0x5e008882d0002 0xb618d80491289))))))))) (q (q (q (q (q (q (q (w 0x2064016803b1041 0x11b44f5852f15ea 0x102432685d50d92 0x208c05684d1012a) (w 0xbc008882d0002 0xb600b80130b0e 0x241c00384c50135 0x207c26581468063)) (q (w 0xb436482db0baa 0xc4412864d012a 0x5c008882d0b0e 0x1a3a016c02f0026) (w 0x375c36687370036 0x2e64128836f0f8a 0x15c1cf807f0742 0x2144001881100e2))) (q (q (w 0x175427885b51046 0x20b42048001012a 0x8418d80670022 0x14268864d1042) (w 0x4c00b802d1066 0x19642a7401b805e 0x1cc424a88190d3e 0xb741dc804f060e)) (q (w 0xad4012801b0512 0x1af400b8011015a 0x134432680011046 0xbc0168833000a) (w 0x68c13881f28037 0x2a440768177016a 0x2084175831b1b06 0x25441180ad0d86)))) (q (q (q (w 0x134432684730002 0x5c00d881f1476 0x20cc00284090026 0x44416802f005a) (w 0x4414481c08023 0x6c40f84731032 0x1426886bd0c9a 0x2b400b802d1066)) (q (w 0xbc00980011046 0x4e483864c8023 0x5e017862f01f5 0x5c415864b0109) (w 0x208c07388250022 0x88c0ae40178002 0x208c28580e70022 0x5c4188ee70002))) (q (q (w 0xbc00084bf1042 0x119413b40179052 0x18bc02888211a0e 0x209c0098011012a) (w 0xbc00b80190a22 0x5e41480011046 0x208c283805100c1 0x6bc00b89eb0002)) (q (w 0x7c41980111056 0x1ba00cc2b5005e 0xad400c8825133e 0x20ac00f8833002e) (w 0x112200cc02f0022 0x141c4a185631746 0x2f3408180968037 0x6c412810b019e))))) (q (q (q (q (w 0x324184882102ce 0x207c4858901007a 0x1dec40c874f0032 0xe46eb81af13d6) (w 0x5c00088230dae 0x20cc008882b02fe 0x660178827003e 0x35a46c380af026d)) (q (w 0x112200dc011002e 0xeac2818975010e 0x25c42038b35069a 0x2c5c0268714805b) (w 0x19843f987f71712 0x20b44bb8cd90796 0x1a0400d80c9005a 0x22441082ef01fe))) (q (q (w 0x5fc00088230d86 0x206400f88330c5e 0x20c435c8825037a 0x6e0178011002e) (w 0x33c03e801d1041 0x6c40f82ed1216 0x20940de87251032 0x5fc00c88310d72)) (q (w 0x5c00886c31056 0xbc413801f1066 0x79415885ea8033 0x35c77d8a8703c6) (w 0x18a46ec8453054a 0x27d410d864b0fba 0x151c6da805b0d92 0x209c00f88330022)))) (q (q (q (w 0x6435e8825002e 0x6e01780011046 0x278478c80351209 0x1a0c0d1881f039a) (w 0x20b431d8ca9008a 0x20644108db50036 0x192c4f587dd0a8e 0x208c00c86bd104a)) (q (w 0x20cc00880170002 0x6e0178827003e 0x6c41886b70031 0x1c039806e8033) (w 0x400880170c5e 0x6e01780190026 0x9400d80771065 0x1cc4108309056a))) (q (q (w 0x1c00683271032 0x4c00080110c5e 0x2aaa00dc02f0032 0x161c6c484f51d82) (w 0x2da41d9401d800e 0x190400e88330702 0x2a7c6748cdf105a 0x6c40f82ed051e)) (q (w 0x1cc18483271042 0x1b0c3178007001a 0x5c00980011046 0x3601780110032) (w 0x18a47248d1319c9 0x1c26285870d92 0x144128833018e 0x64009800d012a)))))) (q (q (q (q (q (w 0x5c01780110002 0x19b423b8d388003 0x461ef8916801b 0x289200bc0e51b3d) (w 0x26ba00ccbfd1bbe 0xa64386401b8afe 0x3c4423873f04c6 0xb141fa8295017e)) (q (w 0x6b46d88675128e 0xd7431989b50ce6 0x7e0008788803b 0x173a016c0011d8d) (w 0x4052402f8002 0xce00086e28063 0x6e1ae801b117d 0xfec07887470f7d))) (q (q (w 0x19cc2fe829715f2 0x746d88947058a 0x761ae81ad136a 0x20c42a3898306a5) (w 0x211c22688c4806b 0xc342e385891712 0x15243858b5d1996 0x316440c839f0b82)) (q (w 0x454007403986ba 0xf6000863e8077 0xaca01fc00105c9 0x406c40418002) (w 0x11600080628087 0xce2024c0010695 0x44e2404d8002 0x1460008646809f)))) (q (q (q (w 0x35e2029c001065d 0x434440578002 0x17600086b480b7 0x1c8a02fc0010141) (w 0x406e40618002 0x19e00082f880c7 0xcfa037c0010b15 0x407040738002)) (q (w 0x1ee00088ba80ef 0x65203ec00105c5 0x4005407f8002 0x21600082d88017) (w 0x105a043c001031d 0x408040898002 0x60008064811b 0x19640c81051835))) (q (q (w 0xd4c187831f1269 0x3a048c795117e 0x1f4019407780ee 0x14fc47481628067) (w 0x11441740958aa2 0x2660128d34812f 0x14400781c715fd 0x31a204dc04904da)) (q (w 0xd740ad818b100e 0x27e0178824813b 0x1b241a98b370171 0x14c4ac8b388143) (w 0x162438e8aa88147 0xc345f385c70746 0x261c17e80a2814b 0xe7c46b8b59176e))))) (q (q (q (q (w 0x2741ae82810746 0x27405240a3878a 0xa042a4815b18da 0x2dc021409d86ba) (w 0x136c2b2873d079a 0x1f8c2ad8a250882 0x2bcc1a98bcd166e 0x42c3648d2b0dc2)) (q (w 0xd7414084d11062 0x10e00f882b013a 0x2dac66c83cb1595 0x14b40f8882d02ee) (w 0x2ce459b81a30ce2 0x261c02986d119f6 0xe8c1cf88d704b6 0x2b4138800300e2))) (q (q (w 0x2064028835d0502 0xe00f882b013a 0x28c0388069014d 0x1b5c4b880031046) (w 0x27440c80510086 0x207c00f809f1056 0x79c01b80568007 0x1f8c0d28ec5058a)) (q (w 0x1b840008091166e 0x1b242a380211a56 0xf92000c01d06ba 0x1ec4f8800f00d6) (w 0x11244ba84bb0102 0x1244b881650926 0xe4408882d00a2 0x38cc00e80011062)))) (q (q (q (w 0x7c001809f09a2 0x1c7402a87c88003 0x6000881e8007 0x28426080710745) (w 0xd43648d2b15e6 0x7626888310216 0x14c17a8a831a2d 0xe8c1cf8987041a)) (q (w 0x9c44b880a700e2 0x101c1ae881900a2 0x16243c040218dae 0x171c1d1831d061a) (w 0x15240ad8c6d17ce 0x1884316801d0042 0x187c4158123058e 0x27c000835d0502))) (q (q (w 0x7c0008ae7003e 0x2f341b24001903e 0x4414401d9bba 0x862c48b3e8003) (w 0x64108001105d 0x21401680991061 0xe60168830806b 0x14c16a817b1511)) (q (w 0x9a461f89f706aa 0x8e011800e8087 0x20440b2807b0136 0x12431780510086) (w 0x151c08584951056 0x2c5c2e185c50a6e 0x2c2e080ff09a2 0x10a029c01f0236))))))) (q (q (q (q (q (q (w 0x2c2e08c3f06b2 0x1dbc01380228087 0x10c408816500f6 0x20ac317805112e2) (w 0x14dc2a388310092 0x8e00f811b01fe 0x1b92013c01f1055 0x2b52024c6c9043a)) (q (w 0x1c7422080490086 0x8c2e380270c5e 0x46c029857f0b12 0x2c55085c101fe) (w 0x2f9c40c4023882a 0x332c00185c68087 0x20ac40c862f0a92 0x170401180430b12))) (q (q (w 0xe00f800b1542 0x13442e1802d0215 0x15fc5ad40238016 0xc07f84d10046) (w 0xf41364003806a 0x3fc02882d1001e 0x27a011c08d010a 0x208441480010006)) (q (w 0xec2000c827105e 0xe039816706e6 0x11a01ac07d124d 0x1bc40f403d810e) (w 0x2b404480028087 0x1f402882710512 0x2a842c1811c808f 0x125466783528093)))) (q (q (q (w 0x56401085c7190a 0x20b4203845d1022 0x2b432c8049088e 0x19c37083bd0512) (w 0x25141948315179a 0x2064364882b00fa 0x71401a4021803e 0xec103403580da)) (q (w 0x104043807f0212 0x1260df89308077 0x1b240648b7909c1 0x13c01d801f1056) (w 0x8409180350092 0x1344418810b008e 0x27c016801f00fa 0x16c01c40218002))) (q (q (w 0x27c41580211046 0x8600f800100fa 0x10a01dc06300ed 0x8641480010042) (w 0x2b4413280590e21 0x35445ef81e5130e 0x179c2ee827d0e52 0x8642ad84db079a)) (q (w 0x42c3648bcd133a 0x20ac31784d11062 0x10c016801f0726 0x23745dc80948087) (w 0x40218828808f 0x20bc413809f0042 0x312c4184001808a 0x8600f887f07c2))))) (q (q (q (q (w 0x13941d3835d002d 0x20c435c80010b0e 0x10e6258000802f 0xd84236808b00bd) (w 0x22fc0188baf048e 0x42c388830f7a 0x10c00f85d50bea 0x5e0008021002e)) (q (w 0xe9c44c835d0021 0x5c35c800109ca 0xddc00089071062 0x4c00040118002) (w 0x643e8810e8027 0x11b457a8e030116 0x22fc5d783590ce6 0x1b242c386210baa))) (q (q (w 0xb3a00bc01f1056 0x207c0e18085004a 0x20bc4108017105a 0x4600880010026) (w 0x10c41040179a86 0x1acc0084019802e 0x207c00585c28023 0x208441285470b0e)) (q (w 0x5c00c80110002 0x5e625881e8023 0x2bd42978a230125 0x5a00cc5870d92) (w 0x208400080190016 0x102005c0130022 0x1cc01d8003010e 0x23c21c400380fa)))) (q (q (q (w 0x1d426082ff0166 0x27940aa800302b2 0xb1c03e8289006a 0x1c30f862f0246) (w 0x20bc41588250216 0x1464009801f0dae 0x2c00084e5005e 0x26a4100803c8007)) (q (w 0x19c467b82890ca6 0xad40168831196e 0x20ac2ba803f0012 0x323c40f4007803e) (w 0xfc2ba882b000e 0x2c001801f0056 0x39da000c8290002 0x316c13a8bad0802))) (q (q (w 0x7c25e850b02d2 0x5401b8db68007 0x6940f381e3128e 0x6c048856504ba) (w 0x9c317803906ba 0xe0568002800f 0xc004c01d1045 0x16d41ae8b7d0afe)) (q (w 0x19441288270002 0xe0178039004e 0x1940018023103d 0xe4138039005e) (w 0xd74003850b0011 0x209c01c80010b6a 0x9c001802f104a 0x4f40148e76800f)))))) (q (q (q (w 0x73c01d800f0106 0x93c0258207009a 0x2c440a882d1021a 0x167c0b48051029a) (w 0x1c40f802501fe 0xe4413800300ca 0xe04b8001005e 0x27a003c0330001)) (q (w 0x2632d899d0aa2 0xd8464280470431 0x746ee800d06c6 0xeb44128823078a) (w 0x1c00487910912 0x1b2401388270b6a 0x400188210232 0x2064030809e800f))) (q (w 0x207c02e84bf0f1e 0x44108119000e 0xe04b8003004e 0xc0008079013d) (w 0x64198045105e 0x20bc000802f0009 0x8a 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h58 h59 h64 h76 h79 h120 h122 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2712254 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1060 85),Z1796,Z2610⟩,⟨⟨Z288,Z4072,Z288,Z288⟩,Z1222,(R u37 Z1973 37),(R u120 Z2838 120)⟩,⟨Z558,(R u85 Z1475 85),(R Z2221 u123 123),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z899,(R u79 Z1589 79),Z2383,Z3546⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3925 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1106 85),(R (R Z1839 u44 44) u164 164),Z2649⟩,⟨⟨Z370,Z4125,Z370,Z370⟩,Z1294,(R Z2032 u56 56),(R u57 Z2923 57)⟩,⟨Z678,Z1516,Z2276,Z3352⟩,⟨(R Z934 u81 81),(R (R Z1630 u64 64) u160 160),Z2416,Z3610⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3952,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1144 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2679 120)⟩,⟨(R u1 Z421 1),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u120 Z2056 120),(R u122 (R u121 Z2982 121) 122)⟩,⟨(R u79 Z753 79),Z1539,Z2336,Z3425⟩,⟨Z970,Z1724,(R (R Z2457 u44 44) u176 176),Z3661⟩⟩,⟨⟨⟨Z160,Z4048,Z160,Z160⟩,Z1190,(R u101 Z1934 101),(R (R Z2777 u53 53) u56 56)⟩,⟨Z502,Z1429,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z799 u12 12) u15 15),Z1566,Z2359,Z3491⟩,⟨(R (R Z1010 u28 28) u148 148),(R Z1760 u97 97),Z2551,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,Z1800,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R Z294 u69 69),Z4103,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u120 Z1226 120),(R u101 Z1987 101),Z2849⟩,⟨(R (R Z644 u5 5) u15 15),Z1500,Z2252,Z3317⟩,⟨(R Z904 u17 17),(R u79 Z1596 79),Z2390,Z3553⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3931 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1110 85),(R (R Z1844 u44 44) u164 164),Z2656⟩,⟨⟨(R Z377 u136 136),Z4139,(R Z377 u136 136),(R Z377 u136 136)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u120 Z2043 120),(R u57 Z2927 57)⟩,⟨Z687,Z1520,(R u37 Z2287 37),Z3372⟩,⟨Z943,Z1637,(R u79 Z2421 79),Z3632⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3959,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1157 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2683⟩,⟨Z459,Z1373,(R u57 Z2074 57),(R u57 Z3106 57)⟩,⟨(R u79 Z763 79),Z1543,Z2342,Z3441⟩,⟨Z980,Z1728,(R Z2482 u128 128),Z3668⟩⟩,⟨⟨⟨Z173,Z4054,Z173,Z173⟩,Z1199,(R u101 Z1939 101),(R u120 Z2793 120)⟩,⟨Z512,(R Z1441 u76 76),Z2183,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z807 79),(R Z1576 u15 15),Z2367,Z3500⟩,⟨(R (R Z1015 u28 28) u148 148),Z1765,(R (R Z2562 u58 58) u178 178),Z3767⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3895 u12 12) u76 76),Z35,Z35⟩,(R u21 Z1081 21),(R Z1814 u97 97),Z2639⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4112,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u57 Z1242 57),(R u101 Z2000 101),(R u120 Z2889 120)⟩,⟨Z651,Z1506,Z2260,Z3321⟩,⟨Z921,Z1601,(R Z2406 u15 15),Z3598⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3938 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1129,Z1866,Z2663⟩,⟨⟨Z404,Z4152,Z404,Z404⟩,Z1325,(R u120 Z2047 120),(R u122 (R u121 Z2974 121) 122)⟩,⟨(R Z695 u142 142),Z1526,(R u101 Z2304 101),Z3384⟩,⟨Z954,Z1653,(R u79 Z2427 79),Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4022,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1168 85),(R u37 Z1908 37),(R u120 Z2690 120)⟩,⟨Z476,(R (R Z1390 u89 89) u123 123),Z2117,(R u57 Z3118 57)⟩,⟨(R u79 Z775 79),Z1550,Z2346,Z3449⟩,⟨(R Z988 u81 81),(R Z1735 u33 33),(R Z2486 u128 128),Z3694⟩⟩,⟨⟨⟨Z180,Z4058,Z180,Z180⟩,Z1214,Z1958,Z2806⟩,⟨(R (R Z534 u12 12) u15 15),Z1447,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3231⟩,⟨Z817,Z1580,Z2371,Z3506⟩,⟨Z1038,Z1773,(R (R Z2567 u58 58) u178 178),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z3918 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1085 21),Z1821,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u79 Z343 79),Z4117,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u57 Z1254 57),Z2020,(R u120 Z2908 120)⟩,⟨(R Z669 u69 69),Z1512,(R Z2272 u76 76),Z3326⟩,⟨Z925,Z1614,(R u79 Z2412 79),Z3604⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3946,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1140 21),Z1870,(R u120 Z2674 120)⟩,⟨(R u1 Z414 1),Z1353,(R u120 Z2051 120),(R u122 (R u121 Z2978 121) 122)⟩,⟨Z721,Z1532,Z2330,Z3417⟩,⟨(R Z962 u17 17),(R Z1657 u128 128),Z2439,Z3645⟩⟩,⟨⟨⟨Z147,Z4034,Z147,Z147⟩,Z1180,(R u37 Z1913 37),Z2753⟩,⟨(R Z480 u12 12),Z1422,Z2135,Z3166⟩,⟨Z792,Z1557,Z2351,Z3473⟩,⟨Z995,Z1753,Z2541,Z3746⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4068,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u120 Z1218 120),(R u37 Z1969 37),(R (R Z2827 u53 53) u56 56)⟩,⟨Z554,(R u21 Z1458 21),(R (R Z2217 u105 105) u123 123),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z894,(R u79 Z1585 79),Z2377,Z3522⟩,⟨(R u21 Z1044 21),Z1785,Z2600,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1062 85),Z1797,Z2613⟩,⟨⟨Z290,Z4076,Z290,Z290⟩,(R u120 Z1223 120),(R u37 Z1974 37),(R u120 Z2839 120)⟩,⟨(R (R Z639 u5 5) u15 15),(R u85 Z1481 85),(R (R Z2222 u105 105) u123 123),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z900,(R u79 Z1591 79),Z2385,Z3547⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3928 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1107 85),(R (R Z1840 u44 44) u164 164),Z2650⟩,⟨⟨(R Z374 u136 136),Z4126,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1296,(R Z2034 u56 56),(R u57 Z2924 57)⟩,⟨Z681,Z1517,(R u37 Z2278 37),Z3353⟩,⟨Z936,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u79 Z2417 79),Z3611⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3953,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1145 21),(R u101 Z1889 101),(R u120 Z2680 120)⟩,⟨(R Z429 u137 137),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u120 Z2057 120),Z3052⟩,⟨(R u79 Z754 79),Z1540,Z2339,Z3427⟩,⟨Z971,Z1725,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3663⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4049,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1193,(R u101 Z1936 101),(R u120 Z2790 120)⟩,⟨Z503,Z1431,(R Z2165 u105 105),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z800 u12 12) u15 15),Z1571,Z2362,Z3495⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z1761 u97 97),Z2553,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3870,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1077 21),Z1801,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z295 u69 69),Z4104,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u120 Z1227 120),(R u101 Z1995 101),Z2850⟩,⟨(R u79 Z645 79),Z1501,Z2254,Z3318⟩,⟨(R Z906 u17 17),Z1597,Z2394,Z3557⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3932 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1111 85),Z1857,Z2657⟩,⟨⟨Z385,Z4141,Z385,Z385⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2044,(R u57 Z2928 57)⟩,⟨Z688,Z1521,(R u37 Z2290 37),Z3375⟩,⟨Z944,Z1643,(R u79 Z2424 79),Z3633⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3960,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1159 85),Z1905,(R u120 Z2685 120)⟩,⟨Z465,Z1375,(R u57 Z2076 57),(R u57 Z3111 57)⟩,⟨(R u79 Z772 79),Z1545,Z2343,Z3443⟩,⟨Z982,Z1729,Z2483,Z3670⟩⟩,⟨⟨⟨Z174,Z4055,Z174,Z174⟩,(R Z1205 u56 56),(R u101 Z1940 101),(R u120 Z2794 120)⟩,⟨Z528,(R Z1443 u76 76),Z2185,(R (R Z3208 u125 125) u128 128)⟩,⟨(R u79 Z811 79),(R Z1577 u15 15),Z2368,Z3501⟩,⟨Z1016,Z1770,(R (R Z2563 u58 58) u178 178),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3908,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1082 21),(R Z1817 u97 97),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u79 Z331 79),Z4114,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u57 Z1245 57),Z2009,(R u120 Z2897 120)⟩,⟨Z654,Z1507,Z2263,Z3322⟩,⟨Z922,Z1606,(R Z2408 u15 15),Z3601⟩⟩,⟨⟨⟨Z87,(R (R Z3939 u12 12) u76 76),Z87,Z87⟩,(R u21 Z1130 21),Z1867,Z2667⟩,⟨⟨Z405,Z4153,Z405,Z405⟩,(R Z1335 u89 89),Z2048,(R u122 (R u121 Z2975 121) 122)⟩,⟨Z718,Z1527,(R u101 Z2311 101),Z3385⟩,⟨Z956,(R Z1654 u128 128),(R u79 Z2428 79),Z3641⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4026,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1169 85),(R u37 Z1910 37),(R u120 Z2691 120)⟩,⟨Z477,(R (R Z1391 u89 89) u123 123),Z2122,(R u57 Z3124 57)⟩,⟨(R u79 Z776 79),Z1551,Z2347,Z3469⟩,⟨Z989,(R Z1737 u33 33),(R Z2487 u128 128),Z3696⟩⟩,⟨⟨⟨Z183,Z4063,Z183,Z183⟩,(R u120 Z1215 120),(R u37 Z1959 37),Z2823⟩,⟨(R (R Z537 u12 12) u15 15),(R u21 Z1449 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z818,(R u79 Z1582 79),Z2373,Z3517⟩,⟨Z1039,Z1774,(R Z2590 u113 113),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z3922 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1103 85),Z1822,(R Z2645 u123 123)⟩,⟨⟨(R u79 Z344 79),Z4122,(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1256 u17 17),Z2022,(R (R u120 Z2909 120) u128 128)⟩,⟨Z671,Z1513,(R Z2273 u76 76),Z3327⟩,⟨Z926,Z1620,Z2413,Z3606⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3949,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1141 21),(R u37 Z1873 37),Z2676⟩,⟨(R u1 Z415 1),Z1355,(R u120 Z2053 120),(R u122 (R u121 Z2979 121) 122)⟩,⟨Z722,Z1536,Z2332,Z3418⟩,⟨Z967,(R Z1658 u128 128),Z2444,Z3647⟩⟩,⟨⟨⟨Z148,Z4041,Z148,Z148⟩,Z1182,(R u37 Z1914 37),Z2770⟩,⟨(R Z481 u12 12),Z1424,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3167⟩,⟨Z793,Z1558,Z2353,Z3475⟩,⟨Z996,Z1754,Z2545,Z3749⟩⟩,⟨⟨⟨Z284,Z4069,Z284,Z284⟩,Z1219,(R u37 Z1970 37),(R (R Z2829 u53 53) u56 56)⟩,⟨(R u79 Z555 79),(R u21 Z1461 21),(R Z2218 u105 105),(R (R Z3237 u59 59) u191 191)⟩,⟨Z896,Z1586,Z2378,Z3524⟩,⟨(R u21 Z1046 21),(R Z1787 u33 33),Z2604,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3865,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1066 85),Z1798,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z291,Z4077,Z291,Z291⟩,(R u120 Z1224 120),(R Z1983 u167 167),(R u120 Z2840 120)⟩,⟨(R (R Z640 u5 5) u15 15),(R u85 Z1487 85),Z2250,(R (R Z3261 u125 125) u128 128)⟩,⟨Z901,Z1592,Z2387,Z3548⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3929 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1108 85),(R (R Z1842 u44 44) u164 164),Z2651⟩,⟨⟨(R Z375 u136 136),Z4133,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1305,(R Z2035 u56 56),(R u57 Z2925 57)⟩,⟨Z683,Z1518,(R u37 Z2284 37),Z3357⟩,⟨Z941,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u79 Z2418 79),Z3612⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3954,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1154 u151 151),(R u101 Z1891 101),Z2681⟩,⟨(R u65 Z434 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u57 Z2067 57),(R u122 Z3094 122)⟩,⟨(R u79 Z756 79),Z1541,Z2340,Z3428⟩,⟨Z972,Z1726,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3665⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4050,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1194,(R u101 Z1937 101),(R u120 Z2791 120)⟩,⟨Z504,Z1433,Z2170,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z805 79),(R Z1574 u15 15),Z2365,Z3496⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z1762 u97 97),Z2557,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3871,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1078 21),Z1808,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R Z296 u69 69),Z4106,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1228 120),(R u101 Z1996 101),(R Z2858 u117 117)⟩,⟨(R u79 Z647 79),Z1503,Z2255,Z3319⟩,⟨(R Z908 u17 17),(R u79 Z1598 79),Z2399,Z3560⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3933 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1112 85),Z1862,Z2661⟩,⟨⟨Z401,Z4146,Z401,Z401⟩,(R (R Z1313 u58 58) u154 154),(R u120 Z2045 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z690,Z1524,(R u37 Z2291 37),Z3376⟩,⟨Z945,Z1644,Z2425,Z3635⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4018,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1166 85),(R u37 Z1906 37),(R u120 Z2686 120)⟩,⟨Z466,(R Z1388 u89 89),(R u57 Z2080 57),(R u57 Z3112 57)⟩,⟨(R u79 Z773 79),Z1546,Z2344,Z3446⟩,⟨(R Z983 u81 81),Z1732,(R Z2484 u128 128),Z3689⟩⟩,⟨⟨⟨Z177,Z4056,Z177,Z177⟩,(R Z1206 u56 56),(R u101 Z1941 101),(R u120 Z2795 120)⟩,⟨Z532,(R Z1444 u76 76),Z2188,Z3211⟩,⟨(R u79 Z812 79),(R Z1578 u15 15),Z2369,Z3503⟩,⟨Z1017,Z1771,(R (R Z2565 u58 58) u178 178),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3910,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1083 21),Z1818,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u79 Z334 79),Z4115,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u57 Z1248 57),Z2011,(R (R u120 Z2906 120) u128 128)⟩,⟨(R u79 Z656 79),Z1510,Z2266,Z3323⟩,⟨Z923,Z1608,Z2409,Z3602⟩⟩,⟨⟨⟨Z88,Z3944,Z88,Z88⟩,(R u21 Z1131 21),Z1868,(R Z2669 u56 56)⟩,⟨⟨Z406,Z4167,Z406,Z406⟩,Z1341,(R u120 Z2049 120),(R u122 (R u121 Z2976 121) 122)⟩,⟨Z719,Z1529,(R (R Z2325 u105 105) u125 125),Z3412⟩,⟨(R Z957 u17 17),(R Z1655 u128 128),Z2435,Z3642⟩⟩,⟨⟨⟨Z139,Z4027,Z139,Z139⟩,(R u85 Z1170 85),(R u37 Z1911 37),(R u120 Z2692 120)⟩,⟨Z478,(R (R Z1393 u89 89) u123 123),Z2124,(R Z3129 u53 53)⟩,⟨Z777,Z1553,Z2348,Z3470⟩,⟨Z990,Z1749,(R u57 Z2490 57),Z3742⟩⟩,⟨⟨⟨Z186,Z4064,Z186,Z186⟩,Z1216,(R u37 Z1960 37),Z2824⟩,⟨(R u79 Z550 79),(R u21 Z1452 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z819,Z1583,Z2375,Z3519⟩,⟨Z1040,Z1775,Z2594,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z3923 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1104 85),Z1830,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z349 u69 69),Z4123,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1288,Z2026,(R (R u120 Z2910 120) u128 128)⟩,⟨Z674,Z1514,(R Z2274 u76 76),Z3328⟩,⟨Z927,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2414,Z3608⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3950,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1142 21),(R u37 Z1875 37),Z2677⟩,⟨(R u1 Z417 1),Z1358,(R u120 Z2054 120),(R u122 (R u121 Z2980 121) 122)⟩,⟨Z723,Z1537,Z2333,Z3420⟩,⟨Z968,Z1712,Z2450,Z3649⟩⟩,⟨⟨⟨Z151,Z4042,Z151,Z151⟩,Z1187,(R u101 Z1932 101),Z2771⟩,⟨Z491,Z1425,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3168⟩,⟨Z797,Z1560,Z2356,Z3488⟩,⟨Z1001,Z1755,Z2547,Z3752⟩⟩,⟨⟨⟨Z285,Z4070,Z285,Z285⟩,Z1220,(R u37 Z1971 37),(R (R Z2830 u53 53) u56 56)⟩,⟨(R u79 Z556 79),(R u21 Z1462 21),(R (R Z2219 u105 105) u123 123),Z3257⟩,⟨Z897,(R u79 Z1587 79),Z2381,Z3525⟩,⟨(R u21 Z1050 21),(R Z1788 u33 33),Z2606,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3866,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1799,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z293,Z4078,Z293,Z293⟩,Z1225,(R u101 Z1985 101),(R u120 Z2841 120)⟩,⟨(R (R Z642 u5 5) u15 15),(R (R Z1496 u89 89) u125 125),Z2251,(R (R Z3263 u123 123) u125 125)⟩,⟨Z903,(R u79 Z1595 79),Z2388,Z3551⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3930 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1109 85),(R (R Z1843 u44 44) u164 164),Z2655⟩,⟨⟨(R Z376 u136 136),Z4134,(R Z376 u136 136),(R Z376 u136 136)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2042,(R u57 Z2926 57)⟩,⟨Z684,Z1519,(R u37 Z2285 37),Z3359⟩,⟨Z942,Z1635,Z2420,Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3958,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1156 85),(R u101 Z1895 101),Z2682⟩,⟨(R (R Z455 u89 89) u105 105),Z1372,(R u57 Z2070 57),(R (R Z3103 u123 123) u128 128)⟩,⟨(R u79 Z757 79),Z1542,Z2341,Z3430⟩,⟨Z979,Z1727,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3666⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4053,(R Z165 u12 12),(R Z165 u12 12)⟩,Z1196,(R u101 Z1938 101),(R u120 Z2792 120)⟩,⟨(R Z506 u76 76),Z1438,Z2181,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u79 Z806 79),Z1575,Z2366,Z3498⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z1763 u97 97),Z2560,Z3765⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3872,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1080 21),(R Z1813 u97 97),Z2630⟩,⟨⟨(R Z298 u69 69),Z4107,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1239 57),(R u101 Z1997 101),(R u120 Z2888 120)⟩,⟨(R u79 Z648 79),Z1504,Z2257,Z3320⟩,⟨Z920,(R u79 Z1599 79),(R Z2404 u15 15),Z3561⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3937 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1128,Z1865,Z2662⟩,⟨⟨Z403,Z4147,Z403,Z403⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2046,(R u122 (R u121 Z2973 121) 122)⟩,⟨(R Z692 u142 142),Z1525,(R Z2299 u173 173),Z3380⟩,⟨Z946,Z1646,(R u79 Z2426 79),Z3637⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4019,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1167 85),(R u37 Z1907 37),Z2689⟩,⟨Z469,(R (R Z1389 u89 89) u123 123),(R u57 Z2083 57),(R u57 Z3117 57)⟩,⟨(R u79 Z774 79),Z1548,Z2345,Z3447⟩,⟨(R Z985 u81 81),(R Z1734 u33 33),(R Z2485 u128 128),Z3690⟩⟩,⟨⟨⟨Z179,Z4057,Z179,Z179⟩,Z1213,Z1957,(R Z2804 u117 117)⟩,⟨(R (R Z533 u12 12) u15 15),(R Z1446 u76 76),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3227⟩,⟨(R u79 Z813 79),(R Z1579 u15 15),Z2370,Z3505⟩,⟨Z1037,Z1772,(R (R Z2566 u58 58) u178 178),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3911,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1084 21),Z1819,(R Z2643 u113 113)⟩,⟨⟨(R u79 Z335 79),Z4116,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u57 Z1251 57),Z2016,(R (R u120 Z2907 120) u128 128)⟩,⟨(R u79 Z660 79),Z1511,(R Z2271 u76 76),Z3325⟩,⟨Z924,Z1609,Z2411,Z3603⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3945,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1133 21),Z1869,(R Z2670 u56 56)⟩,⟨(R u1 Z408 1),Z1352,Z2050,(R u122 (R u121 Z2977 121) 122)⟩,⟨Z720,Z1530,Z2329,Z3415⟩,⟨(R Z959 u17 17),(R Z1656 u128 128),Z2437,Z3644⟩⟩,⟨⟨⟨Z141,Z4033,Z141,Z141⟩,(R u85 Z1171 85),(R u37 Z1912 37),Z2693⟩,⟨Z479,Z1421,Z2126,Z3158⟩,⟨Z791,Z1554,Z2349,Z3471⟩,⟨Z992,Z1750,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3745⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4067,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u120 Z1217 120),(R u37 Z1961 37),Z2826⟩,⟨(R u79 Z551 79),(R u21 Z1456 21),Z2201,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z883,Z1584,Z2376,Z3521⟩,⟨Z1041,Z1782,Z2595,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z3924 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1105 85),Z1831,Z2647⟩,⟨⟨Z353,Z4124,Z353,Z353⟩,Z1293,Z2029,(R (R u120 Z2911 120) u128 128)⟩,⟨Z677,Z1515,(R Z2275 u76 76),Z3351⟩,⟨(R Z930 u81 81),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u79 Z2415 79),Z3609⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3951,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1143 21),(R u37 Z1879 37),(R u120 Z2678 120)⟩,⟨(R u1 Z420 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2055,(R u122 (R u121 Z2981 121) 122)⟩,⟨(R u79 Z751 79),Z1538,Z2335,Z3424⟩,⟨Z969,Z1723,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3651⟩⟩,⟨⟨⟨Z157,Z4043,Z157,Z157⟩,Z1188,(R u101 Z1933 101),(R (R Z2776 u53 53) u56 56)⟩,⟨Z492,Z1427,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3178⟩,⟨(R (R Z798 u12 12) u15 15),Z1562,Z2358,Z3489⟩,⟨Z1005,Z1756,Z2548,Z3753⟩⟩,⟨⟨⟨Z287,Z4071,Z287,Z287⟩,(R u120 Z1221 120),(R u37 Z1972 37),(R u120 Z2837 120)⟩,⟨(R u79 Z557 79),(R Z1470 u157 157),(R (R Z2220 u105 105) u123 123),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z898,Z1588,Z2382,Z3545⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1791 u33 33),Z2607,Z3824⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
