import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2691348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1245208) (lf 57349) (lf 57349)) (lf 99517413531813) (lf 106115691421857) (lf 132507057823917)) (node (node (lf 92919001325701) (lf 138552693194836) (lf 92919001325701) (lf 92919001325701)) (lf 7315267629) (lf 4058707078566841466894) (lf 1007707)) (node (lf 14295408787) (lf 97318390276241) (lf 1117015867454570708) (lf 3293461)) (node (lf 14698111123) (lf 9150449853405299277976) (lf 141302345490649) (lf 3227975))) (node (node (node (lf 4630683653) (lf 125355600674856) (lf 4630683653) (lf 4630683653)) (lf 56628540203047) (lf 125358017388676) (lf 13503521126143398363182)) (node (node (lf 9731956871) (lf 131956831289446) (lf 9731956871) (lf 9731956871)) (lf 1433647) (lf 62128917192721) (lf 8255168575)) (node (lf 47832446984211) (lf 3959840787) (lf 68725718605909) (lf 3293473)) (node (lf 12819062935) (lf 68723570860085) (lf 59380406698052) (lf 3293523))) (node (node (node (lf 4764803079) (lf 1490998) (lf 4764803079) (lf 4764803079)) (lf 1035923583082487942) (lf 181425459019852) (lf 141303419363505)) (node (lf 97316511015053) (lf 11745419407) (lf 12470404365078758055954) (lf 141303419248833)) (node (lf 118209782145171) (lf 34088551858214) (lf 15101305045) (lf 3244331)) (node (lf 1297089473536073752) (lf 12953559213) (lf 130857454854342) (lf 3342691))) (node (node (node (lf 7305658333200028598407) (lf 136352327729216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 6789194545579406164104) (lf 15906513101) (lf 2040021)) (node (lf 84672462880915) (lf 62126769446957) (lf 51682885550102) (lf 3211529)) (node (lf 119307280507017) (lf 106115288719513) (lf 123710025195735) (lf 3277117)) (node (lf 15100813457) (lf 12953575611) (lf 1117020816129425576) (lf 92368640737296)))) (node (node (node (node (lf 1106053) (lf 125354526933016) (lf 1106053) (lf 1106053)) (lf 99517413499013) (lf 9445602264933595545776) (lf 139104127590573)) (node (node (lf 1155085) (lf 131955757547606) (lf 1155085) (lf 1155085)) (lf 4094009357) (lf 16040714439) (lf 68727732019261)) (node (lf 99516071190661) (lf 132503030833297) (lf 1117015867454554264) (lf 3277079)) (node (lf 12684845197) (lf 8254890043) (lf 8302034753247350751392) (lf 3195211))) (node (node (node (lf 11074084997) (lf 138549740404776) (lf 11074084997) (lf 11074084997)) (lf 10847144907794660253702) (lf 1468229559387799623) (lf 131407143362735)) (node (node (lf 13892722831) (lf 138554572243056) (lf 13892722831) (lf 13892722831)) (lf 7449485359) (lf 123709085573265) (lf 8188051518)) (node (lf 10256777044238822162438) (lf 29140480991253) (lf 68725718556749) (lf 3227941)) (node (lf 855771900466610318) (lf 68723570810925) (lf 1062977070777794724) (lf 3277149))) (node (node (node (lf 4764917767) (lf 125356540198966) (lf 4764917767) (lf 4764917767)) (lf 22542605918217) (lf 1679437) (lf 9445818464107210014896)) (node (lf 7674638256168252850312) (lf 8781505959783715618958) (lf 51132995510293) (lf 1157561459784024256)) (node (lf 118209782145159) (lf 105015777091735) (lf 14832804045) (lf 3178801)) (node (lf 1581217) (lf 16980091061) (lf 130857387475110) (lf 3309933))) (node (node (node (lf 22541666164743) (lf 1835104) (lf 22541666164743) (lf 22541666164743)) (lf 8560118009301034123400) (lf 15906480269) (lf 2072757)) (node (lf 46732801122323) (lf 62126769446929) (lf 122060287959190) (lf 3178765)) (node (lf 7969822190145161576596) (lf 136901614297241) (lf 15101321423) (lf 3244351)) (node (lf 1351717) (lf 12819325111) (lf 62129722662989) (lf 116557896908816)))) (node (node (node (node (lf 1089541) (lf 138548666662936) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 9445602263833815416992) (lf 7584211047)) (node (node (lf 11611021453) (lf 126458870415456) (lf 11611021453) (lf 11611021453)) (lf 11879686285) (lf 8781650092566125265038) (lf 68727664902204)) (node (lf 14295408773) (lf 132504104607889) (lf 6376087635) (lf 3195163)) (node (lf 990895282853200020) (lf 3959840795) (lf 9445746396616225063072) (lf 3342667))) (node (node (node (lf 13221601413) (lf 116560312827956) (lf 13221601413) (lf 13221601413)) (lf 127005338443943) (lf 118211393151111) (lf 62129856946257)) (node (lf 26940249612301) (lf 4228243471) (lf 132505178579089) (lf 141304224751841)) (node (lf 10268893319) (lf 29140413874196) (lf 12839492372788973043788) (lf 3162407)) (node (lf 999903581619536014) (lf 106115557187765) (lf 56631493189671) (lf 3244383))) (node (node (node (lf 11208302727) (lf 138550679928886) (lf 11208302727) (lf 11208302727)) (lf 22542538801160) (lf 6241755205) (lf 1007699)) (node (lf 1812111379) (lf 62125695688745) (lf 414377900465750036) (lf 3227907)) (node (lf 13745439023113) (lf 104465954168982) (lf 53332690034775) (lf 3326257)) (node (lf 15100813465) (lf 4362592315) (lf 136905372803303) (lf 3244399))) (node (node (node (lf 9739988966106397196292) (lf 2031736) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 483375) (lf 6376005711) (lf 2039929)) (node (lf 46732801122309) (lf 91882494649641645491191824) (lf 136903762043093) (lf 3293453)) (node (lf 155035032051730) (lf 101716973658265) (lf 53332690051153) (lf 3178821)) (node (lf 55528894308389) (lf 35738356260913) (lf 68726792429645) (lf 126453501706256)))) (node (node (node (node (lf 1409392645) (lf 1376296) (lf 1409392645) (lf 1409392645)) (lf 30239321546759) (lf 55531042021381) (lf 7584210991)) (node (node (lf 13758734477) (lf 126459138850916) (lf 13758734477) (lf 13758734477)) (lf 12684992653) (lf 62127843434513) (lf 68726725247036)) (node (lf 47830433718291) (lf 3959857203) (lf 122060556427418) (lf 3326235)) (node (lf 14966595739) (lf 104466222637210) (lf 59930162520133) (lf 3342673))) (node (node (node (lf 1105927) (lf 126455917625396) (lf 1105927) (lf 1105927)) (lf 100617059360903) (lf 126457663250566) (lf 62129789829200)) (node (lf 1771031555610981269512) (lf 12819243183) (lf 6107603027) (lf 141304224555201)) (node (lf 118207768879239) (lf 34638307680295) (lf 15101305051) (lf 3309863)) (node (lf 53330676293657) (lf 16980091067) (lf 56631426072614) (lf 3162467))) (node (node (node (lf 13355835527) (lf 123158187999296) (lf 13355835527) (lf 13355835527)) (lf 101716168335497) (lf 6241755149) (lf 679987)) (node (lf 3422740499) (lf 35737416605737) (lf 52232641372183) (lf 3318163)) (node (lf 13745371906056) (lf 101717107974313) (lf 6510338127) (lf 3309875)) (node (lf 10805780625) (lf 4228341815) (lf 132506789388457) (lf 3252619))) (node (node (node (lf 92918464454791) (lf 125358553464916) (lf 92918464454791) (lf 92918464454791)) (lf 12483674284) (lf 5302181903) (lf 1153058409375531192)) (node (lf 10268876947) (lf 106114751783057) (lf 136903762043033) (lf 3293455)) (node (lf 1532059) (lf 136901614182553) (lf 53332622934096) (lf 3293509)) (node (lf 55528894275589) (lf 35738289143856) (lf 13429788193594314162220) (lf 92369177608216))))) (node (node (node (node (node (lf 155653) (lf 116558433779736) (lf 155653) (lf 155653)) (lf 125905692598437) (lf 141300197744829) (lf 139104396091597)) (node (node (lf 92919001391241) (lf 123159664394326) (lf 92919001391241) (lf 92919001391241)) (lf 4094009381) (lf 14027448519) (lf 1007675)) (node (lf 10268876933) (lf 132503030833321) (lf 1008925627905638552) (lf 3326229)) (node (lf 14698373275) (lf 1531963) (lf 141302345474265) (lf 3293511))) (node (node (node (lf 4630814725) (lf 126455112319016) (lf 4630814725) (lf 4630814725)) (lf 56628540137479) (lf 1630279) (lf 132507192058063)) (node (node (lf 96216999387271) (lf 136354877866086) (lf 96216999387271) (lf 96216999387271)) (lf 3288719399) (lf 12396644407632502292496) (lf 7449862207)) (node (lf 47832446984199) (lf 11289668611578937106450) (lf 53332555767885) (lf 3326241)) (node (lf 14966546583) (lf 35738221977645) (lf 59380406698020) (lf 3178845))) (node (node (node (lf 1543626759) (lf 116560447045686) (lf 1543626759) (lf 1543626759)) (lf 1035927981531652230) (lf 1695949) (lf 141303419347177)) (node (lf 6493974569610265067656) (lf 16040452263) (lf 1744981) (lf 1157563659344281824)) (node (lf 12282159239) (lf 34088551858198) (lf 139103322218701) (lf 3260715)) (node (lf 1297089473536073744) (lf 139101174472877) (lf 130857454854310) (lf 3178861))) (node (node (node (lf 1122313) (lf 138551351017536) (lf 1122313) (lf 1122313)) (lf 8560118009301034123428) (lf 13758931085) (lf 2039989)) (node (lf 1220629) (lf 35737416572945) (lf 122609976533143) (lf 3227913)) (node (lf 119307280490633) (lf 136902151184567) (lf 15101321435) (lf 3309885)) (node (lf 15101075617) (lf 106115691372719) (lf 1117024664621449384) (lf 98965710602256)))) (node (node (node (node (lf 1204357) (lf 126454038577176) (lf 1204357) (lf 1204357)) (lf 125906229502117) (lf 9445602264933595545760) (lf 1080994217999302828)) (node (node (lf 1206988890464952324) (lf 136353804124246) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 7315365933) (lf 13893165199) (lf 68727731888189)) (node (lf 117108257235077) (lf 106114751733905) (lf 6376104027) (lf 3293463)) (node (lf 14832328845) (lf 4228341811) (lf 9445746397716005191840) (lf 3244363))) (node (node (node (lf 13221568645) (lf 100067638165556) (lf 13221568645) (lf 13221568645)) (lf 10847144912193109417990) (lf 1468220762757849094) (lf 131957436235950)) (node (node (lf 113811198713999) (lf 138555109113976) (lf 113811198713999) (lf 113811198713999)) (lf 4228243495) (lf 132505178595473) (lf 67077592039486)) (node (lf 10268893331) (lf 33538661720085) (lf 12839366271999406669900) (lf 3260709)) (node (lf 999887088542466190) (lf 11658630518499585720364) (lf 1892455) (lf 3293533))) (node (node (node (lf 4765048839) (lf 126456051843126) (lf 4765048839) (lf 4765048839)) (lf 26940786663433) (lf 5436448837) (lf 9445818464107209818288)) (node (lf 7674638256168252833928) (lf 1450033) (lf 50583239802948) (lf 3162371)) (node (lf 7896026202252887867526) (lf 101717107859607) (lf 16980353237) (lf 3211569)) (node (lf 1843361) (lf 16980091053) (lf 132506789404901) (lf 3342701))) (node (node (node (lf 13745036271621) (lf 1867876) (lf 13745036271621) (lf 13745036271621)) (lf 8560118009301034107016) (lf 8707854109071898083468) (lf 1876181)) (node (lf 29138736029701) (lf 91880723694654925561987088) (lf 118761685827734) (lf 3195149)) (node (lf 7969822186296669536392) (lf 106115288703145) (lf 14967070935) (lf 3309887)) (node (lf 29140078370853) (lf 12819292335) (lf 62129722662957) (lf 117657408552976)))) (node (node (node (node (lf 1409359877) (lf 98967321215016) (lf 1409359877) (lf 1409359877)) (lf 30239724216359) (lf 1613893) (lf 62129856897103)) (node (node (lf 13758505101) (lf 131956428636256) (lf 13758505101) (lf 13758505101)) (lf 15906250925) (lf 1712209) (lf 68727664771132)) (node (lf 14295670933) (lf 8855301943827497320616) (lf 8255168603) (lf 3244315)) (node (lf 990895282853200012) (lf 4501284810151336230938) (lf 6913040483) (lf 3211601))) (node (node (node (lf 11074183301) (lf 117659824472116) (lf 11074183301) (lf 11074183301)) (lf 100616656707719) (lf 127007486173319) (lf 62129856946225)) (node (lf 26940249612297) (lf 7449600047) (lf 132506252353681) (lf 141304224751809)) (node (lf 12282175639) (lf 32988905898004) (lf 12839492374438441812044) (lf 3211559)) (node (lf 1318945) (lf 12953559227) (lf 61029808136231) (lf 3293535))) (node (node (node (lf 13355786375) (lf 1572928) (lf 13355786375) (lf 13355786375)) (lf 26391030841352) (lf 7315497029) (lf 1007667)) (node (lf 3422724115) (lf 35737416622097) (lf 50583239688212) (lf 3252619)) (node (lf 18143619768329) (lf 101167352037526) (lf 6510338139) (lf 3162419)) (node (lf 12953329809) (lf 35738356211759) (lf 132506789404841) (lf 3285391))) (node (node (node (lf 9740061023700435124228) (lf 2064508) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 163831125229612) (lf 7449747535) (lf 17249018073)) (node (lf 10182836929063844724740) (lf 106114751783081) (lf 119311441764505) (lf 3162383)) (node (lf 155037179535378) (lf 106115288604825) (lf 53332690051105) (lf 3195205)) (node (lf 55528088969221) (lf 35738356260897) (lf 68726792429613) (lf 131951059927056)))) (node (node (node (node (lf 2483134469) (lf 116559507521576) (lf 2483134469) (lf 2483134469)) (lf 56628540153895) (lf 1459212463857246212) (lf 7449927759)) (node (node (lf 918828891648401540) (lf 131956697071716) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906349229) (lf 62128917192781) (lf 1153060608667254972)) (node (lf 30238247673863) (lf 3557187603) (lf 1810525) (lf 3178785)) (node (lf 14966595735) (lf 1548349) (lf 59930162520101) (lf 3162451))) (node (node (node (lf 1006706695) (lf 131953475846196) (lf 1006706695) (lf 1006706695)) (lf 127005875364007) (lf 647245) (lf 62129789829168)) (node (lf 2951623176328392572936) (lf 11879702671) (lf 5704933395) (lf 141303956250849)) (node (lf 118209782161559) (lf 34638307680279) (lf 14832853205) (lf 3326247)) (node (lf 53330676293649) (lf 106115557138605) (lf 60480052314150) (lf 3195235))) (node (node (node (lf 11208417415) (lf 125357211287616) (lf 11208417415) (lf 11208417415)) (lf 97318121808009) (lf 3984911095072614285324) (lf 67076786634802)) (node (lf 5570224147) (lf 26941055115281) (lf 51682885648454) (lf 3326211)) (node (lf 17593863946248) (lf 101717107974297) (lf 6376087639) (lf 3326259)) (node (lf 12953329817) (lf 4228309039) (lf 136904835899561) (lf 3187075))) (node (node (node (lf 92919001325703) (lf 126458065109076) (lf 92919001325703) (lf 92919001325703)) (lf 1417261) (lf 7449862223) (lf 1024123)) (node (lf 99516071190675) (lf 132504104607919) (lf 136904298930389) (lf 3178773)) (node (lf 1794203) (lf 7084382990303170461848) (lf 53332622934048) (lf 3342661)) (node (lf 10773132750418941878276) (lf 35738289143840) (lf 13429788191944442740780) (lf 98966247473176))))) (node (node (node (node (node (lf 155655) (lf 117657945423896) (lf 155655) (lf 155655)) (lf 99517145063557) (lf 141300197728441) (lf 139104396091565)) (node (node (lf 756683911430455428) (lf 125358687682646) (lf 756683911430455428) (lf 756683911430455428)) (lf 3020201997) (lf 14966989007) (lf 2072701)) (node (lf 12147957909) (lf 106114751766673) (lf 1117012018962530456) (lf 3211543)) (node (lf 10403094669) (lf 4228358203) (lf 141302345441489) (lf 3342663))) (node (node (node (lf 2508919334607006007301) (lf 131952670539816) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 10846928735012546469894) (lf 56630687948871) (lf 132507192058031)) (node (node (lf 113809185431687) (lf 138553901154406) (lf 113809185431687) (lf 113809185431687)) (lf 4228259887) (lf 12396716465226540220432) (lf 8188182622)) (node (lf 10256632912558071889926) (lf 1482805) (lf 68725987057749) (lf 3178789)) (node (lf 12819062927) (lf 68723839311925) (lf 55531914428452) (lf 3195229))) (node (node (node (lf 2617368583) (lf 117659958689846) (lf 2617368583) (lf 2617368583)) (lf 1384489) (lf 1794255) (lf 132507057660081)) (node (lf 7674566190327676371080) (lf 12819226767) (lf 51132995625029) (lf 1157563659344281792)) (node (lf 14429642887) (lf 30239925518358) (lf 15101305037) (lf 3309867)) (node (lf 1319065) (lf 16980123837) (lf 1071984270166769830) (lf 3195245))) (node (node (node (lf 13745036271623) (lf 1736788) (lf 13745036271623) (lf 13745036271623)) (lf 8560081976655523119240) (lf 15906611405) (lf 2072805)) (node (lf 29138736029715) (lf 62126769446953) (lf 122060287959238) (lf 3293449)) (node (lf 6789122479188201341064) (lf 101717107875993) (lf 123710025162959) (lf 3326269)) (node (lf 123708011454617) (lf 12953575607) (lf 1941613) (lf 100065222246416)))) (node (node (node (node (lf 1204359) (lf 131951596797976) (lf 1204359) (lf 1204359)) (lf 1026915284316102788) (lf 9445602264933595480224) (lf 1135037413527748780)) (node (node (lf 1207006484530044932) (lf 138552827412566) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 3984766962290204639244) (lf 16040845519) (lf 68726792364093)) (node (lf 117110136316053) (lf 132504104607913) (lf 6241869907) (lf 3326231)) (node (lf 846764701211852940) (lf 4228341787) (lf 9445746397716005126304) (lf 3260747))) (node (node (node (lf 10000375941) (lf 105565196386356) (lf 10000375941) (lf 10000375941)) (lf 100617059377319) (lf 1468229558850871302) (lf 131957436039342)) (node (lf 13892968591) (lf 3154436111) (lf 132506252353741) (lf 7382745150)) (node (lf 100615582834835) (lf 32988906012708) (lf 12839492374438441861204) (lf 3309861)) (node (lf 999903581619568790) (lf 11658900736126696767532) (lf 61029808365639) (lf 3342685))) (node (node (node (lf 2582715319200744800263) (lf 131953610063926) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 26940786647049) (lf 6241787981) (lf 9445818464106941382832)) (node (lf 1204243) (lf 35737416622121) (lf 50583239802900) (lf 3187075)) (node (lf 1253401) (lf 855785096552431766) (lf 16980353229) (lf 3260721)) (node (lf 10805780625) (lf 1564735) (lf 136904835916005) (lf 3162479))) (node (node (node (lf 22541666164741) (lf 1884262) (lf 22541666164741) (lf 22541666164741)) (lf 385069) (lf 1695823) (lf 1876149)) (node (lf 46730922074117) (lf 91882494649641645491191848) (lf 122060220711062) (lf 3244301)) (node (lf 7969822190145161576584) (lf 106115288703129) (lf 14967038159) (lf 3326271)) (node (lf 55528357437477) (lf 864796144299327662) (lf 68727060930637) (lf 123154966773776)))) (node (node (node (node (lf 2483101701) (lf 100066832859176) (lf 2483101701) (lf 2483101701)) (lf 25841275035655) (lf 55531042086981) (lf 62129856897071)) (node (node (lf 11610988677) (lf 136354475212896) (lf 11610988677) (lf 11610988677)) (lf 12684992677) (lf 62128917192783) (lf 563017030879117372)) (node (lf 1237015) (lf 8855234388183685070992) (lf 4501428942933745877018) (lf 3277083)) (node (lf 990895282450497676) (lf 12819341499) (lf 194620404039779) (lf 3244369))) (node (node (node (lf 13221666949) (lf 123157382692916) (lf 13221666949) (lf 13221666949)) (lf 127005875314855) (lf 127008023044231) (lf 62129856716849)) (node (lf 44533509398537) (lf 4058562945784431820814) (lf 1080978823360118928) (lf 141304224686305)) (node (lf 14429659287) (lf 846777897163456660) (lf 123709890978005) (lf 3227943)) (node (lf 35736342700049) (lf 139101174472891) (lf 60480052543558) (lf 3318163))) (node (node (node (lf 10134610055) (lf 116561118134336) (lf 10134610055) (lf 10134610055)) (lf 26391030824968) (lf 5167947789) (lf 811091)) (node (lf 5570207763) (lf 62126769446959) (lf 990910679573102740) (lf 3260675)) (node (lf 18143619751945) (lf 104465886920854) (lf 53332690001999) (lf 3195187)) (node (lf 15100813457) (lf 4362592311) (lf 136904835915945) (lf 3309935))) (node (node (node (lf 9740061028098481635332) (lf 117661971955796) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 1433773) (lf 6375989319) (lf 17249018041)) (node (lf 10182981044251920580612) (lf 97318524493969) (lf 136904298930391) (lf 3211535)) (node (lf 155037179789339) (lf 136902151184553) (lf 53332689952801) (lf 3227973)) (node (lf 29140078338053) (lf 35738356162593) (lf 13429788193594314358860) (lf 136349106503696)))) (node (node (node (node (lf 4630618117) (lf 117659019165736) (lf 4630618117) (lf 4630618117)) (lf 56627600613383) (lf 1459221259950268420) (lf 7449927727)) (node (node (lf 1216014783430656015) (lf 136354743648356) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 15906218125) (lf 53331750395921) (lf 8255299679)) (node (lf 47830433718279) (lf 3959873587) (lf 53332555817045) (lf 3211553)) (node (lf 14966841505) (lf 35738222026805) (lf 55531981545509) (lf 3227987))) (node (node (node (lf 1543577607) (lf 138550545711156) (lf 1543577607) (lf 1543577607)) (lf 127005875298439) (lf 745549) (lf 62129789599792)) (node (lf 2951695233922430500872) (lf 16040468655) (lf 6107619411) (lf 141303956250817)) (node (lf 12282159251) (lf 30239992635415) (lf 16980353243) (lf 3162411)) (node (lf 1297071879269580816) (lf 12953559221) (lf 128108608413863) (lf 3228003))) (node (node (node (lf 13355901063) (lf 126456722931776) (lf 13355901063) (lf 13355901063)) (lf 101716168319113) (lf 14027432133) (lf 2072825)) (node (lf 3025491222364862709779) (lf 62125695672361) (lf 51682885648406) (lf 3350935)) (node (lf 17593863929864) (lf 136901614297269) (lf 6376054863) (lf 3178813)) (node (lf 15100813465) (lf 11732417495893935570990) (lf 136905372803241) (lf 3219847))) (node (node (node (lf 84122371432581) (lf 131955623329876) (lf 84122371432581) (lf 84122371432581)) (lf 3288703013) (lf 6375989263) (lf 8389615707)) (node (lf 117108257235091) (lf 132503030849681) (lf 123709622493337) (lf 3227925)) (node (lf 12550627475) (lf 9150449853405433594024) (lf 53332622835744) (lf 3162439)) (node (lf 10773348923201055662084) (lf 35738289045536) (lf 139104396091621) (lf 100065759117336))))) (node (node (node (node (node (lf 141838207991812) (lf 123155503644696) (lf 141838207991812) (lf 141838207991812)) (lf 125905424130181) (lf 7121298999747529801888) (lf 139104127590605)) (node (node (lf 756688309476966532) (lf 126458199326806) (lf 756688309476966532) (lf 756688309476966532)) (lf 7315234853) (lf 14966972615) (lf 68727732019293)) (node (lf 14295441557) (lf 132504104607917) (lf 1117015867454570648) (lf 3227927)) (node (lf 12684845205) (lf 4094124083) (lf 9445746397716005191888) (lf 3162443))) (node (node (node (lf 10000343173) (lf 136350717116456) (lf 10000343173) (lf 10000343173)) (lf 10847144912193109426215) (lf 56630687883271) (lf 132507191861423)) (node (node (lf 11745239183) (lf 136355548954736) (lf 11745239183) (lf 11745239183)) (lf 3288719375) (lf 132506252353743) (lf 8188182590)) (node (lf 10256777027746147745798) (lf 33538661834773) (lf 68725987057741) (lf 3195173)) (node (lf 14966546575) (lf 68723839311917) (lf 59380406452260) (lf 3244381))) (node (node (node (lf 2617434119) (lf 123157516910646) (lf 2617434119) (lf 2617434119)) (lf 26940786663461) (lf 14631420108) (lf 9445818464107210014928)) (node (lf 7674638256168252850316) (lf 16040583343) (lf 51132995624981) (lf 1157563659344150720)) (node (lf 14429905047) (lf 34088551759894) (lf 16980386013) (lf 3326251)) (node (lf 1319057) (lf 12685058221) (lf 127558852591782) (lf 3244397))) (node (node (node (lf 22541129293831) (lf 1753174) (lf 22541129293831) (lf 22541129293831)) (lf 8560118005452542083208) (lf 14832738445) (lf 2072789)) (node (lf 46730922074131) (lf 62125695639569) (lf 999917878962077846) (lf 3326217)) (node (lf 7969714099905612644488) (lf 136901614297257) (lf 15101321431) (lf 3211583)) (node (lf 123708011454609) (lf 12953575599) (lf 68727060930661) (lf 1179664)))) (node (node (node (node (lf 9798992004) (lf 136349643374616) (lf 9798992004) (lf 9798992004)) (lf 1026919682631049348) (lf 9445602264933327044768) (lf 1957999)) (node (node (lf 9731940485) (lf 125359358771296) (lf 9731940485) (lf 9731940485)) (lf 11879686309) (lf 14966972559) (lf 68727664902236)) (node (lf 12147925125) (lf 132503030800529) (lf 8255152219) (lf 3162395)) (node (lf 990879889287708812) (lf 8254906427) (lf 9445746397715736690848) (lf 3293515))) (node (node (node (lf 11074117765) (lf 1474612) (lf 11074117765) (lf 11074117765)) (lf 96218610196615) (lf 127008023109831) (lf 1974385)) (node (lf 927837190414786694) (lf 7449468967) (lf 123709085556881) (lf 141304224751857)) (node (lf 118207768879251) (lf 32988906012692) (lf 12839492374438441861196) (lf 3326245)) (node (lf 999903581619568782) (lf 11658900734477227950124) (lf 61029808365607) (lf 3211615))) (node (node (node (lf 10134560903) (lf 136351656640566) (lf 10134560903) (lf 10134560903)) (lf 26391030841380) (lf 7315529805) (lf 1007715)) (node (lf 1543675923) (lf 26941189333009) (lf 46734747664404) (lf 3195139)) (node (lf 18143619768341) (lf 104465954168998) (lf 1826911) (lf 3309873)) (node (lf 12953329817) (lf 35738356244535) (lf 128108608659625) (lf 3211631))) (node (node (node (lf 22541666230281) (lf 1966192) (lf 22541666230281) (lf 22541666230281)) (lf 483373) (lf 5436465223) (lf 1745077)) (node (lf 46732801155093) (lf 91882494582086001678942224) (lf 123709622509781) (lf 3260685)) (node (lf 7969822190145161560200) (lf 136902151184565) (lf 1843297) (lf 3350935)) (node (lf 29139809902597) (lf 1581121) (lf 68727060930605) (lf 125353990062096)))) (node (node (node (node (lf 4630585349) (lf 105564391079976) (lf 4630585349) (lf 4630585349)) (lf 56628003282983) (lf 46734412128261) (lf 7584211023)) (node (node (lf 13758472325) (lf 138553498501216) (lf 13758472325) (lf 13758472325)) (lf 11611185293) (lf 53331750412305) (lf 563017030879117372)) (node (lf 30238247673875) (lf 3691421747) (lf 14967070875) (lf 3293467)) (node (lf 990895282853150860) (lf 12819325083) (lf 1876069) (lf 3293521))) (node (node (node (lf 7231862348606289805445) (lf 125356405981236) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127004935774343) (lf 117661570228358) (lf 62129722499121)) (node (lf 44533509529617) (lf 11879702695) (lf 5839167571) (lf 141304224686273)) (node (lf 100615582834823) (lf 1499191) (lf 139103322218715) (lf 3260711)) (node (lf 53328528744465) (lf 12685107381) (lf 60480052543526) (lf 3342687))) (node (node (node (lf 11208351879) (lf 117660629778496) (lf 11208351879) (lf 11208351879)) (lf 97318121824393) (lf 7315628109) (lf 811059)) (node (lf 1812127763) (lf 62125695688721) (lf 1761367) (lf 3293443)) (node (lf 17593863946260) (lf 106115288719541) (lf 6510338135) (lf 3227955)) (node (lf 15101075617) (lf 4362592303) (lf 136905372803301) (lf 3342703))) (node (node (node (lf 84122371432583) (lf 123159530176596) (lf 84122371432583) (lf 84122371432583)) (lf 1532077) (lf 7449731143) (lf 141303956185305)) (node (lf 10182981059645083369476) (lf 132503030849705) (lf 123709622509721) (lf 3244303)) (node (lf 1269907) (lf 136902151184537) (lf 53332555735073) (lf 3260741)) (node (lf 55528894341157) (lf 35738221944865) (lf 13429734148748914294828) (lf 138548129792016)))) (node (node (node (node (lf 2483200005) (lf 123156577386536) (lf 2483200005) (lf 2483200005)) (lf 30239724199943) (lf 117111747289221) (lf 7449731119)) (node (node (lf 1216014783430647814) (lf 138553766936676) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 8707709976289488437388) (lf 62127843418129) (lf 8255299647)) (node (lf 47832447000599) (lf 3691405331) (lf 68725987057755) (lf 3244321)) (node (lf 10403111055) (lf 68723839311931) (lf 59930162274341) (lf 3277139))) (node (node (node (lf 2617319431) (lf 105565330604086) (lf 2617319431) (lf 2617319431)) (lf 819750800968704134) (lf 745551) (lf 62129655382064)) (node (lf 2951695242168969052172) (lf 12819226791) (lf 5839151123) (lf 141303956119745)) (node (lf 14429642899) (lf 34638307581975) (lf 123709890928845) (lf 3195179)) (node (lf 1297089471455625232) (lf 139101174472885) (lf 131407143297191) (lf 3309923))) (node (node (node (lf 13356032135) (lf 131954281152576) (lf 13356032135) (lf 13356032135)) (lf 128104447385737) (lf 14832771277) (lf 2040037)) (node (lf 10134659219) (lf 35737416605713) (lf 47834259308566) (lf 3178761)) (node (lf 101715631349911) (lf 106115288719529) (lf 12913153249393756520526) (lf 3244349)) (node (lf 12953329809) (lf 106115691405495) (lf 1080992019110461608) (lf 83572547584016))) (node (node (node (lf 92918464454789) (lf 136353669906516) (lf 92918464454789) (lf 92918464454789)) (lf 4094042157) (lf 7449731087) (lf 8389615675)) (node (lf 12147925139) (lf 106114751766697) (lf 136904298930329) (lf 3277077)) (node (lf 12550627475) (lf 9150418326558640242840) (lf 53332488618016) (lf 3211591)) (node (lf 10773348927599370608644) (lf 35738154827808) (lf 132507057823949) (lf 105563317338136))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22b6212855509b5 0x1dc457c07d001d 0x22ce07781569163 0x43c10483c70669) (w 0x43c1028334916b 0x22e633d86a8916f 0x132a45dc4b709b9 0x1aa245ec68f0ca2)) (q (w 0x3bc19748bf8ca2 0x1a461c3171183 0xd02462c06900da 0x7f413983db0426) (w 0x1b3436987250e82 0x231e00386cb0da2 0x1a9a464c11f02ad 0x158c22348cb8c22))) (q (q (w 0x196426e48cd8ad2 0x234618b8342919f 0x3a469c4b70999 0x1cda46ac12b0262) (w 0xde440b47378fa6 0x17f441b48d790c2 0x22aa46cc83b107a 0x218a46dc6630cd2)) (q (w 0x205a46ec89703ae 0x9e246fc37106da 0x5b2470c3e107ce 0x164c2da48e3839e) (w 0x21c427f886891cb 0xdcc47148e79002 0x22540eb886091d3 0x23b61bb88d691d7)))) (q (q (q (w 0x209a477c7dd0f11 0x209e46b88ed06e6 0x235e43484fd10c9 0x23b643484f710cd) (w 0x74440f88e910b1 0xd9441f48e982da 0xdcc40a48f1902e 0x1ffa478c8f106c2)) (q (w 0x23c43fe87f906be 0x1ffc1ba880e91e3 0x1a92413c8270ff2 0x23d623f88f38cf6) (w 0x13a247bc0130661 0x194435248f98ace 0x1a9a47ec4db11f7 0x80413c48ff8cf6))) (q (q (w 0x240e1ea86a89203 0x1f7438849058cf6 0x241e38281268e23 0x9e2484c1c502c9) (w 0xc5c198490b85fe 0xac41568340921b 0x243e1ea83fc855b 0x20ba488c1c50355)) (q (w 0x1a6a086c865021a 0x1b6438549138bfa 0x1974333887e8db3 0x245618686488e17) (w 0x237c41683731025 0x19a4333883091bf 0x1d143da878e922f 0xd4a48cc2730882))))) (q (q (q (q (w 0x198c417491b8466 0x11e423f88fc923b 0x23f61e6835088ff 0x1d1e13986dd0e8d) (w 0xf9448fc2330699 0x248e32b85a49243 0x1c1a492c1c502cd 0x184435647078fb2)) (q (w 0x14ec2a48446924f 0x1c3636e870c9253 0xa3c13c492b824a 0x1534301869a925b) (w 0x21c427c8866925f 0x24ce116834c9263 0x216249ac5251021 0x1a6a49bc1dd03b6))) (q (q (w 0x159c27349398bca 0x24f634086a89277 0x3a49fc6530d51 0x14f4223494181f2) (w 0x251632c84ce9287 0x13723a2c74504e5 0x4140b74947917e 0x4b4007494983b6)) (q (w 0xf14208494b826e 0x10bc433494d83b6 0x25461ea8346929f 0xfea4a9c1f10665) (w 0xc5c197495587aa 0x256607e800e92af 0x40c4a0495b8216 0xc5c1d2832c92bb)))) (q (q (q (w 0x2074422885703e2 0x20cc1bc836906ee 0x223432f88850cc6 0x19ec349495f8cba) (w 0x258e33d869092c3 0x4d40d849658bca 0x25a61ea834092cf 0x136a4b5c10302dd)) (q (w 0x1964197496d8aae 0x110447787ce92df 0x240a4b9c62112e3 0x25d62ab89690ca6) (w 0x1c3c587d90da1 0x8c12849778882 0x25ee18b832c92f3 0x168a4bec7d90f15))) (q (q (w 0x14f428c497f8c9e 0x260e0bd85189303 0xd024c0c17b1301 0xf2c13c4985862e) (w 0x15344a143b98772 0x261e0f885a49287 0x6c40d5839707d9 0x1b6e36e86da87db)) (q (w 0x1b7626586550b41 0x3a4c4c00101e5 0x1a9a4c5c10f01fe 0x7c4127498d8c42) (w 0x264625b84da931f 0x34626680d102e1 0x26124c9c67b0d1d 0x1954267499587aa)))))) (q (q (q (q (q (w 0x26660f885a6932f 0x21324cdc3df0815 0x191a4cec8490bce 0x191c306864d0526) (w 0x25d64ba88408c8f 0x1a424cfc5ef0d21 0x198443249a18c66 0x26961e088e09347)) (q (w 0x269e0e48411081e 0x9e447083b30815 0x7244d389a985fe 0x26b6250857c9357) (w 0x21024d4c1c91351 0x1d0413949af932a 0x1c36886d30e83 0x214c48a886e9363))) (q (q (w 0x17942df85bd0bce 0x216c1ba89aa922b 0x1b4c36880069357 0x8c448a89aa9367) (w 0x84411a868f135e 0x247432f867b0a4a 0xcc432c84cc922b 0x200407785251357)) (q (w 0x197c43549af9346 0x20644d781f1136b 0x183248ac9a3122a 0x1836324864d08c2) (w 0x21ba324c1790359 0x56a4d7c86b0bce 0x245448e49b780de 0x26e61d28692922b)))) (q (q (q (w 0x55a4ddc7470fad 0x114c34749bd822a 0x14944dc891c937f 0x8d440c49c18cf6) (w 0x20924e2c8411387 0xf3435349c78bce 0xb2c31984071393 0x1af44d7868e9397)) (q (w 0x197c292867b10a6 0x273e0bc8192939b 0x9e24e8c0ef1219 0x106443549d382f2) (w 0x275e2f3868e93ab 0x27324ecc6bd10a5 0xcba48ac9151382 0xe9407789c18ca6))) (q (q (w 0x194434749cd9372 0x193c2d049db899a 0x1e2e3c5844093bb 0x9e24efc3b104f1) (w 0x1a4a1dbc3c7076e 0x278e26589e18ca2 0xcc24f2c2e5131d 0x3bc19849e7928a)) (q (w 0x27ae357886e93d3 0x1ca4f6c091053d 0x1c36586cd0dbe 0x27c625087e693df) (w 0x23124f9c08f032d 0x1a368c6d30da2 0x21ca365c6cd0d96 0x1b4e48a86cd8cba))))) (q (q (q (q (w 0x56a462c4b712d9 0x74c20349158236 0x27de3b383dc93eb 0x27e622087890fba) (w 0x15ea4fdc17b088d 0x13c443349fd8aae 0xc5c1a249ff90ca 0x1b4e36988649403)) (q (w 0x101a501c6b310a5 0x3ac0ae4a058392 0x28260f88250940f 0x1b4a505c54f09d1) (w 0x5dc0c846d38cc2 0x283e3298692941b 0x31a387c7db0e1d 0x155c40e4a118612))) (q (q (w 0x28560bb80e09427 0x19ec34a4a178202 0x286608a81648d2b 0x240e42989031081) (w 0x21124bac21112e9 0x25d61088975132a 0x5a250dc17b0321 0xd1250ec95d038a)) (q (w 0x17c1088a1d022a 0xc5c33986750da6 0x17c09a8a1c943f 0x2872510c6730cea) (w 0x2102339c6750ce6 0x4cc3394675943e 0x19ce369805f0cea 0x10da33ac1c50361)))) (q (q (q (w 0x26ec3104a1d890e 0x138e2718a1c943f 0x28762f783a90d21 0x1ebe22088ef0f5d) (w 0x1b4a477c2c1015d 0x108c4624a219442 0x288441986611062 0xeec4ef46738ce6)) (q (w 0x19ce331867293bf 0x108c46289751065 0x288446288569443 0x25d442a4a218846) (w 0x9e24baca211062 0x10421e0c3b30782 0x25d41e081db1352 0x198c330867909f2))) (q (q (w 0x16f402f823f06f2 0x24c24bac6730da6 0x26a62118671118a 0xf34510c13306a1) (w 0x21d42ab867b0d52 0x198433c84f91352 0x1b3436985bd06d2 0x153c4b34a238ce6)) (q (w 0x257c33d81c51206 0x26a433c8377118a 0xafc4d182c10846 0x1b4c3398a2312ea) (w 0x27ea2dec6cd0b7a 0x23340d881ad0916 0x1b4e32884ce8ce7 0x2882462c41309a9))))))) (q (q (q (q (q (q (w 0x195c2d1490386d2 0x19542da495f8662 0x1a924bac4df12cf 0xf8c13c49a98c22) (w 0x15942724a2187be 0x28962b084e49447 0x1684513c64f0d1d 0x28ae03787e69453)) (q (w 0x1dca516c6110b75 0x28be3c987738fba 0x28c602e805f06a5 0x18b2519c1e90669) (w 0x187448c4a358912 0x86c2dd4a378c36 0x5b251dc6111473 0x18442da4a3d80a2))) (q (q (w 0x10441f183c0947f 0xf044cd4a41881e 0x290418382fb04f2 0x290e308863a9337) (w 0x2382268c41509a1 0x29162058411060e 0x163a523c5670b1d 0x1642524c4a70aca)) (q (w 0x14e42c54a4b8a8a 0x179c3484a4d8ac2 0x5b40138168949f 0x294e2e8867894a3) (w 0x41419a4a558d76 0x104418288e094af 0xc1c13c4a598816 0x102c20883df07c6)))) (q (q (q (w 0x297611d834e94b7 0xe6252fc3df04f1 0x13bc2744a6182f2 0x9c014833494c7) (w 0x299e0bc819094cb 0x24b2534c0c70109 0x14c2e342b98572 0x29ae2a781b0925b)) (q (w 0x1642519ca330b4d 0x1b6c0034a6d88c2 0x29be17d89de8db7 0x277a538c23d06a5) (w 0x29ce208840f07c6 0xd4a53ac0a70361 0x16da53bc351057e 0xf341a64a798b26))) (q (q (w 0x29f63568a7b8422 0xfac1a682c10361 0x2a0615b834c94ff 0xc4a541c5930b71) (w 0x15c0614313851e 0xb9c3f34a8580a2 0x23842074a8790de 0xed413c4a8983ae)) (q (w 0x104c01b4a8b8786 0xf8c540840e951b 0x2a3e1f2834c9503 0x1074220897d0ee9) (w 0x2a462f385ed12fb 0x29ce5398a6f14b5 0x2a4e1dd83070821 0xbe01782970419))))) (q (q (q (q (w 0x248214bc05711dd 0xdb44a448ef8286 0x19ce0e586729243 0x13424a4c1d314b1) (w 0x157423f44d18a52 0x1b5e36b800688ff 0x1a367c6cf000d 0x1cf413940078daa)) (q (w 0x1cf639f82728dab 0xc8a139c74304e5 0x1d54191473f8eae 0x1d563ac83228e87) (w 0xc8a3a9c7530645 0x1e1c22043238eb6 0x1d663c484408eaf 0x11023adc78d0881))) (q (q (w 0x1e4422047878f1e 0x1e263d084c08883 0x13023c6c79d0981 0x1e6c260478f8f3e) (w 0x1e463de85948983 0x16523cdc7c10b29 0x1efc2ca479d8f76 0x16563dc85948f3f)) (q (w 0x1cc2379c7db0de5 0x1f6c3be47318fb6 0x1e863ed87cc8efb 0x1d4a36ac7db0da9) (w 0x1f6c3ab47538fb6 0x13063ed84c08eaf 0x1baa2cac7db0b29 0x1f7439346eb8fba)))) (q (q (q (w 0x1e963ee87a48e4f 0x1b3a3dcc7dd0f89 0x1f7439e46cf8fba 0x1d0e3ee87428e7b) (w 0x1e723acc7dd0eb1 0x1f64371479d8fba 0x1bf63ec86fc8dc7 0x1cd2394c7d90e51)) (q (w 0x1f643ba47358fb2 0x1e063ec87808eeb 0x1e3239fc7d90e7d 0x1f643c8478d8fb2) (w 0x1cae3e9872a8f23 0x1bba3bbc7d30eed 0x1f4c3a646ef8fa6 0x1e3e980068e9b))) (q (q (w 0x1d6a139c7d304e5 0x1ed4372475b8fa6 0x1bc63da86f08dcb 0x1c0237cc7b50df1) (w 0x1ed438b47018f6a 0x1c863da87208e2f 0x1e0a3bcc7b50ef1 0x1ed43cb47838f6a)) (q (w 0x1eae3da87aa8f2f 0x1b5a3d9c7b50f65 0x1ed43c346d78f6a 0x1e263da87888f0f) (w 0x1cba3b6c76f0ed9 0x1dbc38c472f8ede 0x1cee3b7873a8e33 0x1c0a373c76f0dcd)))))) (q (q (q (q (q (w 0x1dbc3b247038ede 0x1c8e3b787228ecb 0xc8a3a8c76f0ea1 0xd7c47743238ede) (w 0x1ed60f8895e8edf 0x1eee0f889230659 0x1ef618d83191361 0x1efe199832f03de)) (q (w 0x29e23e0c2350b8d 0x24623e2c61114fa 0x169414087cd88a6 0xba41fe47d38b46) (w 0xb9c03782548fb3 0x1f760f8832c8fb7 0x102c17c830514bd 0xf8c20748ef8822))) (q (q (w 0x23bc54582f91247 0x293c32987dc92bf 0x524542835294b3 0x29f63b8841a94bf) (w 0x168c2d0875703e6 0xcd40178196950b 0x289e51385a2952b 0x2a5e25d84b912ed)) (q (w 0xcba54cc49b0afd 0x27043494a9b928a 0x85c10e89b0953b 0xc1417c8278953f) (w 0x2a8608b89b2860b 0x9e2551c3cd080d 0x7b43a24aa58122 0xf6c19f83d9049e)))) (q (q (q (w 0x24f62a9893c954f 0x2aa624a849b0881 0x2aae129833f02b1 0x1a92556c0d702e5) (w 0x2ac65548aaf8d02 0x1ab2559c5e90c71 0xd1a55ac5750c6a 0x111a125c1590496)) (q (w 0x154c5574ab78152 0x2ae631a8aa9155f 0x154c3518ab30881 0x1d1c55c857d0ab2) (w 0x1a0c3a34ab987b2 0x24f431a8aa90d4e 0x2aee10d8a788c6b 0x2af60ad833f04a5))) (q (q (w 0x91410885e30b85 0x2afe18e89b08bc7 0x2b06128834103e6 0x21ec317860f0bc5) (w 0x9342d145e38436 0x46c08b86571582 0x18cc2f183470682 0x178e16e82d110f2)) (q (w 0x2b0636a875d075d 0xb941ff4ac383da 0x126c54b84cc958b 0x1452563c577092a) (w 0x2aa425c868101a2 0x34613987470e2a 0x1b40348155158d 0x2b263cf865a958f))))) (q (q (q (q (w 0x18ec54b86d70d3e 0x86c10c833901ce 0x94c555801f050e 0x126c0688ac704aa) (w 0xf6c2bb8575092a 0x39c4d840d187b2 0x2aac0f681f30432 0x2602555c25504a6)) (q (w 0x4fc07049818ad6 0x2b2e07f8177158f 0x2a9a566c08f001e 0x1b403481170dae) (w 0x1c22553cabd02ae 0x2b460948acf800e 0x94c07680e7008e 0xd0a569c15d02b6))) (q (q (w 0x22fc32984cd029e 0x2b562bb85750d52 0x2b5e3c387c90bf5 0x132a56cc45309a5) (w 0x7cc2cf8219152e 0x1b6a56dc25504a6 0x56c07680e70236 0x39c0ab4add82ba)) (q (w 0x1a436d4adf822e 0x2b8656f8add00da 0x15f429185590881 0x2b8e5708aa90afe) (w 0x45c572c31f0685 0x2ba61f2835095cf 0x2bb61ab8aeb828e 0x101c1a681b31379)))) (q (q (q (w 0x2bbe28e84ca937b 0x2bc628e85530af5 0x196a579c59d0cb5 0x148c54c4af58b32) (w 0x2bde35185789533 0x83257cc0070dfd 0x1e8c298420d851e 0x2bee28585318eae)) (q (w 0xf4c55e86d10e81 0x2af610d85b88da3 0x2bf62b6856b088d 0x18fa51fc593147d) (w 0x194c1a04aff8b3e 0x1a0c29189189603 0x1ab435485790c2e 0x8641a24b03927a))) (q (q (w 0x3b410c8abe960b 0x2b9c12583470686 0x2c1e28484e88497 0x1a0c1ee4b09822a) (w 0xd5c2034b0b8eda 0x2c3e1ab8350961b 0x2122588caed1081 0x2a5a589c85b15da)) (q (w 0x133426984150832 0xf945864b158236 0x74c57687e4961b 0x2b8e5788ae2962f) (w 0xd14550c11b1541 0x2c6e29289929633 0x2c764218851133a 0x15cc2ac814f1629)))))))) (q (q (q (q (q (q (q (w 0xb741688b030496 0x18cc353424b956a 0x227c292867b0d1e 0x178c47f424b8496) (w 0xf3458e824b1102 0x6cc208840d06ae 0x15bc31786c30596 0xd5c58b84108497)) (q (w 0x2ad6165862f163a 0x2ae431a85e30c71 0x2b8c44088790bce 0xb44173824b156a) (w 0x15bc31786c305ba 0x178e33d8a4e8497 0x92a31ac88110f2 0x179c58d424b877a))) (q (q (w 0x218c42d8855156b 0xeaa125c2e50496 0x2c0e36a8ab98eba 0x1d1c5544b158712) (w 0x1a3c2bf867d0712 0x14945134b178d32 0x119414f4b1b8bce 0x111c08781970412)) (q (w 0x5e40078acd04f2 0x28405480a702f6 0x119656581b1035a 0x2ae2125c6690495) (w 0x126c33e83890eae 0x18fc34c868f092a 0x149458d85e703da 0xc745848342959b)))) (q (q (q (w 0x154c35187870e8a 0x15e430c86170a9e 0xfbc589856f0c7a 0x2c240688ad49613) (w 0x19ec34785ed0bde 0x2b345898525029a 0x34643983ef064a 0x15f256acaed10a1)) (q (w 0x2aa4220863d08f6 0x2b565718ad49613 0x133426580ed0839 0x2b843bd8b090972) (w 0x15fc24d8acd1626 0xc940688ad50a4a 0x3461f7824b0cd2 0x2a16327867d1509))) (q (q (w 0x219256ac3851171 0x82401b40d181a2 0x9e40718413011e 0x5e426684cb001e) (w 0x6b454b80a1014e 0x18c03680690362 0x2b4c5658147038e 0x153c25084950fee)) (q (w 0xde428857b0afe 0x93c2d185930455 0x1a413685eb03da 0x1cec3b28ad3075e) (w 0xc9401b851d1612 0xf341c283d51532 0x218c0dc83ff07fa 0x2b3442d4037913e))))) (q (q (q (q (w 0xacc58b47f78372 0x2b340f6863b07fa 0x2b8e2928b1b0bce 0xc4c00780e31519) (w 0xaec05084cd0996 0x11940d88a970182 0x71c031806d00d2 0x21245698acb028e)) (q (w 0x15ec2a7862f048a 0x126c24a84a10fde 0xf341ff839b0afe 0x1b42060c85b07fa) (w 0xe7c1d380c115be 0x2b8c42d83ff07fa 0xc9401b85250fee 0x2c5c28f8b08806f))) (q (q (w 0xe9c24d82b30e8e 0xff431f863b073e 0x21542f381b907fe 0x34401b888110f2) (w 0x1a3a01bc6690496 0x1082060c699162a 0x1a9a068c4630062 0x92e3c38745070a)) (q (w 0x106a01bc66f006d 0xaee12a85a700da 0xeaa189cad50e8d 0xc4c13882b307fa) (w 0x1d943b882bb03da 0x15dc2b88b090eae 0x2a14527868f0a3e 0x18fc31d84950936)))) (q (q (q (w 0x15b427342bb8bce 0x108633f86928627 0x304292866f10e9 0xc9417282d105ba) (w 0x2b32231c8850bce 0x118c15d8ae30372 0xc9401b8885111a 0x179c4c940378cd2)) (q (w 0x4fc0a2800e8577 0xa9415486a688c7 0xa9415486ac88cb 0x1fbe3ac87928da3) (w 0x56c3fbc04704a1 0x19a44394a8580d2 0x1d5c3e185f8951b 0x2b56470840c959b))) (q (q (w 0xa045664ae38c0a 0xa8c58084649613 0x18843524b01854a 0x2c5636a87489627) (w 0x842d34b1785e2 0x2c7e3f784a4963b 0x1dea590c2810bf1 0x2c8e010841b0db6)) (q (w 0x2c7a592c02102b9 0x2ca62a98b2788e2 0x2cae1c5873f0e81 0x1102596c6570b71) (w 0x9fc2f882f10ea2 0x154c2ac868f08ca 0xd1a3a8c67b12c2 0x196a597c2a50546)))))) (q (q (q (q (q (w 0x6dc3a84b31870e 0x2c9c2bf4b338372 0x19ec34785f10aa6 0x166c2dc8620964f) (w 0x2a1402380490496 0x5740ad80e70252 0x9fc2328b2700de 0x1f543ad870912c2)) (q (w 0x1a3c2f885530f0e 0x2b842bf84710cf6 0x154c2bf84710882 0x2cd633d868f0be2) (w 0x1c24094800101ed 0x33c3ab875b0df6 0x2c9c037815d02b6 0x154c2bf8471064a))) (q (q (w 0x2cd433d868f0be2 0x11941cf8918964f 0x196a59bc27f0cf6 0xc743108b398b26) (w 0x1e1c3ea89190496 0x56c067875b0f1e 0x2cdc3a8806f02ba 0x9fc2f88b35164e)) (q (w 0x25842a9868f08ca 0x15fc23880370cf6 0x1d4613f86988497 0x105436e4b278be6) (w 0xe7c2104b358be2 0x17c42258a28966f 0x28be51784a49453 0x92a57ccaf901ed)))) (q (q (q (w 0x92e54680371666 0x22e43688385162d 0x15ec0dc81b712c2 0xdc5468b270496) (w 0x2c9e02485b88497 0x2cce15482a314f1 0x2cee03680ed02b9 0x2a5a59ec5930b45)) (q (w 0x2cfe26684d3082a 0x11d45a0c47b0b69 0x2c960368b249687 0x106a593c047164d) (w 0x113c5904b458896 0x2d262c985a0968f 0x218a58ec1f31639 0x115c2d34b4b8cd2))) (q (q (w 0x3542604b4d88a2 0xd525a7c4c70a1a 0x19a44284b51828e 0x2b8e571869a96a7) (w 0x26325aac4571611 0x24643ac83d10f9e 0x2d342d18b3d0c9e 0x2d663a387ca96af)) (q (w 0xf445adc6830d51 0x2c8e2648b2296bb 0x2d7e1ab83bd0669 0x22025b0c4570b41) (w 0x164c5934b638cde 0x2d3c06d815896cb 0x1a442cd865b0982 0x1d2458b838b070a))))) (q (q (q (q (w 0x6dc2b982f11172 0x19ec232851f0a4a 0x125c5894b4f84fa 0x23417880bb0ae2) (w 0x1bfc3d086ef0e9a 0x3dc0218b650df6 0x56c0ae80cf15f2 0x9f412681f3169e)) (q (w 0x19ec23285270a4a 0x101c1ab88408ddf 0x22e41e68853077a 0x1e8616581b30ae6) (w 0x8ac39c86d90251 0x2be459285a50b26 0x9440ad815d019e 0x2a16542867b08ca))) (q (q (w 0x15642be84730d49 0x17cc13f86909627 0x2c5c1ec88b8964b 0x11940db85730f42) (w 0xcfc4c647a18cf6 0x9440ad8a850436 0x1d243e782f100de 0x1e8458987570eb2)) (q (w 0x149c29283250dde 0x19ec59284650a3e 0x3dc3ab86fa8ddf 0x7cc0ad815d019e) (w 0xf441fd40f7849a 0x2d5c48c868d0f43 0x1bbc0dc8b1301ee 0x147c2938525064a)))) (q (q (q (w 0x3de33d8b2508ca 0x1a1c377c59b0cb5 0x27764ee8690931b 0x2c92542c0cf15f1) (w 0x2a32592c5f312fe 0x21ac01b824b01ee 0x92e034891481ef 0x133248ac01f04a1)) (q (w 0x1d425a7c0e701b6 0x2c4c48c47518502 0x7cc036825496af 0x2da61eb83fc96cf) (w 0x56c0ae80471509 0x19a45b14a8584a6 0x2dae337886496c7 0x2a325b6cb5f16a5))) (q (q (w 0x214a5b7cb6b0a4a 0xc445714b718372 0x21cc43787e70d6e 0x2dce1e686a895c7) (w 0x2a12571c3bd15c5 0x153c2734b7596ce 0x1e4c1eb873c96ef 0x15ec5148471094a)) (q (w 0x2dd403783fd0afe 0x21541ff83a7073e 0xdc192866f16c6 0x1d625b1cb6f01ee) (w 0x26cc3ca4b758aa6 0x1bc59f84a501ce 0xe6c4b04b7980d2 0x112c22786dc96f7))))))) (q (q (q (q (q (q (w 0x4542118b768dbb 0x144c2cf868e96ef 0x26cc54b878b0996 0x9541298b4f008e) (w 0x11c459d8b7902b6 0xe141558ac296fb 0xffc1fe825504a6 0x11c45be886316f2)) (q (w 0x2cec2bf857b0dba 0x3dc01b83250cd2 0x2e2561cb6b16de 0x2342528b7f813e) (w 0x1bb437b87950426 0x11c07189b316da 0x5745a781e903da 0x2cec0ad825504a6))) (q (q (w 0x1b742388b7d16f2 0xdc59d857f0af6 0x2b0c5b58b6f01ee 0x1e562ac86a88ddb) (w 0xa2c3af83ab070a 0x12ec34786931366 0x55459f84cd0ca2 0x2d9c0dc832500d2)) (q (w 0x1e541c28aaa9587 0x30456d89610cf6 0x2cd41928b110426 0x2b0c12a81ed04a6) (w 0x6cc57181b90183 0x1bb45b58b71036e 0x1bb65b780f7006e 0x28be5a2844b145d)))) (q (q (q (w 0x1bc2528b750f25 0x15fc514857b08e2 0x28a61928a848f27 0x2a9a3c9cb670f26) (w 0x9241a2834102a2 0x113c2d085a70cae 0x11c40378a2f1652 0x28be5768b5316ce)) (q (w 0x28a2542c6830d4d 0x15ec3c98a2f16ce 0x3dc01b8b630afe 0x23405c479396de) (w 0x94c0f68213013e 0x1bd4374806f04aa 0x1e6436786cb094a 0x2cec570824b15be))) (q (q (w 0x2e45bc8ad28173 0x15fc2bd86dd08e2 0x2dbc07b80371676 0xbf413c40b98f26) (w 0x1e4e5b880b88dd3 0x12ac0d5818b018d 0x51405084470ada 0x2a425580c69453)) (q (w 0x3c0478447145f 0x14ec1888a299452 0x1f9c4378acb0a92 0x2192553c1b70366) (w 0x28a2060c1b90182 0xc442a6853d1596 0x30443787e710e6 0x3060db81b3154e))))) (q (q (q (q (w 0x12ac311842f0921 0x1e4a248c56d0152 0x2dbc37680b90182 0x22f201bc0f7006e) (w 0x17da05cc44b089e 0xa7a060c7870f92 0x21aa07bc0910c0a 0xe9c4d84037806e)) (q (w 0xde01b88668a7b 0x1d12376c39f0f41 0x170a3c9c2cd05b2 0x2c0a3d0c6250476) (w 0x246245ec3d907b6 0x12e42654a2996ba 0xfa61f48278954f 0x2aea355c6830d55))) (q (q (w 0x74c2064aab8d46 0x108c2734abb8622 0x23c0634ac3822a 0xde331803695a7) (w 0x2b6e2ac85530f0d 0x2b7e2ac85530f15 0x111a570c4b915dd 0x164c55e4ae38ada)) (q (w 0x2c46292857a95df 0x9e2594c49d0afd 0x13aa5a2c30705f6 0xbf40634b63886a) (w 0x2dae3b28aa896cf 0x1a3a5b6c44b0b41 0xb0c11f4b6f8cfa 0x65a11fc5c70b82)))) (q (q (q (w 0x29c0634b718126 0xfac52e42fd85fa 0x2dd605080c294bb 0x15f25bccb3307f9) (w 0x12c2154b439686 0x10743bc87c896fb 0xd025c1c5f71703 0x2e1e1e98b858442)) (q (w 0x2a845c4c2230689 0x2e2e3a287410dae 0x2d0c239846f0b69 0x2e3603f800e9687) (w 0x11742234b8f80f2 0x2e4616f83fe88bb 0x7ea5c9c22d069d 0x3b42694b95850e))) (q (q (w 0xe943484b978832 0x138e02e84e29733 0x2e6e36a87c30bed 0x2e7600387090249) (w 0x2ba5cfc6110c71 0x158c0d681ab058a 0x184447940af888a 0x2e8e2f3863a9743)) (q (w 0x104434d82930629 0x2a2c5a28922862b 0x3a5d2ca5b076a 0x14c21c4ba782ee) (w 0x13dc09a88f89753 0x24b6028892c9757 0x13a2509ca13103d 0x1adc5d24bad8276)))))) (q (q (q (q (q (w 0x2ebe05381a8974b 0x13aa5d8c103032d 0x128431f4bb38276 0x13a42438438976b) (w 0x4c40b64bb789d6 0x5ba5dcc077039a 0x5a25ddc169009e 0x1dc420e4bbd826a)) (q (w 0x11dc2164bbf8d96 0x17042de85c29783 0x40c03e81648b7b 0x2f160a1800e9787) (w 0xc144d34bc7827a 0x17342de4bc98766 0x2f2e30b86a48b9b 0x140a5e6c47f0901))) (q (q (w 0x2522281c6790cc2 0x15c0d849499792 0x79c4af4bc9869a 0x257e0a484ea83cf) (w 0x66e0cd81a3031d 0x68e1d3875107fd 0xd0c5738221157d 0x14442664abf868e)) (q (w 0x47c26f4bcf8a16 0x102c1cb82b897a3 0xf541a142b98822 0x2f4e1d28a58872f) (w 0x25aa5eac6bf0b15 0x26843534bd78102 0x1ad4259858c9343 0x2f6e33d865a97b3)))) (q (q (q (w 0x25325eec3c50d35 0x73c0b44bdf861a 0xae419a4be186e6 0x2f8e39481fc8573) (w 0x121e274848709d5 0x59247cc4f511f1 0xff25f2c1cd0106 0x1afc33c4be785c6)) (q (w 0x103a5f4c4ff06ee 0x196a5f5c2cb079a 0x78c2c64bed862e 0x139402e84e897df) (w 0x2fce2a2858a97e3 0x5145fac43109cd 0x2fe60a284ec97ef 0x171c02d84f509d5))) (q (q (w 0x72c2c54bfb886a 0x2ffe2ab890497fb 0xd0a600c1b71359 0x10c42764c038ca6) (w 0x301e4708406980b 0x1a6a604c4930af1 0x12b42c44a6d94da 0x303630888fe9817)) (q (w 0x303e0f183bd0321 0x2fd2608c1dd0b21 0x14625fac5650272 0xf541fc4c138ac2) (w 0x267e1d3899e982b 0x47c60bc317072d 0x306e29c85189833 0x32a60ec2e50c79))))) (q (q (q (q (w 0x132a60fc4b10126 0x8441294c218a4a 0x30960ee81689847 0xffa613c5e50c7d) (w 0x1ad44894c298376 0x2e961b08ba49857 0xd4a616c05f0871 0x14c5d94c2f846a)) (q (w 0x30c639a822a9767 0xd120bfc17f0731 0x40c0074399919e 0xaf615e862c9867) (w 0x137a485c2f31215 0x142c2204c35896e 0xf6c48c4c3788ae 0xabc1124c3987b2))) (q (q (w 0x15f261dc5b50b72 0x1adc34d4c3d82a6 0x3c436d4c3f878a 0x14944f14c4181d2) (w 0x304e29b8c1293c7 0x310e08f88cf0685 0x30da1cac39504f1 0xcbc348801f0db6)) (q (w 0xd32622c32d0d26 0x9c1304c478266 0x1ef419740278066 0x1ef609889248067) (w 0x5a2492c3a90d25 0x8c5ce4c498a02 0xcbc19983170636 0x173c3e04c4b8992)))) (q (q (q (w 0x26341438b9a989b 0x313e349869108ae 0x1ca40918b0503f9 0x31463a287410dae) (w 0xea419682870d31 0xd1402584de98a7 0x11bc2164c558246 0xf542ab894698af)) (q (w 0x240e1e68902928f 0x289a62cc51b12c1 0x23ec26e4c5b8bce 0x12943cb87d491f7) (w 0x11343528b130c42 0x155c0dc857d0af6 0x317e037815c98bb 0x1c2630c1cf0815))) (q (q (w 0x1d6c3c74c638dce 0x319e0f2840e98cb 0x31a633d85570d49 0x234a635c5f70d21) (w 0x73c6034c6d8a4a 0x170c2448436980f 0x4dc03d816498df 0x31ce0a784e098e3)) (q (w 0x24e263ac4ff0cf1 0xa7430549398736 0x14040b34c7788d2 0x10743bb876098f3) (w 0x1b9c5544761875a 0x38c4624c7b80e6 0x31861b98c60918b 0x196a242c4850b21))))))))) (q (q (q (q (q (q (q (q (w 0x6e42bd4c7d8d02 0x19444b64c7f8aae 0x18fa640cb1308de 0x2a72641c457089a) (w 0x150c5364c858a4a 0x321e1e2892e94db 0x65c26a866b01a1 0x2d1a644c39b01a3)) (q (w 0x1adc64346378c6e 0x31c61b28c70968f 0x2eda59ac5291669 0xd5c5394c87801a) (w 0x79e35c81e694e7 0x1b72592c27d1649 0x14a405c46dd889a 0x322e0f8890c8173))) (q (q (w 0x323628e85230881 0x20024c3c593130d 0x31dc0cb4c8f9456 0x2c9c4d84c918d36) (w 0xcb41528385019e 0x26141a2824f0662 0xcb2649c21b062e 0xc5c649824f04fe)) (q (w 0x94418b88f70436 0x324e2c9821b11ef 0xcc264ac79b0cb5 0x1a41284c9783f2) (w 0x46426f4c99843a 0x14142c54c9b897e 0x1b5c30c8744993b 0x194c18d83190d4a)))) (q (q (q (w 0x327e2f5859f0662 0x32861c283870681 0x1372651c11f02b1 0x10944bb4ca58232) (w 0x22ec26d8119194f 0x32ae2f485a09953 0x2efc22085210995 0xc7c1a24cad8db6)) (q (w 0x26fc2654caf8242 0x8429e4cb18a52 0x14f626684cb0d26 0x32ce36586fb01e5) (w 0x5a265ac27d03fd 0xe6207dc12f01f6 0x7940b74cb7823e 0x25fc5274cb989fa))) (q (q (w 0x32ee095800e92ff 0x162a65ec4a110dd 0x48c6594485890a 0x163265fc11f0242) (w 0x15e2660c4ad0a8a 0x18f2661c50d0a22 0x2f2a662c2a3055e 0x3bc3da4bcb8ca2)) (q (w 0x3326288878e998f 0x2e42665c3a70d25 0xa641ca4b91836a 0x24440c78191058a) (w 0x11c0934299835a 0x139a162c3430682 0x139a02fc05b00be 0x1a921cac04f00a6))))) (q (q (q (q (w 0x1a9a488c6810ab6 0x1e142164c039806 0x156c2ae8918999b 0x334618c88c0999f) (w 0x334e25784a9088d 0x33562be844d0af5 0x8a266bc3a512c1 0x246266cc6d70e72)) (q (w 0x170a16fcb1f05be 0x1b7a66dc2350b9e 0x1b5c3964cdd8d96 0x20c0b64cdf83fa) (w 0x1cd41124ce183b2 0x157435642258e82 0x33962ab86ac99c7 0x339e11083db1309))) (q (q (w 0x6560ca8199032d 0x98a0ccc1f10661 0x1642674c2690052 0x65a675c1e509ee) (w 0x29da14ec29d0536 0x1e8c2954ced86b6 0x7c66f4cef8eae 0x103266fc32d065e)) (q (w 0x261214dc29b0526 0x30e448c88ff055e 0xea41d085290a42 0x1a94238863899e3) (w 0x10d42e34cf38c2e 0x33c6594cf5846e 0x15542a8878a99ef 0x33ee154862099f3)))) (q (q (q (w 0xd0a67ec36706a1 0x22e267fc317023e 0x14c21b4d018aae 0x1e2c3c0842c9a07) (w 0x2fe621a8bf89a0b 0x5ba683c13b06a5 0x2612684c16d01be 0x3bc0ac4d0b8436)) (q (w 0x1fbe3f784a29a1b 0x32da687c5ef1231 0x42c65c4d118436 0x42e085816e9973) (w 0x94a689c11f09c1 0x1b6c6664d1580de 0xd1432c8bd0999b 0x346625f865a9a2f))) (q (q (w 0x196a68dc7910cb5 0x40c0b24d1d8d42 0x348609084dc9a3f 0x137a51ec05b1479) (w 0x15042c64d23973a 0x349e49f83409a4b 0x311a694c4f5086d 0x13641a34d2b86ca)) (q (w 0x168a697ca831a5b 0x592698c2830516 0xe8c3a34d33826a 0x14944e64d35873a) (w 0x86c59689689a6f 0xe7c1d38918965b 0x241e36789069a73 0x33740384d3b863e)))))) (q (q (q (q (q (w 0x34f60dc83fc99bb 0x1a3a69fc7290e81 0x34426a0c67d0a42 0x59a688c21b1a5e) (w 0x2e725d4c4eb1752 0x34b46934d2f81d2 0x34b610d83d5165a 0x95e02882570481)) (q (w 0x24626a1c52519ad 0x86c4ca4d458c2a 0x35261ea8c0c9a8f 0x28da6a5c6d70e71) (w 0x41c0b44d4d8a3e 0x17ac2f489189a9f 0x354e09a84e89aa3 0x10e26aac39b1539))) (q (q (w 0x3945c5405980b2 0x2a843a04d5781d6 0x344e2ab8d129ab3 0x1a926adc3190659) (w 0x106a6aec5590c36 0x357e4f4833101d6 0x15042b384ef0b11 0x358e2d982509ac3)) (q (w 0x35960f682d904a9 0x2d9426c811f1875 0x4f450b4d678b26 0x35a60738158942f) (w 0x10642d24d6b8232 0x109c5414d6d83e6 0x15742204d6f843a 0x35ce55081569ae3)))) (q (q (q (w 0x2a126bac0ef1535 0x18c447f4d7787a2 0x110439181c29af3 0x35f61c288fe9af7) (w 0x18f26bfc5290d1d 0x94a6c0c4710c2e 0x8644d94d838556 0xb941fc4d858e82)) (q (w 0x19f4285868e9b0f 0x15f428f8aa89b13 0x47436d4d8b8af6 0xe843484d8d8232) (w 0x364648c8d8f8cfe 0x24626c9c35906a1 0xd7c2074d9584fe 0x1d6c3d4852e9b2f))) (q (q (w 0xe4a6cdc55d1b33 0x11446cc4d9d82e6 0x10401f8d169b3f 0xe340ba4d17823e) (w 0xe3639e873282eb 0x17b4347844d0c71 0xe361c682289b43 0x368e1eb83d10e89)) (q (w 0x32c26cbc3e51b2d 0x11dc2204da5896e 0x1ae42a38bdc9b4f 0x36a6259864a97bb) (w 0x26a46d5c64f0b6d 0x1d741d64dad8c22 0xf143614daf8daa 0x347e0408d1e9b63))))) (q (q (q (q (w 0x16da594c5271651 0xcb26d9c2ab0566 0x36d61fc8985048e 0x18fa567cacf0589) (w 0x164c47b4db78516 0x76c6a748f783e2 0x2f9e0dd8be69a9f 0x26ca6dcc52512c1)) (q (w 0x11dc31e4dbb81e2 0x1b3c3bf8c57085a 0x22ec26d8119023a 0x4740ac4dbd896e) (w 0x12c1294dbf80d2 0x370e21680411b83 0x11043bf8d8d09be 0x2f3c6c08dc58eb2))) (q (q (w 0x37260da87d89b8f 0x136c6e5c04919ed 0x9526e6c4b71176 0x36f20f9c01303e6) (w 0x133426784511b8e 0x341426f4dbd896e 0x373e01182549b8f 0x374645d847509bd)) (q (w 0x374e23b88f30a5d 0xaac1c282830e89 0xffc12982550dae 0x53c0a8811d07fa) (w 0x7fc14183fe9bab 0x375e129824f02aa 0x113c61b8bbf0995 0x375c2d9863d0c76)))) (q (q (q (w 0x109c36b86db0e5a 0x375445d84df1b02 0xb9407380ed096e 0x1b6c21384de9bb3) (w 0x142c5534ddb9b1a 0x1dec220841d154f 0x94c01e8c349bbb 0x338a61ac21d084e)) (q (w 0x10744be87791b46 0xe2c1c383f89bbf 0x30dc2d04de18eaa 0x144c3c584150996) (w 0x375445d84df08ea 0x196c07380ed096e 0x376c36b89b31bc2 0x30d407380ed096e))) (q (q (w 0x1a2459e4de38b26 0x37841d781fb0cb6 0xe14698872d0ec6 0x2d941fe83ff0dae) (w 0x1452344c593029e 0x2d8426543918722 0x156c5ae4b61882a 0x29e430d87450882)) (q (w 0x1f2c5908b3d048e 0xb3416c8ddb0dae 0x11ec53c4b219ade 0x16943c58ca9048e) (w 0x1d1459b84c90a42 0x164c16682d9096e 0x39c07689b30dae 0xfec0a78dd09bcb))))))) (q (q (q (q (q (q (w 0x196c290838b0f16 0x1d1433f8b37073e 0x3b425b86d71366 0x143c32d4dd181ce) (w 0x1eb46f0852f1bcf 0x2d026f4cddb0dae 0x376c2208ca9084a 0x17cc59e4b41896e)) (q (w 0x37ae10b82491232 0x29e412781ed146d 0x196c1908deb1bdb 0x137c23a85930cf6) (w 0x2d0408c8d6b1176 0x35bc2c984b70a42 0x37be23b88f29bd7 0x37ce2ae8df189b6))) (q (q (w 0x2cf26fac1b500e5 0x9345e784751612 0x4646b588bb09be 0x106426684511642) (w 0x196a584c4b7099e 0x2cf43e986870642 0x22ec26f824d08ea 0x14845a081191ad6)) (q (w 0x11442c98d6f1612 0x12dc2678419099a 0x12dc6f44b09859a 0x36045e78d989bd3) (w 0x37de6f481191176 0x36345e787ad0a5d 0x133c22884df09b6 0x14ba6fcc4b7099a)))) (q (q (q (w 0x1a2c1fc4dfb887e 0x3784115865b0556 0x167436786d70e66 0x5641298255023a) (w 0x37f620c84b71ad6 0x10b26ffc4751bdd 0x1a42700c52f087e 0x8ac33f82510b3e)) (q (w 0x1b3c36b87330e8a 0x5640ae811d07ee 0xb3416c84191ad6 0x1eb47008df89c07) (w 0x56408e8d8d0f0a 0x12dc26684cf08a2 0xc946b58de89c03 0x12dc26684cf08a2))) (q (q (w 0x12cc0ea85909bd3 0x1ad46f48e059456 0x18bc5848deb10e6 0x106426684510a36) (w 0x53433884d70a0a 0x12dc26788690986 0x37da6f4cd6f0b26 0x37a443782e51bd6)) (q (w 0x114419285931ade 0x12dc2678419099a 0x380435a8e049bd3 0x12dc266851b10e6) (w 0x153c6f84deb90d2 0x37f451584b30b12 0x114428d84b71b8a 0x111a515c5210832))))) (q (q (q (q (w 0x37162b185690126 0x18c25985890196 0xb2c1718e030fce 0x146c6f581cb1456) (w 0x135c2828419099a 0x21a4261814d0ce2 0x36f22c4c4b7099e 0x37a42c4886f05ca)) (q (w 0x12dc2678419064a 0x193c2c98c5c8b13 0xe141d7826d1a62 0xebe0dc8d3d07fe) (w 0x33e42be8c5709b5 0x149422883af1612 0x26cc0ae806f099a 0x1b5c3b18d8d0f0a))) (q (q (w 0x6e40ab811d0232 0xebe25b84cf0832 0xb946de88ad1919 0x6e40ab8d8d075e) (w 0x12dc2678419099a 0x16261928589075f 0x28ae22086e700e5 0x2062584cd8d1ae1)) (q (w 0x374459045898b12 0x378c17282d9059a 0x12dc2c98d6f16c2 0x162407380ed064a) (w 0x137c0348dc09643 0x370a62ecd8d0db6 0x12dc45d84df08ea 0x12dc62e87851baa)))) (q (q (q (w 0x1d026dec0e701da 0x33ec5424dc196ba 0x37a66d1855d1bc7 0x1b5c3eb8dc10e82) (w 0x39c07686db1366 0x370616682d90c5e 0x378e3e88de30e81 0x33ec5b0864f0d4d)) (q (w 0x1d626f5c7d70882 0xe4c3e7865716c2 0x5cc54286830c42 0x37ae6f587190e8e) (w 0x11d41fa83f70ab6 0x1a445d84df02b6 0x39c25b8dc1023a 0x36f416682d90c5e))) (q (q (w 0x166c1cf86909b83 0x37443a082510c9e 0x26cc36787330456 0x39c0768151023a) (w 0x2cda6e8c2cd05b2 0x37c63c587410a42 0x37de290867d0d25 0x1b5c6ea8b5d0f25)) (q (w 0x3b445d8dfd823a 0xb946f44e0181ce 0x19a44544de98f26 0x2c846e08dbd05ca) (w 0x37446ea4dc18b12 0x374659a80e701da 0xfd41fb8df71bd5 0x37c44d9806902b6)))))) (q (q (q (q (q (w 0x36f417282d9059a 0x2cd46e884df08ea 0x39c07684b71b82 0x16262c48b211c02) (w 0x15ec237851d0f15 0x12dc2be84db19aa 0x323436e857e9643 0x26cc590855519f2)) (q (w 0x1b760dc811d1b1a 0x15746e0c55b0881 0x38062f986909be3 0x132a2c4c5891031) (w 0x32bc4bb4e03882a 0x106468b8d050436 0x133c6518bcf08a2 0x12dc5e88475099a))) (q (q (w 0x3442702c11f1176 0x11d46664e0787aa 0x382e07380ed1c13 0x1a41a383f504a5) (w 0x381c705824b0432 0x22ec25b8bd11c0a 0x345c5154e07823e 0x2f3c2288419036a)) (q (w 0x133426788c91946 0x22ec25b8bd108ea 0xf4c55f4a2b823e 0xc74414853d1996) (w 0x142c289865b0cd2 0x109c6ed8b610882 0x12dc5e884750b26 0x39c076811f1176)))) (q (q (q (w 0x2afe2c48e071456 0x22ec25b8e0917a1 0x28ac07380ed023e 0x28ae55f85891c0e) (w 0x2f44515804b12a1 0x162625b8589023e 0xf941a682cb1845 0x218c1ab83bd161a)) (q (w 0xe2c49f495190a2 0x1334287865b0eaa 0x164c45d8119064a 0xe443aa4a2b896e) (w 0x7244a843918ca6 0xe4432d495190c6 0x19a44a885210cfa 0x1b5c5a08a2b02a2))) (q (q (w 0x12dc2c98d6d16c2 0x46408a8589064a 0x360a1c8c8bb023a 0x1a0c1ee81530da2) (w 0x1a9435681538afa 0x1d52515c6850a5e 0xf945874abf8716 0x11442c48a2a961f)) (q (w 0x1d9c6c687ad099a 0x11dc237843f0d9e 0x4742678419199a 0x136c1c888bb0232) (w 0x2c3c4314a2b896e 0x28ac4798c2390a2 0x133c20c8ccd08ee 0x45425b84db0b12))))) (q (q (q (q (w 0xe4445d811d0232 0x954151822a9457 0x15142234e0984a2 0x3332707c5391c1b) (w 0x3b43348c231bde 0x46408e83911456 0x12dc45d84db022a 0x15cc6bd43918b12)) (q (w 0x137c0ab806f08ea 0x2f3c5a081191ad6 0x35bc1c88589099a 0x12dc2c98b611ada) (w 0x39c2ad8b409457 0x35bc6b68b611456 0x28ae1c884b70b26 0x1e8c5a0c4750ead))) (q (q (w 0x11445e7852f1bf2 0x35ae25b84cd099e 0x55c6b7cd8d1919 0x12dc26685730aaa) (w 0x1b6c03481589af7 0x142164df99b1a 0x36346fc877f09be 0x2f3c2ae84410eb2)) (q (w 0x12dc26684cf08a2 0x384625b84cf0832 0x137c709c04b04a1 0x382270ac11d00d2) (w 0x1b3c26f873302a2 0x3b425b8e151c16 0x1d4c55c4e1781ce 0x167434b865b070e)))) (q (q (q (w 0x142c28984cb0b3e 0x38662cf89929573 0x26343484e1b8992 0x18845428abf070a) (w 0x70c23282e70e8a 0x132c70ec1ed0cf6 0x1f3c126815b1c36 0x1e1c3918d8d18ba)) (q (w 0x2cd407684410eb2 0x39c70b81ed1572 0x157425b83251c22 0x162433488630aae) (w 0x56a55cc3911456 0x1f3c126852f1c3a 0x1c8c6c68c5d0f46 0x11043ab87590f0e))) (q (q (w 0x214270dc55b0aba 0x12dc70d4b5f96be 0x386e70b80e701da 0x12dc70d8e190995) (w 0x2d7c70ccb351c2e 0x385c07181e90cd2 0x2ae42ab83251c22 0xe462c483911456)) (q (w 0x47c45d8aab1a21 0xa945b08cce9457 0x195c18e825303da 0x31540348e15068e) (w 0x38145158e0b0432 0x47c45d84b717a2 0x2c3a1c8c3911457 0x162440b88bb022a)))))))) (q (q (q (q (q (q (q (w 0x2f22555c391102a 0x43c4c583e5178e 0x165c1de81e3152a 0x162440b881506ae) (w 0x207c266851b0a9e 0x12dc26784191af6 0x289a55cc3911556 0x146c15c86c1138e)) (q (w 0x7a40f18a95031a 0x165c1de8335005e 0x38c33488291426 0x20541ab8aab1572) (w 0xe442c4881709ae 0xc7c0ba80dc8573 0x110438c86db15ce 0x2f3c22884191a2e))) (q (q (w 0x11d426684cf1946 0x47c45d84b717a2 0x376c5b08dc081bb 0x12dc5e884750b26) (w 0x32720bac11f1176 0x271e0f186b90a8e 0x284e2a784d71426 0x156c61c8d311c01)) (q (w 0x194c32b83471557 0x11d46668c550096 0x284c41484b717a2 0x37407680e702ea) (w 0x130c0a6811f1176 0x284c4148b350ce2 0x205c15c811f1176 0x130c33885890722)))) (q (q (q (w 0x1e8c2974175829a 0xe4608c8bbe8573 0x284e2288589823a 0x9542d983f50d59) (w 0x5c0118b3b04a2 0xb643a04ab9977e 0x382412a82a30e6a 0x284c00b802304a2)) (q (w 0x2c3e08e811f16ba 0x1f0c5afc67f18d5 0x2f2629087571232 0x1a4255cc4511571) (w 0x10fc2978c6b8cfe 0x1e0c2fb842d0e7a 0xb9416c87a50f72 0xfdc15187330e72))) (q (q (w 0x94470482550372 0x284c00b80231676 0x133c22888531572 0x47c25b84db099a) (w 0x1e9645d811d0232 0x14a426584531325 0x8aa656ccad1573 0x32d40ff825304da)) (q (w 0x4646fe4d119c12 0x1e9407688531b83 0x25423d2c8bb02ea 0x2a3a6fec3ef11e6) (w 0x3822702c85106ae 0x11dc708c4410e76 0x38142908dfd0b66 0x5c01182510422))))) (q (q (q (q (w 0x133c22886691426 0x47408f8115099a 0x37f625b84db1176 0x10943348cad12a1) (w 0x1b5c399872d1a22 0x37f407681510d9e 0x46408e87a507de 0x22ec26d8115023e)) (q (w 0x1e960ba8325096e 0x15cc656c6851b35 0x16be2d7865a9b37 0xe146fec387150a) (w 0xb9c16d8bc9199e 0x19ec22087230386 0x15cc25b88630aba 0xae26cdcd9b0546))) (q (q (w 0x157415cc7571792 0x2f261fb82e505b2 0x94415185731b36 0x2cec00b802304aa) (w 0x2f3c6df84510722 0x12dc2668175099e 0x15743ac4d9b8f4a 0x47c6cd8e090e66)) (q (w 0x11441c880170046 0x1e945e78dbf099a 0x366e25b84cf02ea 0xe141c385af11fd) (w 0xb6c33d89190572 0x1c8c70481c305ce 0x15cc25b84410e76 0x157412a82510546)))) (q (q (q (w 0x15cc6568e051c2f 0x366c1f782510422 0xe4400b80231676 0x2f3c0ba8115023e) (w 0x133c2288dbf0f4a 0x25f2656c4b7099a 0x137c0ac847500da 0x133c5e78451195a)) (q (w 0x1e940ba84b7099a 0x2d7e1cf8b5e995b 0x39c36d855d1bb9 0xfea6cdc11d01da) (w 0x9441e886831bfa 0x2d2c6ea8cb50f26 0x1e946cd85291bbb 0x1cb468884b7029e))) (q (q (w 0x39c36787330dae 0x47465680ed02a2 0x366e1928175023e 0x34440a789931bb9) (w 0x1b3c39986d70e5a 0xc9408f811d02a2 0x366c265858908a6 0x39c0768175096e)) (q (w 0x142c6b84d9b995a 0x37741c884ca9bbb 0x25426eec11d096e 0x12dc55c83ef0cd2) (w 0x5d436d8d9b1bba 0x45407380ed0f4a 0x32b40a8811d023e 0x1b6c65a8e1492a3)))))) (q (q (q (q (q (w 0x1a9a55cc72f18ba 0xfd412886830b66 0x366e3968cb50f26 0x196c14186a107f1) (w 0x9546f085b103fe 0x33343968d9b04a6 0x378a6cdc4750dae 0x32d41fa82e50e52)) (q (w 0x38546e1827d059a 0x11d40ad8d9b084e 0x366e55c878509be 0x2a141fd85ad1661) (w 0xb643c98da30d06 0x1a842d8865a9bbb 0x37741fe8dd71bc2 0x55436b8ccd0e5a))) (q (q (w 0x33326ebcd9b00d2 0xf5469683470432 0x37861ea86a69bbb 0x39c26f84751bad) (w 0x37726ebc4b701da 0x377625b84df08ea 0x25443d288531bae 0x5d465680ed01ce)) (q (w 0x271c44f4dd7864a 0x14a46fec66d111e 0x53426b84c30882 0x12dc1928ab90a9e) (w 0x137c23a86710a16 0x386e07680e7096e 0x107422989931bf9 0x53426b84c30ce2)))) (q (q (q (w 0xc9455c877b0a9e 0x39c70d84b70996 0x32d41294dfd81da 0x155c6fe4e1b84a2) (w 0x1e9465689511bae 0x11445df417582ea 0x5d60ba88188f4b 0x25f24a8c017177d)) (q (w 0x137c0ac8475002e 0x375e00b815c995b 0x133c2668d7b0ae6 0x2f3c6564d7b896e) (w 0x133426784511176 0x156c4be4dfd896e 0xc6469883ac9c3b 0x387e41681f10666))) (q (q (w 0x1d5448885b3131d 0x196c70f8b5d0f26 0x10fc2878ccd0b26 0x387e36b87630a5e) (w 0x1484710cdef0881 0x47408f8e1f1c47 0x1eb426684cf08a2 0x46425b84db1bf2)) (q (w 0x133c45d8a131176 0x36ba70fc4b7099a 0x27a4199831904fe 0x1ab2713c82d1c4b) (w 0x136c1fa8b0f0b66 0x133c26688bb1c4e 0x2dca587c2a3096e 0x20fc4f4834d0ca6))))) (q (q (q (q (w 0xfd445c4b73905a 0x9541088b0f16e6 0x5c0118b3b04a2 0x12dc2678e1f0832) (w 0x2c3e45d811f022a 0x3bc0768dc11059 0x5d445d8381161e 0x2d121c0c671029a)) (q (w 0x290c3aa883b0706 0x17942c982cb0cb6 0xf145ee8ccd081a 0x12dc297843f0a1e) (w 0x75c41583e50dae 0x47c41a883d0d72 0x46408e8d8d0f5a 0x133422884db1176))) (q (q (w 0xeb2587c4b7099e 0x27a4199828b0632 0xfbc5878cc703e2 0x47408c86d70ec6) (w 0x133c45d8a131176 0x3882587c4b7099a 0x133c587852108a2 0x136c45d8d8d099a)) (q (w 0x290c46c4b0f896e 0x324246cc5e51a22 0x5e446c8597168a 0xf1420681910596) (w 0x20f435c854717ba 0x20ac1f281c9106a 0xe1415983dc91b3 0x2dce4b088f31172)))) (q (q (q (w 0xfbc59a8dc19c46 0x34442d988f29c3f 0x54446c8e1f1c36 0x1cb458780e301de) (w 0x1b3c36b87330ece 0x47408c811f1b1a 0x236625b84db1176 0x2c3e35c83c50819)) (q (w 0x20ac41a883d07ca 0xfbc7128e1f8366 0x16cc7044e218596 0x136c711873b11e6) (w 0x2462711c251096e 0x2462712c8f308ee 0x388c7104e27884a 0x8c12882550546))) (q (q (w 0x2cec26684cf08a2 0xe0446c80ed00da 0x12dc45d811f023a 0x37e46b8438182ea) (w 0x23660f889e90636 0x2f3c6df83911959 0x12dc26684cf08a2 0x2f3c46c882e8723)) (q (w 0x12dc26684cf08a2 0xe461c081750722 0xb3417285931bc5 0x368c5848dd516c2) (w 0x26cc6b2855b0aba 0x12dc08e81510dae 0xb646f448d981ce 0x1e1c6ed8c5d0f9e))))))) (q (q (q (q (q (q (w 0x156c584c4410eb2 0x20ec0d98bd898bb 0xb8c172815b0fc6 0x164c7058dbd00d2) (w 0x137c23a8c5d16c2 0x12dc41e854711b2 0x3bc41a80e70a9e 0x37446f28dd491b3)) (q (w 0x2cd470380e7023a 0x36f636b875498bb 0x16642cf865b1c2a 0x144c6c484cb166e) (w 0x11d458484b70a16 0x236459a8c5d09be 0x3bc07384b71c0e 0x2c266c68df091b3))) (q (q (w 0x156c2208ddb1c31 0x2cd458484df08ea 0x28ac41689c7107a 0x135c261867111b2) (w 0x39c2a7814d096e 0x20ea46cc0ef106a 0xb943f1883b97b2 0x151c0e58dd505c6)) (q (w 0x20ea515c835107a 0x1bc21687e31bb2 0x1e140e58d9b00d2 0x20f42a388d91572) (w 0x28ac26f8475106a 0x12dc07780e70a9e 0xd1c10c842c8fc7 0x47c3c283d51a5a)))) (q (q (q (w 0x1f8c25b8bd108ea 0x39c07788d91572 0x369422047e3896e 0x20ee2ad855d0cf6) (w 0x236455c882d0fc6 0x39c0ba80ef0702 0x20f23f1c4b70722 0x2ae43f189c71076)) (q (w 0x3bc073883511b2 0x12dc26b84c30722 0x153c338814d02ea 0x2f2441643918702) (w 0xfbc70b8e1e8fc7 0x328c5e780010fc6 0x133422883811676 0x95415182cb0832))) (q (q (w 0x3b4267802304a2 0xe440368175096e 0x1ccc2da8e088fc7 0xa8c48c873d08f6) (w 0x333a46cc25104aa 0x27a4199831904fe 0x94412a82a30fc6 0x133426784510046)) (q (w 0xe041c880ed00da 0x54c6714381896e 0x315c23b811f0d4a 0x1e146468767075e) (w 0x36343678a131952 0x22ec26d811d0232 0x1334291851d099e 0x199441b4153896e))))) (q (q (q (q (w 0x20f40a984190723 0x12dc26684cf0a4a 0x26cc0a78b2082a7 0x46408e815301da) (w 0x30f470441539176 0x32343998ca908de 0x10640f88d8d0d9e 0x22ec08e8119023e)) (q (w 0x148c28e84cf09b6 0xebe25b80ef099a 0xc6413f82a31b5d 0x27a4199825104aa) (w 0x5740dc85890046 0x148c29283af12a2 0x54c07784cd099e 0x12dc45d8119023a))) (q (q (w 0x54e0ba83810aae 0xe061d181f70665 0x1aa4356850f1b4d 0x1f8e36b83af9b46) (w 0x3bc20c83811b1a 0x20de08e811908a2 0x27a419983f3127d 0x25440ae8a130046)) (q (w 0x133c2288817106e 0x136c40980ef099a 0x22ec08e8119096e 0x2d12515c15302ea) (w 0x290c4128ab994c2 0xf1420685e50596 0x333441486b917ba 0x136c266843f0a42)))) (q (q (q (w 0xf940eb811d0232 0x22ec08f88151456 0x204c07784cf0832 0x28ae0ba84b702a6) (w 0x11445158dd30881 0x1eb440f84db099a 0x3bc26784191b1a 0x5d445d84b71026)) (q (w 0xacc7124a2b82a6 0xea4584c8f31172 0x19944148bc98a42 0x8c4f483330632) (w 0x136c51588211426 0x133426784511176 0x5d425b881301de 0x1046fa4a1382a6))) (q (q (w 0x363426f815902ae 0x10646b88a2b8dce 0x12dc26684cf08a2 0x3bc40b8a13179e) (w 0x2f660a981751026 0x8c19983a50a5d 0x11043ab8d8d0f46 0x205c5ec8dfd0aba)) (q (w 0x12dc26684cf08a2 0x204c0778a13179e 0x35aa40bc17502a6 0x10b418d859317b6) (w 0x137c0ac80410db6 0x11043c58d8d0f02 0x2f3c26684510aba 0x12dc07784cf0832)))))) (q (q (q (q (q (w 0x54c0ba881317b3 0x15c1aa4bdb9426 0x36340088177001e 0x35c408f8815022a) (w 0x75c1f281ad0362 0x37f408a811f102a 0x153c5e7881717b6 0x133c228881f1426)) (q (w 0x54c40980ef099a 0x2c8240bc175096e 0x9b41d6481f8372 0x194c34183dd065e) (w 0x11dc40f86a519c6 0x26cc64687670ec6 0x10646c686cf0dae 0x133429284db099e))) (q (q (w 0x47c08e8119096e 0x3bc40b8d7b1176 0x207e0a981751026 0x27e623b82b313f1) (w 0x194c18c86a5127e 0x57401181b913d2 0x47440f89510b12 0x22ec26d811f0232)) (q (w 0x114440b8d7b0a3a 0x204c07784cd099e 0x5d625b817502a6 0x38022c4c6691021) (w 0xd6c1a84813874e 0x207e0f6824e902f 0x1ce41d787930456 0x2ce421643af96ba)))) (q (q (q (w 0x1b6c3c080d91427 0x19ec23b84410f16 0x1fea590c04911e6 0x2a344174b398b12) (w 0x4141de8a9497b7 0x14845904c3d86da 0x136c45d8bdb1643 0x133c20c84cd08a2)) (q (w 0x16b432d4c5d896e 0x10fc2878911085a 0x1e9c6b5c52f1953 0x3643b887750efa) (w 0x1242288bbf083a 0x4845df47a789b6 0x22ec25b87a69ae3 0x8c6b18d048f4f))) (q (q (w 0x23cc23b897d002e 0x32a47134d7b8a42 0x1ccc3a0873f0456 0x2f043564d9b8e7a) (w 0x1e0c6cd83d51a5a 0x214c5ae82d90f26 0x8c12a82510546 0x11443d38003002e)) (q (w 0x22ec25b84db0092 0x136c02484511af6 0x1e7a3d3c8bb096e 0x143c216865b0f06) (w 0xe7c15c4bc1887e 0x1cf215cc5211232 0x1ccc3dcc7b916be 0xb9415c84251c12))))) (w 0x95412882a305b2 0x2d7e22880170046 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(19,6789194545579406041221),(23,125355601207437),(25,18135842856281024290144260),(27,8412530502476195242009),(44,126457663250575),(47,999917878961823879),(87,68010157747887788702957702),(92,68725181653069),(96,33853944789827131569438764),(104,8117540287062320873620),(110,3726634162789846032404),(123,76473450268042321884119185),(125,65289927187903518518485139),(133,65289853400915678338285701),(134,84122639433780),(169,6198650992155781570585),(186,756671263690891289),(191,104466222637203),(202,1004423675800354956),(204,454892702778335252),(205,1004423673317326988),(209,563000535318634528),(243,9335065917328413089937),(249,454889953395122181),(262,1026918033095172228),(274,17531416839961858464342022),(287,8560329690579020873862),(293,247720521641435143),(299,1035925232752582793),(313,220455974060076),(331,113260906021007),(332,67103500276664964442407060),(333,9445800424966601416864),(334,1067474069577007252),(342,30239925592079),(348,170159794680888893517279396277449465905196),(349,68727060865116),(350,131957436039345),(354,84023517582450822507331602),(367,2271852729299684337512623165022254),(382,8892267488468502978700),(386,106115355779217),(393,972895730905170070),(394,348491185430730741382270250912280632098960),(401,15089697890763104739346),(448,454899300049461268),(454,30829748429675369062522886),(456,139100301328436),(458,999917878961578119),(459,35737819299862),(460,423386197419933718),(471,37272796641320116714035013668082946048807571628038),(475,12685058222),(476,16980091054),(480,12953559214),(500,105015642800300),(502,67102467358087024095707278),(528,68725651243067),(544,224306412503116),(558,119860794867909),(561,14429642884),(562,8187682863),(575,5839118351),(578,9445746396616225054880),(579,118761685901462),(584,1085494518219399313),(608,14351972260597132320786),(616,4612140928724500062228),(625,14966907031),(641,77380439978843247752970392),(664,4575211414528975290444),(670,20771662115917615945649282286008549382),(708,99516003876888),(714,213861857525859),(727,4501505510174120886311),(734,1121527164670107745),(742,1121527164602982497),(753,68727060865084),(774,633901471333153050184327233708),(794,9298185950420471021628),(795,1639378441399312433),(803,633901471333153050184327495884),(804,999903583431557270),(825,1013422079700615318),(826,999903581149773966),(836,9409543089573630755317315991699625297100285296644),(842,68726725247036),(853,60479448268859),(869,213856219611140),(870,2039932),(871,216055242866692),(872,6308634671),(873,67625669918740),(874,213858904293420),(875,222652312633348),(876,3318039),(877,224851335888900),(878,2048763556633712892450439201701892),(881,3252489),(882,3318025),(883,3350793),(884,1085469776657350801),(885,3219725),(886,68723839295520),(887,4501496501875354517541),(888,3318029),(889,3186959),(892,3318031),(894,3252501),(896,3318037),(897,3350805),(899,3252503),(901,16979525716),(902,3350807),(903,3186971),(904,3219739),(907,3318043),(908,3350811),(912,3318049),(913,3350817),(915,3219749),(916,3252517),(917,3285285),(919,3350821),(920,3186983),(922,3252519),(923,3285287),(925,3350823),(926,216057927548972),(927,14646976032994075500562),(928,217707194990636),(929,14499402080404399087634),(930,222105241501740),(931,224854020571180),(934,3285297),(936,68725651152941),(937,14351828127814722674706),(938,14905230450026009223186),(939,213861052039244),(940,216060075294796),(941,220458121805900),(944,2515266401832800720248480370884612),(946,3350845),(950,3350847),(951,106115154387079),(953,3219781),(954,3252549),(955,3285317),(956,3318085),(958,3187015),(960,3252551),(961,3318087),(963,222657145061452),(964,14942268070955837972498),(965,217709342736460),(966,14647120165776485146642),(967,14757800630218742456338),(968,218259904036963),(969,1819489987478298665),(970,67076719501374),(971,3318097),(973,224307217989731),(974,216060880781411),(975,222108194734179),(976,1085495069048758447),(978,3689767687441614946308),(979,31903500377511246847773978349527269417),(981,3318109),(983,192970331111500),(985,3318111),(986,486444288650321940),(988,973058653942692927491902128172),(989,454900949786730537),(990,972861642084778119),(991,18135842856281025699545094),(992,1044962120432017577),(994,55617339886205993157959774),(998,32946549349750620708782124),(1001,250093509938992619872183500836),(1004,508942496181780497),(1005,508929300297359377),(1006,454896551270432809),(1009,67792534561813272292497836834474213380),(1015,3542180230654153293840),(1019,184667377475059719),(1033,563017030409134125),(1035,855784546662293654),(1039,454889953663721510),(1043,833231906056503320),(1051,137489696551489132399444381983768160968727),(1053,1837537373819953237),(1110,463924093772251215),(1111,689131017068421254),(1112,84122438606985),(1113,382835107532316694),(1114,101167217877125),(1115,846777897163497605),(1116,8389378110),(1117,51682885672982),(1118,2361467001750143008812),(1119,6308913214),(1120,382838957232504857),(1121,382838957366747161),(1122,990910679572062229),(1123,2028384578034299038793861311807492),(1124,391843406298685460),(1125,67077793439806),(1126,15101321420),(1127,51682885394454),(1128,34088551882774),(1129,50583374045204),(1130,10268893316),(1131,119307280056404),(1132,1092865836982787079590684291614834700515868678),(1133,12147720312),(1134,1134995625105686592),(1135,833250047998459944),(1136,12953575596),(1137,7969862735735947444360),(1138,60480052568134),(1139,119305065463832),(1140,534845713204365852970920181800),(1141,1116981226327769152),(1142,119307280056406),(1143,77378373745326616365760657),(1144,833201119059836952),(1145,8389509214),(1146,68725785616399),(1147,3800484172986658922534),(1148,136904298913942),(1149,60479448473622),(1150,101167351906367),(1151,8389509182),(1152,837769048171552933),(1153,136901479833663),(1154,68725785501751),(1155,3172948079714691497988),(1156,828746454143238280),(1157,106115355779241),(1158,30240126828564),(1159,35737819283488),(1160,7382720599),(1161,9445872508951536042172),(1162,184668476852469765),(1163,16979230772),(1164,3320765255823988736044),(1165,828762948092739719),(1166,2039860),(1167,7010591510957722353799),(1168,972883634532065416),(1169,77378373727311667630825632),(1170,563017029805056045),(1171,62129319952446),(1172,14832804046),(1173,15089679859869974413318),(1174,127558852092039),(1175,1153060609002676412),(1176,119307280253014),(1177,7010591510958125162646),(1178,9297843613625530097688),(1179,88520954478656),(1180,1153060607592603709),(1181,1013428677844189334),(1182,6510305342),(1183,6308741171),(1184,84122639843460),(1185,16980353230),(1186,46733808001044),(1187,436896996973273110),(1188,140750441873553),(1189,100615582834820),(1190,9445872482560236716185),(1191,127007486173270),(1192,3689691126247949672454),(1193,454896551270359060),(1194,35738154885152),(1195,32989040254996),(1196,959350843269759108),(1197,117108257235078),(1198,10268876934),(1199,972895730301067399),(1200,8389361724),(1201,8389492796),(1202,15905824828),(1203,60480052420678),(1204,35737819299878),(1205,7969822190145161461893),(1206,53332153090118),(1207,45633759518740),(1208,201766424133708),(1209,33854018585810625662386222),(1210,495452589698629654),(1211,3320765255821304053764),(1212,310770916827136005),(1213,32989040255012),(1214,3689754181594427990020),(1215,4612194984565687156772),(1216,16980336855),(1217,14899970267),(1218,34088551882790),(1219,463926291520200745),(1220,10182836929063844724743),(1221,12147925126),(1222,37782953708079925550268453),(1223,454892702644117542),(1224,51682885673030),(1225,8389492828),(1226,35737819324454),(1227,54431530385428),(1228,486444289657053225),(1229,9445818439364708327584),(1230,8855464076159572877366),(1231,563017031214440493),(1232,4612235519708495314993),(1233,2039892),(1234,12953575613),(1235,140750441873584),(1236,67077793439838),(1237,414377898519330836),(1238,508960090515308561),(1239,131956697178221),(1240,2140029502323630850052),(1241,218254266122244),(1242,2039908),(1243,184665178586136593),(1244,563017029805154357),(1245,201764276387884),(1246,3914975527546003584288477463912468),(1247,563017029805252677),(1248,67623992074260),(1249,127005875298344),(1250,127004800630824),(1251,626472621581253276056335949976),(1252,12818792558),(1253,477901681466801135825560903729),(1254,4612100396326712680473),(1255,990895284665188492),(1256,382836208453320729),(1257,11678351515),(1258,125350030385157),(1259,563017031214735452),(1260,141303956250688),(1261,563009333223923732),(1262,563009333827764284),(1263,106115557138606),(1264,68725651431484),(1265,563003285440069692),(1266,4169419059958408093734),(1267,382843355278901268),(1268,382835108740366361),(1269,141304224751728),(1270,8707709976289488437393),(1271,1475820599486753849348),(1272,79172421296209),(1273,8117414157133011886213),(1274,7121298999747529801873),(1275,14462535618802949210158),(1276,274849892356520640150032039990),(1277,13826097307),(1278,53332488675360),(1279,136903760986196),(1280,30240126844950),(1281,141304224751680),(1282,869299194305118384),(1283,238708374114467845),(1284,454892702174330888),(1285,118761685434463),(1286,990895282853150867),(1287,68725651243059),(1288,72845455256526777146785932),(1289,807173781578177826368549961734),(1290,10067542163),(1291,14295687315),(1292,6789122479188067024919),(1293,990912327162527892),(1294,563017031214342189),(1295,33854018585804027250196524),(1296,106115691372716),(1297,1013428677844263110),(1298,1013430327178879174),(1299,563009333827960868),(1300,28413077526199610064093228),(1301,1012661249297576467108089462788),(1302,62129319755814),(1303,8892262985418631422092),(1304,109413756493959),(1305,56826302738939599989284932),(1306,131957435981998),(1307,4095641104608263618604),(1308,495452588557656105),(1309,508963387439767593),(1310,7969822193993922060423),(1311,62129320009798),(1312,9445602261634725052576),(1313,62129655570480),(1314,9445818439364976771232),(1315,9445746394417134698656),(1316,77380144799408473029337248),(1317,9445746394416664912032),(1318,9445746396066469306528),(1319,563017031214735420),(1320,7969822190145161576581),(1321,9445854494553160745144),(1322,9187564043226247266488),(1323,846777897163456665),(1324,4612194980714644938793),(1325,77380144655277889710121120),(1326,127005942538415),(1327,532369834232716843631435153543),(1328,12752224443),(1329,1013431976379195542),(1330,846777897163235461),(1331,990895284665188500),(1332,4219177003234163923543927248961668),(1333,855771900198109279),(1334,77380587521266241387331744),(1335,1085473625753428145),(1336,1040432681274491015),(1337,9445818439364641202336),(1338,8191210148874247389329),(1339,101167352111254),(1340,60480052568102),(1341,828762946816958503),(1342,1747442840008957956),(1343,8191183131675536392342),(1344,77378373727311667563593878),(1345,56631627399206),(1346,7382483003),(1347,131951059410985),(1348,9445746381770670342316),(1349,139101174472878),(1350,1482876),(1351,869295895434543254),(1352,37783101318059662709923844),(1353,77380144655275690485457056),(1354,564567155771016743521914978452),(1355,3136320334185749331972),(1356,508960089911697440),(1357,382843355748802580),(1358,563000534983155732),(1359,31131979875570177766735876),(1360,1787959290313760772),(1361,7121289990348714803263),(1362,102266259513485),(1363,52232909922372),(1364,1837530776884428881),(1365,20771662138204466141414310884390985783),(1366,155037179535383),(1367,7382769755),(1368,15053052131384536842321),(1369,508967237811044429),(1370,563012082607071317),(1371,119860458823823),(1372,1085473625820594353),(1373,9445818439365111021713),(1374,463924642386993193),(1375,14905252968024146075666),(1376,4575067281746565644332),(1377,999917878961037335),(1378,508942496047636512),(1379,118207835963539),(1380,14905518706793661481010),(1381,14429888659),(1382,37480832969667857997201452),(1383,212944427136656475319624056836),(1384,3173083187703512612868),(1385,7674638256168252850309),(1386,9445602263833278513312),(1387,37480722248671019093557292),(1388,490942942623146004),(1389,222657614962764),(1390,15089819488501457166344),(1391,217709812637772),(1392,53332421550148),(1393,122610177990860),(1394,34088551628819),(1395,34088551653395),(1396,106115221610646),(1397,118210453504183),(1398,118210453495989),(1399,463926291654434857),(1400,53332421550112),(1401,4501460462632102674469),(1402,4501496501875354673202),(1403,499952891126743103),(1404,3099287203109908037636),(1405,4575220423377497473100),(1406,14967038156),(1407,4169419068205819101221),(1408,3691388975),(1409,2361457992901419450412),(1410,247725470047715335),(1411,74961665957369359715467414),(1412,37782400256208771775676460),(1413,15089990630237180182574),(1414,7121289989799294664864),(1415,9335065917328815685792),(1416,563003286044188704),(1417,67076719501344),(1418,167679415926828),(1419,33852284393686771224117264),(1420,14646962519995230396420),(1421,4612194980717128228900),(1422,486444287844851717),(1423,4132476041012858945552),(1424,20771236190270117380108165284882472964),(1425,3431436709216217350150),(1426,68726255132717),(1427,56631425687559),(1428,563003284902903825),(1429,19042574141505591390339090),(1430,463909248888660009),(1431,30239858483222),(1432,549493036112388155),(1433,56631627227183),(1434,68726255427661),(1435,68725651284027),(1436,83571205636120),(1437,382828510462550021),(1438,59380540940324),(1439,30528771529027799841030148),(1440,1751952487889862727),(1441,463924644199129120),(1442,132504104681649),(1443,139104395829441),(1444,59380540940356),(1445,105565263986752),(1446,55531578957860),(1447,414377896640176147),(1448,118210252169382),(1449,100067705847862),(1450,37480832969669508069965873),(1451,302086689357514680561196957728),(1452,200664764760108),(1453,6308741179),(1454,6308765755),(1455,11419096709591488517494840943821032655660850921477),(1456,454917444139106381),(1457,1040450275608019079),(1458,56631627014151),(1459,72845455265533976401526924),(1460,35737349513248),(1461,1427703210793713745),(1462,486444291670548557),(1463,68726725247067),(1464,8117490733720645304465),(1465,11732692232515917185078),(1466,6493974569610130817159),(1467,972895723387936791),(1468,3800484178484821090336),(1469,12684599388),(1470,1468220762757849127),(1471,5476443726140886613743508215889926),(1472,1643868844672458756),(1473,33853944789819434383802372),(1474,463904850171019311),(1475,463906499438460975),(1476,463901001544548359),(1477,2089231806845254059076751080964100),(1478,761188611106349190),(1479,92918531629193),(1480,292766964148019217),(1481,855785096552505513),(1482,10773389459995748507652),(1483,454914145603756037),(1484,563017030878896181),(1485,33853944789819433645621292),(1486,1992356458997280194564),(1487,62129655570512),(1488,68727060881502),(1489,563012083211083824),(1490,9335137974922383720601),(1491,10402971780),(1492,569517707998561897618575900820),(1493,15101255833),(1494,999917878961954969),(1495,7010550965915685666961),(1496,8117414157133347389573),(1497,7969961814377993674887),(1498,508966138030718993),(1499,1035946675980648582),(1500,972878684850626695),(1501,7969822190145161560199),(1502,7969961814928219381908),(1503,3689691126247949647876),(1504,252569994591212212169598189574),(1505,6789122479188201316485),(1506,100615448576132),(1507,12282159236),(1508,2535533961294506049330354818859061),(1509,62128715882575),(1510,4058707082415199346758),(1511,52232909922324),(1512,391858252256043033),(1513,4612194980714980483113),(1514,75263934305763913476087968),(1515,7969822195093433688197),(1516,30528919148021337955934233),(1517,1015860),(1518,139104060448961),(1519,77380587593311189632098457),(1520,7969862727489610236052),(1521,14647165178680061501444),(1522,6789163011584847675537),(1523,436884902143926289),(1524,1121523865665151129),(1525,9445602261633180622897),(1526,549493036112338997),(1527,9445746397716005126337),(1528,122060287959175),(1529,9445746397715736666272),(1530,8302007728900203028615),(1531,999917878962151559),(1532,127008492937351),(1533,9187523510829600923783),(1534,1153045214564942040),(1535,563003285574262839),(1536,508960090515251217),(1537,60477300727830),(1538,999917328668999815),(1539,7121289990348714901657),(1540,114905475432540),(1541,72846082666534655126773920),(1542,68727060881470),(1543,8302025731202339782804),(1544,9445746396616225063065),(1545,1139534415481462938),(1546,35738154885168),(1547,35737819324438),(1548,391848905400557593),(1549,123709958086810),(1550,508967236401635369),(1551,8892253978219376681096),(1552,563003285440184388),(1553,9297974247153862180918),(1554,8302007711854148894868),(1555,130299711848496),(1556,436884902009765905),(1557,9335137994716412084412),(1558,126457663250599),(1559,1040432681274646678),(1560,14647174191377277050886),(1561,84122639941766),(1562,3800421139084214607879),(1563,1837528577726980174),(1564,3320765255824324354092),(1565,88859848212345678522023942),(1566,68916889154720540321382553),(1567,1139543212715376833),(1568,1842018980395655174),(1569,423386197889835033),(1570,2535603286540910613948541442342918),(1571,855785096552431769),(1572,5030592243528567713122289458528404),(1573,230282539526668469289428901894),(1574,1040457421293019305),(1575,2535603291678992921266053890555941),(1576,16617114660564635238629881849370001412),(1577,563000534513369133),(1578,391858251249369095),(1579,1468229559052197894),(1580,14832083004),(1581,563012082607030308),(1582,3726665689088762740756),(1583,184665178586120209),(1584,9445602264933595422873),(1585,15089544747482167164932),(1586,27204004159657838140555282),(1587,77379554359468630516039833),(1588,68726859505751),(1589,68726724984891),(1590,563003285574426644),(1591,8560329699376254730374),(1592,6752269527285920596103),(1593,3468379737510098706453),(1594,9445854489604955504793),(1595,131957302001805),(1596,5030592243528567605032049909596296),(1597,2292152472784079615701248995540996),(1598,53882177339442),(1599,436899747228819481),(1600,436896998047211552),(1601,62128648724528),(1602,4612122914324513988628),(1603,1035946675980648595),(1604,8117540287060441727037),(1605,454893802491289620),(1606,1837521980522930254),(1607,83572547723273),(1608,633901773527669423098173849748),(1609,3800484172986658922532),(1610,15053092659383337893938),(1611,454892702778163205),(1612,463893304023654407),(1613,47833453633555),(1614,5192910944804581875748044407046296),(1615,2292182186670048214738724150362116),(1616,33539064520742),(1617,391843405828882440),(1618,423386199231766547),(1619,255042852133805447216663412740),(1620,807165016497073259030002417670),(1621,508962289807368260),(1622,16617276999079299553541270503644381204),(1623,47832447107091),(1624,563017029335531597),(1625,1918569481602930360324),(1626,10773348927599706152964),(1627,423386197419933721),(1628,68009936535594184767242373),(1629,84122774061188),(1630,131947905556497),(1631,3209981195393813356548),(1632,9445818456959444689056),(1633,53332421533776),(1634,62127776063527),(1635,3984951630216428855321),(1636,14757823148216879308818),(1637,563017029805154349),(1638,3763487110841554223108),(1639,3505273228957730586668),(1640,382838957635182617),(1641,123709689569425),(1642,53332622811168),(1643,68725651284021),(1644,30829305680793252013326340),(1645,1071983720276615337),(1646,885524789128048197636),(1647,247606143699950350403966746630),(1648,7969822195092963901585),(1649,60478978646078),(1650,60479649800254),(1651,56628540252207),(1652,8560118009301034123397),(1653,77379554481079565961142425),(1654,824258249356419222),(1655,3542193746401240399948),(1656,37782363340203725060235317),(1657,67077793480783),(1658,1044962121572753543),(1659,1918569482702643314692),(1660,1783478785128718412),(1661,13503521126143398363185),(1662,1121500773102198934),(1663,391847256133115929),(1664,68725987008574),(1665,117661570228361),(1666,3763541157889266212870),(1667,968375087236694169),(1668,7969822190145161552008),(1669,463904850171043881),(1670,382835107062530056),(1671,309519165997544756920166334510),(1672,48855051561269917769169213553247305732),(1673,436896997308817433),(1674,216195324652494865),(1675,391843405828792327),(1676,549493036447842323),(1677,14647264289761727758386),(1678,441404995788070962),(1679,6789163015433339715717),(1680,423386199232012307),(1681,215426352397745645625091866628),(1682,9445746397715535364256),(1683,51681207705638),(1684,9187491977934352736390),(1685,855784545857093785),(1686,463918594737496105),(1687,210466129132542415076772069380),(1688,55531914371117),(1689,7932928701997742456968),(1690,1842007985816510510),(1691,4612122914324849532953),(1692,37782252628212986168188974),(1693,25993934493259411985842180),(1694,436884902143983641),(1695,161082346160172),(1696,68726725238869),(1697,563003285440045109),(1698,279808000370424894123485380652),(1699,463906499438485545),(1700,563012082741026871),(1701,162179173105668),(1702,309518561313305554164793163820),(1703,7969952812678377578646),(1704,34156176249234388490338350),(1705,122060287959193),(1706,851249055224209428),(1707,2089231806845364757556692634509333),(1708,17531453733450004876681220),(1709,32989308690468),(1710,67077122302031),(1711,97925795604661681705484313),(1712,1013428127954239648),(1713,4095641094160554164232),(1714,454899299512557576),(1715,727939876666328871027303718935),(1716,382819713698390024),(1717,473727223310031079913923618110876990980102),(1718,454917444138770437),(1719,240188478356786131135161884676),(1720,247614304797868550980628430852),(1721,14646962510098753290244),(1722,382843355748802585),(1723,7382507579),(1724,563012083143811134),(1726,68726859210811),(1727,563017030879060045),(1728,62128782958640),(1729,283753167957860360),(1730,143617668984422448746939432964),(1731,508942496182009897),(1732,68726725271643),(1733,15053106176229332729888),(1734,1842020078028251140),(1735,68726724976693),(1736,309517654139239919536151314476),(1737,855784546662424726),(1738,27203708975711765798461486),(1739,9445602261084499419296),(1740,4575224926977527496780),(1742,698235057715145910666859528210),(1743,4575224926977527496773),(1744,563017031214809165),(1745,222105711403052),(1746,563017029469773901),(1748,77380144857966263972266129),(1749,67627347927078),(1750,62129319952422),(1751,4575080794195117850668),(1752,9482743478550726713533),(1753,56631426015279),(1754,19647332235249081842548777),(1755,508950742452011053),(1756,68725986992188),(1757,14647097629632178044934),(1758,17531416866987303042596868),(1759,391835709247488007),(1760,8276010485937267268516088006574134),(1761,12027736546106338050089),(1762,123710024589453),(1763,252566972055261712116812529670),(1764,508942496181723153),(1765,2619671858843062804484),(1766,28412966877247168307175428),(1767,310774765319159813),(1771,310765968152494085),(1773,123616465476733266517180420),(1774,1927044339605816337703794494291972),(1775,2231312671613581839798668552929284),(1776,67077591801911),(1779,441403896880578610),(1781,10231648936810477264425593746595332829818315440146),(1782,255046176790489844744339136550),(1783,68725785616455),(1784,224306748121164),(1785,68725315878991),(1787,68725584339004),(1789,12839492374438441771084),(1790,3689740674640413638676),(1791,8389255239),(1793,454914145604223053),(1794,76169447894176891979923510),(1796,88859811120683203371794438),(1798,123709890969806),(1799,15101305038),(1800,2069028632356399382493496514510854),(1801,319778115947659271),(1805,88255274414892394825711620),(1806,30226650763595787818016772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691348,get4 s2691348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x254410d8979177d 0x13343d384ce92f3 0x34423d3cc5d096e 0x1dc43bd87310e5e) (w 0x19a46114d11883a 0x45441783ef1af7 0x11dc6714d9b9176 0xcfc19e8bc11a0a)) (q (w 0x25445df802304a2 0x1144024812112f2 0x22ec25b84db1b36 0x8c6b1842c9783) (w 0x11dc3c5897d0f02 0x12dc26d804911e6 0x2f0429084511176 0x5c6f7897c9ac7))) (q (q (w 0x1e9c5e085211ac6 0x136c26684cf08a2 0x1f8a3d3cc5d096e 0x5d440047e38db6) (w 0x15f41fa8ce29783 0xb3448c846f08ee 0x85c48c4c5d96ba 0x30c43a04d63884a)) (q (w 0x11dc67183d71863 0x31741298d631a0a 0x35965a58b5d1aca 0xcfc3a281ed04a1) (w 0x11dc67183db07b2 0x48436d86d7191a 0x12dc26d80491aca 0x3596292851d1176)))) (q (q (q (w 0x1c262ec2d918b9 0x358c3738d311852 0x164c2128ded191a 0x1b941d74c298a3a) (w 0x6ec1eb80710dce 0x11bc23b857d19c6 0x2d7462e8c291a0a 0x12dc26d80491696)) (q (w 0x3594292851d1176 0xcfc40f8740875f 0x338c05983db07b2 0x323423784770afa) (w 0x48466e86db1366 0x136c0248d65075e 0x114441788bb096e 0xe2432d40b38832))) (q (q (w 0x2ce0ba80b2875f 0x25f438680030249 0xcfc6714c29991a 0x3414011847704a2) (w 0x4844bc8951177e 0x114461449798092 0x318c3bd4c298a3a 0x373a631c41d1a22)) (q (w 0x6ec6318d11802e 0x30a4456846f0afa 0x14744bc804918ba 0x22ec25b84db08a2) (w 0x30a45a5882c9853 0x2ce0ba80b30a4a 0x1f4a59cc5251671 0x187451b8ded03da))))) (q (q (q (q (w 0xf723e9c5930b66 0x1f4c53c86ad042e 0x164c06c865b0d06 0x3234682876d0db6) (w 0x1f4e28e8049096e 0x11bc2be81b31879 0x146c25b84db0fa6 0x207a614c59707de)) (q (w 0xcfc20387410596 0x6cc1e683d907b6 0x11bc23b857d19c6 0x48436d89b3191a) (w 0x1241de836d1852 0x338a40fc4b709b6 0x1f4c1b0847711fa 0x12dc26d81151056))) (q (q (w 0xb6c12747d387de 0xf6c19f874103da 0x15f467181bd07b2 0x323438f846f08ee) (w 0x1f4c09086db1366 0x1240ba8b39103e 0xfbc45d84b709b6 0x207e0ed8c3c8fa7)) (q (w 0x2cc22884190fa5 0xfbc08a8d7a8fa7 0x20f247ec4db12f2 0x2cc3e988fd0722) (w 0x147422884b71176 0x133426787a70a4a 0x29ec49340b3896e 0x8f42e343919b5a)))) (q (q (q (w 0x1f4e51083508f4f 0x95247ec0131229 0x33ea48ac013003e 0x245417282d91376) (w 0x349c23b82af1b9a 0x136c69683d50d5a 0x4924bccb5d096e 0x33c48a87930db2)) (q (w 0x2d744bc8cf70092 0x124059817510a6 0x25e645d84b709b6 0x29ee050807700c1) (w 0x11dc2d9833f1c21 0x14a429088f31172 0x2ce612880491022 0x146c614c66d103d))) (q (q (w 0x4c00f8b39187b 0x136c19280b31b9a 0x19a40ba88bb096e 0x18e259cc32512f2) (w 0x1d0262ec46f08ee 0x846e542cf859e 0x12dc45d84cb09b6 0xc94059817518c7)) (q (w 0xe8c19940b39672 0xfc449f4b3983d6 0x8c198833304aa 0x3c46974ce3802e) (w 0x114467187e29acb 0x30523f1c4cf1672 0x1b5c3a087930746 0x9fc1994ce39366)))))) (q (q (q (q (q (w 0x1a042204d7b83d6 0x1ab435484771b37 0x372e14082549b4f 0x12dc26d80491739) (w 0xfac1f44dcd9176 0x36626e7c35107d3 0x1aa4356868108ee 0x374e3bc841c9ba3)) (q (w 0x214c6eacdd11b46 0xc6c19881f103d6 0x114434284db1b9a 0x376625b84cd099e) (w 0x48448681f1177d 0x114445d84db0092 0x378e25b84cd099e 0x26a47044dd99bb2))) (q (q (w 0x30ac3a0885f0e6a 0xc641cd827f0546 0x94442c885b0ca6 0x2434198833304aa) (w 0x7bc20c80170fc6 0x133c28d8dd90006 0x12dc26d8049099a 0x1246974c2b9176)) (q (w 0x3c445d84b709b6 0x26541098ce29a5f 0x136c024885316ba 0x3a407888bb096e) (w 0x30ac6b28ce392f2 0x136c024817512f2 0x20ba4bcc8bb096e 0xa2c2fc40b38166)))) (q (q (q (w 0x30ae0f887b50666 0x376648681ef1bc5 0x296a6f1c8e10815 0x1994424889b06c2) (w 0x102a52dc6b903ca 0x21241b08de587ca 0xcbc0f8839b0cca 0x1ae46e6831b0662)) (q (w 0x26a41154de983ca 0xa8c39e8a5b0e66 0x194c18c839b04fe 0xcc4199825504a2) (w 0x37a40f78419002e 0x133c45d84db0092 0x226a6f4cdd9096e 0x296a6f6c849174a))) (q (q (w 0x18643564a5b878a 0x37d66978de89bdf 0xa2412a80bf19b9 0xf6435540bf84fe) (w 0x11dc23c80bf075a 0x26cc3af8c57199a 0x7c4649832d08f3 0xcb2355c3170d0a)) (q (w 0x1d0404f81eb017e 0x333468583db07b2 0x1dec20e843b0896 0x3c44d986f71882) (w 0x2d6a37bc31701d2 0x7ac4634b5b87b2 0x86c23c4c93862e 0x11e61d6827f049e))))) (q (q (q (q (w 0x1aac5ad8c93065a 0x1d7c6fa83170382 0x31044d987850e3e 0x2f046f480f101d2) (w 0x12dc26d804902ea 0x25e41f786851176 0xc6c6e646ab8166 0x133c0f884190662)) (q (w 0x19944474de9896e 0x34bc6facdd91bd2 0x324e0f88c929a5f 0x9fc12a806318f1) (w 0x2d6c649832d075a 0x24dc3af8d2f062e 0x38c07880e91366 0x2cc35588071bea))) (q (q (w 0x19c4342897907de 0x4540ba84d70986 0x22ec25b84db0092 0x136c6ea88628d57) (w 0x12dc26684cf08a2 0x14841d08b0892f3 0xc6c19789791613 0x7bc0f881eb1b9a)) (q (w 0x1334267845109b6 0x2f244314979896e 0xccc18d83190fc6 0x136c02489790662) (w 0x133426784511176 0x2c244394979896e 0x114426d831b065e 0x2c2625b84cd099e)))) (q (q (q (w 0x38242d988f30759 0x1d0436a87350eba 0x95418c82a31af6 0x5c198833304a2) (w 0x22ec26d804903de 0x2c225e4c4b7099e 0x373418d833103d6 0x35944bc83ef1792)) (q (w 0x22ec25b84db0092 0x25e46718dd892f3 0x2c260ba80b30d56 0x22e41d483db0e81) (w 0x338e050806098f3 0x2c241f781c108f1 0x2d6c649832d18f2 0x26cc3c2871f0ebe))) (q (q (w 0x4846ec80f11882 0x1aac0598979062e 0x12dc45d84db0092 0x11dc3c3447982ea) (w 0x194c49f86a5157e 0x358c39a8e088d57 0x25f24bcc2510e82 0xe1435448ad915a)) (q (w 0x14746824abf8d06 0x377c3b04b098a46 0x22b455f8b0908ee 0x7ac6e6831b065e) (w 0x22ec26d804903de 0x37a4291851d099e 0x1d8625b84cd0a4a 0xc6c3f18bc91b99))))))) (q (q (q (q (q (q (w 0x12426687610662 0x359445d84b709b6 0x22ec25b84db0092 0xeb413f824e8ec3) (w 0x33323f1c3d5067e 0x1f8c68586ad08ee 0x2d6c649832d18f2 0x376407889b30ebe)) (q (w 0x2cc3b083170242 0x12dc26d804902ea 0x15f2059c4791176 0x1ddc20e447988de) (w 0x1d86228852f0f52 0x16523bbc7870f3d 0x10744be8771084a 0x11443b0868b0cb6))) (q (q (w 0x1ea61e2883e8d17 0x1e2a3f1c36102d1 0xb3a456c5290a42 0x151c44742cf85b6) (w 0x2c262a3886885b7 0xb3c1518cdd04a1 0x356a167c9b30e82 0x10ec6fd4bc98742)) (q (w 0x2a7c167824e9a5f 0x93c1098740859f 0x13343d284ce953f 0x3c40f7890c8f4b) (w 0xe743c98a9e9ab7 0x2a7e18b832d0746 0x20226bdc2b1013d 0xcd26e6c85b1bda)))) (q (q (q (w 0x1eac6974dd586da 0x17e456687c90aaa 0x1ed45e78b39169a 0x17e60f884b7099a) (w 0x942566c0411c25 0x2b3426f8047007a 0x37666cf84ce959b 0xb8c0df4ddf899a)) (q (w 0xcac6d183f907f6 0x19944354de983d6 0x380a6fac8731bdb 0x1b6c6fcc441169a) (w 0x17e456680f101d2 0x156c2ae8df503e2 0x37322fcc0b3096e 0x30fa6e6c1d10cca))) (q (q (w 0x37ee44788590bfa 0x37ec6e689c70ffd 0x373433282da9b9b 0x217a16dc4d70986) (w 0xb6c406889314b6 0x1b041b0899a85b7 0x2144454889711ba 0x155c16d88631022)) (q (w 0x26cc3e342db8a9e 0x2d3420c831b1856 0x7c426684cf0662 0x156c2ae8df88f8f) (w 0x7c456687c71882 0x12dc33885f905b6 0x366216dc0b302ea 0x114456b863f0ae2))))) (q (q (q (q (w 0x13342678bcf1672 0x18fa2fcc2e51b02 0x320c6cc47c788a6 0x110246ecd810a16) (w 0x2b5a3e3caa90f8e 0xffc2ba863f08a6 0x310456681eb0656 0x17e41728d810f8e)) (q (w 0x2b3252dc551096e 0x15cc62083ff0656 0x360452d84cb191a 0x296e25b85f905ca) (w 0x114c56b83a307f1 0x360460e863f0d46 0x37a45664c1d85ca 0x11043c387231882))) (q (q (w 0x132c2ad8c1d0896 0x36042fc8a5b11ba 0x2cc0ba84b705ca 0x18c12945f985b6) (w 0x12dc6ef4a5b8422 0x155c60ec55b0aba 0x157470e4c2b8166 0xd844a64c8381e2)) (q (w 0x377e0998c489b9b 0x73c1b08dcd0d72 0x37e64e388069b9b 0x18fc1658dcd1081) (w 0x130c641844b08a6 0x27ea641c0e309ae 0x1ae42c681910952 0x373442387a90fca)))) (q (q (q (w 0x237422482cb05ce 0x320c265851b1b32 0x38c4298df9039e 0x135c26186711856) (w 0x17e42a78175096e 0x2cc2ae855b0aae 0xd8457447a985b6 0x20444288c2b8266)) (q (w 0x5d42fc87a910c6 0x30dc18d86da8bf3 0x133c3da83310832 0x348a3d4c1f1099a) (w 0x106418d8c8388ea 0x12dc26783310f52 0xc6416747a983e2 0x144c32d85eb059f))) (q (q (w 0x33342208593167a 0x10545ce84df08ea 0x1ea462080e901e2 0x348e25b81f1159a) (w 0x2d342858cf90a5d 0x26cc3d68d230996 0x1ea407880e91882 0xb6c2fc81f1159a)) (q (w 0xb6e0598175096e 0x133c5e785570ec1 0x17e625b8d5b099a 0x26cc36b8de9153d) (w 0x17e407486cb0e36 0x356c25b831718aa 0xf6434183928ec3 0xc5c0f5832b118e)))))) (q (q (q (q (q (w 0x342c35185ba918f 0x27c05f4a9f8436 0x196c1c483ad04da 0xcb404fca9f0f36) (w 0x5cc220844b118e 0x70437b855b0aba 0x1c6c62084b7062e 0x1c38a86cb0eba)) (q (w 0x2fe07486cf0dea 0xd0c10d86a11929 0x136404f46f7868a 0x5cc463832d0dee) (w 0x14bc697844d0382 0x1d8405f84cb0a16 0x1d7438d8c410f5a 0x1bd400387150d96))) (q (q (w 0x2cc2fc80e90d9e 0x12dc18b8c551ab6 0x2cc2ab817505b6 0x2d34285852e813f) (w 0x132c20a8df0817f 0x1eb40f884b7017e 0x323470140bf9882 0x26cc05f855519f2)) (q (w 0x7c448680e91882 0xc5c6ad8c55013e 0x27e05984b705b6 0x14a405fc55d12f9) (w 0x12dc2678bcf099a 0xa8c4bc88d885b7 0x95432b83190752 0x5c198833304a2)))) (q (q (q (w 0x14a416d800103de 0x12dc26684cf179e 0x1a5c2298bbe85b7 0x2b3419386530992) (w 0x3a407884b70652 0x26cc64188ac8bf3 0x3a407884b7159a 0xca42fc84cb0d2f)) (q (w 0x20ea2fcc2db096e 0x1bde16d86f59882 0x1bdc566832b12c1 0x27c16d84b70992) (w 0x49426f46f78166 0x1104384876188ea 0x3c425b8c41000e 0x109c516400781d2))) (q (q (w 0x1a443c885f7043a 0x1e1c3e4867b0cb6 0x14a428584b7115a 0x7ac19580070aba) (w 0x132c28585290d2e 0x5d416d85f90dee 0x87625b809f0166 0x2cf432d85f3059d)) (q (w 0x144c26f8ccd0b26 0x3a40038b9d087e 0x2cd456687a901e2 0x5d425b821d03e2) (w 0x137a003c09f0166 0x1494294868b1ae2 0x13342678bcf065e 0x12dc18b8c551ab6))))) (q (q (q (q (w 0x315404f80b30dea 0x5d600384b7062e 0x84c4c782a51309 0xe841d486d70e8a) (w 0x7c4486832d01d2 0xc5c6ad8c5502ea 0x1e25b809f000e 0x20d204fcc9d100d)) (q (w 0x2b220bac8970cd2 0x1cb210ec69d0c22 0x11c70d841d0ef2 0x423a84df007a) (w 0x25f2167c00112fa 0x19a441742db8042 0x1a2e0038bda8bf3 0x347434bc12115c9))) (q (q (w 0xcf426f46f5863e 0x8c00b8251085a 0x1e7c37a865b0db6 0x94219ec55d096e) (w 0x32bc36d8023002e 0x1c2610c86da8def 0x32fc1ea86971bb9 0x1e0c21647798042)) (q (w 0x91400385f88f53 0x236618e865a918f 0x25e665788fd01e5 0xeba516c0211965) (w 0x33c5ce43af863a 0x11c01e8e1a953f 0x1d5c395847509be 0x407986fb0dfe)))) (q (q (q (w 0x11d46824ac9800a 0x2efe54f84df15cb 0x1ce43ac86d90ec1 0x4c00f8e090e66) (w 0x1d865648bbf0006 0x2efe1b681cf02c9 0x33ea641c6db1075 0x245466786a705ba)) (q (w 0x196c659831d0672 0x86410987d50dea 0x1c0c4bc87870f22 0x20ec33d8529115a) (w 0x142c0a98007096e 0x236219cc2450166 0x1cac65a46f58cfe 0x32cc37f8acd186a))) (q (q (w 0x54c00384b701e6 0x75c40346ff848a 0x1b04539472b839e 0x236633688088f23) (w 0x146c41788531852 0x19ec6d282db0996 0x54c25b855b0aba 0x21cc12280b3000e)) (q (w 0x19b442d48c7918e 0x914003882d12f3 0x1e0410d833c9853 0xb2c203433d8dee) (w 0x91461e88d88def 0x101c1488bb0986b 0x15c1e08279001e 0x6c4160817902ee)))))))) (q (q (q (q (q (q (q (w 0x4cc1f2834d035a 0x30d43fd882b06c2 0xcf202bc51b0e56 0x20ec4568787059e) (w 0x15742ad8007096e 0x14a433d82450166 0x234c26780570523 0x153c0038153096e)) (q (w 0x2cc2ab8c29118e 0x231c2ab8c1d048a 0x370a02bc2450166 0x1cf43be82c1842e) (w 0x1c426f86e10dbe 0x2b341278255153e 0x137c1608252867b 0x3cc00280cf00e2))) (q (q (w 0x1df436a86e50e02 0xcf40ff87250e5a 0x1a640dd83a707ee 0xb6c22584530afe) (w 0x15442aa800702a6 0x9142928b370166 0x12dc610802100ae 0xd1c10c8a2c83ff)) (q (w 0x15544be42c18d2e 0xfcc34c433d8aa2 0xcf422584530afe 0x840ff8cbf0582) (w 0x2cc25b85251842 0x15c1228153000e 0xb06172863e83ff 0xcf609287b90e09)))) (q (q (q (w 0xe9c4cf8c4f049d 0xf5c1e88da305c6 0x16b470d88ff00e2 0x34c26f865b0b62) (w 0x1e1c56486ff19ee 0x19ec6d287610aba 0x1cbc25b80070ab6 0x2cc0a9883b0dce)) (q (w 0xae237fc24500ae 0x245416682d905ca 0x12dc16d84cb0dfe 0x2cc2ae855b03fe) (w 0x91402b867b1b4a 0x34b419c84ca83ff 0x12dc2ae81ff0ef2 0x15c12280070166))) (q (q (w 0xb64172833c83ff 0x2d7c12a84df059a 0x31b40018023002e 0x133429484cf059e) (w 0x1c02b81ff179e 0x12dc12281530166 0x2cc5e784cf017e 0x12dc0ff84cd0a52)) (q (w 0xf4c3a24057848a 0x133414884ce817f 0x1a2c0ff8057096e 0xf426f4057848a) (w 0xc8c57a41ff84a6 0x34c41d542919326 0x358c599824e859f 0x11d4682891905b7))))) (q (q (q (q (w 0x17cc5668cf709be 0x1a4c34c867f0b3e 0x54c00380b31bee 0x132c20c8b35048a) (w 0x32ca19cc057096e 0x1664566865b01a6 0xcf62898d890b3e 0x166407980d30cb5)) (q (w 0x19ec41d89930e06 0x2cc25b84cb0832 0x15c1228153000e 0xaac47f451391a6) (w 0x1194127868b855e 0x164c68246ff8cf6 0x33c06984df0cb6 0x38223b0c67b000a))) (q (q (w 0x4c00f8d6d0b26 0x1d843bcc0f30002 0x157441d873b0e06 0x14a4059850b096e) (w 0x9140a9800700ae 0xb6c3a247618a26 0x1a1c2f9865b0642 0x2bd216dc5930b46)) (q (w 0x167c16d47b98d0e 0x36416784df0d22 0xb3e2c9865b0642 0x2c9467d8d7d0e89) (w 0x8ac038824f05ce 0x1a442ce86ff1c12 0x137c06c87b90cb6 0x19ec00282cf1a0a)))) (q (q (q (w 0xc8a167c7870faa 0x167c32d8691070e 0xb3c36d8acd0b3a 0x20ec39d86e70eca) (w 0x133c20c855d0cf6 0x144c28585290ec2 0x54c00380b3096e 0x7fa167c057048a)) (q (w 0x1b543c98475042a 0x32cc37d87010eae 0x2bd44c941ff81e6 0xcf40ff80d30cf6) (w 0x2cdc19c8419074e 0x54c25b88d30996 0x15c59a80070166 0x26342d04215848a))) (q (q (w 0x1de2191c59305b6 0x341219cc6fd0e6a 0xb6e002878705b6 0x3643dc8d390d21) (w 0x19ec37f82db09be 0x36451b8dc685b7 0x368c32d86a70642 0x12dc16d81ed0b3a)) (q (w 0x2cd42ae87870cf6 0x914059850b00ae 0xc8c68241ed800a 0x133c06780d309be) (w 0x1e1c25b800503da 0x142c02b8b350aba 0x91416780b3042a 0x1a441cf873e83db)))))) (q (q (q (q (q (w 0x2b342ce859f0cb6 0xce426784191366 0x157433d878b03da 0x2cc25b82150a16) (w 0x15c59a8153000e 0x2b920f6c245059e 0x48465784df0436 0x7b459a84b7000a)) (q (w 0x914059850b00ae 0x12dc5668c82842b 0x144c10a82450166 0x2ca167c0570832) (w 0x144c10a82451906 0x2aaa16dc0570832 0x137c329834708ea 0xb6c0918c550432))) (q (q (w 0x2cd425b82cf0b3a 0x914059805703da 0x12dc61c8dea859f 0xb6e02b81ed166a) (w 0x1c840e0c1c10175 0xbc2191c745162e 0x1c3c3a6871b0382 0xc8c1c98aad0e2a)) (q (w 0x11c423e84df067e 0x23f410982db08ea 0x32cc009801903e6 0x179c34686570b26) (w 0x169456686870be6 0x14940a980070b4e 0x85412280b30a16 0x12dc16784cf0a26)))) (q (q (q (w 0x1bea00cc05703da 0x32fc07984df1682 0xb3c2678019003e 0x12dc289850b042a) (w 0x9140a980070166 0x6602b81ed166a 0x1c743888d9d0e79 0x137c19f83fb037e)) (q (w 0xb3417182db08ea 0x164c65981f311fa 0x1c2d28acd0cae 0x142c292801902a6) (w 0x133c10a82450166 0x1a1c0f684b7059e 0x1a3402b85e70be6 0xc740ff41c18a26))) (q (q (w 0x17cc0e0801f131a 0x6459a800702a6 0x85412280b30a16 0x12dc16784cf0a26) (w 0x7fa0e0c05703da 0x277458e839f074e 0x85416784cf0382 0x54c25b85130a16)) (q (w 0x2cd412280070166 0x20bc546801900ae 0x1102003c245000e 0x132c07384151bb6) (w 0x6625b8b97099a 0x133202bc30d1b2d 0xc5c62a40b381de 0x2a220e0cc4102a7))))) (q (q (q (q (w 0x7b6360830d1526 0x176410186010b51 0x130c4e3883483e7 0x80e485840683ff) (w 0x104420583df1215 0x2a2c4858922842b 0x1ff2167c215076a 0x70216dc82b01de)) (q (w 0x167c0fe41c1896e 0x1b6c02084de85e3 0x6e40738d8d02b6 0x194c1964323896e) (w 0xd6c1ac8bc08673 0x20444dc87fa867b 0x16a604187e68a27 0xcb466f827d07f1))) (q (q (w 0x1a1e2d882288c03 0x1bfe1ce83a30e89 0x20d2380c13d001d 0x1692387c80701de) (w 0x71462447118b26 0xc8e07683228e2b 0x169a39fc4b717a1 0x29c06147618bce)) (q (w 0x231e032815a8ef3 0x37f248fc137123d 0x274a06ec0dd023e 0xee40cb81910122) (w 0x26363b7800e9247 0x7f2414c82910c6 0x1b2c2cf82870e4a 0xccc32980230d22)))) (q (q (q (w 0x47408c8d75065e 0x2f24dcc00701de 0x196a142c28504fa 0x78c16746878d0e) (w 0x80a516c35f13a7 0xdac41f420382f2 0xd7c4164ac9867a 0x133a564cac91056)) (q (w 0x12dc1918d8d1bae 0x2b3608f88ba8647 0x136c572c0491ac9 0x20d4336888e95eb) (w 0xa660bb8298964b 0x3122599c3a51371 0x167c3d24b4192ba 0x194c18d80230d22))) (q (q (w 0x12dc1978333099e 0xe8c0fb832c96bf 0x337c1ce874483ef 0x6fe05e81be9763) (w 0x2f0610a8a811515 0x6e42bd83231919 0x185630a863c8647 0x206260ec52518c5)) (q (w 0x11bc2204c21800e 0x15f45788cd51b1a 0x30a62ab814f01da 0x1fec2c485571839) (w 0x25b42ab88bb1852 0x31b45464c1d896e 0x28ca60ec82f183a 0x293c4eb839b0992))))))) (q (q (q (q (q (q (w 0x7b4404880d0bce 0x38c403872b0cda 0x166459883aa8e57 0x264c4b0841d0be6) (w 0xd3a519c67b0996 0x2e9c0c84b31846a 0x28cc28d83bd116e 0x1d8c3b889b30072)) (q (w 0x12dc3c387570f16 0x38c6d2855d0ab6 0x1cac0e480ed01ce 0x28ce60e8c210cf6) (w 0x3a61acd8d1075 0x297409e83b7116e 0x1b6c42e8039185e 0x20ec07380ed1bb6))) (q (q (w 0x12dc51987ff107e 0x19ec3954c3d9842 0x310610181908e57 0x195c1a38aab12f1) (w 0x3b436d8c550096 0x1ffc08f8bd101ce 0x12dc61e883b1466 0x25e633d8da50aba)) (q (w 0x804519c8e10405 0xef419a81911557 0x12dc266851b1842 0x1540d64c3d8392) (w 0x15651988e1035e 0x17242198d0304c1 0x212c219c60f046e 0x101c1e68c0d0d4e)))) (q (q (q (w 0x213402a820105fe 0x135c423800f03da 0x26341de867b0a9e 0x72461080ff021e) (w 0x26364bc8c1d187a 0xef46078aab0669 0x1a9c219880a9557 0x80417f8c39181a)) (q (w 0x3fc007805504f6 0xef440688b71556 0x263406e880703da 0x307461084d70392) (w 0x36942ae855b0a9e 0x25e4266851b0cf6 0x50c53b4055896e 0x5e40bb8279001e))) (q (q (w 0xcd445b81910402 0x21741908dda83db 0x29743dc85f3199e 0xe6c1db86910542) (w 0x19b442d841903da 0x7b628d867b096e 0xc86119814306a5 0x7b407f810f001e)) (q (w 0x1ffc06e81cb107e 0x133441d805510b2 0x308425b8979099e 0x15633d8da5183a) (w 0x20ba0f6ca330321 0xdac429405580aa 0x1566108055105e 0x101c233830b0135))))) (q (q (q (q (w 0x28cc47081ed031a 0x7b619a8201040a 0x2d2c07183bd0392 0x1f4c09e88288867) (w 0x804102866910a2 0xf8c5c94467866a 0x119c1df89df10a2 0x1c2c480dd077f)) (q (w 0x234c16588dc88cf 0x19a43c888a9161a 0x9c06f88288f23 0x277c485822d1c0a) (w 0x2d4c33487910762 0x119c0e4800702ea 0x308460e80550866 0x154219858901ba))) (q (q (w 0x9e02a8b4b1842 0x37e41681ff1079 0x307433884d7004e 0x1a1a013c0550a9e) (w 0xd0c1a286a107b6 0x37c1b58b4a82eb 0x135c2a78055004e 0x9e60e8c210ce2)) (q (w 0x26cc3b488ad16e5 0x33c1b5872b01da 0x1a9423b88bb0092 0x15625b84db0cf6) (w 0xdac02a8acd0e55 0x1c1b583be80ab 0x2b342c440df81c6 0x307402a80df03ff)))) (q (q (q (w 0x1e7a02acc21004e 0xe2c3dc865b0b5a 0x19ec3528abf18d6 0x196c2d68d0481bf) (w 0x136c4fc86a48717 0xcec1c543b1896e 0x11dc3c380df0762 0x133c26d86a50092)) (q (w 0x234c45d85290a42 0xcee25b867b1172 0x19a445d81151845 0xe2e01380550676) (w 0xe2a1d8c6b91459 0x9c02a833b03fe 0xf3408a8d9280ab 0x20fc5a588b91176))) (q (q (w 0x308402a87ff159a 0x1da46e04055804e 0x36346d289b309b6 0x12dc33d88bb023a) (w 0xec441e41ff959a 0x20b407380ed03fe 0x7fe3fd8acd1056 0xcec41e86b913a5)) (q (w 0x2b34564882b03fe 0x15441a882d0ff6 0x9e6108c1d004e 0x301c12d88d5177d) (w 0xef419a82050402 0x9c46f8c21020a 0x4c40b24027800e 0x4ac14c405580f6)))))) (q (q (q (q (q (w 0x9e01388528263 0x594116823504ad 0xf940998d2b080e 0x9e013882e83ff) (w 0x104412bc2ff11c1 0x242c544429998c2 0x1ae414c83c3076a 0x16cc15782288677)) (q (w 0xe2e1ea8c03068e 0x188426582e111b9 0x1cf43eb883b082e 0x1ccc39d87590d9e) (w 0xabc18e804b0452 0x300c1a183470b66 0x156c2ab84b709be 0x1c1ea86970aba))) (q (q (w 0x8a43d48738876b 0x349c23b85b3055e 0x12400383d50d5a 0xefe45d84b709b6) (w 0x22d41db83e91725 0x10645154417916e 0x10ce00384b70992 0x169407685f303f5)) (q (w 0x164c21984cf0b42 0x2f1c61788910032 0x12dc41d872f082e 0x15742ad8027000e) (w 0x155c6108b25067a 0x119e2ab8669112e 0x12c36787330715 0x1cfc573834701da)))) (q (q (q (w 0x211c1ea811f01ba 0x9c003880708ce 0x3b436d438b8aae 0x10cc656446781ce) (w 0x20ec2ad88d30867 0x1a1e33d8da5096e 0x13244be8b370521 0x156c34380e701da)) (q (w 0x369425b883b0aba 0x1d52148c67b004e 0x264c2cc865b01a6 0x84264897d166e) (w 0x3a395c7870cf6 0x4f46108755882e 0x210419e88410286 0x168400f8b948ed3))) (q (q (w 0x202440585930b4a 0x64453f83b68f23 0xe43aa81770396 0x132c28d879108ce) (w 0x153c00384b70e56 0x36941c5855d0ab6 0x9c41d872f0cf6 0x308419e8c2f0cda)) (q (w 0x33448d87548f53 0x202c20c84270db6 0xa44617866d1012 0x20ec61087a9099e) (w 0xcf43b484b709be 0x19a445242919082 0x4f43b4cc2f0eab 0x376c3d4c039001e))))) (q (q (q (q (w 0x105c07384b708ce 0x1f4e334889e8f73 0x2d842c987a90859 0x3b43dc87850882) (w 0x12dc2c484170fa6 0x19b419e855d0ab6 0x11442198440882f 0x15742ad84cf11a6)) (q (w 0x105c6104433896e 0xa4442085890866 0xa4601384b709be 0x1e4220bcdd911a5) (w 0x12dc41d872b0e5e 0x36942ae855b000e 0x30d2219c67b004e 0x30bc336843301da))) (q (q (w 0x210419e8291022a 0x5e448044339842 0x29fc1db8191066a 0x234c28d87918396) (w 0x4541c5854f0866 0x3084420833d0522 0xfec1c387428717 0x1ccc351869d0cb6)) (q (w 0x1d546b388e50b26 0x1c25b814f0fa6 0x162420b811909b2 0xcf43368c2f0716) (w 0x12dc14881151082 0x156c2ab8c21004e 0x187415c42918aba 0x47c40042b9981a)))) (q (q (q (w 0xa461488027076a 0x1ff44c5833d0641 0x12dc34384ce8643 0x105e33689d48717) (w 0x1104190838b1b1a 0x15742ad88d308a2 0x366425b80e3099e 0x156c46984510aae)) (q (w 0x12dc07184cf0aba 0xc8406e88008643 0x3084013829101c6 0xa4630c86a681bb) (w 0x19ec6d284b70e55 0x140698a128643 0x7c388842c81a7 0x21ac06980f30002))) (q (q (w 0x19ec26f814d0cda 0x156c2ae87590efe 0x33c4c4812481a7 0x156c25b832101a6) (w 0x1c0c33d8da50aba 0x3740a6883b0e1a 0x4cc3c840d3804e 0x30ba190c371164a)) (q (w 0xe2e1b8886d0266 0xdc40b28081001d 0x109c36d80cd0266 0x31c419084190716) (w 0x71425b84df1082 0x10ce098800e8643 0x594040868780f6 0x146c0e28321022a))))))))) (q (q (q (q (q (q (q (q (w 0x20ec06988d3099e 0xdc42ab854f096e 0x34e54680dd1842 0x2262190c3e91a55) (w 0x414069469d8cda 0x1a1c0b240d381ba 0x8426581c50a36 0x32fc0088371096e)) (q (w 0x19b44354687822a 0x110420b86da8e07 0x1a1c46984cf08a2 0x1a5c610854f096e) (w 0x9c1da812307aa 0x156c2ae80dd01a6 0x14f2069c0dd020a 0x4941eb8707115a))) (q (q (w 0x1245ae867b1172 0x37645d84b709b6 0x19a41c58873084a 0x53425b84db1082) (w 0x34c61088bb019e 0x2c84546438b804e 0x12dc26d87030832 0xe2c46984cf08a2)) (q (w 0xe2e06988bb096e 0x148422080ed1b19 0x132c33d8da501ba 0x22ec25b84cf019e) (w 0x12dc26d88f308ee 0x32a45aa85a081bb 0x109434487c50b26 0x1d546de87d30f0a)))) (q (q (q (w 0x162461780ed08ce 0x4545ae80070cda 0x33c26584db0092 0xed645d84b7099e) (w 0xed220bc59316c1 0xe2c6108b53067a 0x37601380d301ba 0xed606784c90a79)) (q (w 0x16b432d80d90d55 0xed446985211a0a 0x23cc6d283d708ee 0x1245ae867b1172) (w 0x9c45d84b709b6 0x164c63e8018876b 0x19b43b487d3084a 0x45454f8b53096e))) (q (q (w 0xcf442040198092 0x842648019067b 0x36f445d84b709b6 0x2d7461080cf0042) (w 0x22ec25b84db0092 0x34c06e83b5004e 0x14f6617869c8033 0xa322c4c41911b1)) (q (w 0x1d4c59587c30bea 0x24444d485ad0cb6 0xf5c1f983f50d02 0x16240ae8dd11b32) (w 0x8c00e853d084a 0x2d7425b80170832 0x1eb46b5428d88a2 0x2d7436d8dbd0f0a))))) (q (q (q (q (w 0x14f625b84db0092 0x136c610828d1081 0x14f41c58115096e 0xed400c88d308a2) (w 0x37401380d31176 0x26a43408d98851b 0xcf414643b5884a 0xa3408c8800851b)) (q (w 0xa36069838b1176 0x12dc3d286dd1739 0x20040dc815c867b 0x200408c833d002e) (w 0xe2c06e8019051a 0x22ec25b84db0092 0x34c1df802701a6 0x336a00cc82f004e))) (q (q (w 0x11e2013cc4d146a 0x12dc26d83230372 0x594040843281a7 0x37663883650266) (w 0x133c146c0e3038a 0xc8e28d854f096e 0x132a19ec0e31211 0xfe2191c4b70646)) (q (w 0x28746d186a70c66 0xe2e33d83a50d22 0x10ce3538cfb07f1 0x12dc26780ef1001) (w 0xc8e42083230032 0x11e635a84a70b19 0xc8e00383231031 0x217429ec6c11335)))) (q (q (q (w 0x192413c4589985e 0x80c0d645f587d2 0x19261f282038782 0x1a1e36086b510c5) (w 0x1a44199859f0571 0xe941c586a70866 0xc8442983cd04f6 0x3c3b7891f0466)) (q (w 0x19ec06e810301f2 0xd9422884c90a36 0x153c00c8d9903a2 0x1d643e787870aae) (w 0x156c191855d08a2 0xae623283f881bb 0xe9407181ff10a5 0x644b088d30736))) (q (q (w 0x2c2414641ff86ca 0x7440ff887311a6 0x37606e85570a9e 0x1dbc42c83a516bd) (w 0x3124071895d0072 0x19c426b84c3038a 0x37409983650032 0x156c6cf41ff8aae)) (q (w 0x1c52146c5570aba 0x7fc14688d301c6 0x130c1b280dd0266 0x376191867109ae) (w 0x7fe360830d134d 0x80a06ec0dd1081 0x2f6400c420394fe 0x3a190c8010aae)))))) (q (q (q (q (q (w 0x4f4190841d0022 0x36943ab87710286 0xc862ad855d0cf6 0xccc143802305e1) (w 0x1ffa178c3a50d22 0x18ea324ca7f0c92 0x162445086898c32 0x333c6178c3b08ca)) (q (w 0xea41d0868d0cae 0x8c26c89b91abe 0x2f6420e8dfd0002 0x155c2a783210c92) (w 0x36943ab87710e76 0x1324178855b0aba 0x37433d883b0e5e 0x72c00380190646))) (q (q (w 0x37f408a82028643 0x201c1f281c917b2 0x1324178832110b2 0x3742ab854f000e) (w 0x20ec39780190cf6 0x2a4440642038646 0x1ffc07881cb0a7a 0x234c4c98513100e)) (q (w 0x155c19282030166 0x374191855d0ab6 0x12dc00c867b0d0a 0xd540f983e88407) (w 0x30ec42e8235004e 0x357c66786570542 0x47401183a90742 0x45426c8c351372)))) (q (q (q (w 0x23c45ec8dfd10b6 0x155c00c800705e2 0x20ec39d872f0826 0x19ec6d287570ee2) (w 0xd7c191855b0aba 0x144c3ff40278406 0xd7c01380ef0992 0xc94342867b0406)) (q (w 0x9e06e83230032 0x9e013828d0645 0x9c25b80b31001 0x3272013c01901ba) (w 0x1194344884d0d82 0xea41d0868d0e8a 0x37f459989b9107e 0x36643c381cb0cf6))) (q (q (w 0x2cc5ec851b08a2 0x9c42387fd05b6 0x12dc26b84c301ba 0x153c00c83250ce2) (w 0xc8c2ae855b0aae 0x22b2013c0071032 0x132c07480f11366 0xbc41ee40dd899e)) (q (w 0x1e1c394876701be 0x132429088ad0eb2 0x374159867b1b4a 0x136c02488f308ee) (w 0x3c44d840df896e 0x13344928abf01d2 0x12415980df12c2 0x22e445d84db11e6))))) (q (q (q (q (w 0x6400384b70cf6 0xec445240df804e 0x214a0f9c23510ba 0x80e1b288731782) (w 0x133c26d80ef15c9 0x9c00c84b71176 0x49418d8ca885e3 0x109436c87830f0e)) (q (w 0x8d41d1886d1b46 0x37441e6834d1896 0xd940a6856f08a2 0x12dc26d8049022a) (w 0x80c35c8852824b 0x794429420390e6 0x22ec08a81250406 0xbc406f80270032))) (q (q (w 0x8c1f98332824b 0x4644a887a502ba 0x114426484b7106e 0x24bc46642038092) (w 0x1ad40e5839b013e 0x80c408880d1896 0x19c426b84c31ba2 0x1242b784510a36)) (q (w 0x36b4697842c813f 0x368c11287830f56 0xf5c1018c4b0746 0x1c5ae8dd1013e) (w 0x1242b784510032 0x9c45d84b709b6 0x72c343899a813f 0x214c1af83b11152)))) (q (q (q (w 0x327c62e8ccc8643 0x2174626885b0832 0x108c00c87ff0232 0x22ec25b84db0092) (w 0x1a0c13d87468647 0x1aa46d382790c32 0xf341ef83e30d5a 0x7cc191835f069a)) (q (w 0x11442648321076a 0x136c45d81150ade 0xaac58541f3896e 0x10946d689a90882) (w 0x11442648323124e 0x9c25b84db05e2 0x9c04f81f28643 0x27e09282f101be))) (q (q (w 0x496674820f04c5 0x22420f9c1fd0661 0x28dc35643238afa 0xe8c62543b59b46) (w 0xed62288787076a 0xf340e2891f1681 0x135c261851d1ba2 0xed21efc3650ce2)) (q (w 0xc8a1dac049084a 0xcbc1a683f3046a 0x1a943568653079a 0xed4682846f08ee) (w 0x11442648b5d07be 0x12408a8365029a 0x21bc35b8bde8647 0xd941efc85310e6))))))) (q (q (q (q (q (q (w 0xd94617886c87c7 0x136c19183e30722 0x6425b88bb022a 0x27c17880df004e) (w 0x80c6e8432386ca 0x312a101c451100e 0x11dc2be86ad07e6 0x34c1da8d0508de)) (q (w 0x11445ae82030a3a 0x22ec25b84db0092 0x1adc1af89a681a7 0x21cc4378853061a) (w 0xc8c00c82f101a6 0x80e01380df013e 0x103c2038a8b0d85 0x6cc1e682cb1266))) (q (q (w 0x11dc2be86ad0c7a 0xd7c1c88d0508de 0x1474101862f0642 0x37c33880d310d2) (w 0x136c024811508a2 0xc8c00c88bb096e 0x210401382f1013e 0x18f45f586ac813f)) (q (w 0x22ea069c46f08ee 0x1334059802715ea 0x9e00c809f096e 0x206204fca8b0629) (w 0x10b2013c007004e 0x1a843c1865b0b62 0x5d41a283430e72 0xff206fc55d09b2)))) (q (q (q (w 0xf5458082ad037e 0x18041d18bb082eb 0x5d41148417037f 0x1c7c36f873300ea) (w 0x1b3c36b844d08b2 0x3c46cc89b30d96 0xf544ca84cf01ba 0x33c46254203862e)) (q (w 0x15742ad8203051a 0x54c06f84df0242 0x12dc00c8007062e 0x33c46224203804e) (w 0x26a146c3170cf6 0x65c19e8be50102 0x2f741e28373053a 0x3664224887310a6))) (q (q (w 0x15bc28d80e3038a 0x114401189768137 0xa3404d84cf0662 0x137c08a81210406) (w 0x1c2ad855d01be 0x6425b8153062e 0x26e0a6856f004e 0x21cc43780d301b9)) (q (w 0x4c419d81ff0b02 0xcf402a8081001e 0x714429837317c2 0x369a069c4cf01c6) (w 0x1b6c4d9874107b6 0x7fe55f80230506 0x13242288c4b0662 0x45409080d3053b))))) (q (q (q (q (w 0x26c4c883bf1176 0x12dc0a98317029a 0x26e28d80270032 0x2044069c4c3138d) (w 0x4843ff828d05e3 0x37c39f84df0406 0x19c426b854f0aba 0x12dc0a98317000e)) (q (w 0x37e2b78019004e 0x376479847701b9 0x366406984491199 0x32a406e8d2f1022) (w 0x133c0e087850f5a 0x54c18b867109ae 0xa744c8856f096e 0xefc45d87ff0242))) (q (q (w 0x26c06f8acd1322 0x6425b8153062e 0x155c434409b804e 0x11440ff40dd8136) (w 0xc5c2678331065e 0x7141b98c4881bf 0x9fc05e41ff90b2 0xa1419642038512)) (q (w 0x15f43a081bd0406 0x11bc23f83db07b2 0xc5c2918c8d1b4e 0x1c3a101c71f1322) (w 0x1b7c03a820303fe 0x3c40e089b30d96 0x45409080df01c6 0x2b344c883bf1176)))) (q (q (q (w 0x135c261809b01ba 0x54c19280070ce2 0x26e0138019096e 0xc5c1ea8175037d) (w 0x37e10e863881bb 0x486429837307bd 0x48440382f10ffd 0x112c22980dd01be)) (q (w 0x110403a841508aa 0x155c2ad855d1076 0x1c33884d70a9e 0x70426580b3062e) (w 0x1b7c4d9871f0dae 0x3a40a980f10d96 0x9c25b809b099a 0xf6463c40078032))) (q (q (w 0xcea03ac8b912c2 0x7fc429887306e6 0x11a422340dd838a 0xf142b48563032a) (w 0x2044069854717ba 0x130c06e88070ffe 0x164c63e40d381c6 0x112c62b841d0882)) (q (w 0x1d4069857908de 0x26441df88bb022a 0x26cc3bd8785000e 0x133407480f10382) (w 0x135c04d80b30996 0x12dc0a983170ce2 0x1e61080270032 0xf0200ccb450819)))))) (q (q (q (q (q (w 0x854520802785e6 0x309204dc1db00eb 0x31bc2e340d38266 0x28d42e140dd8baa) (w 0x2254331883481bf 0x77427f81688243 0x5d61638a3482a7 0x12dc45d8c2909b5)) (q (w 0x7061458b02837f 0x7b20ffc00710e1 0x14e422341ed877a 0x162c66084a70407) (w 0x87607f8a14842b 0x22ea142c4610b19 0xa3608f82898aae 0x19e214ec3c914ad))) (q (q (w 0xbc62ee82c78d76 0x54c5dd8bd71975 0xedc19a415383ba 0x26cc67c4315820a) (w 0xc8e33181fe8643 0x1a2219dc1b50fcd 0x17b4687433d88ca 0x2a2414a84108723)) (q (w 0x24107429583ae 0x99c134828f01ba 0xc8e191882e851f 0x2ff21dac2af0d4d) (w 0x13fc17843bf8a8e 0x1d60f180748793 0xf7e29b8543088d 0xae21f1c3290b49)))) (q (q (q (w 0xb5434442b987ae 0x115635d886e882f 0x19ec19183a5149d 0x230c426445588aa) (w 0xe942f1446f901a 0x7fc22a887288ff 0x132e30785c488ab 0x37222ac45510d5)) (q (w 0xfa467e40dd846a 0x16061d289568a27 0x11522c4c0231535 0x129222ac1ff0cbe) (w 0x36e443446498376 0x1154343c323074a 0x1a2651b8a7888ab 0x21ca34eca31001d))) (q (q (w 0x71468f445588aa 0xbfc1e084068d57 0x2462289c5131266 0x214a36ec5290a42) (w 0x21a422a81ff0d7e 0x1c3e2ce84ce8e07 0x144a388c45510a5 0x2a8a289c37507ca)) (q (w 0x45414447158736 0x38c266471f8e06 0x12dc26b84c31892 0x22ac292856f03b6) (w 0x1c0c1228827101e 0x1c7c003845510c2 0x22ac29280b28e57 0x1c191872b096e))))) (q (q (q (q (w 0x73c28940b38e06 0x1af440681330a27 0x1cfe09988008e57 0x1c422d4c5a902c9) (w 0x202a289c0b30a26 0x144c617867b1352 0xdd4395873f0aae 0x144e38180b30e22)) (q (w 0x38c2d48cbd0af1 0x31b41ba81cf0a4a 0x2cc38886bd0aae 0x6f44fe472b8e06) (w 0x1c742bc85250942 0x3c414481230d9e 0x1ff42ab8c6d01d2 0x144c437871f0e56))) (q (q (w 0x1c0c22a83230a4a 0x21cc05987110d7a 0x6dc250857e8167 0x21cc0778c6c837b) (w 0x2ce38183230166 0x1d2144c3eb06a9 0x1c473407586be 0x22b418d89b288ab)) (q (w 0x164c21284270cb6 0x3744ea886d09be 0x135c08a81431536 0x21ac33d80ef096e) (w 0x144e19189cd074a 0x164c32d83190d11 0x8441f4886d04f6 0x144c1a98351185e)))) (q (q (q (w 0x21ac26889cd0a42 0x3bc25b867b10a6 0x197c1b382f108aa 0x115619181ff0ade) (w 0x21021e4c3790791 0xc8c40088531832 0x21cc22a81ff0792 0x13462ea867888ab)) (q (w 0x21aa09bc137001d 0x197c22a886f08fe 0xa3a22ac32303fe 0xd9c11a80dd125a) (w 0x115442940dd8baa 0x11560bd818e851f 0x21ca06ec65f01b9 0x1a1c429428f851e))) (q (q (w 0x269a147c873051e 0xa6614c8513804e 0x242c47083b314c1 0xece1ba89a705fe) (w 0xeca14cc1cf0531 0x2ce0ff828f0166 0x329a147cce9041d 0x108c26543b3884e)) (q (w 0x1a1e250863c8997 0x7f2344c1bb0fb1 0x1c0e19783310746 0x35ba388cd3f03f9) (w 0x12dc26784cd0832 0x12542be471d81de 0x2fa38ec1b90e3a 0x1c740ab40bf879e)))))))) (q (q (q (q (q (q (w 0xf3e07781b90aae 0x36ba38ec3e906a9 0x1cae1c2871f8506 0x2cc0ff86b110d1) (w 0x26b23a1c5570e7f 0x27ac0ff47538376 0xd9c61747558166 0x22ea3b7c86d0ed3)) (q (w 0x1dbc0ff47718e86 0x184448186ac8edf 0x20040ff87430ede 0x7fc357886f1082) (w 0x1dbe3b881150166 0xbd41078a350b99 0x9a413380610602 0xf544934061846e))) (q (q (w 0x21b40508060841f 0x19dc10786ab001e 0x1f9c07c808319c2 0x1d5434481c50b52) (w 0x7fc357832506f2 0x1dc408a87430166 0x1dbc1ea83230e7e 0x2cc35988531002)) (q (w 0x375c3d2406183fe 0x1d5425b83cf099e 0x6e40ab8119023a 0xc8c39f806101de) (w 0x18450180b280c3 0x13fc2c7406183fe 0x7fe32e81fe84cf 0x95c20540b38166)))) (q (q (q (w 0x324a12bc1d7134e 0x6dc4db42f583de 0xf3e0db8c5e8647 0x16a619989390f69) (w 0x13722e6c1d71bc5 0x73c6f246778246 0x16e02d85c68d13 0x2a02355ca8b0819)) (q (w 0x171a39fc1cf0266 0xf8453040df81be 0x1d0e32e887087c3 0x6c2265c2110995) (w 0x1b5c37f475587d2 0x1dc6034815a8edf 0x30423c8c3191231 0x8ec14447a589fe))) (q (q (w 0x1ea6351863c8513 0x35123dcc2d50dfd 0x7ac19647c58c26 0x1f4e08189f28f9f) (w 0x2c8a3ecc4f31759 0x72c6b047fb88a2 0x14f60f1853c8ffb 0xb3a04dc3610135)) (q (w 0xdac0f642cf86be 0x20360e48c4083db 0x7b2098c0f90261 0xde463a41ed8392) (w 0x20a6145863a9023 0x20ae1f48a750be9 0x59a416c1ef0661 0x12a42c6407d80fa))))) (q (q (q (q (w 0x162c25688cc906b 0x20ee6d588ca906f 0x27020dfc557037d 0x132c35648a187e6) (w 0x132e2ab896d1a4e 0x21c228cc1830a31 0x7c42d448ab9346 0x1c2e0ff870a8b53)) (q (w 0x137245bc31b0661 0x368c1fd48bb823a 0x234e53684469197 0x2192115c03f0455) (w 0x237e0ff88d98cce 0xff2473cc810af9 0x1ee66d183fb0f72 0x65a480c1ef1c11))) (q (q (w 0x312481c08f0222 0x67e0bd819f19a6 0x15a4484c0a90361 0xb861708da29237) (w 0x67e04781cb033d 0xb861fd82e107fd 0x169248fc3e5069d 0x9b437f45a5802e)) (q (w 0x338a170c7b905c2 0xc6419747b980f2 0x108c30785c8924b 0x33622e4c4e111f6) (w 0xe141c64927897e 0x255c1558d170506 0x243467f83451946 0x2832496c11f062e)))) (q (q (q (w 0xf6c493492f8202 0x47c621839909ba 0xccc13e83fe924f 0x22fc26549398746) (w 0x12c27044cb8aae 0x25de091834512a3 0x1dc24bcc483088d 0x152c4c14771823a)) (q (w 0x251e08f894692fb 0x26260f881eb18a1 0x47c1cc8951124d 0xfec1e88792924f) (w 0xc5c4c4479387fe 0x262625e84dc92a3 0x1bec07a498d8ab6 0x12fc69040f58d96))) (q (q (w 0x248e0e389228df7 0x3d454f84bf09b9 0x26de06780f49323 0x26e61ed82131309) (w 0x2c12062c0a10189 0xdcc02a49c18246 0x271e256844680ab 0x1eee3dd88c50665)) (q (w 0x231618b821b0689 0x1f9a313c6270591 0x104c4cc49d38646 0x27ae0f28ba493ab) (w 0x2a2a47bc21b11ed 0xf643a249f385f6 0xf5c16683fc93f3 0x8ae115824e93fb)))))) (q (q (q (q (w 0x1cfa14dc29b0c15 0x1bec07a473f86c2 0x280e0998a8e81eb 0x36b23f9ccbd0fe5) (w 0x1b46c64a0d8436 0x28ae0368a069427 0x19262bd86490af1 0x188635282b30c41)) (q (w 0x2442516c651117e 0x39436d4a318c22 0x7e42d24a3381d6 0x5c2d345a5940e) (w 0x50c1aa4a57802a 0x29b624f863894bb 0x2566528895902d1 0x29d608e842709c1))) (q (q (w 0x25d253bc4bf1949 0x20ba213c11d084e 0x44c417466d8cda 0x25d62b48d248227) (w 0xcb252ec23d14b9 0x1ccc0fc873d073a 0x48c0fb822919b2 0xc5c4c286970686)) (q (w 0x7de616834c8247 0x2fba53cc4ef09c9 0x78c5ea4a818d82 0x2a361b18ae89513) (w 0x36124b7c96f0999 0x114c2fb4a8f8426 0x15e3608056953f 0x3940758a8f1631)))) (q (w 0x14dc5fe4aab862e 0x2b965f884389593 0x182a574c1ff10cd 0x260464e460b8cca) (w 0x25f429b86710396 0x2b242b788d712fb 0x18141e1869a91af 0xc0b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,8120885333),(12,77380144655278989490208928),(19,106115557105833),(23,125355601207437),(25,18135842856281024290144260),(27,8412530502476195242009),(42,7121204408760111628423),(43,8892344059559316627616),(44,126457663250575),(45,1044962120431755399),(47,999917878961823879),(48,141298586280021),(58,1153045212618481833),(62,65287897906426778783719557),(77,1153027619761234073),(79,42540427909024748703872391591845167248),(87,68010157747887788702957702),(89,11342110805),(92,68725181653069),(95,1819489987813892140),(96,33853944789827131569438764),(98,7674566190327542120583),(104,8117540287062320873620),(105,8302007711856162185364),(110,9187518997881305858217),(111,1080991469421314214),(122,232759024621528825423844130820),(123,76473450268042321884119185),(125,65289927187903518518485139),(133,65289853400915678338285701),(134,84122639433780),(137,14295408692),(144,123153356161076),(145,2069055869756940962659333069717544),(146,574473093789347045242760929446),(152,999920074293977235),(155,824242854582960260),(169,75263934278722521348120724),(186,131957435982015),(191,104466222637203),(202,1004423675800354956),(204,454892702778335252),(205,1004423673317326988),(207,8301732974134400450693),(209,563000535318634528),(222,508960090381033489),(223,436896998315204629),(224,4021678471983831351342),(243,9335065917328413089937),(246,106115020169364),(249,722987208043732522256977526788),(251,69520835582720337681768598),(255,16979255381),(257,123709890871500),(262,1026918033095172228),(263,508963389050462263),(266,77380144799411771631345824),(270,12147933331),(274,17531416839961858464342022),(277,727939572700668332718904606729),(287,8560329690579020873862),(293,247720521641435143),(299,9445746381770938843305),(307,77380439947316950446899353),(313,220455974060076),(322,77379997225459182223335584),(324,127005875363990),(326,436896998315450393),(327,4706083584322330994628697534021797),(328,67077793103919),(330,9445746381770670342309),(331,113260906021007),(332,1153027619828342937),(333,633897844408075202315341512864),(334,1139511872942538905),(342,30239925592079),(348,67074571862063),(349,68727060865116),(350,131957436039345),(352,508966136890007593),(354,84023517582450822507331602),(355,9187564043776003080376),(359,9445872482560169549984),(365,6715425574331791884309),(367,2271852729299684337512623165022254),(368,1819516376227160096),(376,9187564039927108141225),(378,17531453764973553806098438),(382,8892267488468502978700),(386,106115355779217),(393,972895730905170070),(394,828761848916770969),(400,29319956398883712532529156),(401,436871705521209361),(412,67623992074276),(413,79169199546393),(414,67077793480751),(448,454899300049461268),(453,1819522976518250549),(454,30829748429675369062522886),(456,37783101318059662709833774),(458,999917878961578119),(459,35737819299862),(460,423386197419933718),(471,441397847553171511),(472,1139534413736370345),(473,31133160660864922755940356),(474,67074370428967),(475,12685058222),(476,16980091054),(479,1153060607929073880),(480,12953559214),(484,1121528813467279513),(487,436871705521192977),(495,139103322218702),(496,12953551035),(497,3726683693039764267029),(500,12819292332),(502,67102467358087024095707278),(523,62129655259183),(528,68725651243067),(531,495452589698260999),(537,906208985126926689974234890300),(544,224306412503116),(554,990912325283381388),(558,119860794867909),(561,14429642884),(562,8187682863),(563,1842018978516606982),(567,72542264476329302475374645),(572,76473450434700800018735264),(575,563012082606809141),(578,9445746396616225054880),(579,118761685901462),(584,1085494518219399313),(608,14351972260597132320786),(613,8560329635047307460663),(616,9445854489054595711145),(625,14966907031),(641,77380439978843247752970392),(649,1153027620164010153),(652,122060556427451),(664,4575211414528975290444),(670,1085491218207932599),(704,562985691240636436),(708,3136216737647807332357),(714,213861857525859),(722,3726683684792017559557),(724,77380587498685011130130452),(727,4501505510174120886311),(734,1121527164670107745),(740,1040422779696635926),(742,9445746381770938843308),(753,68727060865084),(762,8191178623127905370262),(764,2072628),(768,2028401911310838193864330094723078),(770,9445872508950931841197),(773,1139542663026540716),(774,633901471333153050184327233708),(778,508963388110798895),(784,110621214004751794283593791),(787,72845418439608621499465870),(794,9298185950420471021628),(795,1639378441399312433),(803,633901471333153050184327495884),(804,831929559901816493596499083329),(822,1876020),(825,1013422079700615318),(826,999903581149773966),(827,423386199232012295),(835,508967237542346769),(836,9445602263833815474329),(837,8388993063),(842,68726725247036),(843,47832917008403),(846,896317493198602372),(853,77380587377136757714043040),(869,213856219611140),(870,2039932),(871,216055242866692),(872,6308634671),(873,67625669918740),(874,213858904293420),(875,222652312633348),(876,3318039),(877,224851335888900),(878,37782363340203724858834988),(881,3252489),(882,3318025),(883,3350793),(884,1085469776657350801),(885,3219725),(886,68723839295520),(887,4501496501875354517541),(888,3318029),(889,3186959),(890,563003834994483255),(891,7121298999747529670705),(892,3318031),(893,51682885427219),(894,3252501),(895,1819489987679658030),(896,100615448477828),(897,722987208486467894123423760388),(899,3252503),(900,15089684372816524361732),(901,16979525719),(902,3350807),(903,3726688205987186515988),(904,30225285519868054475153412),(906,7121271971551084273725),(907,3318043),(908,3350811),(910,100616858026134),(911,4575080794195117850661),(912,3318049),(913,3350817),(915,3219749),(916,3252517),(917,4575080795294830805029),(919,3350821),(920,3186983),(922,3252519),(923,3285287),(925,3350823),(926,216057927548972),(927,1153027619761283225),(928,217707194990636),(929,2072696),(930,222105241501740),(931,224854020571180),(934,3285297),(936,68725651152941),(937,508960090515578897),(938,8191178622027588354190),(939,213861052039244),(940,216060075294796),(941,220458121805900),(944,563012082606833700),(946,3350845),(948,1121523313090568342),(950,3350847),(951,19647295310230786880356356),(952,391835709717291015),(953,3219781),(954,3252549),(955,3763586205431351590988),(956,6494042131851214160008),(958,3187015),(960,3252551),(961,3318087),(963,222657145061452),(964,14942268070955837972498),(965,217709342736460),(966,14647120165776485146642),(967,14757800630218742456338),(968,27203708975707367282163756),(969,1819489987612450848),(970,67076719501374),(971,3318097),(973,224307217989731),(974,216060880781411),(975,222108194734179),(976,1085495069048758447),(978,9445854485756329459865),(979,1044962120432017543),(980,508958990064410672),(981,3318109),(983,192970331111500),(985,3318111),(986,486444288650321940),(988,7305671852795540676743),(989,544758907138594382882588139556),(990,972861642084778119),(991,18135842856281025699545094),(992,1044962120432017577),(994,34156250045217882449068076),(995,123314603001751481291939888),(998,32946549349750620708782124),(999,270245118056177705),(1001,8117414157133347430533),(1004,999917329071923353),(1005,508929300297359377),(1006,454896551270432809),(1009,65289115526649130328965268),(1015,3542180230654153293840),(1017,1080943082923106385),(1019,184667377475059719),(1021,418872699906048006),(1022,123709488275664),(1030,66498041377804352138584212),(1032,9445854489604955381913),(1033,563017030409134125),(1035,855784546662293654),(1039,8412706195644597207193),(1043,833231906056503320),(1044,508967235126427693),(1045,8191178622027588354193),(1046,238718270792957957),(1050,77379554490089513927573649),(1051,77380144799410672119718048),(1053,508967237945114662),(1104,4538191810746502094868),(1109,983124),(1110,1783494178157273166),(1111,689131017068421254),(1112,84122438606985),(1113,382835107532316694),(1114,101167217877125),(1115,29139474219027),(1116,8389378110),(1117,423386199231766535),(1118,2361467001750143008812),(1119,6308913214),(1120,382838957232504857),(1121,382838957366747161),(1122,463901001746030614),(1123,144128933447737351),(1124,391843406298685460),(1125,1819489987612475424),(1126,15101321420),(1127,51682885394454),(1128,34088551882774),(1129,633901772974222062692798529696),(1130,10268893316),(1131,77380587521269540861190228),(1132,2072660),(1133,12147720312),(1134,4575301489820795904048),(1135,2072663),(1136,12953575596),(1137,7969862735735947444360),(1138,60480052568134),(1139,436900846740561952),(1140,534845713204365852970920181800),(1141,1116981226327769152),(1142,119307280056406),(1143,77378373745326616365760657),(1144,833201119059836952),(1145,8389509214),(1146,68725785616399),(1147,463926290647785513),(1148,136904298913942),(1149,60479448473622),(1150,22542538678277),(1151,8389509182),(1152,727939572700690847966047551493),(1153,8117526762517664243845),(1154,68725785501751),(1155,3172948079714691497988),(1156,8191286718314249896081),(1157,106115355779241),(1158,30240126828564),(1159,35737819283488),(1160,7382720599),(1161,9445872508951536042172),(1162,26391030702085),(1163,16979230772),(1164,3320765255823988736044),(1165,8301967182756507205777),(1166,2039860),(1167,106115221610662),(1168,972883634532065416),(1169,1139531663681945745),(1170,32989308690452),(1171,30831076779902308186267652),(1172,14832804046),(1173,15089679859869974413318),(1174,30830818381368988665061396),(1175,990909028627644563),(1176,119307280253014),(1177,7010591510958125162646),(1178,9297843613625530097688),(1179,88520954478656),(1180,292763115857379348),(1181,1013428677844189334),(1182,6510305342),(1183,6308741171),(1184,84122639843460),(1185,16980353230),(1186,46733808001044),(1187,436896996973273113),(1188,140750441873553),(1189,100615582834820),(1190,9445872482560236716185),(1191,127007486173270),(1192,1764713253186938012756388855562244),(1193,454896551270359060),(1194,35738154885152),(1195,32989040254996),(1196,65289853400915678338400390),(1197,117108257235078),(1198,10268876934),(1199,972895730301067399),(1200,8389361724),(1201,8389492796),(1202,15905824828),(1203,60480052420678),(1204,35737819299878),(1205,7969822190145161461893),(1206,53332153090118),(1207,414377898989232148),(1208,201766424133708),(1209,33854018585810625662386222),(1210,9445746392767397486752),(1211,423386197420032007),(1212,119860794851527),(1213,32989040255012),(1214,77380587521269540861444217),(1215,4612194984565687156772),(1216,16980336855),(1217,14899970267),(1218,34088551882790),(1219,463926291520200745),(1220,51683154124822),(1221,12147925126),(1222,6107619350),(1223,454892702644117542),(1224,232759024621524321824216760324),(1225,8389492828),(1226,35737819324454),(1227,54431530385428),(1228,486444289657053225),(1229,9445818439364708327584),(1230,8855464076159572877366),(1231,563017031214440493),(1232,4612235519708495314993),(1233,2039892),(1234,12953575613),(1235,140750441873584),(1236,67077793439838),(1237,414377898519330836),(1238,508960090515308561),(1239,131956697178221),(1240,2140029502323630850052),(1241,218254266122244),(1242,2039908),(1243,3099161103420054618116),(1244,30240126918697),(1245,201764276387884),(1246,3914975527546003584288477463912468),(1247,563017029805252677),(1248,391843407506776071),(1249,127005875298344),(1250,127004800630824),(1251,1085491219885859022),(1252,12818792558),(1253,477901681466801135825560903729),(1254,4612100396326712680473),(1255,990895284665188492),(1256,382836208453320729),(1257,648571675406966806),(1258,887268506998317097),(1259,563017031214735452),(1260,141303956250688),(1261,563009333223923732),(1262,563009333827764284),(1263,106115557138606),(1264,68725651431484),(1265,563003285440069692),(1266,4169419059958408093734),(1267,382843355278901268),(1268,382835108740366361),(1269,9335137992515241042073),(1270,8707709976289488437393),(1271,1475820599486753849348),(1272,79172421296209),(1273,1139543209829441713),(1274,7121298999747529801873),(1275,14462535618802949210158),(1276,1819488887765319724),(1277,13826097307),(1278,35737282355232),(1279,136903760986196),(1280,30240126844950),(1281,869295895434543257),(1282,869299194305118384),(1283,238708374114467845),(1284,454892702174330888),(1285,118761685434463),(1286,508963389050380329),(1287,68725651243059),(1288,72845455256526777146785932),(1289,15089828488003660734473),(1290,10067542163),(1291,14295687315),(1292,6789122479188067024919),(1293,990912327162527892),(1294,563017031214342189),(1295,33854018585804027250196524),(1296,106115691372716),(1297,1013428677844263110),(1298,1013430327178879174),(1299,563009333827960868),(1300,28413077526199610064093228),(1301,238713322386694149),(1302,13503521121195059208270),(1303,8892262985418631422092),(1304,62129319927895),(1305,1842001386330562566),(1306,131957435981998),(1307,4095641104608263618604),(1308,495452588557656105),(1309,508963387439767593),(1310,7969822193993922060423),(1311,62129320009798),(1312,9445602261634725052576),(1313,62129655570480),(1314,9445818439364976771232),(1315,9445746394417134698656),(1316,77380144799408473029337248),(1317,9445746394416664912032),(1318,9445746396066469306528),(1319,563017031214735420),(1320,7969822190145161576581),(1321,9445854494553160745144),(1322,9187564043226247266488),(1323,59380405968901),(1324,4612194980714644938793),(1325,91818415226921),(1326,127006345191559),(1327,532369834232716843631435153543),(1328,12752224443),(1329,1013431976379195542),(1330,846777897163235461),(1331,990895284665188500),(1332,4219177003234163923543927248961668),(1333,855771900198109279),(1334,508967238280781841),(1335,1085473625753428145),(1336,1040432681274491015),(1337,9445818439364641202336),(1338,463922444504342535),(1339,51682885181459),(1340,1013431976379195590),(1341,7305658334849832984711),(1342,1747442840008957956),(1343,8191183131675536392342),(1344,8892344075504718577857),(1345,56631627399206),(1346,7382483003),(1347,131951059410985),(1348,9187491980684071469249),(1349,139101174472878),(1350,136902151168150),(1351,17531453724441157293981700),(1352,37783101318059662709923844),(1353,77380144655275690485457056),(1354,564567155771016743521914978452),(1355,3136320334185749331972),(1356,508960089911697440),(1357,382843355748802580),(1358,563000534983155732),(1359,13429734148748914237484),(1360,1787959290313760772),(1361,7121289990348714803263),(1362,102266259513485),(1363,52232909922372),(1364,1837530776884428881),(1365,982941922646356913473246666773),(1366,155037179535383),(1367,7382769755),(1368,15053052131384536842321),(1369,508967237811044429),(1370,563012082607071317),(1371,119860458823823),(1372,1085473625820594353),(1373,9445818439365111021713),(1374,463924642386993193),(1375,6308732987),(1376,4575067281746565644332),(1377,999917878961037335),(1378,508942496047636512),(1379,118207835963539),(1380,9445872500154973249752),(1381,14429888659),(1382,423386199433338905),(1383,212944427136656475319624056836),(1384,3173083187703512612868),(1385,7674638256168252850309),(1386,9445602263833278513312),(1387,37480722248671019093557292),(1388,490942942623146004),(1389,222657614962764),(1390,15089819488501457166344),(1391,217709812637772),(1392,53332421550148),(1393,122610177990860),(1394,8486502191785355886791),(1395,34088551653395),(1396,16980295765),(1397,118210453504183),(1398,118210453495989),(1399,463926291654434857),(1400,53332421550112),(1401,4501460462632102674469),(1403,499952891126743103),(1404,3099287203109908037636),(1405,4575220423377497473100),(1406,14967038156),(1407,4169419068205819101221),(1408,3691388975),(1409,2361457992901419450412),(1411,74961665957369359715467414),(1412,16980353120),(1414,7121289989799294664864),(1415,9335065917328815685792),(1416,563003286044188704),(1417,67076719501344),(1418,167679415926828),(1419,33852284393686771224117264),(1421,4612194980717128228900),(1422,486444287844851717),(1423,4132476041012858945552),(1427,56631425687559),(1428,563003284902903825),(1430,463909248888660009),(1431,30239858483222),(1432,1040435979876753577),(1434,68726255427661),(1435,68725651284027),(1436,292763115857453076),(1437,382828510462550021),(1438,59380540940324),(1439,30528771529027799841030148),(1441,463924644199129120),(1442,132504104681649),(1443,139104395829441),(1444,59380540940356),(1446,55531578957860),(1447,414377896640176147),(1448,118210252169382),(1451,302086689357514680561196957728),(1452,200664764760108),(1453,6308716599),(1454,6308765755),(1457,1040450275608019079),(1458,56631627014151),(1459,72845455265533976401526924),(1460,35737349513248),(1461,1427703210793713745),(1462,486444291670548557),(1463,68726725247067),(1464,8117490733720645304465),(1466,6493974569610130817159),(1467,972895723387936791),(1468,3800484178484821090336),(1469,12684599388),(1470,1468220762757849127),(1471,5476443726140886613743508215889926),(1472,1643868844672458756),(1473,33853944789819434383802372),(1474,463904850171019311),(1475,463906499438460975),(1476,463901001544548359),(1477,2089231806845254059076751080964100),(1478,761188611106349190),(1479,92918531629193),(1480,292766964148019217),(1483,454914145603756037),(1484,563017030878896181),(1485,33853944789819433645621292),(1487,62129655570512),(1488,68727060881502),(1489,563012083211083824),(1491,10402971780),(1492,569517707998561897618575900820),(1493,15101255833),(1494,999917878961954969),(1495,7010550965915685666961),(1497,7969961814377993674887),(1498,508966138030718993),(1499,1035946675980648582),(1500,972878684850626695),(1501,7969822190145161560199),(1502,7969961814928219381908),(1505,6789122479188201316485),(1506,100615448576132),(1507,12282159236),(1508,68723436593188),(1509,62128715882575),(1510,4058707082415199346758),(1511,52232909922324),(1512,391858252256043033),(1513,4612194980714980483113),(1515,7969822195093433688197),(1517,1015860),(1518,139104060448961),(1521,14647165178680061501444),(1523,436884902143926289),(1524,1121523865665151129),(1526,549493036112338997),(1527,9445746397716005126337),(1528,122060287959175),(1529,9445746397715736666272),(1530,8302007728900203028615),(1531,999917878962151559),(1532,127008492937351),(1533,9187523510829600923783),(1534,1153045214564942040),(1535,563003285574262839),(1536,508960090515251217),(1538,999917328668999815),(1539,7121289990348714901657),(1540,114905475432540),(1541,72846082666534655126773920),(1542,68727060881470),(1545,1139534415481462938),(1546,35738154885168),(1547,35737819324438),(1548,391848905400557593),(1549,123709958086810),(1551,8892253978219376681096),(1555,130299711848496),(1557,12953510041),(1560,30829748465705265861550086),(1561,84122639941766),(1563,1837528577726980174),(1564,3320765255824324354092),(1565,88859848212345678522023942),(1567,1139543212715376833),(1571,855785096552431769),(1572,5030592243528567713122289458528404),(1577,563000534513369133),(1580,14832083004),(1581,563012082607030308),(1586,27204004159657838140555282),(1587,77379554359468630516039833),(1588,68726859505751),(1590,563003285574426644),(1593,3468379737510098706453),(1595,131957302001805),(1597,2292152472784079615701248995540996),(1599,436899747228819481),(1602,4612122914324513988628),(1603,1035946675980648595),(1604,8117540287060441727037),(1605,454893802491289620),(1606,1837521980522930254),(1607,83572547723273),(1608,633901773527669423098173849748),(1611,454892702778163205),(1612,463893304023654407),(1613,47833453633555),(1614,5192910944804581875748044407046296),(1616,33539064520742),(1617,391843405828882440),(1621,508962289807368260),(1624,563017029335531597),(1627,423386197419933721),(1628,68009936535594184767242373),(1632,9445818456959444689056),(1633,53332421533776),(1634,62127776063527),(1635,3984951630216428855321),(1636,14757823148216879308818),(1637,563017029805154349),(1639,3505273228957730586668),(1640,382838957635182617),(1642,53332622811168),(1643,68725651284021),(1644,30829305680793252013326340),(1646,885524789128048197636),(1647,247606143699950350403966746630),(1649,7305658333200229924999),(1650,60479649800254),(1651,56628540252207),(1652,8560118009301034123397),(1653,77379554481079565961142425),(1654,824258249356419222),(1655,3542193746401240399948),(1656,37782363340203725060235317),(1657,67077793480783),(1658,1044962121572753543),(1659,1918569482702643314692),(1661,13503521126143398363185),(1663,391847256133115929),(1664,68725987008574),(1665,117661570228361),(1667,968375087236694169),(1668,7969822190145161552008),(1669,463904850171043881),(1670,382835107062530056),(1672,37936372719621),(1673,436896997308817433),(1674,216195324652494865),(1676,549493036447842323),(1677,14647264289761727758386),(1678,441404995788070962),(1684,9187491977934352736390),(1687,1567320846489067599),(1688,55531914371117),(1689,7932928701997742456968),(1690,1842007985816510510),(1691,4612122914324849532953),(1693,25993934493259411985842180),(1694,436884902143983641),(1696,68726725238869),(1697,563003285440045109),(1699,463906499438485545),(1700,563012082741026871),(1701,162179173105668),(1702,309518561313305554164793163820),(1703,7969952812678377578646),(1704,34156176249234388490338350),(1705,122060287959193),(1706,851249055224209428),(1707,2089231806845364757556692634509333),(1708,17531453733450004876681220),(1709,382836208453361669),(1710,67077122302031),(1716,382819713698390024),(1718,454917444138770437),(1721,14646962510098753290244),(1722,382843355748802585),(1723,7382507579),(1724,563012083143811134),(1725,1216014784571498502),(1727,563017030879060045),(1728,62128782958640),(1729,283753167957860360),(1731,508942496182009897),(1732,68726725271643),(1733,15053106176229332729888),(1735,68726724976693),(1736,309517654139239919536151314476),(1738,27203708975711765798461486),(1741,224308627095628),(1743,4575224926977527496773),(1744,563017031214809165),(1745,222105711403052),(1748,77380144857966263972266129),(1749,67627347927078),(1750,62129319952422),(1751,4575080794195117850668),(1752,9482743478550726713533),(1753,56631426015279),(1754,19647332235249081842548777),(1755,508950742452011053),(1756,68725986992188),(1757,14647097629632178044934),(1759,391835709247488007),(1762,123710024589453),(1764,508942496181723153),(1765,490917101146767368),(1767,101167352086678),(1769,1824012829767278596),(1770,7121289988698641997972),(1775,5030592243528567713134934312034452),(1776,67077591801911),(1777,9445602263833815384224),(1779,441403896880578610),(1782,2072676),(1783,62128715710511),(1785,68725315878991),(1786,1015908),(1791,8389255239),(1798,123709890969806),(1799,15101305038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2691348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aae05383050d55 0x6c4355829706a9 0x11140c183e5028e 0x78c2b086b91826) (w 0x20c40ff88328d57 0x1c2e385888a9063 0x253420582931441 0x207257ac3c506c2)) (q (w 0x201416780ef0f6a 0x20c42f281ff110a 0x199c3328af50cd2 0x1ae43558bdd03c6) (w 0x206c07187b4960b 0x21e428b82cf0322 0x1c2c57a8b0512fa 0x199c2f288310cca))) (q (q (w 0x19741e28bdd03c6 0x1ae429b86690d56 0x111c2b284788a2f 0x24cc545446988d2) (w 0x1a9a200c35f0802 0x19a441946ab9b56 0x2212385c1ff01de 0x20cc40e87b50cca)) (q (w 0x1c2c3348bdd0bca 0x23641d881ff100a 0x206e2b3858c8e17 0x206443585a9105d) (w 0xec42a386690d72 0x65c2348c908763 0x2f740f183b101c6 0x145c35c8547078a)))) (q (q (q (w 0x323c40c43b18e16 0xec633283b088d3 0xb3c0f3873f013d 0x7941b086b913d6) (w 0x234a04fc5470762 0x162c2b08485078a 0x151c35c81e509ee 0xec62b08ac883cf)) (q (w 0x1ab228bc567077d 0x55a2d4c5590c2e 0x333a009c15b0026 0x1d02385c3a7073e) (w 0x22ba39fc1a3166e 0x5a45dd87e70256 0xf0c470481d82de 0x20c61b0853c8787))) (q (q (w 0x26423e7c3a90f9d 0x147c22040f581ea 0xf400b8a969067 0x55c0ae84d3099a) (w 0xfc02085b8915f 0x2c7a469cb6502b6 0xff2499c2d305aa 0xfc4d8497d965e)) (q (w 0xd1c009815b063a 0x4e573897d0686 0x25f62ad855d19dd 0x264642281ff1085) (w 0x235a4d8c00710ad 0x1f2c2fd48d78ac6 0x126c55949eb8e8e 0x205e09988169517))))) (q (q (q (q (w 0x266a559c4ff14a9 0x2b261b481db0d7a 0xafc12081dd1479 0x13fc1e4835106a6) (w 0xe941fc4a3d86d2 0x78c1e0840a95eb 0x37633180dc960b 0x33ba02bc1d700ad)) (q (w 0x1ebc2af4b0b88ae 0x135428d86948f5f 0x2b3a58cc4130b3e 0x2b3e18b80e901e2) (w 0x36ea590c4751231 0x12ec2664b2381d2 0xeb2595c0e9164b 0x2c541754b2f8eca))) (q (q (w 0x2cce1ec8a84962b 0x2d062db8b7d0b69 0x276a5a5c51f16dd 0x150426a4b538a4a) (w 0x117e22f858a96ab 0x305229ac5350b15 0x268633d83d51342 0x1b5c25e855b1175)) (q (w 0x3ac07780e50a56 0x33cc67848bb8f56 0xfc0ac4b5f8d1a 0x2dbe0a3882a96c3) (w 0x24ee27b81351275 0x39e07380ed0dad 0x171c2e082c30c59 0x1e2c3c08b408587)))) (q (q (q (w 0x2dce2f387b48c5b 0x2fc25aac4fd16a9 0x185c4794b7d8ac2 0x36cc5bc4b939b02) (w 0x283c3ee4b798b26 0x3940f888b6941f 0x2e76293857e972b 0x13a25d2c2f90781)) (q (w 0xb9457a4bb18ad6 0x2efe3298a4e95eb 0x13925e0c7750835 0x8fa246c5c1091a) (w 0x10bc511405b80b6 0xa2c14083fe9447 0x2f661d08a8e97ab 0x15fc2bd84710949))) (q (q (w 0x4c60e28130894b 0x175e35d85d70cf1 0x161a5efc56109d1 0x2d522c3c4a70d76) (w 0x9f41994b55820e 0x2e42bf4be184fe 0x2acc51e4be58a4a 0x4e4097800e947b)) (q (w 0x2b7c34089a897d7 0x2fc63bf87810eb2 0x18b654c8b430c59 0x3a5a1c4b105f9) (w 0x118c2744c03827e 0x271e25389c6981f 0x145e27a86b10a2d 0x292466082030b15)))))) (q (q (q (q (q (w 0x16442b089c68407 0x158470649c78b16 0x80e5248203138e 0xdd426849c783c6) (w 0x304662c858c89a3 0x30761c8852b0d1d 0x162531c14714c5 0x13bc4e340598916)) (q (w 0x11d43d749c78d82 0x257e21a895e9843 0x2a3a611c3c10819 0xb9c68a4c25863a) (w 0x294e35e8a5285cf 0x492614c14709d1 0x2fc45a0412584ea 0x30b6258844697e3))) (q (q (w 0x30be52282fb0781 0x23ba61ac9a70392 0x3092477ca41174a 0x23841a1834704f6) (w 0x51c2764ba5879a 0x22f61ea88bc987b 0x2e22620c4f91aa5 0x2bc43164b89964e)) (q (w 0x188631086a88c5b 0x2dba03bc0770189 0x3546324b6f838e 0xf3445c40d58a22) (w 0x31160dc89549887 0x36a20a0c14106a5 0x2d52625c3110d82 0xa0c2d34c4d8056)))) (q (q (q (w 0x24641d383dc8b4f 0x1aa447982b3157e 0x1dae3c3876b0cf6 0x11524c1c53b1305) (w 0x100420444558a76 0x311413f83fc8803 0x10260dc83d50026 0x273a627c0a1018d)) (q (w 0xbe617c83050782 0x20024e7c3d517cd 0x238a628c82f020a 0x155c47348e3826a) (w 0x267c32987ce91cf 0x3ac00a890c98ab 0xa5c0d44a07940e 0x56214bc17906aa))) (q (q (w 0x5c20d446988d2 0x14cc21e852c98af 0x14ce00388768a5b 0x1e9a62ccbe51231) (w 0x50400747a7886a 0x317e0a48a7098bb 0x25ca630cae910c9 0xaa4319847b0a16)) (q (w 0x115c1fc86a90d4e 0xe944b0867b1732 0xa94227891898c7 0x2cdc1ff83fb0d32) (w 0xe140e041a38346 0x1a6632989688383 0x1a44219845712e1 0x1a4c285867b12c2))))) (q (q (q (q (w 0x23fc45c847b0cf6 0x33ec58089ba8867 0xfe4140869092e3 0xacc47949bb874e) (w 0x159c5314c659172 0x31062b58c4094c7 0x1f4a344c3610d11 0x75448d47d383b2)) (q (w 0x1560e7805483ab 0x20aa246c42f0919 0x77c17c482b838e 0x11a60a6846885f3) (w 0xb7a48dc4871751 0x14e454042df9266 0x25961cd89649267 0x196a540c3a71721))) (q (q (w 0x156c31047778eee 0x2e466cd87d70882 0xea44b1828712f5 0x1e8c33d8c1c9753) (w 0x149434947a38eae 0x19f42858692983b 0x31ae2ab89a88cfb 0x21844d8c9b110a9)) (q (w 0xe1c1c2834298df 0x31c60848dd4870f 0x266a51ec3691479 0x9244e8499b86c6) (w 0x47c0ac8317068a 0x1afc2054c7581de 0x214a63cc36f077a 0x75c63c4c7d87aa)))) (q (q (q (w 0xf341ea88531903 0x31d4417811f0686 0xa344344c8390e2 0x320e0038c831927) (w 0x95c0eb8027081d 0xf5442986bf06ea 0x206400388711926 0x47c1a183cd1906)) (q (w 0x1b40768158804f 0x1c64088709907 0xc5c41783cd1926 0x2e92013c853004e) (w 0x9c6418c790d2e 0x21c463a882f023e 0x214c0eb8819000e 0x159c22f8a46804f))) (q (q (w 0x2d9e2598b6688bf 0x1eba5d2c9eb0c71 0x11c44794c79979e 0x1d94220447388e6) (w 0xaac15985ba8ecb 0x14d62b185349903 0x291a572cae509c9 0x2a324bcc45f12f2)) (q (w 0x5ec60d4a478266 0x306e2d988fa951b 0xa62641c437047d 0x281c3b7429980c2) (w 0x1f441728cfa9927 0x325608d8aa119b2 0x44007843509d9 0x35dc3ca854f192a))))))) (q (q (q (q (q (q (w 0x2b2c1c48ca116b6 0x9fc1ea8ae71582 0x324c41e8115114a 0x311444684090236) (w 0x243c58083d515ce 0x111a41ec9470372 0x2a6448b494f929e 0x1cec3ac87d719f6)) (q (w 0x35dc3ca82290e66 0x20f456083891942 0x46c649827f127a 0x2b9c4878b010812) (w 0x16ac0dc8c4507aa 0xe44293868e922f 0xe7c3ca89711232 0x245c4b8c67b11fe))) (q (q (w 0xf5449e8b010b56 0x31140dc890f04fe 0x24f45808970922f 0x1fc24b8c27f07aa) (w 0x111c17484310f72 0x1d643eb844919f6 0x44399873b001e 0x1e541088cd90452)) (q (w 0x26041c48ca11aee 0x2b2c4b8883d1582 0x251c44388391046 0x324c08a827f127a) (w 0x243c58084090236 0x6e462283d515ce 0x1c341624409922e 0x12e425d84411872)))) (q (q (q (w 0x284c0ae44318cb2 0xe9c1ff473b82ae 0x2aa45ce475985b2 0x362c2aa85510882) (w 0x17cc69889628f73 0x208e2ab8c648fe3 0x135241cc75714f9 0xc24374483d883e)) (q (w 0x245e0e58a4a8dd3 0x1d124a3c4890c8d 0x17dc6a0497181ce 0x258a3e5c7cb0882) (w 0x7043494a1397aa 0x28420e0c67b1326 0x29740074a118122 0x1f6081807c9497))) (q (q (w 0x1a3a0d1c1a30afd 0x29f62938579089e 0xd1a00cc6b70031 0xf5410d8b2d1586) (w 0x18f41408b149587 0x29bc2074b158c72 0x16d2537c6bd0816 0x11444df4b9d88ea)) (q (w 0x86c34c86a6937f 0x199c439469987aa 0x277c1058334988b 0x2be2105c3e711c2) (w 0x8441c43e791fa 0xc741ec83929073 0x62417e49df8d06 0x2be605381c7035e))))) (q (q (q (q (w 0x199c649c00710f1 0x5a4041837c992b 0x25dc07a4c9f82ce 0xf0417c877881eb) (w 0x32545ff889e85f3 0x25de29d8a1a8ef3 0x71c0c48baf0781 0x2ebe60480c69437)) (q (w 0x180e258860308d5 0x2d8a604c53f1079 0xc7c6124b638272 0x30be61789a6984b) (w 0x21bc35e837703b6 0x32961de882e992b 0x1af454988e114dd 0x16cc6894a6f86de))) (q (q (w 0x20bc537886e8b67 0x2a4e29284cc94df 0x322a642c0ef1909 0x35542084ca781de) (w 0x3bc35e8375061a 0x219432e88730a4a 0x266c4204ca98cc2 0x32a440c8ca71337)) (q (w 0x198432f886510d6 0x20044378a6f0d7a 0xdd41784a6f992a 0x9c1ba8c2e85e3) (w 0x13ec27a886510ce 0x268a654c6bd07de 0x21a465482f1004e 0x21bc64a8a6f1002)))) (q (q (q (w 0x80c433402787de 0x200435e8ca9004e 0x29bc4348c9510de 0x9e43786bd1336) (w 0x9a101c2bf0485 0x155c58840278392 0x24340a882508487 0xf6408b811b05ea)) (q (w 0x54610d8985118a 0x30e215fc5631519 0x19ec5d488b914fa 0x266e5038aa08d7b) (w 0x2e12537cb010569 0xe842104a8d87b6 0xe1c155871e8843 0x2e0a5c2c3450686))) (q (q (w 0x275426a4ca988a6 0x2e0a4eac51b0d1a 0x276c26980230b3e 0x2eec0074cad921a) (w 0x7bc4df8b82995f 0x1a3c4d584d30332 0x149432c865118a6 0x123c0d44b839526)) (q (w 0x33c190448f835a 0x2ca41e787710af6 0x20ba190c1b70646 0xc6c68c435786ae) (w 0x32d607789aa9967 0x32ee028804f0699 0x32f6443800710f5 0x292a65fc1e31981)))))) (q (q (q (q (q (w 0x312a666c3e5142e 0x312e3608abb12ca 0x193432585ff0bc1 0x178414b8b448bc3) (w 0x333450b800f0286 0x153c479860f1896 0x15c1f281d70b1a 0x110c04f88730d82)) (q (w 0x11aa02bc53f095a 0x44404b819512ca 0x1b042c6841f0a7e 0x14fc256809f10e6) (w 0x75c013886f00ae 0xa5e2b1898280af 0xa5c22384a712e9 0x21bc02b81e30d82))) (q (q (w 0x26fc25c80c080af 0xa2c0f884cd09a6 0x19ec4ed86931356 0x129c2b2858d0a36) (w 0x219c04f887308da 0x20bc02b8865000e 0xa5e43786c114e6 0x11a408a867309d9)) (q (w 0x330422389330966 0x159c0f188010d82 0x20bc077829707ca 0x78c03a8a731032) (w 0x1c433886f0d82 0x20c402b88651002 0xc1c203405790de 0x1d61f281331b9e)))) (q (q (q (w 0x19bc417429786c2 0x11a61e28aba883f 0x14fe35b81b70fce 0x219c0a38667160d) (w 0x14fc2bd854f0aae 0x1786434880107ca 0x1a6c43585e50f69 0x1adc1e288191226)) (q (w 0xc3420082ce8bff 0x55c08a85ff06be 0xb3e1f2853f0d6e 0xb3c200c0ef11b1) (w 0x178428d8669105e 0x189a167c8691002 0xb2229fc239014a 0x2d62051c2390146))) (q (q (w 0x258c19785f70632 0x1cf44fb87948473 0x19ec11c83a11232 0x156430f88f28473) (w 0x1dac0508a6a8bc3 0xd422ffc7e703be 0x17fc1e7881906be 0x5242f080c10d22)) (q (w 0xfbc11c882310ce 0x147c29383e5066e 0x21bc16788730cf6 0x200402b8869004e) (w 0xcca2ffc5971856 0x187e1d48963050e 0xcc4d985e10f15 0xcbc199831b03f2))))) (q (q (q (q (w 0xc3411989bc8c4f 0x1a343da881906be 0x17fc43586270736 0x147c29383e50072) (w 0x21cc40088690c3e 0x21bc02b8c2b059e 0xf3c40c45ff804e 0x192e188830d0fce)) (q (w 0x1f9c4818a17001d 0x101c1af8819079e 0x219428d83e50736 0x192c0e485ff0a4a) (w 0x200401382cf10e6 0x21bc02b88691856 0x8e42f080c08bff 0x15cc35242398c3e))) (q (q (w 0x2cc443688d3146e 0x189c0f8881906be 0xccc32b83190472 0x187c2ff8963065e) (w 0x149c1f2833707de 0xb3c439867b0a3e 0x15c434802710de 0xb2211ccc2b1002)) (q (w 0xf04053860f045a 0x15cc20387e711e6 0x17861af81b3036e 0x1e3446985571459) (w 0x3942cd83290cb6 0x2cc4469886c8653 0xca6194832d0cae 0xca42ffc66b10d5)))) (q (q (q (w 0xd7c292886512c6 0x1b6c3c387d50f16 0xc342f08b130882 0x149c28f867b07ca) (w 0x15c167887310d2 0x394075802710de 0xca661588010472 0xd7c194839b1019)) (q (w 0x8e4071851b07ca 0x19ac504886a8653 0x1b6c034815b008e 0x178640c8b130882) (w 0xbf422a8a2f1859 0xc44481808f0782 0x5e4552819488ab 0x28c0d481b10782))) (q (q (w 0x115400781430142 0x23cc50b83110c1e 0x17840db85730fce 0x3ac07283290392) (w 0x219433d823901c6 0x146c29385250a3e 0x21bc167887307ca 0x200402b8869004e)) (q (w 0x2444e940a39856 0xa84411827915a2 0x1a4c1d083a90e8a 0x65c0c881790cf6) (w 0xcdc5bd86d70392 0x299a0cac0391032 0x72417d8b450782 0x2b40a381b08473)))))))) (q (q (q (q (q (q (q (w 0x135422385070ada 0xc404b817904f2 0x65c0c88977012a 0x6540078b7b0063) (w 0x3bc0728865142e 0x21cc434880107ca 0x111a04ac1c9059e 0x24404982790a7e)) (q (w 0xf3c01887e7001e 0x5ec0bb8b8310ca 0x2dec0cb819102f2 0xf940e48239012a) (w 0x9c43782cf10e6 0x30ac400805710d2 0x141a018c8190146 0x244049882b15c6))) (q (q (w 0xf3c20987e709aa 0x50c5c1802510ca 0x2240bd8177001e 0x7245bd81970322) (w 0x44075806d03de 0x21bc16788730062 0x200402b8869004e 0x4640c80a31856)) (q (w 0x6c40c2854f175d 0x3c05081430352 0xf3c50b81110fce 0x7245c188650c96) (w 0xb3c43983e501c6 0x15c434802710de 0x20640518c2b1002 0x21c0a1848e804b)))) (q (q (q (w 0x28bc0648ad30316 0x111c018c4ab0152 0x21943f389770a92 0x21bc5c1864b079e) (w 0x21e0e488191002 0xc8c19087f715a1 0x22640087e7191e 0x111c04483110061)) (q (w 0xcac43289770a92 0x21c07780eb01ca 0xcdc33d86930736 0x21bc167887307ca) (w 0x200402b8869004e 0x4440c80a31856 0x2812008c1c9004a 0xc3433d86930736))) (q (q (w 0xf94051801106be 0x21bc61582cf10e6 0x31b2008c057004e 0x21945768867037e) (w 0x4441788690cde 0x30ac40082cf10e6 0x4602b886f004e 0x2582012c20918e1)) (q (w 0x14c2018c8b90e2a 0x149c6a6408799aa 0x25639e89f68113 0x1e4a051c39d19a1) (w 0x337a056c9fd0dfe 0x219a0c5c32f01ca 0x3bc199419591be 0x6fe4298865074a))))) (q (q (q (q (w 0x8e635884f50761 0x34a2167c6531731 0x5d42e142fb8912 0xd9c2ea834f0f82) (w 0x18442b4175846a 0x240c497800e80c3 0x5d60ba8840846b 0x2752188cadb05c1)) (q (w 0x7c451387b501c6 0xc8e33388508643 0x2062194c4af0b21 0x5d440c43b197a6) (w 0xe9c3a3445597a6 0x115622a891c8913 0x34a26aca4710a5 0x115426a450781c6))) (q (q (w 0x197c43588011082 0xb3e167832e88ab 0x21ac2f38cc71031 0x5d622a865f02ea) (w 0x268a22aca591031 0x5d6366891d02ea 0x283a26ac1f10f75 0x21ba26ac4d50a36)) (q (w 0x15b4276417582ea 0xdc417453f885e 0x17862f3897e806f 0x34a422184a70c8d) (w 0x174432f85c10c4f 0x17060ba8a550d76 0x33042a280970335 0x25e15f81cb088e)))) (q (q (q (w 0x151423585e51731 0x111c0168035095a 0x14f415f809710a6 0x1a1400485c10c46) (w 0x1aec331882f0cf6 0xbec313402d82ea 0x108c26f40358d76 0x219443384b70b8e)) (q (w 0x1984016834b022a 0xb60a381750ba2 0x914317802706f5 0x138c10a8266812f) (w 0xd433c809702be 0x197c0168663047e 0x240ba85d10d76 0xb63668685048a))) (q (q (w 0x188c0a38009086d 0x17441a585c30b8e 0x37440c419b82ea 0xb40cd8a5509ea) (w 0x146c5fe40dd82ea 0xbc441f83a5153a 0x52c16d84f50ace 0x210c33183c9105e)) (q (w 0x197443980dd102a 0x5d435d8661005a 0xd2004c0090016 0x25c40a400b80ba) (w 0xdea016c37506de 0x198442186630166 0x2c059805a806b 0x210c32f803514aa)))))) (q (q (q (q (q (w 0xd60ba85d10cc2 0xd40eb802d185d 0x1aec33088451322 0x300a016c86902ea) (w 0x1744004802d17f6 0x99a016c86902ea 0x4bc64184e3094e 0x57c02d805d001e)) (q (w 0x174401683c91566 0x21a400481750d76 0xd240048a4a805b 0x8f43804035827a) (w 0x197452a800b0b8e 0x197c004802d006a 0x2643481750ba2 0x21cc33d89c906a1))) (q (q (w 0x197453885c10c1e 0x6fa005c8690012 0x21cc40c89b503e2 0x198c4178661032a) (w 0x23e4005836706c6 0x28f440088690012 0x21040ba88690012 0x3bc63688568013)) (q (w 0x15bc281400b9a6e 0xb60ba85d10012 0x19e40168c691261 0x242de860f0ce2) (w 0x197443981750ba2 0xda46348804805b 0xb443283630016 0x2104331882f10e6)))) (q (q (q (w 0x16f4307865d0cc2 0x2e0ba85d10012 0x2002016c62f004d 0x219401688531a6e) (w 0x20bc004867909f2 0x5d433085d10cc6 0x36e4432400b8016 0x2c1b18853074a)) (q (w 0x19844208663105e 0x2e32e88730012 0x21ca016c54d088d 0x10bc2e24035832a) (w 0x2764005405b8c46 0x34dc01b409782ea 0x2c357887281bb 0x283c40c400b82ea))) (q (q (w 0x4cc43287690a4a 0xe9442088010cc2 0x2c04b865f10d6 0x34dc4d1414b8012) (w 0x2c04b80090296 0x1afc2684009923a 0x25e1d288c28017 0x26220a5c1ff10e6)) (q (w 0xbcc131415f8aa2 0x24a441e41758462 0xa8c091419b888e 0x85650e8d90837f) (w 0x149433d89d71369 0x9c32e88731346 0x20145f48882847b 0x1afc2898256847f))))) (q (q (q (q (w 0xa62133c375100e 0x99c4d1829986ea 0x8f62ea823d047e 0x201444483791565) (w 0x99e05989a2847f 0x2cc441423f847e 0x220a11fc9a3047e 0x11fc11f426784ce)) (q (w 0xde40a9423f905e 0x197c404415381c6 0xafa0a9c153057f 0x244ab815309fe) (w 0x99c11f882f074a 0x18440841538cc6 0x175413381530ffe 0x186366823d1346))) (q (q (w 0x198c4178cd710ad 0x31a432e88730a4a 0x16f4307865d10e6 0x18411e89a30baa) (w 0x54e0238ace80c3 0x139411ec54f0d59 0x54c1a0423f87aa 0x4920a9c3170686)) (q (w 0x49651a82bd0b7e 0x99e2e182111329 0x197c41782c3024a 0x99a15fc0090baa) (w 0x13a2133c0090baa 0x33a4007812f047a 0x183c320823f0b7e 0x12341ea82bf04ce)))) (q (q (q (w 0xde427c867919ea 0x24331882f1002 0x214a11ec0610baa 0x18440084f914a6) (w 0x914338823d104e 0x8fc09282c2847f 0x209c32f86630b7a 0x12341228671047a)) (q (w 0x1842ea880109f2 0x8f45d58858824b 0x4960308801024a 0x25745eb8beb02d1) (w 0x13e467a812503b6 0x18411e88271002 0x18633882450baa 0xaea092c5e71331))) (q (q (w 0x198c41781250992 0x198c41785e70f6a 0x26d401380611032 0x8f63308876824b) (w 0x49636681251345 0x8fe1a18c25068d 0x22133c48508b9 0x36d215fc12518fa)) (q (w 0xb6e1d282c3862e 0xafc32e88730012 0x77441b87a485e3 0x209435d89610a36) (w 0x21cc27f83a505e2 0x18440088690cba 0xc9448e42f1923a 0x11fc57a882085f7))))))) (q (q (q (q (q (q (w 0xbc432f82fb105e 0x18415f865d10e6 0x2f62178c12510a6 0xd2e19682fb8752) (w 0xc4e21781350625 0xef407d8a65195d 0x3ee0ed8921020a 0xbea092c12510a5)) (q (w 0x17821b1c0e901e2 0xd9e2f389dd1632 0xb6a03bc1cd00ed 0x2f4c437436f87aa) (w 0x416082882e86f7 0x20bc1d8837b1049 0x26d409280610cc6 0xf2629288648763))) (q (q (w 0x4941788bff0011 0x3e4563445d90ce 0x1dc063800f034e 0x1f4258809309d2) (w 0x13e46208135088e 0x8443fc87e100b6 0x174422e899505b6 0xb2c1fd81bb0366)) (q (w 0x20bc1d282f107f2 0x4941d882bf0cc6 0x1fa202dc00900c2 0x16c4394061939e) (w 0x1f657d857c80b7 0xca202dc65d00b5 0x23c25a40c783c2 0x1eba092c9fb031e)))) (q (q (q (w 0x11ec3d741a78d02 0xafe1db882e83c3 0x35ca16dc6170721 0x92e1258b3b08ce) (w 0x21ca178c5590af1 0xe344b4432991be 0xede0eb845e8763 0xd1222ec0eb0331)) (q (w 0x214a1a5c3170696 0x34dc429446b804e 0x268c366891d00b6 0x21940778b5288ff) (w 0x1984366891d0bce 0x1216435802700b6 0x5d2246c3a90e81 0x9d411882f3051e))) (q (q (w 0x11fc32f848482eb 0x26bc3da886a851f 0x2c317865f1032 0x2474434802709ea) (w 0x2474077865d10e6 0x111a11ec23d00b6 0x78c5268a2308be 0x8f611e86bf09ea)) (q (w 0x159c5118e0f17f9 0x21f222fc4f50d76 0x214c1d280970c6a 0x21cc02d800908be) (w 0x198411e891d0cba 0x219c147865f10d2 0x214c1d28954847b 0x2448e84fb0016))))) (q (q (q (q (w 0x219407788c88017 0x16c004891d0016 0xa344d1400b847a 0x16c4348009047a) (w 0xd2a005c00b051b 0x47c18b845d172a 0x13ec190428f83e2 0x2c147881888bb)) (q (w 0x8f402d8009123a 0xf0412b400b936a 0xc941ba81750d7e 0x24720bac5d5123a) (w 0x16c11e80091832 0xa3e22e891c84af 0x15cc3fd86550ced 0x289c4cc85a301ca))) (q (q (w 0x219414788690f6a 0x2402d823d18ea 0x179c52c891d03e2 0x2e4da891d0016) (w 0x206412b817510a5 0x21cc146865f0016 0x2aac3a0400b8cba 0x5d618b87cf12ae)) (q (w 0x214c330814b10c9 0x247402d8009004e 0x2212004c00b047a 0x132434a400b8ace) (w 0x1f1202dc9dd065e 0x52e31d863f089a 0x2194059856710cd 0x2cc433423d8cc2)))) (q (q (q (w 0x95e27d886509ea 0x22b2059c0b310c9 0x2e8423a8b410f02 0x21cc51f86110576) (w 0x164c35d86b110de 0x2e82146c00910da 0x28fc29085291842 0x21ca147c86f0576)) (q (w 0x8f42b7828f077e 0x95c146800910da 0x251a147c8650166 0x13945728443094e) (w 0xa3414785dd0cba 0x8f400480b310ce 0x26d42cb886504ae 0x2efc02d40b38cc2))) (q (q (w 0x1b7415d405b8bce 0xaec2938bf0847b 0x95e33d85931aba 0x95a146c67b18d5) (w 0x197c2ef42578c22 0x2b4a147c0090cf2 0x15ac28c43bf8dd2 0x1136305869a8887)) (q (w 0xf8222ec7630759 0x230c41743e1877a 0x123a1dec39b077a 0x13cc0b4445f82ee) (w 0x88c4b8447f820e 0x27cc20542218442 0x30e43b54223881e 0x11cc17844859172)))))) (q (q (q (q (q (w 0x15741ed87a285e3 0x23cc47f8b331b42 0x27a2268c67b1222 0x3bc32b86550e1e) (w 0x13965098da289c7 0x2a7227dc5650b0d 0x1e441974503874a 0xfec1ff82a51272)) (q (w 0x146628f857a8a27 0x18f229ecda10881 0x62a2a8c61908ca 0x28741d083190bc6) (w 0x1ea41fe45658cf6 0x168e35b86048b0f 0x290a1b6c36d105d 0x9f419c4287850e))) (q (q (w 0xe8c5ea83ff1732 0xf1e1e3882e8673 0x20ba104c209105d 0x22d441742018402) (w 0xd761ae882e8b7b 0x20ba1ddc3bb105d 0x43c4174335866a 0x3fe07f882e821f)) (q (w 0x20ba084c109105d 0xdc4417436b86d6 0x816102882e86e3 0x20ba1acc359105d) (w 0xc941bf435b86b6 0xdf6192837c86ff 0x20ba2dfc8db105d 0x2b2c41745c194ca)))) (q (q (q (w 0x1756576882e8ba3 0x20ba2efcb0d105d 0x33b441745e1952a 0x182e40f882e8c0b) (w 0x20ba311c98b105d 0x7b4417421d843a 0xc5618a882e83db 0x20ba14ec29d105d)) (q (w 0x37544174627902e 0x82e105882e8c6b 0x20ba192c325193d 0x3ec4174025804a) (w 0xf861f0882e81f7 0x190620c8945192d 0x54267865913d1 0x2d7c2694017802e))) (q (q (w 0x1a9c0f088b88c8f 0x2a840ac41e18cf6 0x3c42c483328c97 0x198e25c8a908b13) (w 0xc5c1a289b91ab1 0xbd61ec82f4868b 0xd12334c0eb1059 0x7bc0f5898507b2)) (q (w 0x19be16a890e868b 0x83c339ca9915b5 0x2e2a107c8c10dfe 0x11946ca46779666) (w 0x33cc31d8d89070a 0x368447988ff12c6 0x155c6d646798cf6 0x12261cf84888d5f))))) (q (q (q (q (w 0x19e2358c35b06a1 0x72c66046e98bce 0x134663484d08e03 0xd061a086571579) (w 0x258a060c51f0181 0x7ac1d4824f0502 0x26cc66a878a8e1f 0x214238ac0eb029e)) (q (w 0x220444b888d14c6 0x7fe0ff88728ed3 0x21a43c8c09f1081 0xf6c429879390e6) (w 0x26fc65647a587ae 0x1ea633d852509a6 0x1eee4ed8ad91959 0x22c21a0c21b0681))) (q (q (w 0x1f060b4816d01f2 0x10c23e2c1eb1b95 0x1f5626684d308a6 0x9522fbc4570bed) (w 0xf0c52247e180d2 0x2612111c6b70446 0x5ba159c2af0566 0xc7c09343c3820a)) (q (w 0xd044b483470092 0x1d0450f87070436 0x7c42fb434187aa 0x9be1378bc91b1e) (w 0x17de1d28541112d 0x249a30ac2d10c29 0x47c65b8d131836 0x1daa3fbc0eb0aae)))) (q (q (q (w 0x1dc4519476b94fa 0x136a39dc7b90e76 0x1554309842512ce 0x155c30888fa8aab) (w 0x1ee62ab88fa8c27 0xf72272c4e507f5 0x12f43b684dd023e 0x2d5a3b6c9731722)) (q (w 0x149c28f82810dda 0x2e640dc82b907fe 0xa0633d83a512c2 0xf8a28cc5530a31) (w 0x12c11243e38cae 0x1fe61ce8924844b 0x65a3fdc3d71bdd 0x25ea0cbc08f021e))) (q (q (w 0x3bc0a9427d84fa 0x28945be843882a7 0x33146d5443989ea 0x2d023ffc6110aa2) (w 0x1a9c39e864f0efe 0xa8c6d5480d950a 0x111421c481188ca 0x87c58144398012)) (q (w 0x87e08d8387068e 0x20564c2804711a1 0x112e269844b115d 0x34f240bcbff03fd) (w 0x1cc6d18d3505a6 0xe043208513007a 0x2bc407788b302ba 0x184431642d38372))))))))) (q (q (q (q (q (q (q (q (w 0x18b607886408a27 0x20d22d3c28b0b4d 0xdcc40c45698ad2 0x19060f38c6086e7) (w 0x2086400881f8cce 0x2062412c00910d9 0x209e43280b3194e 0x13146cf850f17d9)) (q (w 0x138c0fc8b3f0b42 0x199408d85e510d6 0x11b42b78b8517ba 0x3bc4868317065e) (w 0xfbc410866710ca 0x238458744c58d0a 0xf7e26283df0b46 0xf7c111830d06fd))) (q (q (w 0xfbc2b7833711d6 0x18bc013819503ce 0x88e46b8446832b 0x2b521efc537088d) (w 0x168c34d858d0c8a 0xe6c0eb856707be 0x200426286b91186 0x1ae45a3822315d2)) (q (w 0x199c3208195098a 0x8e41db8446832b 0x2e3211cc6b909ea 0x69427680c300a6) (w 0xc1463b829b0342 0x21c20c0c1810306 0xdfa0c1c4c50472 0x163420884b50302)))) (q (q (q (w 0x1134304829303ae 0x14dc2b08c130d36 0x131435c8337088e 0x230c1cd8671032a) (w 0x2fba0d0c1831002 0x1a6c30384610016 0x135c35c81a10a86 0x2e40088c30736)) (q (w 0x6862a182850d35 0x1a6c2c681810969 0x68422385371826 0x206435c81d70ace) (w 0xe6c00585970332 0x131418b80ef1186 0x682005c801032a 0x88c0eb8567078a))) (q (q (w 0x131435c81830016 0x207c333886515d2 0x81419a400b8bf2 0x205466c418186d6) (w 0xf6c1da89848307 0x28ac36b80ac832b 0x88e5c788188343 0x30e16582e50186)) (q (w 0x36846bb83d7199d 0x267c3088c0d1742 0x15745e642398cf6 0x200a142c4730c36) (w 0x184441d4293800e 0xed61ea8c628537 0xede08b811b0d95 0xf7e1ed8ba913f1))))) (q (q (q (q (w 0x113642180071089 0x15ea230cc990341 0x12d631e849b0622 0x6e418b866f041d) (w 0x4a40018072841f 0x143e0e68908898b 0x1394244846516d1 0x2ca428c87870882)) (q (w 0x2062272c67b0376 0x32942e0426b84d6 0x150e65283348a6f 0x3ea2b0c5d1001d) (w 0xdb429b40fb86da 0x153c27645378ac2 0x82c20344ed8062 0x13b428d8ca50c16))) (q (q (w 0x58429b805306da 0x76c16580fb02c6 0x329431a40fb90ce 0x3ec12a81e9020a) (w 0x9207dc81900c6 0xbc421840258776 0x58e1b68d3282c3 0x58a105c9f10fe5)) (q (w 0x73c6994163839e 0x3ec082816285e3 0x7b207dcbdb10ce 0x181207dc0fb020a) (w 0x107c62441638276 0x135c1b681cf11aa 0xf845a240fb81f6 0x2384603840b0d86)))) (q (q (q (w 0x17e41b681cf004a 0x5fc48540fb81f6 0x1544708c07001e 0x18d41b682010302) (w 0x6942c28a6880ab 0x4ac070816502d2 0x160c2f0417f801e 0x10440bf8bbb0303)) (q (w 0x3ec0e7820d080e 0xdb4336802f123a 0x5ba017c0550c6a 0x942e085cd0302) (w 0x247407d866d005e 0x329402a81cf06da 0x1ec40c4025820a 0x2b2404d828e805f))) (q (q (w 0x21a427f83771082 0x3254146886c80ab 0x15602a807b8012 0x1afc03dc07b10d1) (w 0x109436e405580aa 0xe6c50e86931476 0x342c1e683d90816 0x73c33d837719ce)) (q (w 0x9402a82991032 0x21b464a807b0d7e 0x153c47940558012 0x321c528800f072a) (w 0x18440e7813511c6 0x13e41bb800910da 0x15602a8867192a 0x1ee2a284ad19d5)))))) (q (q (q (q (q (w 0x13e4004812f190d 0x219402a86cc8137 0x2cc22a40558cc2 0x3ee10889848167) (w 0x2a120bfc1bf1309 0x46c4f74181870a 0x6fe0ab815d022e 0xffc1e882d90e8d)) (q (w 0x7b64fe8d3507f6 0x6c40d680a1174d 0xa3e183829e841b 0x378414cc47b143d) (w 0xb66329893f053f 0x69a183c7a50521 0x8ac12a41a7889e 0xdb62f68b9e8457))) (q (q (w 0x20541bbc01f136d 0x1fd400387e8870b 0x1441a943958fd6 0xa430283148777) (w 0xd6c0d9810902ca 0x285400743158266 0xd6c08281650776 0xc5618a81330366)) (q (w 0x23c2e0819f0319 0x293c17e8888831b 0xd440c6839b057e 0x221443983e90cf6) (w 0x19b42fc85bd011e 0x144062419f821e 0x24410e83bb801e 0x2f1c1a8835307d2)))) (q (q (q (w 0x67e4328007033e 0x158c2c585f90d89 0x12cc2238e0f0a0a 0xe540cf84a9095e) (w 0x20040da86710366 0x67e20f83ef062a 0xfa42de869d1879 0x51c2b385d106a2)) (q (w 0x6e43f6419f833e 0x6ec40343e18fbe 0xa6c4494411836a 0x317c52f88910612) (w 0x24440081b9001e 0x8441e683e90b7a 0x51c2e8835306a2 0x67c20883e10366))) (q (q (w 0x107c29943e1862a 0xf8440081b91106 0x203a0cfc19f062a 0x67c09081b9123a) (w 0x383c0924121862a 0x2b4c5b384a9095e 0x3c053810f011e 0xd3c09e8143056e)) (q (w 0x43c0c6412587d6 0x6cc09282bf178e 0xc5440041258242 0x49415bc33b031b) (w 0x233404980c4824b 0x28441f4882b1976 0x3a062c4b30142 0xd441f485bd043a))))) (q (q (q (q (w 0x16fa062c0c5043b 0x24444e80c31746 0x18441a883e90cda 0x3453880a11146) (w 0x247406288a7043a 0x67c0908125056e 0x2440c7400d8366 0x3c057810f16de)) (q (w 0x17440a3853902f6 0xf1c0cb40af8ace 0xeea061c20d1056 0x24c17e82bf032e) (w 0x75470780c3119a 0x64a061c4b306aa 0x284451781a51c1e 0xfa415f80910612))) (q (q (w 0x30a062c4b307d6 0x30e0628197178e 0x2be40538dc516cd 0x5dc07f8190818b) (w 0x75422340c38186 0xfa406240ff8286 0x31625983c7057e 0x43e0d783490355)) (q (w 0x5e407f83bf001d 0x284408783e902ee 0x22e42a784470152 0x21cc33d869307e6) (w 0x30c28d85390a8a 0x342fc84b3018a 0x2ba061c2b70366 0x158c64e810f0142)))) (q (q (q (w 0x1412057c35d02f6 0x111c06384af1036 0x2be1ae8e0f015e 0x21ac43982bb10dd) (w 0x2bc2b4866d0a36 0x30c36283150366 0x341ae83ef0bf2 0x6340da87e7083e)) (q (w 0xfcc6bc8992801b 0x124c2c68c110a36 0x3443440af8366 0x2642006c18d0372) (w 0x146451440c38cce 0x15b45fb40c59626 0x3fe0ec8bc2818f 0x7fa087c13d1429))) (q (q (w 0x4440cd41218486 0x4f658881fe824b 0x3da0a1c1df11dd 0x73c14b40f78796) (w 0x63655a81fe82f7 0x20420c9c9a51435 0x186416d41978552 0x67e0ec87c08337)) (q (w 0xae20d5c3a5059d 0x74c17c41af8cf6 0x77e212828483ab 0x5a106c1ef12a1) (w 0x164c469401781da 0x90e19084d4843b 0x2062142c3791031 0xbfc40c42978bba))))))) (q (q (q (q (q (q (w 0xade18088188553 0x206215cc3031031 0xbcc40c42018402 0xb6e1858818859f) (w 0x2062179c30d1031 0x176440c42f98bb6 0xbfe2e7881885fb 0x2062180c5d31031)) (q (w 0xd7c40c430386ea 0xc2e1b588188613 0x2062186c30f1031 0x96c40c42f785ee) (w 0x20e041881884b7 0x2062040c0811031 0x1e440c407f80fe 0x816102881880f3))) (q (q (w 0x2062187c3651031 0x8b440c431586b2 0x8be1178818845b 0x2062118c2311031) (w 0x81c40c4237846e 0x96612c8818840f 0x206212fc25f1031 0x8cc40c425d84ba)) (q (w 0xc861b888188467 0x2062131c2631031 0x9a440c426184c2 0x996132881884d3) (w 0x212120c2450481 0x9141bf4085848a 0x916122837c8677 0x4a1a4c00709a1)))) (q (q (q (w 0x4e1fe83fb04fe 0x258a1a0c31d0681 0x9a21aac3a90f8a 0x270c2e3435985e6) (w 0xd7e4708a0486bb 0xa1414b84ff058d 0x101c11683c0852f 0xc240a383e5069a)) (q (w 0x183c2b988f2845b 0x6d454088ca858f 0xdae30f809486cb 0xb621b8c7710341) (w 0xd0c1a3831d055e 0x11c433e81a285b3 0x26cc39f41a38afe 0x15ea1bac21d16f2))) (q (q (w 0x11dc3b641a38346 0x31a46898a7d16b6 0x155c5ff8d011046 0x204c16c43798cf6) (w 0xb6633d83d51bc2 0x3ac0ac80150661 0x270c180826486fb 0x97462e437f861a)) (q (w 0x20462e40298052 0xc241ac425d861e 0x2d9401f8d0c86b3 0xefe1878d068777) (w 0x1b5a130c9c304c1 0x32321e3c0e7164a 0xf862bf857d0ab2 0x15642b885511231))))) (q (q (q (q (w 0x9e2208c67b0a4e 0x111a212c2b905ee 0x1aec5f98a490872 0x13d427d443189ea) (w 0x11de16d80ca88ab 0xc2421b805d06a1 0x150a02ec35d1442 0x16c450041138226)) (q (w 0x10de32a811f17a2 0x1f8a254c00710c9 0x20465c40fd81fa 0x342409b816c895f) (w 0x3f609680fc826f 0x353c0b7802b1295 0xd840f28b55020e 0x4541a9402b89fa))) (q (q (w 0x3a259c9c30b92 0x13b609b84d1805e 0x98a27dc01f03f9 0x179c1214505840e) (w 0x8cc0a4834c8487 0x13ac24381f6869b 0x5a45d9894083ef 0x1466528813b02da)) (q (w 0x562299c0e5116d 0x1352020c0410092 0x5f407044d5874a 0x17e02f824081c3) (w 0xd9a0bec13b03ed 0x23a20fbc95701c6 0x143a120c02f06e6 0x1640d843678ada)))) (q (q (q (w 0x42c09b44e789ce 0x42410283348217 0x13c02984ea8213 0x14e4e1825c809f) (w 0x5b409bc02f12b5 0xbc4ae425d82d2 0x10ca275c16902da 0x180229bc3d51342)) (q (w 0xfe434b8b8702fe 0xf4c18b82c3102a 0x270c180826882ff 0x2e8c157898e87a7) (w 0x8448643f985a2 0xe8410645398046 0x2492106c90d12ae 0x11d426e45438742))) (q (q (w 0xbfc2e344dd89be 0x1e45ba44df9386 0xf5c30e88fe8a8b 0x23cc6d98b208ac3) (w 0x164c51b86a711ca 0x155c53a45638cf6 0xbcc1b9894c8ad3 0x9440338b168b07)) (q (w 0x9e4100826a80cf 0x1e42028c22f00a2 0x27c421422f8016 0x3ea128c8550016) (w 0xdcc63340fb879a 0x16360f18c228b0b 0x13b2028c05104c5 0x79407e8361095e)))))) (q (q (q (q (q (w 0x1ec22340fd89fa 0x1ee0f28a49149a 0xc0431282310b85 0x3a276c2f30b1a) (w 0xd4a017c02f0102 0x52618a82330292 0x68a2c6c27f1b6d 0x379a0d1c3a50a4a)) (q (w 0x29422345a38a1a 0x29662780c90126 0x8860a78221068d 0x1eea2d8c1db12d5) (w 0x1a1a2dfc31718a6 0x266c0ab45c185d2 0x150c5cd81aa8b8f 0x173620a8caa8b93))) (q (q (w 0x2a4a1e1c1dd0785 0x2d4a2e7c52513c2 0x27d22e9cb1b0656 0xb3c58245d985b6) (w 0x1c42207c1e3081e 0x255c48685430752 0x26bc2e9805a8bb7 0xba02dc86f10d6)) (q (w 0xff2095c16f0256 0x1e1c56e80bf016a 0x2d60dc84970882 0x71c04882b70195) (w 0x2d624e80b4817f 0xc0417b823104d1 0x1e40a28ce2856f 0x286217bc435046e)))) (q (q (q (w 0x84411b8a0112ba 0x174e0ec8b70846f 0x30722eec2491219 0x1d022f0c3a10cfe) (w 0x180659589b30842 0x2b5c2fd8b8115c1 0x18f431d84950516 0xe9c0068ac48bf7)) (q (w 0x148c20e460598aa 0x2cac18d84cf0332 0x3a600180e90976 0x7bc0788d1113cd) (w 0x66609d86b081e3 0x14944f18a9f0d29 0x241c07785be8c0f 0x94c5958d5b007a))) (q (q (w 0x2cac3e78a8f1402 0x14946ad83170bc2 0x2d4c65484d28bc3 0x844f146098a4a) (w 0xc5c3e740218b9e 0x1a4c145868e8c17 0x18d601288088517 0x181c1fb8be50949)) (q (w 0x1d1436a87970f86 0xb8c1668525166e 0x8fa303c5250ea2 0x173c01080f3019e) (w 0x37425283f507ee 0x165c59a86fd0f2e 0x181c59b87410e8a 0x1d4400382e3059a))))) (q (q (q (q (w 0x18d442d40218a4a 0x3763258740819f 0x3ce279830f02f9 0x1e403f8ba7031d) (w 0xc3460f85490126 0x129666485ae82fb 0x15266778c531231 0x280203ec07d0afd)) (q (w 0x76460f45af9542 0xe9433388968b9f 0xff40cb8d348c0f 0x65e49c8da307f6) (w 0x9e409780f901c1 0x1f4c0558091001e 0xf1405280c90196 0x2604439409185b6))) (q (q (w 0x2ae2bf80a58a4a 0x26041b986c31291 0x15bc338831110a6 0x2942bd40e190de) (w 0x111c055820b01c2 0x3a052c86f1532 0xbc1788103180a 0x214c09a813106e6)) (q (w 0x15f428d854f0622 0x143a055ca990afe 0x214c09a80bf11c2 0x2fe041854f0622) (w 0x21cc170809110a5 0x2fc2bd851b0a4a 0x124c105808303b2 0x111423687870156)))) (q (q (q (w 0x2bc44378a99014a 0x2baa048c8651002 0x2a8442080a58612 0x21bc1888adf10a6) (w 0x26b463d857c8157 0x57400b803d0156 0x3bc4598a9915e2 0x244055c86510de)) (q (w 0x2fe1f2834c8123 0x328459986110451 0x255c2c683ad04e2 0x257401c80bf1082) (w 0x4c401782f101c6 0x153c2bf851b0a4a 0x2b6c3b18adf0e6a 0x1124188885306e6))) (q (q (w 0x20c0498476817f 0x71405f84930416 0x21bc224831110a6 0xb6c1708852817f) (w 0x24c0ec87870196 0x124c10584950106 0x200457880bf0afa 0x1124432886f0156)) (q (w 0x1adc2c140918122 0xc3c09d81648157 0x368c36883fc817f 0x255a065c7871452) (w 0x322070c90d0e3e 0x7660e38c1f156e 0x21b213cc6b708d1 0x17d40cb82b907a6)))))))) (q (q (q (q (q (q (q (w 0xc3c05f8a7f01c6 0x65e09a81c50a9e 0xff41fd8b010dfd 0x214c0cb884107aa) (w 0x21cc56d802f0156 0x146c29285230262 0x4c62a7857f07c2 0x65c01780f9021d)) (q (w 0xc5c1ea82c4821f 0x1104383810f1082 0x200426b8adf15b6 0xc340ec410f8ab2) (w 0x12743f38083032f 0x68c4398981021e 0x15c4595849315e2 0x2462087c8010262))) (q (q (w 0x2ea405c8421032a 0x8b443988410cf6 0x43c42982f30156 0x15640e281310ae2) (w 0xffa05cc80115e2 0x335406582df0746 0x173a065cb5d0afa 0x111c3f38083061a)) (q (w 0x2604065846d092e 0x149443980ab10a6 0x200405c857d0af6 0x214a05ccaf10c5e) (w 0x210420e801105a6 0x2a5c08b8775099e 0x1b9c36d8adf15b6 0x3bc2bf83e10a46)))) (q (q (q (w 0x15c4225410f8ab2 0x22cc0778559021e 0x26040cb87e6821f 0x124c31780cb092e) (w 0x125c3c541318afa 0x4442085c7037e 0x15f4439813110a6 0xf40878b1119aa)) (q (w 0x22cc0ae8063002e 0x219457880b901de 0x111a00bc0910c5e 0xc3460f81d90956) (w 0xfdc613869a8123 0x8cc1df40b98736 0x3fc4a080be821f 0xd4205fc30f0106))) (q (q (w 0x5dc0174131861e 0x68e1788191032f 0x1ab20dfc6f70c79 0x3840ecc3db0566) (w 0x65e0cb81ac8467 0x2fe09a810f017d 0x21041ea815312ad 0x146c2bb80b9017e)) (q (w 0x244364886f09ae 0x20c6a188731302 0xfbc0d981bb0fce 0x1f1a05cc56f0ce2) (w 0x134c4b7870d07ee 0x24f40a985a9058a 0x2fc420831707aa 0x24443780b91656))))) (q (q (q (q (w 0x1f9c43980831302 0x6cc26b81bb1a86 0xf9409840b99002 0x2e442988010276) (w 0x38c0d140bf802e 0x76443980e1078a 0x146c2b9852516b6 0x43e42983730366)) (q (w 0x4c61e686a3037d 0x1c1426985390d9d 0xc5c40a82c502a6 0xe4443941a39656) (w 0x1a8c0988639078a 0xbc40c384068263 0x5e4017886f084a 0xf640d681770262))) (q (q (w 0x4d40d183cd07b6 0x153c2ba85590aa6 0x214c1b981b309ae 0x4c640080b9021e) (w 0x324050895d05e1 0xdcc105808305b6 0x21ca041c49310a6 0x20c17980ab0062)) (q (w 0x210408781310af2 0x2e44298373017e 0xc600b81b31002 0x15cc2928b5b0465) (w 0x2ccc3088cd88107 0x2e14070811b1942 0x238413c40ab862e 0x21bc3d4887301ee)))) (q (q (q (w 0x2ac4eb85da8173 0x194429c81950172 0x20c59584cd09a6 0x230c4e8828303d2) (w 0x1f9c16d822d1082 0x6e40db80ef10a6 0x219400b81b30062 0x1a9445086ac802f)) (q (w 0x2a1c105863c8063 0x6046d740ab90de 0x2f9c35185c08173 0x198c26940bf8ea6) (w 0x3bc5c980f11526 0x1a2420688010596 0x214c1cd81c907ca 0x14946a189611326))) (q (q (w 0x21bc33286c310e6 0x5c2b786711082 0x1b843b980e88193 0x682038c07119ba) (w 0xfc03885330372 0xb944f280bf04aa 0x1542038c62d03e2 0xc646d783ad16d6)) (q (w 0xccc28e85eb0ca6 0x3bc65a87b513d2 0x1c44298c2b1002 0x21bc435805b03e2) (w 0x16e00b80c91082 0x15b40c48b43088d 0xfac0538b6f0352 0x71c0a383b90796)))))) (q (q (q (q (q (w 0x15b43aa40719302 0x51c25580a91422 0x7b464640a9838e 0x257205fc5590ae6) (w 0x24c25885d300ee 0x26040548071088e 0x15f424b80ca80e3 0x104c36940778376)) (q (w 0x6e430180cb1626 0x111c400809301de 0x1dc3f380a900e2 0x4442980bf1302) (w 0x146c292851d10e6 0x127422040778c5e 0x15640dd81ed0afe 0xb403840c98aa6))) (q (q (w 0x15ea016c9810152 0xb43f381bb0192 0xb603b8d4310e6 0x214c038c36115d5) (w 0x5c02d8841005a 0x15340498602805b 0x18240548873088e 0x1f9c20981471762)) (q (w 0x134c0f581f103de 0x14240778cb5079e 0x210403b802d1002 0x18bc00b856f0ce2) (w 0x2a5c3bb402d80b6 0xf645898d0b102a 0xc5c07080830d06 0x148c28e85251ab6)))) (q (q (q (w 0x15b433a405b9372 0x29c09a85d3088e 0x250a03bc9811246 0x1de09a807706ce) (w 0x1bfc6458dd3099d 0x2fc1618153117e 0x148c4dc8d5b07aa 0x185c6a887768107)) (q (w 0x2ac5da869f0c22 0x200403b8a870fce 0x38407180ef098e 0x147418b83cd07b2) (w 0x14944398853078a 0x148c26b808310de 0x322c02d40939372 0x16c049815280b7))) (q (q (w 0x21aa049c4d70106 0x30fc2f285fd1332 0x214c02d84c90126 0x146c29288730106) (w 0x20543b7405b89ae 0x20e4dc83d50586 0xbec229834502c1 0x1334070861f16a6)) (q (w 0x26e44ab890d09a6 0x24e6ad8b2b0106 0x2a61058af70155 0x346a03bc3c500ed) (w 0x275c0b08adb1b5a 0xd8c3a085ed0cf6 0x25845d4899307be 0x2004054807710e6))))) (q (q (q (q (w 0xf6404980e301de 0x214c18b84d7079a 0x356c595808310de 0x1f1a03bc9b900b6) (w 0x1b6c48684d3048e 0x26140a9893d0b52 0x135c4378077102a 0x1de6ad805b1656)) (q (w 0x642238179091d 0x7241e28981168e 0xcac03386008033 0x25845d485e106c6) (w 0x200409a801910e6 0xf341ec809301de 0x20c42989b909ae 0x16c59580770c5e))) (q (q (w 0x322c6fa40679ab6 0x18bc03381530b7e 0xb426b805b00ee 0x1f745cd402d802e) (w 0x1cac198405b8f9e 0xb44324067865e 0x71409a816c80ef 0x242049c09b005e)) (q (w 0x19841e44091838e 0x2a63a1887310e2 0x2ae27c83690a31 0x10e422384ad122d) (w 0x13d405fc4550d76 0x24e14280928193 0x145c054c0a910d1 0x24e27c80928197)))) (q (q (q (w 0x2fe27a851b017d 0x22646a48c291091 0x13d4004865f1136 0x21cc05f837b0ace) (w 0x30a205fc0a90196 0x3a627a80e18ace 0x2102078c3a508dd 0x3a406480f11a92)) (q (w 0x202c04b884a8193 0x25e00480e90192 0x5b40b781391865 0x774142809b005e) (w 0x2a427a80bf012e 0x146c4d180cb10e6 0x1c0423c8446812f 0x2fe35a85670396))) (q (q (w 0x11aa04bc09710e1 0x24d440140c98c5e 0x3a626b89fe8197 0x98c13580790405) (w 0x27441cd81e90bb2 0x18f2078c2db1186 0x1fc0ea40f785ae 0x23e0e48903011e)) (q (w 0x5dc4978193031d 0x1412087c1c90202 0x170c217800f057a 0x270c1ae87a70282) (w 0xaa4510413185fe 0x159c54441399482 0x2a428d887109ea 0x2faa04bc09710a6))))))) (q (q (q (q (q (w 0x1ea054c1690102 0x21c203dc4f70d82 0x15442940938126 0xab46628a6e8283) (w 0x19cc2bd416187b6 0x118c087800e82db 0x23e223853b011e 0x5de3a28adb0af5)) (q (w 0x4a20bcc3a10919 0xb8401e86d9169e 0x3bc0dc815d1166 0x16602c8c3c830f) (w 0x6c20c4c56716dd 0x184431e405980b2 0x2fac01785b0831f 0x2fd2097c4eb025e))) (q (q (w 0x1e841e0419389ee 0x378a0bdc5cb02f6 0x6864d381c90552 0x214c18183c50d66) (w 0x3a607488708347 0x2004436820f030d 0x3a4437800909ae 0x2e2a074c871012e)) (q (w 0x61e18b8ae70146 0x21c427a80e910d1 0x212a074c8710346 0x3c43f341a3814a) (w 0xea43a2816d036e 0x21044ab8ce70742 0xc0c43582f9014a 0x214c43980ef04ae)))) (q (q (q (w 0x219426b880110da 0x5da078c00909e2 0x255c67383a10752 0x25c078886e82db) (w 0x273443940f190e2 0x25c07888651002 0x21a4074887109e2 0x12d2074c87109ea)) (q (w 0x2462078c1b905ca 0xdb42ac85530c2a 0x51c02c41779742 0x5b42a7884107ca) (w 0x16643680ef1622 0x126c02c85751741 0x32141d083a902ee 0x214c0e9865d10e6))) (q (q (w 0x18441e787e701e2 0x24400886d01de 0x21a443784f110ca 0x21c404b80e909ea) (w 0x21cc12b89b480b3 0x2443684d70e86 0x103a074c86f10e2 0xc0c35f81e30272)) (q (w 0x209c070884081e3 0x2004330865f10d6 0x3a402c887110d2 0x159c1e684e680b3) (w 0x24e049805881c3 0x3a60e889791275 0x2ae09d81d10155 0x7345dc8a51001d))))) (q (q (q (q (w 0x2ac434413993e2 0x4ec1b4818f0272 0x26c27c8d471082 0x214c172800910da) (w 0x164049886f00aa 0x2aa41b6405590e2 0x15202cc55315b6 0x21ca02ac8710192)) (q (w 0x25c438865d19ae 0x1aec074405580aa 0x172049cc4109f2 0x37c2e182750c52) (w 0x1e7a02ec2ff1386 0x19ec10a40979176 0x2ae2ae89a88137 0x9c413682d10295))) (q (q (w 0x7bc4d9409b8136 0x1a3419783330636 0x1e2c0778dbf0136 0x25204dc5290a42) (w 0x37e2ad88b918ca 0x3a64e182ff0b85 0x231a09cccb31715 0x2c2c348414b836e)) (q (w 0x23ca0b6c67b12c2 0x270c38e417792e6 0x68416783c0831f 0x6c636181ad934e) (w 0x1d20dfc02f02c9 0xc3c259407583b6 0xc3c4e18352838f 0x71450b81be839b)))) (q (q (q (w 0x6fe083830f0266 0x25620e9c54b1245 0x99c2c841d58482 0x65c0b341ed8a6a) (w 0x34c09b810a832f 0x34e27e830f03a2 0x7b2096c12d005d 0x15040ee84fd0d82)) (q (w 0x1a043c3413796aa 0x71409584ea83db 0x21e043857a8257 0xd2101cc4510c9) (w 0x7fc432420b80aa 0x154433420f90ce 0x8b628f8420842b 0x344c1be815f0765))) (w 0x155c53b8317023e 0x467 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,8120885333),(4,2040039),(5,139103321989175),(6,100609676443681),(8,106115153993840),(9,2398355982997856133142),(11,7933054781343073214504),(12,9335137987017682960534),(16,20771641883029240753533376015639126057),(18,12953264180),(19,16711688304),(20,64986515060305552884154408),(21,1013427027100229785),(22,7933054781343073476661),(23,84122438541352),(24,4058707070318759125012),(25,18135842856281024290144260),(26,1753212),(27,8412152194057900466201),(32,39034340671495),(39,118761685328007),(40,574460400068223070638363279400),(41,69823399006939383589814312),(42,14429388853),(43,1013416031312355440),(44,123325376026403963298127967),(45,20771459333908819869865572055300554793),(46,72544072604081779660742696),(47,69521425955105633276846121),(48,64078381538763922316124201),(51,37479061875050856176795668),(56,118210453495961),(58,8892199941622528925849),(59,968390476238168117),(60,79723788034088),(61,1085491219684401305),(62,37480279454750158468251680),(63,79723788017704),(64,84121834528808),(65,2398324456701556834308),(66,648593671881523241),(67,37480279499791652702765088),(68,37783027504065619404734508),(71,532378599793585396015099330600),(72,1085487366695616552),(73,1121528813467656345),(74,2361467000100808409132),(75,16949685432359187976228232936479203349),(77,20771479601468281981090585792106274841),(79,139103321989303),(81,382841706414252057),(82,118210453495848),(84,534855083523211044262629154856),(85,549501283859095631),(86,1819489987142688800),(87,633893310382385404447734374433),(89,75263933868855918030454837),(90,1967616586453945731687391428812817),(92,4575287961427445661740),(95,9335137992517053268183),(96,2535578531972177098388667116388396),(97,139102583701558),(98,2535603287145963891630405574819872),(99,118761685901447),(100,16712081472),(101,9298113859840010592280),(103,1026875694917255192),(104,8117540287062320873620),(105,1013427026428895272),(106,28715161434176124608938005),(110,143617668984422439949571260420),(111,37782289562226932694040620),(112,69521536635570074594492479),(115,1824004580007124998),(116,1071983720276615208),(120,1121520015226888232),(121,69521167687164059169529896),(122,232759024621528839717696741380),(123,508967236401487889),(125,105014568083509),(126,8301994206005082398760),(127,828746454143213701),(130,10268876852),(132,6936804518167793008680),(133,65289853400928323191906440),(134,84122639433780),(135,8117526765265772241041),(137,959372835851370548),(144,53332153114656),(145,2069055869756940962659333069717544),(146,981903480318443653),(149,972878684850651176),(150,824242854582886440),(151,65289927228437564432261160),(152,72544072604082328812576808),(155,1085491219550183577),(156,1360485669730347099899032106072221965416079364),(158,436900846740611104),(160,16711360576),(161,1153027619828457617),(164,968374534258720808),(165,436862909226819591),(168,463901001746030617),(169,3173222820734921252885),(175,53332421566486),(176,4169459600601525927983),(177,968374536943902772),(182,4612118413475276505148),(186,309503145848709327832360493081),(187,309518863507853457226652549166),(188,1783494176009527342),(189,8892371100948961353881),(190,72845639868082702519509032),(191,3210026235790281318447),(192,7382474811),(193,2068959300762027352157247196250116),(195,17115534611498047742306578086584590340),(196,1013428125940678801),(197,247606143699950350403966803974),(198,508962289740341333),(199,1040432130780479528),(201,1013428127551135879),(202,67073900716079),(203,549710666447451440103361249320),(204,968378385771470900),(205,4612194986215491715130),(207,972878684850667665),(208,1153027620096901160),(209,8486470653935996026920),(211,37178490775755712606380110),(213,563009331411722260),(214,140750441873448),(215,68723839303727),(216,76171477301769266768838696),(222,508960090381033489),(223,117110270533672),(224,4612100384781706362926),(227,8523220004904570118184),(230,1040432129505411112),(233,1139527815391248529),(234,35893476517338778029709387245050921000),(236,51680737927215),(239,68726389661775),(240,4612118413475410706494),(243,1139534415212847257),(246,222659359653964),(249,722987208043732522256977526788),(251,534854476883373738474619723829),(255,8322211925),(256,95118829191208),(257,1015892),(258,90718635196456),(259,125905155432488),(260,95118829854772),(261,8322482229),(262,309511305987302251089151295506),(263,14363033724),(266,8053768245),(270,463926289104052231),(271,158475065629483205501621837831),(272,2089298657723290842374773225496597),(273,80274080735272),(274,21460573363691889757585447),(277,88859811120687052333850660),(278,563003285842649141),(279,16980385985),(280,127005338427432),(281,31133418915281953616207897),(282,8117526762517664243846),(283,4685692230856549504012846495080488),(284,563012082741207105),(286,309519165702374333741468598316),(287,2287643987311497232388),(289,65289853135177458309832745),(290,9150449853405432553513),(293,123627312153226566145671193),(296,1139534415010627648),(300,101716033871912),(301,97317853143080),(302,65289853400915678338400296),(303,128104178720808),(304,69822255308819459793289256),(305,8560118009300832780328),(306,8560081975006121230376),(308,8560118009300832550952),(311,110016861775403971802210345),(313,220455974060076),(318,270246217769164845),(320,563003284097769497),(323,508963385963290661),(324,127005875363990),(325,68727664771117),(326,563012082741289047),(327,72846488364282292471103628),(328,67077793103919),(329,954846692007141400),(330,9445746381770670342309),(331,1121528813467148328),(332,33854018585813373099032620),(333,62129319690278),(334,1139511871801598004),(335,2474731301045417291216056138186796),(345,61026586763311),(347,8892371076208741384232),(349,68727060865116),(351,12685000756),(352,508966136890007593),(353,2398355985748178935849),(354,84023517582450822507331602),(355,1076429036928606241),(364,37783064393052364340650006),(365,106114751537192),(368,1819516376227160096),(371,508929300431577105),(377,132504104607784),(378,19042611039491840274481158),(379,1040449721154461736),(382,132506789388328),(384,132506789404712),(385,136902151184424),(386,106115355779217),(387,558513431587323951),(388,106115288719400),(389,106115287646248),(391,101717107744808),(393,1040450275608486041),(394,101717106917416),(400,101715093651496),(401,117110203187254),(402,41210449345230767934855319467030880309),(404,1015895),(410,846777896022474804),(412,562985691106353184),(413,9150418326556760252457),(414,67077793480751),(416,152464945163502311546574480529446278602776),(418,2029380561430840123417),(420,4612231016112089391159),(421,309501634506904309066553769988),(426,562979093499682824),(427,106115288719412),(428,72846340790326953545629736),(429,101717107744820),(431,869298094524989612),(434,14905532197248893657105),(437,309504354959009894547738443796),(439,562985691240636457),(440,26296534892061089178263570),(441,106115288473640),(442,2535556246633323030260554492166148),(443,3099219650765100589062),(444,37783064393050166793789465),(446,238718269719232517),(447,72846303851792363083071528),(448,454899300049461268),(450,207992666979528472166138044437),(451,33539064520726),(453,1819522976518250549),(454,30829748429675369062522886),(456,37783101318059662709833774),(458,1117010369560313872),(459,35737819299862),(460,423386197419933718),(471,441397847553171511),(472,2068966729309031234143860690321414),(474,563006032876855349),(475,1751930493294796804),(477,31133566480214698580189191),(478,869298637636034585),(480,12953559214),(481,8302007711854148780084),(483,14942277077601376845828),(495,1819522973162725429),(497,454900949316952085),(499,25389360857959355314749446),(500,12819292332),(502,67102467358087024095707278),(508,4612194980714175127593),(512,139091777888277),(516,3763572675938422685721),(519,9445746381771073060904),(520,309519165554845425396550680620),(523,62129655259183),(527,1744948),(528,68725651234869),(531,495452589698260999),(536,9187564039927511048352),(537,4612190477665109000252),(539,3800475183379724541977),(544,224306412503116),(545,120960977658043),(549,27808430162463454560198676),(550,963886880704634934),(558,14905527693099577851948),(559,932349587208978579),(560,255035295092896613544600215570),(561,14429642884),(562,8187682863),(563,1842018978516606982),(569,8389271631),(575,7933059319581545537686),(578,37782400256209871622873132),(579,118761685901462),(580,1842040971433844782),(584,1085494518219399313),(594,66463874518071261215460302063141183506),(596,14228070487),(599,68009936535594184767217704),(601,8523224524996871905320),(608,14351972260597132320786),(610,5639163528149804608873601035214854),(613,8560329635047307460663),(616,689131016531509288),(618,65289853135170858824146985),(622,47834259382294),(623,1040457421293019176),(625,454917993894682649),(626,563003284970283025),(627,69521425955105634350530710),(629,7969822190145161576488),(630,77380144826435017119350824),(637,10773348923201055662101),(641,563000535318700052),(643,8302007711856162185237),(649,34155954874798553921396768),(662,1567320846489067604),(664,4575211414528975290444),(665,29139474259987),(667,563006032876896311),(668,37936842579973),(670,123315045836211887536816206),(671,127008023109782),(673,68723436593172),(674,6493974569610130808872),(676,20771134768315858466097421907279626286),(680,67077793251375),(682,508963389251969103),(688,68726389481519),(689,37782732347149391365619756),(690,37783101092859337825787910),(692,463924093771784199),(704,562985691240636436),(706,77379554359468629978980392),(707,4169392046607786442784),(708,46733271146501),(714,213861857525859),(721,53882311630898),(722,3726683684792017559557),(723,55529901105197),(724,62128917176382),(727,14646962521644497838084),(729,33551491960482140067782681),(734,101166680678452),(735,37783064348007571302817812),(739,14646962521644095184916),(740,2535578529251208416403032958664724),(742,508962289807433805),(744,14429610036),(746,118210453495860),(747,9187564042126735638712),(748,7121298999747529547816),(749,309515234996215998633901981700),(750,2029380561430907093001),(751,7121289989798958989364),(753,68727060865084),(763,76170481055921719178928181),(764,2072628),(765,20605326119328444036092139734431039492),(767,1744996),(770,6752071343057886617641),(771,8265100664523429748789),(773,562980193548214313),(774,633901471333153050184327233708),(777,508963389251969046),(783,68723033874452),(784,13503566162689428013134),(785,10000318516),(787,104465886814260),(795,1639378441399312433),(803,2535603291981335092664600063549460),(804,831929559901816493596499083329),(820,238718270792998917),(822,1876020),(827,2231320088674351436269122761146372),(828,68727060938860),(837,8388993063),(844,495452588222111785),(853,60480052248614),(855,508963389251969062),(862,37782510954695309593600053),(871,216055242866692),(872,6308634671),(874,213858904293420),(875,222652312633348),(876,3318039),(878,37782363340203724858834988),(881,3252489),(882,3318025),(884,68727060938853),(885,3219725),(886,68723839295520),(887,4501496501875354517541),(888,3318029),(889,3186959),(890,563003834994483255),(892,3318031),(893,51682885427219),(895,1819489987679658030),(897,722987208486467894123423760388),(899,3252503),(900,15089684372816524361732),(901,37782437136186119910039598),(902,3350807),(903,562979093499682854),(904,30225285519868054475153412),(906,16118796218247631296296920847959080966),(907,3318043),(908,3350811),(910,100616858026134),(912,3318049),(913,3350817),(915,3219749),(916,3252517),(919,3350821),(920,3186983),(922,3252519),(923,3285287),(925,309519165554809374606010613785),(926,216057927548972),(928,217707194990636),(930,222105241501740),(931,224854020571180),(934,3285297),(939,213861052039244),(940,562985690569449504),(941,220458121805900),(944,563012082606833700),(946,174278633439308),(948,9297717512285738139702),(949,309521885637935053062493675574),(950,1248992833438191500789342291469416329482977305),(952,391835709717291015),(956,68913236280512995559743543),(958,3187015),(960,3252551),(961,3318087),(963,222657145061452),(964,14942268070955837972498),(965,217709342736460),(966,14647120165776485146642),(967,14757800630218742456338),(969,106111194366006),(970,67076719501374),(971,3318097),(973,224307217989731),(974,216060880781411),(977,2535581003922877761965156278419502),(978,68176163889199),(979,1044962121572868231),(981,3318109),(983,3542202753600629358668),(985,3318111),(986,486444288650321940),(988,60479649800214),(990,972861642084778119),(991,18135842856281025699545094),(997,1010196855121254340687550840876),(998,32946549349750620708782124),(1002,2211010453760302005698900166639636),(1004,999917329071923353),(1005,508929300297359377),(1008,216195324518277127),(1015,3542180230654153293840),(1016,68726255534125),(1019,29319661106850702196678677),(1020,35738087759892),(1021,62128715735087),(1022,123709488275664),(1023,62129319837743),(1030,33249260456033939540525100),(1033,563017030409134125),(1034,34088551882759),(1035,436896998315532343),(1038,7969822190145161560080),(1041,68725987008559),(1042,2039910),(1044,508967235126427693),(1049,15053106167432971141196),(1052,3320792278522472734741),(1109,983124),(1116,8389378110),(1117,1002760449472315026431040233493),(1118,283760315320401964),(1119,6308913214),(1121,382838957366747161),(1122,463901001746030614),(1127,51682885394454),(1128,34088551882774),(1130,10268893316),(1132,2072660),(1134,4575301489820795904048),(1139,53332153065504),(1142,119307280056406),(1144,833201119059836952),(1145,8389509214),(1146,68725785616399),(1147,463926290647785513),(1150,22542538678277),(1151,8389509182),(1152,727939572700690847966047551493),(1154,68725785501751),(1158,30240126828564),(1159,35737819283488),(1162,26391030702085),(1164,3320765255823988736044),(1165,69521204589642911155667092),(1166,2039860),(1167,106115221610662),(1171,30831076779902308186267652),(1172,14832804046),(1173,15089679859869974413318),(1174,30830818381368988665061396),(1179,88520954478656),(1180,292763115857379348),(1181,123709488152729),(1182,6510305342),(1185,16980353230),(1189,100615582834820),(1191,1040451374381850710),(1193,454896551270359060),(1195,32989040254996),(1197,117108257235078),(1199,1040450275608289415),(1200,8389361724),(1201,8389492796),(1204,35737819299878),(1205,7969822190145161461893),(1206,53332153090118),(1207,414377898989232148),(1209,33854018585810625662386222),(1211,986405429000274068),(1213,32989040255012),(1214,3542202755249963958348),(1216,16980336855),(1217,14899962069),(1218,34088551882790),(1219,463926291520200745),(1222,6107619350),(1223,454892702644117542),(1225,8389492828),(1226,35737819324454),(1227,54431530385428),(1230,8855464076159572877366),(1236,67077793439838),(1238,508960090515308561),(1239,131956697178221),(1240,963886881375723584),(1241,218254266122244),(1242,2039908),(1244,30240126918697),(1245,563017027993190445),(1247,68727664648261),(1248,391843407506776071),(1249,127005875298344),(1250,127004800630824),(1251,1085491219684565185),(1253,477901681466801135825560903729),(1256,382836208453320729),(1263,32989308706842),(1266,4169419059958408093734),(1267,382843355278901268),(1269,37480722248663321169739820),(1270,8707709976289488437393),(1271,1475820599486753849348),(1278,35737282355232),(1280,30240126844950),(1281,869295895434543257),(1283,247727118711201797),(1285,118761685434463),(1286,508963389050380329),(1290,10067542163),(1291,14295687315),(1294,563017031214342189),(1302,13503521121195059208270),(1304,62129319927895),(1305,1842001386330562566),(1306,131957435981998),(1308,495452588557656105),(1323,59380405968901),(1324,4612194980714644938793),(1325,91818415226921),(1326,127006345191559),(1328,12752224443),(1329,123709488275639),(1334,508967238280781841),(1338,463922444504342535),(1339,51682885181459),(1340,1013431976379195590),(1341,7305658334849832984711),(1342,563017030140936269),(1345,56631627399206),(1347,131951059410985),(1349,508967237811183693),(1350,56628540227631),(1353,563003285440184340),(1356,508960089911697440),(1357,382843355748802580),(1360,1787959290313760772),(1361,7121289990348714803263),(1363,52232909922372),(1364,1837530776884428881),(1365,982941922646356913473246666773),(1366,155037179535383),(1367,7382769755),(1368,15053052131384536842321),(1372,1085473625820594353),(1375,6308732987),(1376,4575067281746565644332),(1377,67103352950382310818504745),(1378,508942496047636512),(1382,423386199433338905),(1384,3173083187703512612868),(1387,37480722248671019093557292),(1389,222657614962764),(1390,15089819488501457166344),(1391,217709812637772),(1394,1035949974583173326),(1395,34088551653395),(1399,463926291654434857),(1400,53332421550112),(1401,4501460462632102674469),(1406,14967038156),(1407,4169419068205819101221),(1408,3691388975),(1409,2361457992901419450412),(1412,16980353120),(1413,4021822604766240997454),(1417,67076719501344),(1418,279807697290302658488111005712),(1422,486444287844851717),(1423,4132476041012858945552),(1425,1787975784867209222),(1426,50583239294995),(1427,56631425687559),(1430,463909248888660009),(1431,15089995133836673368108),(1433,7382458423),(1434,68726255427661),(1435,68725651284027),(1436,292763115857453076),(1437,382828510462550021),(1438,59380540940324),(1440,12027772588649064611918),(1442,132504104681649),(1444,59380540940356),(1445,68726725288027),(1446,55531578957860),(1448,118210252169382),(1453,6308716599),(1454,6308765755),(1456,175654130839355399),(1457,1040450275608043655),(1462,486444291670548557),(1465,4612194980714175078420),(1467,972895723387936791),(1471,5476443726140886613743508215889926),(1474,37479061866044756433608726),(1476,463924641380319239),(1481,68727060684848),(1483,454914145603756037),(1484,563017030878896181),(1485,33853944789819433645621292),(1486,495452590437032015),(1488,68727060881502),(1490,2515298598550835377058386100469804),(1492,68723168157741),(1493,15101255833),(1494,999917878961954969),(1496,120411020517526),(1499,1035946675980648582),(1502,7969961814928219381908),(1504,1787975236655292420),(1506,100615448576132),(1508,68723436593188),(1509,62128715882575),(1511,52232909922324),(1513,4612194980714980483113),(1517,1015860),(1519,1013430327178879126),(1520,29140346839060),(1521,14647165178680061501444),(1532,127008492937351),(1535,563003285574262839),(1536,508960090515251217),(1540,8302007727800557142149),(1541,72846082666534655126773920),(1542,68727060881470),(1543,122060287959172),(1546,35738154885168),(1547,35737819324438),(1548,391848905400557593),(1550,563017030140862524),(1560,30829748465705265861550086),(1562,140753663172792),(1563,1837528577726980174),(1565,88859848212345678522023942),(1569,12818817118),(1570,1745020),(1571,855785096552431769),(1574,1013427024415498373),(1576,9999646744),(1579,1459212463857246217),(1580,2535541388028047405901083754987552),(1581,563012082607030308),(1585,563006032876912693),(1586,8389378095),(1588,68726859505751),(1591,1117010369560707136),(1593,3468379737510098706453),(1596,29017724939481407440912404),(1599,436899747228819481),(1600,56629546967087),(1604,8117540287060441727037),(1605,454893802491289620),(1606,1837521980522930254),(1608,633901773527669423098173849748),(1609,1026937271394009175),(1611,454892702778163205),(1613,47833453633555),(1616,33539064520742),(1617,391843405828882440),(1618,12953559092),(1624,563017029335531597),(1625,549493036447866899),(1626,414377898519330841),(1630,1035945576267456614),(1631,9445818456959444689089),(1633,53332421533776),(1634,62127776063527),(1636,14757823148216879308818),(1637,563017029805154349),(1639,3505273228957730586668),(1640,382838957635182617),(1644,30829305680793252013326340),(1650,60479649800254),(1651,56628540252207),(1656,37782363340203725060235317),(1657,67077793480783),(1659,1918569482702643314692),(1663,391847256133115929),(1664,68725987008574),(1665,117661570228361),(1669,463904850171043881),(1678,441404995788070962),(1687,1567320846489067599),(1690,1842007985816510510),(1693,25993934493259411985842180),(1694,436884902143983641),(1696,68726725238869),(1697,563003285440045109),(1699,463906499438485545),(1700,563012082741026871),(1701,162179173105668),(1704,34156176249234388490338350),(1707,2089231806845364757556692634509333),(1709,382836208453361669),(1710,67077122302031),(1716,382819713698390024),(1718,454917444138770437),(1722,382843355748802585),(1725,1216014784571498502),(1727,563017030879060045),(1728,62128782958640),(1729,283753167957860360),(1731,508942496182009897),(1732,68726725271643),(1735,68726724976693),(1743,4575224926977527496773),(1744,563017031214809165),(1745,222105711403052),(1751,4575080794195117850668),(1752,9482743478550726713533),(1753,56631426015279),(1759,391835709247488007),(1764,508942496181723153),(1775,5030592243528567713134934312034452),(1776,67077591801911),(1782,2072676),(1785,68725315878991),(1791,8389255239),(1799,15101305038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2691348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103a0a0c1411001 0x21a2120c6bf0606 0x2410a886d051a 0x1332004c20b10e2) (w 0x12dc33d80ab0136 0x26004886e8137 0x3c41e68cff1081 0x8540a088530482)) (q (w 0x2092055c00910e2 0x21c407782150136 0x50405588ab0416 0x2cc4da409b90e2) (w 0x82c004809b074a 0xe62004c86f10e2 0x26e2ab87b90b66 0x2ae43880c90011))) (q (q (w 0x6ac199859f10d5 0x7fc1d280ef1536 0x197c05582151156 0x6bc3df40b390e2) (w 0x3c6083812a8193 0x7fa059c0b31001 0x22ac02a88671a86 0xa5a0a0c8690156)) (q (w 0x2443880b306de 0x22ac0ff80ab0282 0x254a105c05510ce 0xda42eb886b0a0e) (w 0xa5c27f820b1082 0x50400488710166 0x22ac0ff80ab074a 0x24b2004c05510ce)))) (q (q (q (w 0x1a8c1a440558fee 0x9c41148ca08157 0x1d7436783ad0e66 0xa0c5c283b7022e) (w 0x1d041c685ae8167 0xc5c15981608283 0x147c679878682c3 0xaec2f387450a4e)) (q (w 0xe32105c67b0742 0x2a843894215902a 0xe4c2a988d102e6 0x7c3418b5b07b2) (w 0xc5c19780e512f6 0x90613f882882e7 0x130202cc0591741 0x1c942ca865b1986))) (q (q (w 0x1564352424783fa 0xc2409842578c2e 0x5cc0ba405d80ba 0x8ec16382c88263) (w 0xe6c1e08961014e 0xa42053c3e5081a 0x22fa0bac2d11b06 0x134c1f983f711ba)) (q (w 0x8ee0778d75099e 0x99e60b81170105 0xcca06ec54301b9 0x2202135cbe1050e) (w 0x1c44199425184a2 0x8942db427599a2 0x1e1c22e42258b6a 0x1844120826a84f3))))) (q (q (q (q (w 0x94633382508483 0x9ae39a89011365 0x252142c309123d 0x150c606861f1902) (w 0x37c08e8564850f 0xa3633d8a1d131a 0x25445c829911fd 0x115c45d87c8852f)) (q (w 0x22ea137cd8f04de 0xd544b18da308ae 0xaa61d28c6312c2 0x151c05fc981017d) (w 0x98c3d38028855b 0xc04179830906b2 0xb443d40299386 0xb444042b38012))) (q (q (w 0x15dc12342b98012 0x25ec4b080eb01ca 0x2ea418b867b12ae 0x332421f8a2c857b) (w 0x17cc4b142c78f1a 0x2b7c31042cf8752 0x68c42e42d38fa2 0x271c42941a3910e)) (q (w 0xb7e3608c3485af 0xbc66c78b0b0841 0x117a111c22306fd 0x25dc0078447027e) (w 0x994202807900fe 0x5ca03cc1c904c6 0xc5c6ab407f8742 0x30e0618850827f)))) (q (q (q (w 0x9964ab82831219 0x30520a9c3d502a5 0xd0a13ec3a304fa 0xc5c1ec8bc9070a) (w 0xbee30d87ca85f3 0x25ec40a815306ed 0xe941ea8c170b02 0x1194345898e82a7)) (q (w 0x13ec4ab42ff8cf6 0x36c40a1430392f6 0x19c442083090bb2 0xc0a186c3cd0ade) (w 0x1f9c18683119b5e 0xbac31f8aa9127a 0x18bc4f58adb1802 0x1d2c3a387450012))) (q (q (w 0xc363a087290e7a 0x1ab431c8c370379 0x2944424343962a 0xd3642080e90693) (w 0x68c1a183558c1e 0x126c6d78303012a 0x1d04394830d0876 0x1e241d743038e8e)) (q (w 0x1ce42b9879d09a6 0x281c29c80eb0e66 0x261440a8cd90452 0xf640b9855315ce) (w 0x53c026417396b6 0x168c2bd830d82aa 0x27456d82270852 0x1cc43be85951552)))))) (q (q (q (q (q (w 0x1cbc250849b0de6 0x7f412387250e5a 0xcbc0c5801f01ca 0x95c18c8cd1065a) (w 0xd540d1409d8d06 0xc0c0b9809d0172 0x1d043948310813b 0x223c04f889e82e7)) (q (w 0x62c074886c8317 0x17443642279082 0x5cc31788410316 0x12e4664405d813a) (w 0x1e743d9865b0abe 0x8a439987390e6e 0x11ec5738985102a 0xc645ad83d91666))) (q (q (w 0x94443441738d06 0x3344128c769048f 0x5cc113860f0302 0x2b5a02ec09d00ba) (w 0x1a042ac863b0936 0x6540ec8b0102c2 0x137c1a4409d8c32 0x68c1a68a351082)) (q (w 0x174150862f013a 0x360422787ae813b 0x186458081610c76 0x5ce094837c82c3) (w 0x28d442084df0315 0x1ab40b082270c56 0x27418387a50d02 0x18bc02e82a10c32)))) (q (q (q (w 0x19c40a80b280bb 0xc5c4868957192e 0x2ce0c18984813b 0x6066a88aa90c7d) (w 0x60e66186ef0c7d 0x15dc2d086550a29 0x10f420d81830c62 0x1a7c60082eb0302)) (q (w 0x1d1c3bd86170d46 0x2ac20c1c73d0e96 0x52c5458b1515b6 0x280401f815b0306) (w 0x1c5c550897b02e2 0x1d143a081411b5e 0x39405983d90e8e 0xc5c04e80ef01d6))) (q (q (w 0xbac22881bc8307 0x24646a881810b42 0x62e39e874b0e8e 0x62c113c3dd1279) (w 0x36bc3b3832f0cae 0x138c32d418b8e7a 0x4a425080db00fa 0x55c0ae803d00e6)) (q (w 0x1cc0ac4303992e 0x196c3c7800501b6 0x167c2cd84d3000b 0x15cc2ba82eb0c7e) (w 0x1c1c3a48303036e 0x1e2c3ab875b0dc6 0x982181c331192e 0x57403188410612))))) (q (q (q (q (w 0x10542ce800480c7 0x1bac372808b08b6 0xbac3a5874f0e9a 0xb2c03181b70ae6) (w 0xc0c24d85e90c7e 0x68c55f81e9127a 0x325c197833100ce 0x60c0c583190d06)) (q (w 0x2ea002c61700ba 0x1940a584590086 0x60417581b7037a 0x1d2c3a389191552) (w 0x1b5c3b382270e7a 0x80a031c7450e7a 0x16002806581de 0x194c18c82570315))) (q (q (w 0x166c31d408b865e 0x1d3c32d81bd05d6 0x154c56d80d50a62 0xc64341832d0d4a) (w 0x3ac0778a8b00c6 0x18e05c808b01ca 0x95c600838f1629 0x18c2ac84950b52)) (q (w 0x1602e8183000a 0x196c058859d08b5 0x35443c4849f0c7e 0x2f2031c7451232) (w 0x1684045c6310c66 0x1454046841b0caa 0x1a8c34f8063087a 0x1bc43a3877b0c2e)))) (q (q (q (w 0x354453640638e8a 0x2dc31d408d9232 0x35432d40b18c72 0x23604686810d4a) (w 0x12643c48d1d0901 0x17a42cd808d087e 0x70c031804b0162 0x2804022803f02b6)) (q (w 0x2a844bd852d02e2 0x36bc3d687170e42 0x1d1c3a287410282 0x3ac07280b307b2) (w 0x11618b809d01de 0xcc2025c03d02b9 0x12c0ab40638dde 0x236377832c8097))) (q (q (w 0x1e4a04ec24710e5 0x16002805d008a 0x3da022c0ef0139 0xeb4197409d8942) (w 0x24f43c386530ec6 0x2c613885a90522 0x195c35285750b49 0x1ca05bcc970ca6)) (q (w 0x15d4371815d0096 0x2cbc55440bb95be 0x1a943298681065e 0xa9431e80b70176) (w 0x27454582710162 0x10c15a409d8c32 0xec15a4043808e 0x18dc021815b007e))))))) (q (q (q (q (q (q (w 0xa9c026403b80fa 0x53c2ba8cc50c7a 0x1e04214803b02aa 0x1e2c2d087c91466) (w 0x20e432787870882 0x16a4148893d0d5a 0xee07786191516 0x234350830d010d)) (q (w 0x1e341f183ad0852 0x20e43b18a330f02 0x3bc3c384410f16 0x18f424a8aaf01ca) (w 0xaac15882a50c76 0x9c4545809d0076 0x133c128403b8c32 0x10e23886390b3e))) (q (q (w 0x11e2f48b6d0c71 0xcbc198804304f1 0x584023804500ba 0x193c32886810d5a) (w 0xec18387a50ca6 0x17400282710c32 0x12842c3400590a6 0x131201dc2e9135a)) (q (w 0x10e0ab815d0096 0x2232022c0e910d5 0x19402140478cce 0xb8437286d90076) (w 0x265201dc1b90812 0x2102026c3d5042a 0x14543c34045808a 0x138c31f852d093e)))) (q (q (q (w 0x1a8c34f865b00c6 0x372418d80db01ae 0x1b94021812905d2 0x12c0ab86170db2) (w 0x176307886d008a 0xcca032c8d90ed1 0x1aa41f983f515fe 0x1e1c2518c790d02)) (q (w 0x19411d84e30b9a 0x185c02e81b5008a 0x7b2022c86d0c1e 0x1c0c2f480630932) (w 0xc6c06d863b0c7a 0x10c09482e900d6 0x5740ab86d90dca 0x2e92021c7290096))) (q (q (w 0x2f3c2af843b08e2 0xfdc4b7404b80ca 0x2f3c3c3852f1b02 0x12c03284e30b9a) (w 0x13402280430062 0x1d043cc87ad0f6e 0xec3fc87470e8a 0x10e1ea80b28063)) (q (w 0x10c077803b00c9 0xc601880eb01ca 0x69a01dc00302e5 0x18f46c082911a7a) (w 0x105c30c87fb07ae 0x14018804385aa 0x214c0148840800b 0xc633380168053))))) (q (q (q (q (w 0x116433800910e6 0x21cc4348b09017d 0x14022886710de 0x1163298066800b) (w 0x992002c3290009 0x294429404b8802 0x51c38e405d9082 0x12c4e2884104f6)) (q (w 0xd4439800510da 0x21a43338076800b 0x24429800b0097 0xc5c33482668017) (w 0x12a005c0050016 0x2c4208009013e 0x27943f08c308097 0x21ac172804303e2))) (q (q (w 0x135c05f866510de 0xb44348b090146 0x12c429866710ca 0x10e004800b000a) (w 0x14741d682570ec9 0x1f840368d4a8097 0x9b416e82550456 0x100459c406383d6)) (q (w 0x2104031801110a6 0x140f580090a66 0x1643980430016 0x194c18c84510095) (w 0xcc465a89e70666 0x1401a400b81de 0x28042ee8ca2800b 0x29dc1b84035823e)))) (q (q (q (w 0x219a021c5570372 0x2362018c0090062 0x2102018c03103fe 0x22025c8530022) (w 0x17ec197406380ee 0x2a640ae8657049a 0x7c407786110a26 0x126c2fd406583de)) (q (w 0x184405c82d10ffe 0x194c2b989a880cf 0x194033832f12de 0x90400581f103de) (w 0x199c031400b81de 0x2e005887480cb 0x1c544d482170089 0x15545188ce514ee))) (q (q (w 0x155c2b486af0c26 0x30c00886110016 0x199c0a880651362 0x2e00280090062) (w 0x37b2022c53308c1 0x140dc804503e2 0x21a2005c0310016 0x2a0a018c853045e)) (q (w 0x11607780410776 0x187410b87a50d55 0x1ab43278b9c80cb 0x19e1ea8de1101a) (w 0x89461d861b0855 0x4a41be865700ef 0x1e0c36c80030002 0x1fe439e87330e8a)))))) (q (q (q (q (q (w 0x2c9c5b085b880fb 0xc6c36b80878082 0x1c9403e87030cae 0x1f63fc87450daa) (w 0x21c56889ef02b1 0xccc32b831b03ea 0x24e41d181b5065e 0x1e0c03b407d80fa)) (q (w 0x1de39e87330e8a 0x2d042af87810f61 0x193c34085b508ea 0x18741eb86a70d5a) (w 0x12e42af88be810f 0x8c30d87b3099e 0x27440c380670e8a 0x3bc04383d504fa))) (q (q (w 0xe0403b40238146 0x1f402285930ff2 0x1c0778023010e 0x2c018800911b2) (w 0x14cc36b4023800a 0x7c42c98d6d008a 0x28c59c87451bda 0xc403288d901de)) (q (w 0x21cc002800b0046 0x5c10585fe800b 0x24a411a400b8012 0xbdc005886f0922) (w 0x187c2e381b70fce 0x5e41cd81c9002e 0x294420819512ae 0x21b4004867b10a6)))) (q (q (q (w 0xfc500400b90ce 0x150c0a080dd1542 0x264a011c95702f2 0x22e449e819b0822) (w 0x2c002404591fe 0xe6c2f182bc8017 0x19c431786c3081a 0x196004856f0d0a)) (q (w 0x21bc0be8491011d 0xfc16d815b00ca 0x52c1e68a010fce 0x72401c88150236) (w 0x21b442980170282 0x65403f8ba910ce 0x38c00280090cf6 0x2e00580eb01de))) (q (q (w 0x2c01cc05d10cd 0xfe2a1836a8017 0x1e2c2f18be31791 0x95c1468485012a) (w 0x3ac33d8a7d143a 0x208c2ab88b9007e 0x37fc63988e680bb 0x8b43b640658aae)) (q (w 0xfc02e806512e6 0x208c63488b914fa 0x19ec00580550aae 0x2e0028281000a) (w 0x325c5c4807301b9 0x6dc17e886b0b26 0x4fc02c85c710de 0x1b7c3a287470e82))))) (q (q (q (q (w 0x1fc18b8a8d0daa 0x6140d440559752 0x3c0a285450142 0x1e202ec1010222) (w 0x25dc0be809104b2 0x724206840700ba 0x12944c2405d85e6 0xf3447f88b915ce)) (q (w 0x171c0db87e700ba 0x7a402a805910de 0x130c4ab890d0736 0x1d0413987470e8a) (w 0x219c4298017027e 0x2ea418b8a8d0cf6 0x2c01c800900fe 0x1560028281000a))) (q (q (w 0x11040bc851f12c1 0xfc0758a331366 0x29dc45c8a7d0466 0x357441185570502) (w 0x20ca02cc67b0ad2 0x16402a405d8a4e 0x8a005c0050016 0x8e30f867b032a)) (q (w 0x281c01c40558072 0x264a02ac00500aa 0x14344798d7b0116 0x26143c68cc9087e) (w 0x1cd4114865b0386 0x6c3cd86f90e42 0x9cc0018001002a 0x325c3a387450e82)))) (q (q (q (w 0xc5c48681950046 0x191c2a1861f0cf6 0x19ec4ab80230a72 0x15400580050072) (w 0x219c014886c80cf 0x2f423e88f48053 0xb1c2df8cf108e6 0x1d2432d81c305da)) (q (w 0x6c3eb879b0e42 0x1b541398003002a 0x325c3a387450e82 0x255c48681950046) (w 0x150c30f867b062e 0x154033886f0052 0x2192001c00b000a 0xb5c432401b8bfe))) (q (q (w 0x178a014c8670047 0x72427785411912 0x214c43288690036 0xa4434401b90ce) (w 0x1400d805590de 0xc07180ef0016 0x16ec6ff842a8007 0x41be8783067e)) (q (w 0xc5c54685db07be 0x1c3401d81fc8037 0x1dfc3c283310e4e 0x1046d9842b0cae) (w 0x6c143803f1bfe 0x19e42f38c0d0c3e 0x8c434401b8c22 0xbcc360840c8077)))))))) (q (q (q (q (q (q (q (w 0x6cc1e6886910a6 0x148429485c703c2 0x230c2df87410736 0x150c30f8317151a) (w 0x6c43788670076 0x339c33b401b8072 0x184450e8039062e 0x6c07280eb0cf6)) (q (w 0x15400180050016 0x14001801b01de 0xa1442040038016 0x6e4368853138a) (w 0x6a01cc9c30509 0x15c420403b925a 0x2ac493404190a6 0x3ac00d800919fe))) (q (q (w 0x6e00280030076 0x21b442986c109d9 0xee67f83cd10d2 0xec02ac04110d1) (w 0xc005801b10de 0xdf409c401b8012 0x10dc6738ba907b2 0x19ec18b8cff023e)) (q (w 0x195c1be81f28077 0x1d1c1438db309b2 0x11042b287291466 0x368421385e70f16) (w 0x18445d08a1d0cf2 0x77c33d8c0d1462 0x17c45a440678076 0x1540044073937e)))) (q (q (q (w 0xc00d80670076 0x14f2001c00b000a 0x474216401b9466 0x156c25e898d09b6) (w 0x162413a403b887e 0x1eac01d852b01de 0xe2c50e85ed0f06 0x6bc4b085e312c6)) (q (w 0x19e11c83a50cf6 0x63c43582071789 0x1f9c13d82cf0446 0x22ec50b83651b46) (w 0x21bc420886518c6 0x115c60c806710da 0x1c1d2896112c6 0xec29540778012))) (q (q (w 0x187c3a387850f5a 0x6bc00380770ff2 0xe944b0896308ae 0x1400580030012) (w 0x53c19c8da280ef 0x22ec2ad898d1172 0x258c22b81df02da 0x2400383a512c2)) (q (w 0x156c53a803280f3 0xccc5cd81f91232 0x77c2b087f90c3e 0xe944b0896308ae) (w 0x2c03b806700f2 0x253a019c0050006 0x303c53c89831812 0x21b4432856709de))))) (q (q (q (q (w 0x3bc01980e310ce 0x1b142538ae480cf 0x1ff40e585410b16 0x219c432856709de) (w 0x1434280090ce2 0x19c2d5800307de 0x2c434803301de 0x167c0d7827480cf)) (q (w 0x187c0d58a9b0666 0x210203bc3a50b12 0x219c4328a6312ae 0x19c0198077074a) (w 0x2c43480050006 0x2e26a85fe8007 0x17fa019c86709de 0xa443780678486))) (q (q (w 0x130c43384ef0066 0x2e4a014c0050006 0x7c42e486dd05ca 0x187c3fc8333035e) (w 0xe9407785030a52 0x1de55581788067 0x1e606e82490689 0x1ecc5e786170abd)) (q (w 0x2543a288b911fe 0x23cc6d08c7880fb 0x1f416886191726 0x150c30f867b00aa) (w 0x1e44e840558012 0x3bc30f8d5b1372 0x2194077803300aa 0x14001856f0052)))) (q (q (q (w 0x29641fc820a8053 0x112019c67b143a 0x1fc03b4045812a 0x1e448640558262) (w 0xc5c3348ba91372 0x2cf449e87cc80ef 0xa5c04a8d5d130e 0x7c417f82cf1792)) (q (w 0x1f62ff80798cf6 0xa0403e80330bfd 0x15403b403390d2 0x18a02ac9b91752) (w 0x219c43480550066 0xa600180050052 0x9aa019c3a50191 0x1e6c65986d700da))) (q (q (w 0x1d143a38741181a 0x36fc0198543007e 0x1fba03bc67b143a 0x15442ae806f1b42) (w 0x1dc63281750c32 0x36fc2a1803301be 0xca03bc67b143a 0x5b2019cdbf0c3e)) (q (w 0x53c32c898d1be6 0x1da03ec0ad00b6 0x37c2a4407796e6 0xe841938b4d19e6) (w 0x7c41fc85e70576 0x1c2b78bd314b2 0x1fe33d8009143a 0x8e456281550551)))))) (q (q (q (q (q (w 0x2f2c6f94087874a 0x25c2d1408b8aba 0x363c17885ed1462 0x1c2b783190842) (w 0x102046c0090116 0xce00480350066 0x9bc22b88bb00f9 0xe944b08b99035e)) (q (w 0xcec16f40418cf6 0xcc020885300ae 0x1c2b7867110de 0x1400180290012) (w 0x15bc01a80768067 0xcac3ed81c2806b 0x1c6c4d989630ee2 0x287436a87410722))) (q (q (w 0x394075808b0cf6 0x1a400d4041810e 0x37c02081750c32 0x19ec50e807f011a) (w 0x6e2b780870116 0x270408f82f50695 0x39400d831719fe 0xa4019803501d6)) (q (w 0xea00dc0050006 0x29f416989730f02 0x31a42ab805900ca 0x29a019c67b1046) (w 0x1b0c1c187e7060a 0x287439d80451802 0x72401f80330c5e 0x22e443688531082)))) (q (q (q (w 0x155c02c804300aa 0xa400d88691046 0x1a1400486710cf6 0xe4008003000a) (w 0x28344628b771471 0x6e5d58002800b 0x219a014c1330399 0x25aa019c8690036)) (q (w 0xc3c275894b0102 0xdcc09740358006 0xfe09a80028077 0x10618789c3188d) (w 0xed46318845079a 0xa021c8870006 0x104001403b8076 0x10663183cd1082))) (q (q (w 0x104022c0d310a1 0x106333800310d2 0x135c02080290899 0xa600480330006) (w 0x252c04089370215 0x13f40a688f1039a 0x20fa020c00310d2 0xc4348041026e)) (q (w 0x213407e885e8083 0x10600188690082 0x270c0e6812d06b1 0x21f42268c6f0602) (w 0x135c33880290082 0x240198003000e 0x6440d281968053 0x17dc2a783ed020e))))) (q (q (q (q (w 0x5fc0ec81150736 0x48c0e88c170542 0xfbc1ea83b5113e 0x21a427e8667066e) (w 0xa020c0030066 0x21a40208853026e 0xca2020c86f0052 0x98a02ac033076a)) (q (w 0x1b0414a858501f6 0x154637837305e6 0xa4020887d0602 0x21a400384d70ce2) (w 0xa600480330006 0xe944b180d31339 0x114317800310d2 0x10600188690cce))) (q (q (w 0x124c2a781d10b1d 0x48c4ca8cc50ff6 0x1041ea83b5113e 0x18bc33883ef0d8a) (w 0x21a427e80090cce 0xa020c0030066 0x23540ea404581a6 0x11441f81e5095e)) (q (w 0xc0a688f109fa 0x41c644404590d2 0x216c43181f70a82 0x15600181d109fa) (w 0x199c02a837301e1 0x104001886909fa 0xa60148041008a 0x2192020c9c31405)))) (q (q (q (w 0x2401980070052 0x11608380028053 0xa014c66b0051 0xa4432405584ba) (w 0x21b40048033000e 0x12bc46a80548053 0xc0df884480af 0x4ec029816a80b3)) (q (w 0x256c4208053861e 0xc02c84f316c6 0x257c4ad805280b3 0x71c420405389e6) (w 0x16ac01480030aae 0xddc197405980b2 0x196001814d065a 0xc3f5810703a5))) (q (q (w 0x1f627984e880ef 0x153c03e80771119 0xabc1fe86ad0376 0xe7402682a10546) (w 0x9f44b4881500ca 0xa400188d1022a 0xf5418b84c30b56 0xf542d58c6300b2)) (q (w 0x2ffc439404d80b2 0x16ac014804d0cce 0x13cc01d404d80b2 0xc0a680f480b3) (w 0xc5c197832d003e 0x102c17986c2803f 0x76c1e6839b080e 0x15bc33888b9003e))))))) (q (q (q (q (q (q (w 0xc1b980090aae 0xbcc55184ca80ef 0x6b41cd86c30602 0x155c2b78671003e) (w 0xa426181cf06e6 0x214c00180090cce 0x20fa00fc5ab009a 0x16ac01485570966)) (q (w 0x534026801f11e2 0x310c203407d8006 0x23c42d580290aae 0x7c179814d009a) (w 0x1fe03e800303b6 0x120c16484030c99 0x8c42e28d030916 0x1fc1e082b70c4a))) (q (q (w 0x13400f88f109ae 0xbcc1808003029a 0x15bc33881b100fa 0x16ac01480090cce) (w 0x534026801f11e2 0x214203ec07d0006 0x7c478807d0966 0xc0a686670aae)) (q (w 0x7e02685ab0052 0x285203ec04d10a5 0x41c040802f11aa 0x8dc134402f8006) (w 0xc040018373005e 0x1f40ed807d05e6 0x76c01d402f8006 0xc1b981ac8077)))) (q (q (q (w 0x24338802f0d86 0x1a142d580290ade 0x7c023402f80fa 0xc0ed8059005e) (w 0x14c41f402f80fa 0x104422404790ae 0xbc023814d11e2 0x106001804d003e)) (q (w 0x10401dc4f30075 0x13400f802f008e 0x2ffc429401f8006 0x1060218856805f) (w 0x83c2d58029005e 0x16ac0148017003e 0x2352021c009003e 0x76c275812b0206))) (q (q (w 0x1404001804306e6 0xa42b780090ce2 0xa400b801f0b56 0x10e004801f0b56) (w 0x71c41f8d431085 0x155c00f80430006 0x16ac02085ab0052 0x1132020c01f041e)) (q (w 0xdcc00480430966 0xa42ab80030082 0xd2023c01f0b56 0x2114280800303b6) (w 0x15bc3388041008e 0x2400f85ab0052 0xa400f80170086 0xa00fc0090b56))))) (q (q (q (q (w 0x2ffc4204029837e 0x115c4be404190a6 0xe944b189611172 0x210442984c307aa) (w 0x10633388730082 0x15a021c0771081 0x10c43481e509fa 0x1041b986670986)) (q (w 0xa433388730006 0xa600484a910ce 0x10642583b510b9 0x1f92014c02910cd) (w 0x4d40e28107064a 0x54c0208d5d09ca 0x53427986710cf6 0x135c00f88530006))) (q (q (w 0x246a020c0090052 0xc2798045038a 0x7c0148c17022a 0x106020832310a6) (w 0x210200dc01b10b1 0x135c001814d02a6 0x77406840438052 0x181c33380450bee)) (q (w 0x305c40a80650736 0x13cc261831707aa 0x10c19180290006 0x6e01480410036) (w 0x6c00480170051 0x6e01484d70066 0xa4004803b002d 0xca00dc01b0006)))) (q (q (q (w 0x6e00d802909ae 0x154079819d0fb1 0x2400f801709e6 0xc00d813b061e) (w 0x23b401a40178052 0x5c001801b038a 0x215200bc02909ae 0x215200dc84300c2)) (q (w 0xacc01688431a8e 0x11fa00fc009002e 0x19c41228003038a 0x7c0048017007e) (w 0x5a40e280028053 0x4d40018b6312b6 0x5c33882450006 0x67a014c0290012))) (q (q (w 0xa4016801b026a 0x5c33882450006 0x168c6cf40298012 0x2c943cd84cf1a5e) (w 0x2c8c0418c8b0976 0x1d0443b87ad1ab6 0xb0c1ce86071a6a 0x351c1ea81530432)) (q (w 0xc5c13e89951372 0xc0a6884710b2 0x29ea019c01709ae 0xb14066800f086a) (w 0x84416186ff0db2 0x26e41ea813501fe 0x215400d8317132a 0x13cc016801f1086)))))) (q (q (q (q (q (w 0x19c412280330052 0x135c00b8003029a 0x41c3de401b8012 0xc09d8bb7009e) (w 0x285c092800e803f 0x121c00f895f1762 0x18c00d80030276 0x13cc031401b90d2)) (q (w 0x6c476801b0006 0x2ef200dc4d70006 0x2400b8671048a 0xc00d81dd09ee) (w 0xa62b38bac803f 0xc00d84f7003e 0x159c21a8ae4803f 0x40c00781931276))) (q (q (w 0x6c27b801f01f2 0x1400b401b8006 0x38468540058c22 0x5c15c88a5112e) (w 0x6c00181cf026a 0x342c1e68018803f 0x7c00181350033 0xb600d8017188a)) (q (w 0x79c01682b31121 0x6c0018c45003e 0x13dc15c8896803f 0xaca016c00309e6) (w 0xc09a80170032 0x6444840338036 0x13dc279802d0066 0x6c0018135003e)))) (q (q (q (w 0x11245cd4019802e 0x15ac02e84471326 0xf6427387470ada 0x342c47b8d5d079a) (w 0x19ec00b89b90c16 0x6c00181cf026a 0x223a016c86d003f 0xf3427385670cd6)) (q (w 0x4d400b8d0b11ee 0xb400d8003039e 0xcc4e388908067 0xb6317801b005a) (w 0xbea01ac01f0565 0x2bf447988770892 0x139c3a3854f0ace 0x342c47b83cd07b2))) (q (q (w 0x4d400b89b90c16 0xee00d8003039e 0xd401d807b1121 0x18bc00d8003005a) (w 0xd603188ec805b 0x135c001802d09e6 0x199445440198032 0x5c47b80051136)) (q (w 0x224433382b2805b 0xc01688a503ce 0xea00cc0190036 0x21b4002801f0066) (w 0x135c01a40058032 0x2104002800309e6 0x3c0878084800b 0x121c0b381251252))))) (q (q (q (q (w 0x256c09a81cf1762 0x6c00184f316c6 0x21a40318005002e 0xa002c0031756) (w 0x16002801b00e2 0xc0a6815310ad 0x66622802f000a 0x37cc024892b00b9)) (q (w 0x196418d88cf12da 0xf4428f819b00b6 0x155c4b0896314fa 0x208c33d8d0118d2) (w 0xe9400b8003029a 0x64422883f0037 0x235200ccc45000a 0x7440b4816f189a))) (q (q (w 0x914022800309fa 0x21a400480170ce2 0xbe42a140198032 0x219a00fc003029a) (w 0x37fc35e4005800a 0x23f419f815f09c2 0x1bec3a0820d1366 0x26e46808557003e)) (q (w 0x5c18b89c10c16 0x21ba00fc4c3000a 0x7c4348003026e 0x13f40338016805b) (w 0x7c016800310d2 0x664208019188a 0x6400fc4a90009 0x1b0c0a140198012)))) (q (q (q (w 0xcdc00d8868805b 0x6e62280050032 0x5c00184fd0015 0x302005c01b188a) (w 0x258c4b081df0e1e 0x280c1cd886d0422 0x155c53e807502f6 0x214c43783610cf6)) (q (w 0x165c00280170032 0x21a4622800b0006 0x280c52d81648037 0x2a1c1b081db0266) (w 0x41c00b801910a6 0xce005862f0006 0x19c442983610059 0xc00486670032))) (q (q (w 0x2c00d80330c5e 0x21cc03c886a8037 0x5c3338019066e 0xb600d88690016) (w 0x2c740bc85271781 0xfe43b08c5b0f6a 0x21ac4d781f114b2 0x14333800710e6)) (q (w 0xb431780170012 0x214a002c8690036 0x1400c80030056 0x7c00440038016) (w 0x153c56140038006 0x26001841e800b 0x2472005c0030cd9 0xc2c08940178006))))))))) (q (q (q (q (q (q (q (w 0x6e0018bda8033 0x200200fc0030bf1 0xb6001802b804a 0xde200cc0030031) (w 0x2412019c11f0136 0x19ec4fe86ed053e 0xee00183e6806b 0x22e201fc3910581)) (q (w 0x1e12002c3d5000a 0x2c9c21581270e1a 0xd1c30d85ad063e 0x86c34c8b2d12d2) (w 0xc14e404187aa 0x23fc59b819a8087 0x214a022c5251326 0x214a015c0030056))) (q (q (w 0x9442b4047804a 0x11a024c003100a 0x1c42140478006 0x1ac30882ee809b) (w 0x26cc3a78add0452 0x2b7c56d8c8d0e6a 0x2d6c5998ca11626 0x14942918ac10712)) (q (w 0xbba027c00304fe 0x119c0738aa90e9e 0x15fc2ac844b016a 0x9fc08d804f0af6) (w 0x4c1fd8ae71602 0x6e41ea890f15e2 0xc18581ac8027 0x86c14d404f8d86)))) (q (q (q (w 0xc652405387aa 0x15e001820880ab 0xd5a02cc0030b79 0xc19a405b8006) (w 0x18600183aa80bb 0x432031c00303f5 0xc15f40658006 0x1ae00185d080cf)) (q (w 0x177a038c0031581 0xc01b40758006 0x1de0018cf6806f 0x2c0a03cc0030c45) (w 0xc313407b8006 0x1fe00188bc80fb 0x702040c00318a1 0xc2ea40838006))) (q (q (w 0x21e001835a810b 0x87a045c0030209 0xc012408d8006 0x23e0018320804b) (w 0x812048c0030615 0xc00640958006 0x25e0018314801b 0x58a04dc0030401)) (q (w 0xc084409d8006 0x28600183c2813f 0x522028c00300a1 0xc06740a38006) (w 0x860018020814b 0xd02001c0030331 0x187430d89691376 0x31bc33d83d50d32))))) (q (q (q (q (w 0x29e10d8671000e 0x23fc1cf83a70531 0x1aa2055c4331172 0x31e2056c6810a16) (w 0xd1c32c814f1962 0x24416f40b192d2 0x14843d781768167 0xa0c03840b58a52)) (q (w 0x2e650588be816f 0x1b72018c03110e5 0x15404189cb1726 0xe5a041c5ef0cf6) (w 0xe7c4ef8719155a 0x2ee48c8441063a 0x35a205ec01710e1 0x2a405040bf822e))) (q (q (w 0x23c27b808b03ba 0x2a605b824e8143 0x2de42a80251005 0x71404a84d102c9) (w 0x4d4021806b0116 0x244324043811e 0x30e005886a8183 0x21ca04fc09f001d)) (q (w 0x97c30640438086 0x1740b2809b04b6 0xe6c30780e3038a 0x23fc36387950faa) (w 0x1494665868f12c2 0xf5402186850cf6 0x2c04780c1026a 0x23e420880110de)))) (q (q (q (w 0xd1c129803d00ed 0x1e543ea8213122a 0x332c34780210156 0x1041ea867b0a4a) (w 0x210404780c10036 0x114021402190d2 0x250a020c3d5127a 0x21b40408c910a7e)) (q (w 0x21cc0d981350016 0x14c02283fd0736 0x1b2402082e51b0e 0xf5449e80210c5e) (w 0x21a442088010182 0xdc00988408043 0x30401088690016 0x8613f80708027))) (q (q (w 0x4e429801310e1 0x1fc56f808d1365 0x19ec4b08b350516 0x1fc5734041972e) (w 0x19ec4b0828b0082 0x2854033809e8083 0x200409d809d0116 0x82021c0a3012e)) (q (w 0xfec5ae88b90da2 0x51c1a883cd07fa 0x21c4004021801a 0xe7c62c40218042) (w 0x6c292875912c2 0x2bc44fe80210ab2 0xfa2010c043001a 0x1ac1a8800f00b2)))))) (q (q (q (q (q (w 0x10e0518097028e 0x4c0608021006e 0x2bcc26740138016 0x26cc0ab84bb01b2) (w 0x94c127806901ce 0x214c00988688043 0x1541af401390ce 0x3c04a805c808b)) (q (w 0x1b0c179804480a7 0x24400c81a10136 0x4c00f801980aa 0x14e03c805280d3) (w 0xb2034c06910c9 0x2c009802d806e 0x22e2034c86900d2 0x3074020828b00fe))) (q (q (w 0x21ca020c67b0a4a 0x38c0a280b91526 0x1641e6805d001e 0xbcc02284070136) (w 0x72403581ad0d86 0x94284809100aa 0x4c034801f0986 0x2c016406990d2)) (q (w 0x1d7c37a8060805b 0x14445538aa10b32 0x1fc45c81e1047e 0x25845cb868f0516) (w 0x21a2030cb350cf6 0x2fc384402d805a 0x92c0e1806f05ce 0x1be220878b0e46)))) (q (q (q (w 0x1c620c89971ad9 0xb6034802d0025 0x12444180370031 0x2c00983ef005a) (w 0x10400d4069803e 0x220c442806910ea 0x4c1f7802d0092 0x18bc0d840418016)) (q (w 0x211401b80910022 0x220c1f780490082 0x7c005802d0026 0x111c04c828e805b) (w 0x118c0638bb10c86 0x26c02c800f00a2 0x6b4035850904ee 0x9402a8019008a))) (q (q (w 0x6645382f30122 0xdc00c862f009d 0xb4407888b112a 0x7c0058013004a) (w 0x1de442d4013802e 0x4a00cc00b113a 0x1922016c01b005e 0x29f46d180890f2e)) (q (w 0x23cc1e8861b0fe2 0x19ec2ab85931172 0x4f443d402f8186 0x155c00681c70aae) (w 0xbc4008009009a 0x48443f402f90a6 0x2184427800d0012 0xb4009801b005e))))) (q (q (q (q (w 0x139428f8b1e805b 0x29f45898c7f0afa 0x19ec00985570372 0x5c00d802d10a6) (w 0xbe1948012805b 0x29f441187590189 0xde00985570cf6 0x2ffc01b800d0899)) (q (w 0x377a01bc01309ae 0x22c4278087038a 0xdc43f880f102e 0x482020c01309ae) (w 0xdc020887f0372 0x135c017800918de 0xb600b802d0026 0xde0128293101d))) (q (q (w 0x4626b80110899 0x1540e48ab900e9 0x44453884f07ca 0x2401780370066) (w 0xb4013802d0026 0x178c5a5876a8023 0x179c33d855719e6 0xb65ff8854804f)) (q (w 0x66016818d0031 0x9c0058c931139 0xbc0048019004f 0x6600b80110026) (w 0xfbc05280cb0575 0x960058685004a 0xb60058acd10f1 0x155c016818d10c9)))) (q (q (q (w 0x240178025004e 0x5c00980110032 0x1374216401190d2 0x1dc408c84bf1936) (w 0x6605080108027 0x2c0415780b107f9 0x11ec1ea80110ade 0x9633d8de1120a)) (q (w 0x34ea013c01910cd 0x93c4b48015007a 0xb3400ac21304a6 0xf5400280ab05b2) (w 0x17a002c0c30036 0x22e4055854f0b56 0xc04e8353079a 0x3409d808713fa))) (q (q (w 0x14420801109ee 0x9c00d801109ee 0xb641fb80148007 0x29c29b80ab006a) (w 0x19ec40983ef07aa 0x21d406180270036 0x2072002c0090006 0xff417188ed0116)) (q (w 0x5600881d10ade 0x21c00a83cd00f9 0xc002844d001a 0xe4008009004e) (w 0xc4c7078c0b088d 0x13dc5ef8aef1146 0x4d40e885670126 0x30c008893b0846))))))) (q (q (q (q (q (q (w 0x5c45340058032 0xa44274005800a 0x1400b801109ee 0x1400b880e800b) (w 0xe023800310ce 0x2002002c0091005 0xab443940038006 0x8841ba40158022)) (q (w 0x2b42c980ed0dea 0x2ec0558c790972 0x442b78025166a 0x26ec47f88b908f6) (w 0xc0618ae70cf6 0x5e00a80c107aa 0x210a00cc04310a1 0x10c42040258012))) (q (q (w 0x14841e34027802e 0xa659a821d0ac6 0x440128a6310c9 0x19c02b89ec804b) (w 0x29741448189001e 0x179443687e700d6 0xb2c17183f112c6 0xf345a882110042)) (q (w 0x1d0401481470156 0x1bb44fe8b3b0e8a 0x9c0128841001a 0x30c00180111026) (w 0x3e00a867b002e 0x3c008856f0061 0x7841ec8562802b 0x19ec03980110ade)))) (q (q (q (w 0x8a00bc5930fe2 0x214a010c011001e 0x2d12011c0110166 0x32fc20684470886) (w 0x1b040eb8567077a 0xf6c05a846d10a6 0x14840f08017079a 0x442b780610a36)) (q (w 0x8c0618003166a 0xe00780150042 0x219c001800f0095 0x10c2001c87110de) (w 0x4400185670396 0x3e2f88d7e8007 0xe437800310cd 0x2f400180070181))) (q (q (w 0x1b401d815c8007 0x30c43c280131366 0x4e3b887470e82 0x1edc2af89af1b11) (w 0x186430b85370912 0xf546a488b911fe 0xc31780110ade 0x210a00ac00b0036)) (q (w 0xe7c1d38009047a 0x19e44b18cf30c32 0xc3178849133a 0x6c00a800b0cf6) (w 0xcdc00f8018802b 0x2d4410880a8802f 0x2b141fe83cd07a2 0xc00b82e513fa))))) (q (q (q (q (w 0x5200bc015001a 0x8f406040198086 0x18141cf89fd0186 0x641728b9307fe) (w 0x5c00a800d0006 0x5e429801590ce 0x6636a872500c5 0x442b780150061)) (q (w 0x1844374885a803f 0x21e2010c00b0006 0xf6c0eb80090106 0x4442486791666) (w 0x2440018611181a 0x2c00a801f0042 0x7c00186110dd2 0x15403580528043))) (q (q (w 0x442b38bf90122 0x5e010801710da 0x1c2010c0150055 0x3c6a0806f01da) (w 0x33cc00a80110ade 0xc00f867b0bce 0x5c06180210182 0x214429400f9082)) (q (w 0x3e433800f002a 0x6432b80010761 0x333c4df8b4d0b42 0x22e41cf83a70c32) (w 0x179c4c9896311fe 0xc6a4867b001e 0x2c43583d50036 0xe7c057803e802b)))) (q (q (q (w 0x153c2ad8d8707fa 0x23fc45c8b930c32 0x441ea801505ca 0x18bc1f786c5001e) (w 0x19c400d86850006 0x2443c40159082 0x2e005800f000e 0x17400480651005)) (q (w 0x400e8b7e802f 0x18fc251841b18ae 0x1e6437c88b907e2 0x12243a2870b0ef6) (w 0x1c2b78761169a 0xcf41d3839f0022 0x3c00d85e70cf6 0x295c00c40018006))) (q (q (w 0x17400b80e302ba 0xe9c19e800103d2 0x258c679839b073e 0x25c00585e71326) (w 0x19ec00780070006 0x600a800d0036 0x7a400b80870009 0x1d0400987350456)) (q (w 0xe6c1cf89fd0472 0x4172860507fe 0xc00a8337001a 0x600d800f000e) (w 0x1c002c009016d 0x26fc2d3400d801e 0x1c2b787a300f6 0x19ec19e8cf30022)))))) (q (q (q (w 0xc007801b0bce 0x408f898d070e 0x6c00185e712c6 0x242264013801e) (w 0x135c005800d0026 0x32f2006c001001e 0x18440048c6f0072 0xc00585e70cf2)) (q (w 0x6c007867109ae 0xe52009c00d0002 0x2984182821105ce 0x78c1f28075069e) (w 0x140048c6f00b6 0x44003867109ae 0x178c1cd800d0002 0x6c00780130016))) (w 0xbd0006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h36 h44 h52 h58 h59 h63 h64 h78 h100 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u79 := (R (R (R Z3969 u15 15) u36 36) u100 100)
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2691348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3928 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,Z920,Z1635,Z2792⟩,⟨⟨Z181,Z4122,Z181,Z181⟩,(R u21 Z1080 21),(R Z1983 u167 167),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u78 Z492 78),Z1220,(R Z2270 u100 100),Z3418⟩,⟨(R u79 Z657 79),Z1446,Z2467,Z3645⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4026,(R u1 Z44 1),(R u1 Z44 1)⟩,Z954,(R (R Z1761 u97 97) u100 100),(R Z2829 u53 53)⟩,⟨⟨(R u79 Z331 79),Z4150,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1129,Z2031,(R u63 Z3227 63)⟩,⟨Z528,(R u57 Z1254 57),Z2335,Z3473⟩,⟨(R u79 Z762 79),Z1507,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3704⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4053 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z985 u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2894⟩,⟨Z382,(R u85 Z1167 85),(R Z2086 u33 33),Z3310⟩,⟨Z554,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u78 Z2368 78),Z3521⟩,⟨(R (R Z800 u14 14) u15 15),(R u78 Z1540 78),(R (R Z2641 u113 113) u123 123),Z3774⟩⟩,⟨⟨⟨Z139,Z4076,Z139,Z139⟩,Z1036,(R u101 Z1934 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨(R (R Z455 u89 89) u105 105),Z1197,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3352⟩,⟨Z600,Z1426,Z2409,Z3602⟩,⟨(R u78 Z818 78),(R u79 Z1582 79),(R Z2697 u100 100),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3932,(R u65 Z19 65),(R u65 Z19 65)⟩,Z926,Z1654,Z2797⟩,⟨⟨Z247,Z4129,Z247,Z247⟩,(R u21 Z1084 21),(R u101 Z1996 101),Z3167⟩,⟨Z499,Z1224,(R Z2275 u100 100),Z3427⟩,⟨(R u78 Z705 78),(R u21 Z1456 21),Z2483,Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4032,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z959 u17 17),(R (R Z1786 u33 33) u36 36),Z2851⟩,⟨⟨(R u79 Z335 79),Z4163,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1133 21),Z2046,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z538 u15 15),Z1296,Z2346,Z3491⟩,⟨(R u79 Z771 79),Z1518,(R Z2590 u113 113),Z3746⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4057,(R u1 Z103 1),(R u1 Z103 1)⟩,Z992,Z1905,Z2907⟩,⟨Z404,Z1180,Z2135,(R Z3315 u127 127)⟩,⟨Z558,Z1373,(R u78 Z2373 78),Z3545⟩,⟨(R u79 (R u78 Z806 78) 79),(R u78 Z1545 78),(R (R Z2646 u113 113) u123 123),Z3816⟩⟩,⟨⟨⟨Z149,(R (R Z4105 u36 36) u100 100),Z149,Z149⟩,Z1040,(R u101 Z1941 101),(R u122 (R u121 Z2979 121) 122)⟩,⟨Z469,Z1202,(R (R Z2219 u105 105) u123 123),Z3372⟩,⟨Z614,Z1430,(R u79 Z2417 79),Z3609⟩,⟨Z883,(R u79 Z1591 79),Z2765,Z3907⟩⟩⟩,⟨⟨⟨⟨Z35,Z3938,Z35,Z35⟩,Z936,Z1658,(R u63 Z2811 63)⟩,⟨⟨(R u78 Z287 78),Z4134,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1105 85),Z2009,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z503 78),Z1228,(R u37 Z2287 37),Z3443⟩,⟨(R u78 Z720 78),(R u21 Z1464 21),Z2487,Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4039,(R u65 Z68 65),(R u65 Z68 65)⟩,Z969,Z1809,Z2862⟩,⟨Z367,(R u21 Z1143 21),Z2053,Z3302⟩,⟨(R u79 Z543 79),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2354 u14 14),Z3498⟩,⟨(R u79 Z775 79),Z1527,Z2610,Z3753⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4063,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1910 37),(R u57 Z2924 57)⟩,⟨(R u1 Z411 1),Z1189,(R (R Z2142 u58 58) u170 170),Z3321⟩,⟨Z567,(R (R Z1390 u89 89) u123 123),Z2383,Z3551⟩,⟨(R u79 Z810 79),(R u63 Z1557 63),Z2678,Z3821⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4111 u36 36) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1050 21),(R u37 Z1960 37),Z3052⟩,⟨Z479,Z1206,Z2252,Z3378⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1434,Z2437,Z3632⟩,⟨Z898,Z1608,Z2770,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4022 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,Z944,Z1732,(R u63 Z2815 63)⟩,⟨⟨(R u78 Z293 78),Z4141,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u85 Z1110 85),Z2021,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z516,(R u57 Z1242 57),(R (R Z2325 u105 105) u125 125),Z3449⟩,⟨(R u79 Z754 79),(R (R Z1496 u89 89) u125 125),Z2547,Z3696⟩⟩,⟨⟨⟨Z88,Z4043,Z88,Z88⟩,Z979,(R (R Z1814 u97 97) u100 100),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R Z374 u136 136),(R u85 Z1157 85),(R u57 Z2070 57),Z3306⟩,⟨Z547,Z1352,(R u78 Z2359 78),Z3505⟩,⟨Z796,(R u78 Z1536 78),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4070,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1023,(R u37 Z1914 37),(R u57 Z2928 57)⟩,⟨(R u1 Z420 1),Z1193,Z2188,Z3326⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1422,(R u63 Z2390 63),Z3560⟩,⟨(R u78 Z814 78),(R u63 Z1566 63),Z2686,Z3854⟩⟩,⟨⟨⟨Z173,Z4116,Z173,Z173⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1971 37),(R Z3103 u123 123)⟩,⟨(R u78 Z486 78),Z1216,Z2259,Z3388⟩,⟨(R u79 (R u78 Z647 78) 79),Z1440,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3639⟩,⟨Z903,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2777 u53 53),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3929,(R u1 Z5 1),(R u1 Z5 1)⟩,Z922,Z1636,Z2793⟩,⟨⟨Z184,Z4124,Z184,Z184⟩,(R u21 Z1081 21),(R u101 Z1985 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u78 Z496 78),Z1221,(R Z2271 u100 100),Z3420⟩,⟨(R u79 Z660 79),Z1447,Z2473,Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4027,(R u1 Z45 1),(R u1 Z45 1)⟩,Z956,Z1765,Z2838⟩,⟨⟨Z332,Z4151,Z332,Z332⟩,(R u21 Z1130 21),(R Z2033 u36 36),(R u63 Z3231 63)⟩,⟨Z532,(R Z1256 u17 17),Z2340,Z3475⟩,⟨(R u79 Z763 79),Z1511,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3742⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4054,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z988 u81 81),(R u101 Z1889 101),Z2896⟩,⟨Z400,(R u85 Z1168 85),Z2117,(R Z3311 u127 127)⟩,⟨(R u79 Z555 79),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2369,Z3522⟩,⟨(R (R Z801 u14 14) u15 15),Z1541,(R (R Z2642 u113 113) u123 123),Z3810⟩⟩,⟨⟨⟨Z141,Z4077,Z141,Z141⟩,Z1037,(R u101 Z1938 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨Z459,Z1199,Z2214,Z3353⟩,⟨Z606,Z1427,(R u79 Z2412 79),Z3603⟩,⟨(R u78 Z819 78),Z1584,(R Z2699 u100 100),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3933,(R u65 Z21 65),(R u65 Z21 65)⟩,Z927,Z1655,(R Z2802 u117 117)⟩,⟨⟨(R (R Z268 u5 5) u14 14),Z4130,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,(R u21 Z1085 21),(R u101 Z1997 101),Z3168⟩,⟨Z500,Z1225,(R u37 Z2278 37),Z3428⟩,⟨(R u78 Z706 78),(R u21 Z1458 21),Z2484,Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4034,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z962 u17 17),(R (R Z1787 u33 33) u36 36),(R (R Z2854 u117 117) u127 127)⟩,⟨⟨Z336,Z4165,Z336,Z336⟩,(R u21 Z1140 21),Z2047,(R (R (R u63 Z3235 63) u64 64) u191 191)⟩,⟨(R u79 Z539 79),Z1305,(R Z2351 u14 14),Z3493⟩,⟨(R u79 Z772 79),(R Z1521 u14 14),Z2594,Z3747⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4058,(R u1 Z104 1),(R u1 Z104 1)⟩,Z995,(R u37 Z1906 37),Z2909⟩,⟨Z405,Z1182,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3317⟩,⟨Z562,Z1375,(R u78 Z2374 78),Z3546⟩,⟨(R u79 (R u78 Z807 78) 79),(R u78 Z1546 78),Z2674,Z3817⟩⟩,⟨⟨⟨Z152,(R (R Z4106 u36 36) u100 100),Z152,Z152⟩,Z1041,Z1957,(R u122 (R u121 Z2980 121) 122)⟩,⟨Z473,Z1203,(R (R Z2220 u105 105) u123 123),Z3373⟩,⟨Z615,Z1431,(R u79 Z2421 79),Z3611⟩,⟨Z894,(R u79 Z1596 79),Z2766,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4017,(R u1 Z37 1),(R u1 Z37 1)⟩,Z941,Z1712,Z2812⟩,⟨⟨(R u78 Z288 78),Z4137,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1106 85),Z2011,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z504 78),Z1230,(R u37 Z2290 37),Z3445⟩,⟨(R u78 Z721 78),(R Z1470 u157 157),(R u57 Z2490 57),Z3690⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4040,(R u65 Z69 65),(R u65 Z69 65)⟩,Z970,Z1810,Z2863⟩,⟨Z370,(R u21 Z1144 21),Z2057,Z3303⟩,⟨(R u79 Z544 79),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2355 u14 14),Z3500⟩,⟨Z777,(R u78 Z1529 78),Z2613,Z3755⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4067 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1911 37),(R u57 Z2925 57)⟩,⟨(R u1 Z414 1),Z1190,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3322⟩,⟨Z570,(R (R Z1391 u89 89) u123 123),(R u63 Z2385 63),Z3553⟩,⟨(R u79 Z811 79),Z1558,Z2680,Z3823⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4112 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1961 37),(R u122 Z3090 122)⟩,⟨(R Z480 u14 14),Z1213,Z2253,Z3382⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1437,Z2439,Z3633⟩,⟨Z899,Z1609,Z2771,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4023,(R u1 Z41 1),(R u1 Z41 1)⟩,Z945,(R (R Z1734 u33 33) u36 36),(R u63 Z2823 63)⟩,⟨⟨(R Z296 u69 69),Z4144,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1111 85),Z2025,(R Z3208 u125 125)⟩,⟨Z520,(R u57 Z1245 57),Z2329,Z3469⟩,⟨(R u79 Z757 79),Z1500,Z2548,Z3697⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4046,(R u1 Z89 1),(R u1 Z89 1)⟩,Z980,(R u37 Z1873 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R Z375 u136 136),(R u85 Z1158 85),(R u57 Z2074 57),Z3307⟩,⟨Z548,Z1353,(R u78 Z2362 78),Z3506⟩,⟨Z797,Z1537,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3767⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4071,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1027,(R Z1931 u166 166),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u1 Z421 1),Z1194,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3327⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1423,(R u63 Z2394 63),Z3561⟩,⟨(R u78 Z815 78),(R u63 Z1571 63),Z2688,Z3866⟩⟩,⟨⟨⟨Z175,Z4117,Z175,Z175⟩,Z1076,(R u37 Z1972 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z488,Z1217,Z2261,Z3412⟩,⟨(R u79 (R u78 Z648 78) 79),Z1441,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3641⟩,⟨(R Z904 u17 17),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2778 u53 53),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3930,(R u1 Z9 1),(R u1 Z9 1)⟩,Z923,Z1645,Z2794⟩,⟨⟨(R Z190 u100 100),Z4125,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1082 21),(R u101 Z1986 101),Z3158⟩,⟨(R u78 Z497 78),Z1222,(R Z2273 u100 100),Z3424⟩,⟨(R u78 Z702 78),(R u21 Z1449 21),Z2478,Z3651⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4030,(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z957 u17 17),Z1782,Z2839⟩,⟨⟨Z333,Z4152,Z333,Z333⟩,(R u21 Z1131 21),(R Z2034 u36 36),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z533 u15 15),Z1288,Z2341,Z3488⟩,⟨(R u79 Z764 79),Z1513,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3743⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4055,(R u1 Z100 1),(R u1 Z100 1)⟩,Z989,(R u101 Z1895 101),Z2901⟩,⟨Z401,(R u85 Z1169 85),Z2122,(R Z3312 u127 127)⟩,⟨(R u79 Z556 79),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u78 Z2370 78),Z3524⟩,⟨(R u79 (R u78 Z804 78) 79),(R u78 Z1542 78),(R Z2643 u113 113),Z3811⟩⟩,⟨⟨⟨Z146,(R (R Z4103 u36 36) u100 100),Z146,Z146⟩,Z1038,(R u101 Z1939 101),(R u122 (R u121 Z2977 121) 122)⟩,⟨Z462,Z1200,(R (R Z2217 u105 105) u123 123),Z3357⟩,⟨Z612,Z1428,Z2413,Z3604⟩,⟨Z822,(R u79 Z1585 79),Z2753,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3936,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z932 u81 81),Z1656,(R Z2804 u117 117)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4131,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R Z1102 u150 150),(R u101 Z1998 101),Z3178⟩,⟨Z501,Z1226,(R u37 Z2281 37),Z3430⟩,⟨(R u78 Z718 78),(R u21 Z1461 21),Z2485,Z3666⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4035,(R u65 Z66 65),(R u65 Z66 65)⟩,Z967,(R (R Z1788 u33 33) u36 36),(R (R Z2856 u117 117) u127 127)⟩,⟨(R u79 Z346 79),(R u21 Z1141 21),Z2051,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z541,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2352 u14 14),Z3495⟩,⟨(R u79 Z773 79),(R Z1524 u14 14),Z2606,Z3749⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4061,(R Z113 u131 131),(R Z113 u131 131)⟩,Z1001,(R u37 Z1907 37),Z2910⟩,⟨Z406,Z1187,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3318⟩,⟨Z565,(R Z1388 u89 89),(R u78 Z2375 78),Z3548⟩,⟨(R u79 Z808 79),Z1553,Z2675,Z3818⟩⟩,⟨⟨⟨Z155,(R (R Z4107 u36 36) u100 100),Z155,Z155⟩,(R u21 Z1044 21),Z1958,(R u122 (R u121 Z2981 121) 122)⟩,⟨Z474,Z1204,(R (R Z2222 u105 105) u123 123),Z3375⟩,⟨Z616,Z1432,(R u79 Z2426 79),Z3612⟩,⟨Z896,(R Z1601 u127 127),Z2767,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4018,(R u1 Z38 1),(R u1 Z38 1)⟩,Z942,Z1729,Z2813⟩,⟨⟨(R u78 Z290 78),Z4138,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1107 85),Z2019,(R (R Z3182 u64 64) u190 190)⟩,⟨Z512,Z1231,(R Z2299 u173 173),Z3446⟩,⟨(R u78 Z722 78),(R u85 Z1475 85),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3691⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4041,(R u65 Z70 65),(R u65 Z70 65)⟩,Z971,Z1811,Z2869⟩,⟨Z372,(R Z1154 u151 151),(R Z2060 u100 100),Z3304⟩,⟨(R u79 Z545 79),(R Z1335 u89 89),Z2356,Z3501⟩,⟨Z794,Z1530,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4068,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1912 37),(R u57 Z2926 57)⟩,⟨(R u1 Z415 1),Z1191,(R Z2165 u105 105),Z3323⟩,⟨Z576,(R (R Z1393 u89 89) u123 123),Z2387,Z3555⟩,⟨(R u79 Z812 79),(R u63 Z1560 63),Z2682,Z3824⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4114,(R Z165 u36 36),(R Z165 u36 36)⟩,(R u85 Z1060 85),(R u37 Z1969 37),(R u122 Z3091 122)⟩,⟨(R Z481 u14 14),Z1214,Z2255,Z3384⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1438,Z2444,Z3635⟩,⟨Z900,Z1614,(R Z2774 u53 53),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4024,(R u1 Z42 1),(R u1 Z42 1)⟩,Z946,(R (R Z1735 u33 33) u36 36),(R u63 Z2824 63)⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z4145,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,(R u85 Z1112 85),Z2026,(R u63 Z3225 63)⟩,⟨Z521,(R u57 Z1248 57),Z2330,Z3470⟩,⟨(R u79 Z760 79),Z1501,Z2551,Z3701⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4048,(R u1 Z90 1),(R u1 Z90 1)⟩,Z982,(R u37 Z1875 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R Z376 u136 136),(R u85 Z1159 85),(R u57 Z2076 57),Z3308⟩,⟨(R u79 Z550 79),Z1355,(R u78 Z2365 78),Z3517⟩,⟨(R (R Z798 u14 14) u15 15),(R u78 Z1538 78),Z2630,Z3769⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4072,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1029,(R u101 Z1932 101),(R u122 (R u121 Z2973 121) 122)⟩,⟨(R Z429 u137 137),Z1195,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3328⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1424,(R u63 Z2399 63),Z3598⟩,⟨(R u78 Z816 78),(R Z1574 u15 15),Z2691,Z3868⟩⟩,⟨⟨⟨Z178,Z4120,Z178,Z178⟩,(R u21 Z1077 21),(R u37 Z1973 37),(R u57 Z3111 57)⟩,⟨Z489,Z1218,Z2262,Z3415⟩,⟨(R u78 Z650 78),Z1442,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3642⟩,⟨(R Z906 u17 17),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2790,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3931,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z925,Z1653,Z2796⟩,⟨⟨(R Z191 u100 100),Z4126,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1083 21),(R u101 Z1995 101),Z3166⟩,⟨(R u78 Z498 78),Z1223,(R Z2274 u100 100),Z3425⟩,⟨(R u78 Z703 78),(R u21 Z1452 21),Z2482,Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4031,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z958 u17 17),Z1785,Z2842⟩,⟨⟨(R u79 Z334 79),Z4162,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1132 21),Z2045,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z534 u15 15),Z1294,Z2343,Z3489⟩,⟨(R u79 Z765 79),Z1515,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3745⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4056,(R u1 Z102 1),(R u1 Z102 1)⟩,Z990,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2906⟩,⟨Z403,(R u85 Z1170 85),Z2124,(R Z3313 u127 127)⟩,⟨(R u79 Z557 79),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u78 Z2371 78),Z3525⟩,⟨(R u79 (R u78 Z805 78) 79),(R u78 Z1543 78),(R (R Z2644 u113 113) u123 123),Z3813⟩⟩,⟨⟨⟨Z147,(R (R Z4104 u36 36) u100 100),Z147,Z147⟩,Z1039,(R u101 Z1940 101),(R u122 (R u121 Z2978 121) 122)⟩,⟨Z463,Z1201,(R Z2218 u105 105),Z3359⟩,⟨Z613,Z1429,(R u79 Z2415 79),Z3608⟩,⟨Z823,(R u79 Z1587 79),Z2764,(R (R Z3906 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3937,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z934 u81 81),Z1657,Z2806⟩,⟨⟨(R u78 Z284 78),Z4133,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1103 85),(R u101 Z1999 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z502 78),Z1227,(R u37 Z2284 37),Z3441⟩,⟨(R u78 Z719 78),(R u21 Z1462 21),Z2486,Z3668⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4038 u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,Z968,Z1808,Z2859⟩,⟨(R Z349 u69 69),(R u21 Z1142 21),Z2052,Z3301⟩,⟨Z542,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2353 u14 14),Z3496⟩,⟨(R u79 Z774 79),(R Z1525 u14 14),Z2607,Z3752⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4062,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1908 37),(R u57 Z2923 57)⟩,⟨(R u1 Z408 1),Z1188,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3319⟩,⟨Z566,(R (R Z1389 u89 89) u123 123),Z2382,Z3550⟩,⟨(R u79 Z809 79),Z1554,Z2677,Z3820⟩⟩,⟨⟨⟨Z158,(R (R Z4110 u36 36) u100 100),Z158,Z158⟩,(R u21 Z1046 21),(R u37 Z1959 37),(R u122 (R u121 Z2982 121) 122)⟩,⟨Z475,Z1205,Z2250,Z3376⟩,⟨Z617,Z1433,Z2435,Z3613⟩,⟨Z897,Z1606,Z2768,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4019,(R u1 Z39 1),(R u1 Z39 1)⟩,Z943,Z1730,(R u63 Z2814 63)⟩,⟨⟨(R u78 Z291 78),Z4139,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u85 Z1108 85),Z2020,(R (R Z3183 u58 58) u190 190)⟩,⟨Z515,(R u57 Z1239 57),(R u101 Z2317 101),Z3447⟩,⟨(R u78 Z723 78),(R u85 Z1487 85),Z2541,Z3694⟩⟩,⟨⟨⟨Z87,Z4042,Z87,Z87⟩,Z972,(R (R Z1813 u97 97) u100 100),Z2875⟩,⟨Z373,(R u85 Z1156 85),(R u57 Z2067 57),Z3305⟩,⟨Z546,Z1341,Z2358,Z3503⟩,⟨Z795,(R u78 Z1532 78),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3757⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4069,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1021,(R u37 Z1913 37),(R u57 Z2927 57)⟩,⟨(R u1 Z417 1),Z1192,Z2170,Z3325⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1421,(R u63 Z2388 63),Z3557⟩,⟨(R u79 Z813 79),(R u63 Z1562 63),Z2684,Z3825⟩⟩,⟨⟨⟨Z172,Z4115,Z172,Z172⟩,(R u85 Z1062 85),(R u37 Z1970 37),Z3095⟩,⟨(R Z484 u14 14),Z1215,Z2256,Z3385⟩,⟨(R u79 (R u78 Z645 78) 79),Z1439,Z2450,Z3637⟩,⟨Z901,Z1620,(R Z2776 u53 53),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4025,(R u1 Z43 1),(R u1 Z43 1)⟩,Z953,Z1756,(R u63 Z2826 63)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4146,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1128,Z2027,(R u63 Z3226 63)⟩,⟨Z522,(R u57 Z1251 57),Z2332,Z3471⟩,⟨(R u79 Z761 79),Z1504,Z2560,Z3703⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4050,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z983 u81 81),(R u37 Z1879 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R Z377 u136 136),(R u85 Z1166 85),(R u57 Z2080 57),Z3309⟩,⟨(R u79 Z551 79),Z1358,Z2366,Z3519⟩,⟨(R (R Z799 u14 14) u15 15),Z1539,Z2639,Z3773⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4075,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1031,(R u101 Z1933 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨(R u65 Z434 65),Z1196,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3351⟩,⟨Z597,Z1425,(R Z2404 u15 15),Z3601⟩,⟨(R u78 Z817 78),Z1580,(R Z2696 u100 100),Z3895⟩⟩,⟨⟨⟨Z179,Z4121,Z179,Z179⟩,(R u21 Z1078 21),(R u37 Z1974 37),(R u57 Z3112 57)⟩,⟨(R u78 Z491 78),Z1219,Z2268,Z3417⟩,⟨(R u79 Z656 79),Z1444,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3644⟩,⟨(R Z908 u17 17),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2791,Z3925⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
