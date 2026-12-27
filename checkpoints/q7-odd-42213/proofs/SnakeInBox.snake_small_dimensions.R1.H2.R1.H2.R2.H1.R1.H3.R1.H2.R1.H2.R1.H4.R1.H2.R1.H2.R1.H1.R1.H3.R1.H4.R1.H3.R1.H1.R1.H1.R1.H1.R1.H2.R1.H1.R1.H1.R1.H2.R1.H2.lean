import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2749552 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16644333688) (lf 57349) (lf 57349)) (lf 15906250925) (lf 132505178579145) (lf 1153060609606910172)) (node (node (lf 7379454313395251101828) (lf 14227955796) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819308711) (lf 139103322218715) (lf 3522857)) (node (lf 12349284488) (lf 1614019) (lf 129757741859012) (lf 3375457)) (node (lf 99517413531813) (lf 1794253) (lf 69826438291535) (lf 13087473688))) (node (node (node (lf 303109) (lf 136350717116456) (lf 303109) (lf 303109)) (lf 11879702695) (lf 8043744303020015894674) (lf 3187075)) (node (node (lf 113810124972175) (lf 126458870415456) (lf 113810124972175) (lf 113810124972175)) (lf 1414164371881811994) (lf 9298167940976811278492) (lf 3326269)) (node (lf 6241361947) (lf 125908377215173) (lf 62129454243881) (lf 3342701)) (node (lf 56627600613383) (lf 15906480325) (lf 13577312605488510992432) (lf 98966515908636))) (node (node (node (lf 9597689991) (lf 12080627764) (lf 9597689991) (lf 9597689991)) (lf 3288703017) (lf 14899929286) (lf 3211535)) (node (node (lf 1812127763) (lf 131956831289446) (lf 1812127763) (lf 1812127763)) (lf 8389107765) (lf 123710025195679) (lf 3342663)) (node (lf 10551960982613777367054) (lf 127007486189767) (lf 1958123) (lf 3506553)) (node (lf 10920940888539839889416) (lf 14966989007) (lf 1728691) (lf 109961766567966))) (node (node (node (lf 84122371432583) (lf 1032259) (lf 84122371432583) (lf 84122371432583)) (lf 12550840499) (lf 68725987057755) (lf 3473689)) (node (node (lf 5704687621) (lf 16644030584) (lf 5704687621) (lf 5704687621)) (lf 4228243487) (lf 141302345474257) (lf 3293521)) (node (lf 123705863938193) (lf 12101532530700077006856) (lf 132507057823917) (lf 98965710602256)) (node (lf 1433773) (lf 62127843418185) (lf 16980598971) (lf 13422362659)))) (node (node (node (node (lf 1106053) (lf 1335422) (lf 1106053) (lf 1106053)) (lf 12684992653) (lf 132505178579089) (lf 1153060608667254972)) (node (node (lf 86321394720901) (lf 138552693194836) (lf 86321394720901) (lf 86321394720901)) (lf 12752191654) (lf 139103053766813) (lf 3260715)) (node (lf 10404369013426366930962) (lf 1613893) (lf 129757741613220) (lf 3490145)) (node (lf 125906229469349) (lf 1053962173398220994) (lf 110621361574202983892762670) (lf 123155503644696))) (node (node (node (lf 13221568645) (lf 13087703092) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 120960574963908) (lf 3260675)) (node (node (lf 10035244958226898321416) (lf 136354475212896) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 12819325083) (lf 53332690034719) (lf 3375425)) (node (lf 121506840682651) (lf 117111747289221) (lf 62129454227529) (lf 3375473)) (node (lf 11342766215) (lf 8707854109071898083468) (lf 141303419363565) (lf 117658213859356))) (node (node (node (lf 13355835527) (lf 14362001475) (lf 13355835527) (lf 13355835527)) (lf 7583703081) (lf 6241869851) (lf 3490065)) (node (node (lf 3556974611) (lf 16107044971) (lf 3556974611) (lf 3556974611)) (lf 95509714816837451367415836) (lf 122610245099679) (lf 3490121)) (node (lf 855771900802187406) (lf 127007083520135) (lf 68727060930661) (lf 3375485)) (node (lf 101716168335497) (lf 16040714439) (lf 991319) (lf 125354929586206))) (node (node (node (lf 110511187370119) (lf 123158724870216) (lf 110511187370119) (lf 110511187370119)) (lf 12550824083) (lf 53332555767885) (lf 3359007)) (node (lf 47830433718291) (lf 11732696719070832476190) (lf 9445746397716005126304) (lf 3473749)) (node (lf 319523) (lf 114362699792580) (lf 139104127590573) (lf 125353990062096)) (node (lf 1532079) (lf 53331750363153) (lf 68726792364093) (lf 14362632278)))) (node (node (node (node (lf 1204359) (lf 116559507521576) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 8855378520966094717072) (lf 141304224751841)) (node (node (lf 95118293049477) (lf 126458199326806) (lf 95118293049477) (lf 95118293049477)) (lf 16711622837) (lf 139103322218701) (lf 3211569)) (node (lf 102814874558611) (lf 46734143692805) (lf 130857387704518) (lf 3424613)) (node (lf 125905692565637) (lf 7315529805) (lf 1080995317913796814) (lf 15771828248))) (node (node (node (lf 882795696314450053) (lf 123157382692916) (lf 882795696314450053) (lf 882795696314450053)) (lf 16040583343) (lf 14765695172) (lf 3350935)) (node (node (lf 6493974569610265067656) (lf 15301697636) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 9224227824150620029082) (lf 69825498701903) (lf 3506497)) (node (lf 990895282853224602) (lf 8412634141899923931268) (lf 57731139051561) (lf 3482023)) (node (lf 8486285992611741450374) (lf 7449747535) (lf 1085498367919390896) (lf 10469859356))) (node (node (node (lf 40133852209159) (lf 15302418532) (lf 40133852209159) (lf 40133852209159)) (lf 132503030849705) (lf 16846135515) (lf 3293461)) (node (node (lf 1946361861) (lf 16912449643) (lf 1946361861) (lf 1946361861)) (lf 103915996946589) (lf 1843297) (lf 3244363)) (node (lf 999903581552459918) (lf 7896134315035445444742) (lf 68727060930605) (lf 3473789)) (node (lf 828759099802173576) (lf 8781650092566125265038) (lf 2039929) (lf 136350046027806))) (node (node (node (lf 110510650499205) (lf 131954818023496) (lf 110510650499205) (lf 110510650499205)) (lf 101716973740197) (lf 53332555702301) (lf 3211559)) (node (lf 10256777027746147745798) (lf 4228358193) (lf 8634112179769926238370) (lf 3359067)) (node (lf 1859747) (lf 114362699792520) (lf 9298240007368015970476) (lf 9664708624)) (node (lf 3288703013) (lf 101553901350691461298487312) (lf 1711436585126035516) (lf 15302156388)))) (node (node (node (node (lf 1597587) (lf 126455112319016) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 14295916691) (lf 141304157634784)) (node (node (lf 9961593105864873598982) (lf 136353804124246) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 136901614280873) (lf 121510330736797) (lf 3522869)) (node (lf 981886983818403986) (lf 97926090784102505085681668) (lf 1071983720075411622) (lf 3178861)) (node (lf 8412526037914533249156) (lf 14027432133) (lf 62129856946281) (lf 10201579544))) (node (node (node (lf 1543626759) (lf 15772057652) (lf 1543626759) (lf 1543626759)) (lf 3288719401) (lf 122609976631495) (lf 3514795)) (node (node (lf 7674638256168252833928) (lf 138553766936676) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8389107771) (lf 69825364353055) (lf 3195205)) (node (lf 52231030431767) (lf 47834058006599) (lf 66527500509225) (lf 3408249)) (node (lf 57727649128485) (lf 5302181903) (lf 2056403) (lf 10470015004))) (node (node (node (lf 22541666230281) (lf 16643981379) (lf 22541666230281) (lf 22541666230281)) (lf 132503030833297) (lf 14698569883) (lf 3293463)) (node (node (lf 5704458245) (lf 136355548954736) (lf 5704458245) (lf 5704458245)) (lf 1135011022429913260) (lf 1585320401457348688) (lf 3178833)) (node (lf 88521357598865) (lf 12101532530700077023300) (lf 110016824881924623630434348) (lf 3383707)) (node (lf 483375) (lf 44535523123217) (lf 17181909176) (lf 12080021539))) (node (node (node (lf 92919001391241) (lf 117661971955796) (lf 92919001391241) (lf 92919001391241)) (lf 101167217918116) (lf 68725718491165) (lf 3408169)) (node (lf 153933305790472) (lf 21475344432) (lf 1603340847951945796) (lf 3293533)) (node (lf 55528894308389) (lf 876623) (lf 62129856897103) (lf 10939990040)) (node (lf 4094009357) (lf 132506252353743) (lf 139105067180221) (lf 1925283))))) (node (node (node (node (node (lf 286725) (lf 16912449571) (lf 286725) (lf 286725)) (lf 12684992677) (lf 114912724066449) (lf 1153060609606910140)) (node (node (lf 7379454317793297612932) (lf 15772319828) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12819259559) (lf 123709890977949) (lf 3162411)) (node (lf 101165808427144) (lf 1630403) (lf 129757741858980) (lf 3408225)) (node (lf 95119098552453) (lf 1695939) (lf 69826438291503) (lf 109961363914776))) (node (node (node (lf 565253) (lf 138549740404776) (lf 565253) (lf 565253)) (lf 12819243183) (lf 1744981) (lf 3195139)) (node (node (lf 113810124955783) (lf 15033262176) (lf 113810124955783) (lf 113810124955783)) (lf 12819341499) (lf 1826911) (lf 3211583)) (node (lf 4093878285) (lf 117111478853765) (lf 66527500755017) (lf 3211631)) (node (lf 10847144907794593103878) (lf 13758931085) (lf 13577312605488510795824) (lf 13087506460))) (node (node (node (lf 11208302727) (lf 13422362691) (lf 11208302727) (lf 11208302727)) (lf 62125695672361) (lf 122060220809414) (lf 3244303)) (node (node (lf 14161240211) (lf 136354877866086) (lf 14161240211) (lf 14161240211)) (lf 4094009373) (lf 123710025162959) (lf 3408201)) (node (lf 105014166282395) (lf 113812943986823) (lf 1925347) (lf 3539321)) (node (lf 10920940892388331929608) (lf 16040730831) (lf 137454121795762) (lf 116558836432926))) (node (node (node (lf 92918464454791) (lf 1597566) (lf 92918464454791) (lf 92918464454791)) (lf 12148170899) (lf 53332555816989) (lf 3490073)) (node (node (lf 10182981046451145162756) (lf 16912466044) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 8523341871) (lf 1153045214564942032) (lf 3342673)) (node (lf 123705863905425) (lf 114912455614661) (lf 139104396091597) (lf 116557896908816)) (node (lf 1532077) (lf 62128917192781) (lf 16846119099) (lf 14227767331)))) (node (node (node (node (lf 1204357) (lf 98967321215016) (lf 1204357) (lf 1204357)) (lf 15906349229) (lf 132506252353737) (lf 69826438225983)) (node (node (lf 95117487743109) (lf 14228111444) (lf 95117487743109) (lf 95117487743109)) (lf 12752142502) (lf 123709890928845) (lf 3309867)) (node (lf 87421711769747) (lf 46734412161093) (lf 1892455) (lf 3514795)) (node (lf 125905424130181) (lf 1679437) (lf 132507192058063) (lf 125354526933016))) (node (node (node (lf 11074117765) (lf 109963242962996) (lf 11074117765) (lf 11074117765)) (lf 11745419407) (lf 14765695186) (lf 3293443)) (node (node (lf 10035389090457605750792) (lf 138553498501216) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 16845889723) (lf 53332690001999) (lf 3408193)) (node (lf 103914386186381) (lf 125907840311429) (lf 62129454227497) (lf 3408241)) (node (lf 15503532199) (lf 1695823) (lf 141303419363537) (lf 123155772080156))) (node (node (node (lf 13356032135) (lf 14362894422) (lf 13356032135) (lf 13356032135)) (lf 62125695639569) (lf 1558297154291458074) (lf 3522833)) (node (node (lf 5704458259) (lf 16108052592) (lf 5704458259) (lf 5704458259)) (lf 103916399665309) (lf 122609976598687) (lf 3539273)) (node (lf 999887088878043278) (lf 127008023109831) (lf 62129722662989) (lf 3391869)) (node (lf 101716168319113) (lf 13893165199) (lf 1040487) (lf 126454441230366))) (node (node (node (lf 110512261111943) (lf 125357748158536) (lf 110512261111943) (lf 110512261111943)) (lf 1482805) (lf 68725987057749) (lf 3522847)) (node (lf 17044108140551) (lf 12819325087) (lf 1153045214564843680) (lf 3490133)) (node (lf 1351843) (lf 936859236700815496) (lf 130307497500845) (lf 126453501706256)) (node (lf 1532067) (lf 62127843385361) (lf 208915598770268) (lf 15033172003)))) (node (node (node (node (lf 1335431) (lf 117659019165736) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 8855446076609906966672) (lf 141304224686305)) (node (node (lf 112710479093893) (lf 14362173526) (lf 112710479093893) (lf 112710479093893)) (lf 12416524441) (lf 123709890863261) (lf 3391797)) (node (lf 120407060603027) (lf 55530236715013) (lf 130857387704486) (lf 3457381)) (node (lf 125906229436549) (lf 6241755205) (lf 1080995317913600174) (lf 131951596797976))) (node (node (node (lf 1105927) (lf 125356405981236) (lf 1105927) (lf 1105927)) (lf 16040452239) (lf 1761367) (lf 3416479)) (node (node (lf 7674566190327676371080) (lf 15772450916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1548349) (lf 53332689936415) (lf 3522881)) (node (lf 990895282651873420) (lf 8412670170696942895236) (lf 66528037642313) (lf 3506545)) (node (lf 1384489) (lf 5436465167) (lf 9445818464107209818288) (lf 131951865233436))) (node (node (node (lf 40134925950983) (lf 15435874371) (lf 40134925950983) (lf 40134925950983)) (lf 132503030849681) (lf 14967070931) (lf 3162391)) (node (node (lf 3557007385) (lf 16913358972) (lf 3557007385) (lf 3557007385)) (lf 139100905971885) (lf 53332690051153) (lf 3260747)) (node (lf 88521357631641) (lf 8486430125394151096454) (lf 68726792429645) (lf 3506557)) (node (lf 828759099802157192) (lf 1712209) (lf 25233924200) (lf 138549069316126))) (node (node (node (lf 92919001325701) (lf 136352864600136) (lf 92919001325701) (lf 92919001325701)) (lf 103916265447589) (lf 68725987057693) (lf 3227943)) (node (lf 10256777031044682629126) (lf 175926021685296) (lf 1876069) (lf 3178845)) (node (lf 1351717) (lf 114362699776136) (lf 9298226494919463764140) (lf 85772107743256)) (node (lf 4094042157) (lf 123709085573321) (lf 1711436585126035516) (lf 15435874339)))) (node (node (node (node (lf 873787397950718084) (lf 11275165736) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228243495) (lf 14698602707) (lf 141304157569248)) (node (node (lf 87420906365063) (lf 138552827412566) (lf 87420906365063) (lf 87420906365063)) (lf 1531963) (lf 139103053717661) (lf 3391803)) (node (lf 981886983952621714) (lf 117111747322053) (lf 62129454243941) (lf 3195245)) (node (lf 1368103) (lf 14832771277) (lf 62129856946257) (lf 86871887822876))) (node (node (node (lf 2617434119) (lf 131953475846196) (lf 2617434119) (lf 2617434119)) (lf 62125695688745) (lf 122060220809414) (lf 3547567)) (node (node (lf 1204243) (lf 15301853284) (lf 1204243) (lf 1204243)) (lf 68723570860085) (lf 105784551419033653416149022) (lf 3227973)) (node (lf 10551960965571011592206) (lf 47833655336967) (lf 893035) (lf 3424633)) (node (lf 57727649128457) (lf 7449862223) (lf 2056371) (lf 10603487262))) (node (node (node (lf 40133852274697) (lf 16644595832) (lf 40133852274697) (lf 40133852274697)) (lf 132503030800529) (lf 9224371956933029675162) (lf 3375385)) (node (node (lf 5704687641) (lf 138554572243056) (lf 5704687641) (lf 5704687641)) (lf 1564735) (lf 193520556818512) (lf 3211601)) (node (lf 123705863954585) (lf 12101424440460528091144) (lf 110016824868412175078228012) (lf 3539327)) (node (lf 876591) (lf 62128917192783) (lf 2039992) (lf 12080930868))) (node (node (node (lf 110511187435657) (lf 123159530176596) (lf 110511187435657) (lf 110511187435657)) (lf 103366241173668) (lf 105181121531399715726917660) (lf 3424553)) (node (lf 101165808427144) (lf 21475328048) (lf 1603340847951945764) (lf 3162463)) (node (lf 55528088969221) (lf 12175328519692063703106) (lf 62129856897071) (lf 92369177608216)) (node (lf 7315365933) (lf 123709085573265) (lf 141304224653533) (lf 16107044899))))) (node (node (node (node (node (lf 548869) (lf 16912769148) (lf 548869) (lf 548869)) (lf 11611185293) (lf 132506252353741) (lf 1153060609606779068)) (node (node (lf 1155085) (lf 131955623329876) (lf 1155085) (lf 1155085)) (lf 12752191666) (lf 139103053766869) (lf 3195179)) (node (lf 101165808427144) (lf 1728707) (lf 125909249589412) (lf 3440993)) (node (lf 125905692598437) (lf 1794255) (lf 69826438094895) (lf 116558433779736))) (node (node (node (lf 9463472261) (lf 11275321384) (lf 9463472261) (lf 9463472261)) (lf 11879702671) (lf 6241820741) (lf 3227907)) (node (node (lf 927837190414786694) (lf 15772418144) (lf 927837190414786694) (lf 927837190414786694)) (lf 12685107355) (lf 53332690034775) (lf 3277119)) (node (lf 6241361933) (lf 125907571875973) (lf 66527500754985) (lf 3285391)) (node (lf 11745435815) (lf 15906611405) (lf 13577312605488242360368) (lf 109961632350236))) (node (node (node (lf 13355786375) (lf 14227767363) (lf 13355786375) (lf 13355786375)) (lf 7583703085) (lf 1794139) (lf 3440913)) (node (node (lf 115460667555987) (lf 138553901154406) (lf 115460667555987) (lf 115460667555987)) (lf 8389107757) (lf 123710025162911) (lf 3424585)) (node (lf 122606352326811) (lf 127008023060679) (lf 2056427) (lf 3187075)) (node (lf 10920940892388331913224) (lf 14027448463) (lf 1040505) (lf 117658348077086))) (node (node (node (lf 110510650499207) (lf 116561655005256) (lf 110510650499207) (lf 110510650499207)) (lf 1532083) (lf 68725718605909) (lf 3522841)) (node (lf 10182981059645553131524) (lf 8523341855) (lf 1013431976714698912) (lf 3391829)) (node (lf 1335331) (lf 110514274869385) (lf 139104396091565) (lf 117657408552976)) (node (lf 1925293) (lf 53331750395921) (lf 1135045110511911098) (lf 14228414548)))) (node (node (node (node (lf 1335429) (lf 11274838056) (lf 1335429) (lf 1335429)) (lf 15906218125) (lf 132505178546321) (lf 1720444884026638398)) (node (node (lf 95118293082253) (lf 123159664394326) (lf 95118293082253) (lf 95118293082253)) (lf 12416622761) (lf 139103322218709) (lf 3326251)) (node (lf 102815008792731) (lf 55530505183301) (lf 127008828350631) (lf 3539297)) (node (lf 99517413499013) (lf 5436448837) (lf 132507192058031) (lf 126454038577176))) (node (node (node (lf 13221601413) (lf 116560312827956) (lf 13221601413) (lf 13221601413)) (lf 16040452263) (lf 14295908548) (lf 3318163)) (node (node (lf 10035389090457605734408) (lf 15033417824) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12550824091) (lf 69825498701911) (lf 3440961)) (node (lf 846764701413228684) (lf 125908377182341) (lf 66527500738633) (lf 3441009)) (node (lf 15503581351) (lf 5436465223) (lf 141303419347121) (lf 125354795368476))) (node (node (node (lf 1122313) (lf 15033983072) (lf 1122313) (lf 1122313)) (lf 7583703057) (lf 14967087323) (lf 3178773)) (node (node (lf 3557007379) (lf 16643981419) (lf 3557007379) (lf 3557007379)) (lf 139100906021045) (lf 1008928926708973774) (lf 3162443)) (node (lf 999903581619609754) (lf 127007486173319) (lf 62129722662957) (lf 3416479)) (node (lf 792726454291169416) (lf 16040845519) (lf 1040471) (lf 10604077086))) (node (node (node (lf 84122371432581) (lf 126457259802696) (lf 84122371432581) (lf 84122371432581)) (lf 4094074917) (lf 53332555767837) (lf 3178789)) (node (lf 47830836387863) (lf 12819226783) (lf 1153045214430625952) (lf 3539285)) (node (lf 1368227) (lf 936859236700815496) (lf 139104127393965) (lf 136349106503696)) (node (lf 1053944579064430754) (lf 62128917192721) (lf 208915598770236) (lf 15033720928)))) (node (node (node (node (lf 1597575) (lf 123156577386536) (lf 1597575) (lf 1597575)) (lf 4228259887) (lf 14430150867) (lf 141303956250849)) (node (node (lf 112711552966797) (lf 15772336214) (lf 112711552966797) (lf 112711552966797)) (lf 16711622825) (lf 139103322218653) (lf 3424565)) (node (lf 102815008776339) (lf 55531042086981) (lf 127008761233574) (lf 3506533)) (node (lf 6641602578041397330052) (lf 7315497029) (lf 1076488969238724782) (lf 136349643374616))) (node (node (node (lf 2617319431) (lf 126455917625396) (lf 2617319431) (lf 2617319431)) (lf 8781505959783715618958) (lf 52232641372183) (lf 3449251)) (node (node (lf 7674638256168252850316) (lf 131956697071716) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094124085) (lf 69825498701855) (lf 3547567)) (node (lf 990895282853224588) (lf 8412670172895966150788) (lf 66528037642281) (lf 3539313)) (node (lf 26940786663433) (lf 6375989319) (lf 1153054011597390000) (lf 136349911810076))) (node (node (node (lf 22541666164741) (lf 15436636262) (lf 22541666164741) (lf 22541666164741)) (lf 97318390276241) (lf 16846151899) (lf 3227927)) (node (node (lf 5704491033) (lf 1032299) (lf 5704491033) (lf 5704491033)) (lf 139100905971869) (lf 1585320401457348688) (lf 3293515)) (node (lf 88521357631633) (lf 8486466157489704943750) (lf 68726792429613) (lf 3539325)) (node (lf 385069) (lf 53331750412361) (lf 2097401) (lf 10604232734))) (node (node (node (lf 110511187370117) (lf 138551887888456) (lf 110511187370117) (lf 110511187370117)) (lf 846777897163571364) (lf 68725718556749) (lf 3260711)) (node (lf 1253401) (lf 21475344444) (lf 59930430971941) (lf 3244381)) (node (lf 29140078370853) (lf 647245) (lf 1957999) (lf 86871619387416)) (node (lf 7315267629) (lf 132505178595529) (lf 141304224768237) (lf 15436374118)))) (node (node (node (node (lf 1089541) (lf 15771959336) (lf 1089541) (lf 1089541)) (lf 7449468967) (lf 14430134419) (lf 141303889133792)) (node (node (lf 96216999387271) (lf 14362329174) (lf 96216999387271) (lf 96216999387271)) (lf 4228358203) (lf 139103053652125) (lf 3178813)) (node (lf 1286173) (lf 125907840344261) (lf 57731273498665) (lf 3244397)) (node (lf 25841275035655) (lf 15906513101) (lf 62129856913489) (lf 10940022812))) (node (node (node (lf 4764917767) (lf 136351522422836) (lf 4764917767) (lf 4764917767)) (lf 3288719377) (lf 14899929298) (lf 3383707)) (node (node (lf 188435) (lf 15435915366) (lf 188435) (lf 188435)) (lf 4094074925) (lf 105785658223678075989245982) (lf 3342661)) (node (lf 10551960982613777399830) (lf 98531217821735768159698950) (lf 909419) (lf 3449251)) (node (lf 10920688686960707141640) (lf 7449731087) (lf 1859795) (lf 92369580261406))) (node (node (node (lf 40134926016521) (lf 16912449603) (lf 40134926016521) (lf 40134926016521)) (lf 1080961229026328744) (lf 1810525) (lf 3408153)) (node (node (lf 3557007365) (lf 16107159664) (lf 3557007365) (lf 3557007365)) (lf 4228341791) (lf 193520556802128) (lf 3244369)) (node (lf 88521223381137) (lf 12101532526851584983048) (lf 139104396091621) (lf 83572547584016)) (node (lf 876603) (lf 53331750412305) (lf 17181909176) (lf 1597475))) (node (node (node (lf 110512261243017) (lf 125358553464916) (lf 110512261243017) (lf 110512261243017)) (lf 103366442524836) (lf 105181121517887267174711324) (lf 3457321)) (node (lf 10738671752) (lf 565315) (lf 1603338648727093284) (lf 3211615)) (node (lf 88255274378863047984037892) (lf 1695949) (lf 69826572574799) (lf 98966247473176)) (node (lf 11879686309) (lf 132505178595473) (lf 141304224653501) (lf 16107462768))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1032227) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218149) (lf 123709085556881) (lf 1139548160517701820)) (node (node (lf 9887797121271134789636) (lf 136353669906516) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12349489318) (lf 121510733455517) (lf 3244331)) (node (lf 1269787) (lf 1859779) (lf 1062975421309026468) (lf 3473761)) (node (lf 99517145063557) (lf 1794243) (lf 110620845065368920025317422) (lf 117657945423896))) (node (node (node (lf 11074084997) (lf 12080144436) (lf 11074084997) (lf 11074084997)) (lf 16040468655) (lf 186923151433796) (lf 3252619)) (node (node (lf 927837191354310790) (lf 131956428636256) (lf 927837191354310790) (lf 927837191354310790)) (lf 16845873339) (lf 69825498701915) (lf 3350935)) (node (lf 6241624093) (lf 125908377247941) (lf 57731273269289) (lf 3342703)) (node (lf 127005338443943) (lf 15906480269) (lf 13577312604388730732592) (lf 116558702215196))) (node (node (node (lf 11208351879) (lf 14228676692) (lf 11208351879) (lf 11208351879)) (lf 3288670225) (lf 6376104027) (lf 3457297)) (node (node (lf 1946361875) (lf 15436071014) (lf 1946361875) (lf 1946361875)) (lf 8389107741) (lf 123710025097375) (lf 3457353)) (node (lf 122606218076303) (lf 118210990497927) (lf 1941613) (lf 3219847)) (node (lf 101716168335525) (lf 14966972615) (lf 991335) (lf 123155906297886))) (node (node (node (lf 92919001325703) (lf 117661166649416) (lf 92919001325703) (lf 92919001325703)) (lf 1466515) (lf 68725718605853) (lf 3326235)) (node (lf 17044108140563) (lf 69823216607263) (lf 1153045214564941984) (lf 3424597)) (node (lf 303139) (lf 114912455614601) (lf 139104127590605) (lf 123154966773776)) (node (lf 1433763) (lf 62128917192777) (lf 2072701) (lf 14362001443)))) (node (node (node (node (lf 1597573) (lf 109962437656616) (lf 1597573) (lf 1597573)) (lf 8707709976289488437388) (lf 8855446076609906966728) (lf 141304224751857)) (node (node (lf 112710479126669) (lf 125358687682646) (lf 112710479126669) (lf 112710479126669)) (lf 12416622745) (lf 123709890928797) (lf 3178801)) (node (lf 120407194837147) (lf 55531042054213) (lf 131407143297191) (lf 3391845)) (node (lf 125906229502117) (lf 6241787981) (lf 131407143362735) (lf 10201423896))) (node (node (node (lf 13221798021) (lf 117659824472116) (lf 13221798021) (lf 13221798021)) (lf 12819226767) (lf 120960574963908) (lf 3326211)) (node (node (lf 97316511015053) (lf 126459138850916) (lf 97316511015053) (lf 97316511015053)) (lf 16845856923) (lf 53332690001951) (lf 3473729)) (node (lf 990879889489084556) (lf 7822338331541218279556) (lf 66527500738601) (lf 3457393)) (node (lf 15503515783) (lf 6376005711) (lf 1153054011731837136) (lf 126454307012636))) (node (node (node (lf 22541666164743) (lf 15301640259) (lf 22541666164743) (lf 22541666164743)) (lf 91882494582086001678942224) (lf 14832853203) (lf 3277077)) (node (node (lf 5704687635) (lf 16644923512) (lf 5704687635) (lf 5704687635)) (lf 139100906021021) (lf 1008928926708908190) (lf 3195211)) (node (lf 999903581619609742) (lf 127008023044231) (lf 68727060930637) (lf 3441021)) (node (lf 828755251310133384) (lf 16040714383) (lf 843863) (lf 131951999451166))) (node (node (node (lf 92918464454789) (lf 13422649416) (lf 92918464454789) (lf 92918464454789)) (lf 169328817643556) (lf 68725987057741) (lf 3227941)) (node (lf 47830433718279) (lf 105015844126878) (lf 15504023779) (lf 3359063)) (node (lf 1466531) (lf 110514207752328) (lf 8855504637150434525356) (lf 138548129792016)) (node (lf 1417261) (lf 101553901283135817486237712) (lf 208915598639164) (lf 15301640227)))) (node (node (node (node (lf 1335443) (lf 125355600674856) (lf 1335443) (lf 1335443)) (lf 3288719375) (lf 14698586323) (lf 141304157634800)) (node (node (lf 9961593105863934074886) (lf 131955757547606) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16711622809) (lf 139103053717709) (lf 3473717)) (node (lf 981886983952629915) (lf 55531042021381) (lf 130857387475110) (lf 3539301)) (node (lf 8412490009117514285188) (lf 7315628109) (lf 1974385) (lf 138548666662936))) (node (node (node (lf 4764803079) (lf 12080472116) (lf 4764803079) (lf 4764803079)) (lf 1450033) (lf 1540282755446259734) (lf 3482023)) (node (node (lf 7674638256168252850312) (lf 136354743648356) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094124061) (lf 69825364451359) (lf 3178821)) (node (lf 1302559) (lf 1630279) (lf 62129453998121) (lf 3252619)) (node (lf 26940786647049) (lf 7449731143) (lf 2056419) (lf 138548935098396))) (node (node (node (lf 40133852209157) (lf 16107724912) (lf 40133852209157) (lf 40133852209157)) (lf 132503030833321) (lf 14967070875) (lf 3277079)) (node (node (lf 3556974597) (lf 1925246) (lf 3556974597) (lf 3556974597)) (lf 139100905906333) (lf 193520556818524) (lf 3342667)) (node (lf 123705863954589) (lf 1646665) (lf 110016382146554406048989228) (lf 3359103)) (node (lf 483373) (lf 62127843434569) (lf 17181909176) (lf 11274616867))) (node (node (node (lf 110512261111941) (lf 13422805064) (lf 110512261111941) (lf 110512261111941)) (lf 103366442524850) (lf 68725718556701) (lf 3326247)) (node (lf 1677910025) (lf 175926021685296) (lf 59930162274341) (lf 3277149)) (node (lf 55528357437477) (lf 745551) (lf 69826572574823) (lf 10200834072)) (node (lf 4094009381) (lf 114912858284177) (lf 141304224768221) (lf 1925155)))) (node (node (node (node (lf 73733) (lf 131952670539816) (lf 73733) (lf 73733)) (lf 7449600047) (lf 14698569875) (lf 3162371)) (node (node (lf 96217938927759) (lf 125359358771296) (lf 96217938927759) (lf 96217938927759)) (lf 4094124059) (lf 9298167940976811344076) (lf 3277117)) (node (lf 4093878299) (lf 112713432342661) (lf 62129454243913) (lf 3309933)) (node (lf 56628003282983) (lf 14832738501) (lf 13577312605488510992464) (lf 92369446043676))) (node (node (node (lf 4765048839) (lf 138550545711156) (lf 4765048839) (lf 4765048839)) (lf 7583703087) (lf 14430126278) (lf 3178765)) (node (node (lf 221203) (lf 15772467302) (lf 221203) (lf 221203)) (lf 4094074909) (lf 123710025195735) (lf 3211591)) (node (lf 10551960982613777399822) (lf 118211393167559) (lf 1941739) (lf 3473785)) (node (lf 10920940892388331929636) (lf 14027448519) (lf 1859763) (lf 98966650126366))) (node (node (node (lf 40134926082057) (lf 16913031292) (lf 40134926082057) (lf 40134926082057)) (lf 1482931) (lf 53332555817045) (lf 3424537)) (node (node (lf 5704687645) (lf 138555109113976) (lf 5704687645) (lf 5704687645)) (lf 8523341883) (lf 123710025212065) (lf 3260753)) (node (lf 123705863938201) (lf 12101532530700077023240) (lf 132507057823949) (lf 86871082516496)) (node (lf 10994736881380318609442) (lf 53331750395977) (lf 16980599003) (lf 1597603))) (node (node (node (lf 6198790635083801870468) (lf 126458065109076) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12416606375) (lf 123709890978005) (lf 3506473)) (node (lf 12349341849) (lf 581699) (lf 13134568226422339960868) (lf 3318163)) (node (lf 88255274414894044026257412) (lf 1679555) (lf 69826572574767) (lf 10201096216)) (node (lf 12685025453) (lf 123709085556937) (lf 139104127525053) (lf 16643981347))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x239632f873d0e09 0x239e0c682d104f9 0x4b2474c25f0509 0x17aa475c203040a) (w 0x1c3a476c6350e9e 0x1bbc21b470f8e9a 0x23be07c865b0c7a 0x1d2a478c4af086d)) (q (w 0x23d638188f38e9a 0x144a47bc4d70bd6 0x105c21548f98b7e 0x4d4152811a91f7) (w 0x1d643ab48fd825e 0x130c19f844091ff 0x240e191842c9203 0x19d2478c0ed11e1))) (q (q (w 0x1d3435546758e4a 0x241e3a386ce920b 0x404c837b0c82 0x1d643804005800a) (w 0x242626d87570133 0x1b9234ac73d0d29 0x264377490b8e9a 0x24360d585148133)) (q (w 0x1ac4487c70b0e11 0x1a4a489c4db1223 0xd1421f4915920a 0x2466262843c922f) (w 0x110248dc31b0851 0x1d64354491d868e 0x248618d8430923f 0x1822491c1530295)))) (q (q (q (w 0x18b432c49258aba 0x1a2c37f86d48c5b 0x6a32cc1df06f6 0x18c43464927868e) (w 0x1054215468d83be 0x24ae16a86049253 0x7b2496c5cd11c1 0x1cdc32a492f8bc2)) (q (w 0x24c624d842a8cab 0x24ce24384990711 0xdc249ac1530fa1 0x7b249bc36f0732) (w 0x1d34349493983fa 0x200442d801a9277 0x24f61a3843e90b7 0xbea3abc91f0ead))) (q (q (w 0x1c2c375491f922a 0x249e18189268dd7 0x24fe0b5816d039d 0x1cea4a0c5470c11) (w 0x11024a1c6ad0e7a 0x17041434945898a 0x252624884e2928f 0x77a4a5c4890711)) (q (w 0xe7c1c4468b8d16 0x44c22d494d889a 0x5bc143494f883e 0xd04433495182da) (w 0x105421e49538696 0x1a5634a874e92ab 0x17ba499c9330855 0xe7c21649578d2a))))) (q (q (q (q (w 0x256e069882e92b3 0x256a228c4510b85 0x24824adc5db0522 0x105c1c489218932) (w 0x256c3d4895d9266 0x1ee03d80fc92b7 0x255e160895704dd 0x2536216894d0855)) (q (w 0x1df24afc50310f9 0x1e2a4b0c2970522 0x6ac3bd49638a06 0x2416482874a92cb) (w 0x1d3433c496785ea 0x14ac13781bf0d26 0x9ba4b4c1790492 0x1cf435646958d2a))) (q (q (w 0x17dc215496b8cf6 0xc8428245f78b86 0x25be2f185c292db 0x1e624b8c2910bb5) (w 0xd143c389738b9a 0x105422a843c92eb 0x25dc13f85c292ef 0x1e1c1a584150712)) (q (w 0x1e44286830312e6 0x1e444a649798bb6 0x105421e841506fa 0xc0c4bc837d06a2) (w 0x24ca4bcc9750096 0x12c1818351082a 0x1dcc15f82fa9267 0xbe24bdc14f02aa)))) (q (q (q (w 0x25ec3ba897d85ca 0x5e42a3896292f7 0x1cbc0df85a702e6 0x1abc31a86370cf6) (w 0x1cf436249638d5a 0xd7c4c0c70512ff 0x1744c2c4db1307 0x1a1c39b8624930f)) (q (w 0x14043c54989800e 0x141410385709317 0x81c0e9498d8a02 0x7b24c7c5710402) (w 0x1cf433d499185a6 0x265622e842e9327 0x1e1a4c8c2cd1321 0x151c2f649978b9a))) (q (q (w 0x18cc3a585ee9333 0x267647a85ee9337 0xcb44c6499f89ba 0x268e160826e9343) (w 0x262a4d2c25f04f1 0x262e184830f0a8e 0x97c3be896312f5 0x2594124819b0506)) (q (w 0x1dca4b1c3e70a1a 0x1174236845b021e 0x1dd431a870509ba 0x261c1af84b50d8a) (w 0x1d740d5877b00ba 0x25e43c2833712c6 0x183c3c983e70f32 0xe2420d85df0b86)))))) (q (q (q (q (q (w 0x1e1c18187910696 0x116a4b1c50d12e6 0x259222dc10f0912 0x183c3c989630a6e) (w 0xd644c585a692c7 0x6ac3bd85370492 0x18dc362872f12cb 0xcdc38287070c6a)) (q (w 0x25ee3c983e70a1a 0x1e2c4c5c5670a01 0x140a4d3c309061e 0x17842e149a98ace) (w 0x182c26d49ab84d2 0x16944d7c2f9135b 0x18d435687050e5a 0x14dc12483590d8a))) (q (q (w 0x258c4d381ab0ef6 0x25e43c2850d066e 0x183c3c983e70f32 0xb3c16b81ec92c7) (w 0x252a4d3c135059f 0x269e4d3894b893a 0xe2400d85df129d 0x252c4d3808f0112)) (q (w 0x11b44bd84dc929f 0x253a4bdc79307ce 0x29c4bd877302aa 0xc0c4b1822b014a) (w 0x1e143c8804b02da 0x25cc3c3834b12f2 0x5e427e494f8c1e 0x18be318862e92c7)))) (q (q (q (w 0x186a318c2630189 0x1b94213497b89a2 0x26ce36189b18c66 0x9dc175820303d9) (w 0x26d612f88e904f2 0x25844dbc25f04ed 0x26e615982c10efa 0x178c4ddc2650b85)) (q (w 0xe240f685e38836 0x1e2c280855f0ac2 0x109c3c88309061e 0x17bc3a786350dce) (w 0x5b418189bd9372 0x11ac3c3834b0a1a 0x1e5c4b989790f0a 0x253c4bd81ad129e))) (q (q (w 0x25ee0bc81be929f 0x9940f649bf8a56 0x25d64ba87829383 0x6b44de494f929e) (w 0x17343c383450f06 0x183c3cc879708d6 0x1e14286816d0606 0x26f64a783c712f2)) (q (w 0x1e14286833712c9 0x1c1431a86c512f2 0x135438386370e5e 0x128c4de879307ce) (w 0x269a31bc975129e 0x133c3ae808f02aa 0x14dc2ef89870712 0x6b413f877b0b86))))) (q (q (q (q (w 0x1e0c2ed83e70356 0xcdc18183450872 0xf1c251879102da 0x11b43b989bd0f26) (w 0x253c31b846b0f2e 0x25e43c284d10a1a 0x170a31bc799132e 0x15b40f6475d8bbe)) (q (w 0x18142ef85e10712 0x1e464a582cf0c12 0x17524a7c8f509b9 0x1b9c21346378c6e) (w 0x25962f7874f0c6a 0x25d60bc853109f9 0xbd24b3c9670bdd 0xf9c26e4915922a))) (q (q (w 0x261e4ce84d692f3 0x269e3e788f1112d 0x26f6478809909ad 0xbec4e1c9050bd9) (w 0x9240e149c58582 0xd7c36486390cfe 0x17c4e3c53707ce 0x272e38586c89393)) (q (w 0x273e1af89cd8cfe 0x702332c63b0cc9 0x109a4e7c531139e 0x3543d049d1861e) (w 0x1896312800693a7 0x36c31b46278c4e 0x205c4e488b493ab 0x2766298835c93af)))) (q (q (q (w 0x14c44d9c9b306b9 0x78c2f249db80be 0x277e086814c93bb 0x17ba4f0c5cd105d) (w 0xe6419749e38566 0x279628185b1005e 0xe244b7c41b12dd 0x14fc2b0855f03da)) (q (w 0x27964f2850093cf 0x5b40d6827f13ce 0xbc0ca49e98846 0x140c280829103fa) (w 0x186c0b689e90b5a 0x27624f4c4d10bce 0x20ac41989d980be 0x1d3c2f782c11016))) (q (q (w 0x1b9c31986350d86 0x20ca372c4270dca 0x1b944f5c82b061e 0xa4423580db066e) (w 0x1434287830313d2 0x175431b834b068a 0x270414246e58356 0x279a4e0c16d035a)) (q (w 0x5b40d689c10506 0x170a141c53f0ac2 0x7b44e082650556 0x1a02155c1ad02da) (w 0x98c00d46818c76 0x1b9637285da9383 0xd7a4f4c53706b9 0x17c4f6c3e70a6e))))))) (q (q (q (q (q (q (w 0x27c608681ec93df 0x77a31dc63b0d31 0xa444d249899312 0x27d64c084dc93e7) (w 0x271e02f89c71075 0xd624fbc0db1015 0x1a1c0ef49f987ce 0x1b9e47686e68d0f)) (q (w 0xd74476c5311169 0xdea4fdc05f13da 0xb2c0f649fd8da2 0x61c4e042cb85a2) (w 0x17ca4e0c27d04ee 0x1cc439749ff920a 0x169c500c7070e5f 0x26041ac4a0389ba))) (q (q (w 0xf9c187852909ba 0xc3c2948358940b 0x238c30788dc940f 0x282450288769413) (w 0x281619b85d51176 0xb5449585bb04f5 0x36c0b988411417 0x1b2431c867f0382)) (q (w 0x209402f853106ba 0x1ee41878791034e 0xc0c47188d71176 0x11740cd816d066e) (w 0xd2c1a2887708da 0x210414c89c08c73 0x69c167829981b6 0x238c46b87b9104a)))) (q (q (q (w 0x5b419b83031392 0x21dc504804b0336 0xd14502846d0c72 0x7b420e89aa8c73) (w 0x1b260c581850036 0x1b2428185fd0531 0x21dc4e48825034e 0xcdc1818a0911ae)) (q (w 0x1434025819b02da 0x175431c88e3068a 0x18e612489be8533 0x203c438882b10d6) (w 0x281c4fd881e8d93 0x1b1436489d7061e 0x136c38286350cf6 0x1b2c34081c08d93))) (q (q (w 0x271a4d5c9fb0a62 0x20aa4dfc9f701b6 0xa444df89c181b6 0xcdc0cd8345038e) (w 0x71e2ea860f0c6e 0x26aa041c0270105 0x26ae02f89d7061e 0x17520e3c1c70bb5)) (q (w 0x1cc436349bf8c1e 0x274a4e3c6610d8f 0x260426d49d381b6 0x2816044813493f7) (w 0x28364e480d50f3d 0x1ef2507c6ad05f1 0x7b425a82b1021a 0xe244d4856d0d92))))) (q (q (q (q (w 0xcdc2dc841b0c0e 0xb3c181894b0b2e 0x140c364456d903a 0x10f42e184a30bea) (w 0xa44140827f0ada 0xc0c0d685db0f22 0xf9c2cb834b02da 0x20742868345141a)) (q (w 0xa6419b819b1392 0x6ac0e386370dca 0x15b614888e88533 0x2702364c5690a05) (w 0xa641a286370ada 0xa6414085da8533 0xd144df88708533 0x275c0bc89aa8f23))) (q (q (w 0x20ec1c489a91297 0x183c14888cb103e 0xc0c20d85d50bb6 0x140c4a549a9866e) (w 0x207c41d85c30bea 0x176c307829104fe 0xcdc4d4819b0baa 0x1e441a5850d0336)) (q (w 0x18dc0e381ab0532 0xa66485865c838f 0x187e310861f000d 0x176c14880db107d) (w 0x71e31b86e5038e 0x97c14882cb04ed 0x226c2e688e28c43 0x19f6398867c8dcb)))) (q (q (q (w 0xb6c2b647918cc2 0x252e25789bc8adb 0x26a617d899b0d55 0x18844d5c0d50f71) (w 0x5b446b8841035a 0x18824dec0db0b9a 0x3543d4816d035a 0x26f444a89d5105e)) (q (w 0x197a0e3c1c70c6e 0x197e35686218e7a 0x20bc4dec5cd1081 0x27562e687b89383) (w 0x23724ebc1730379 0x1f52506c8970b9a 0x27b2478c89d11e2 0x1f524f6c3e713f6))) (q (q (w 0x173441249fb8b9a 0x284e2e6888a9423 0x21e24e7c179139d 0x21941a28a158b9a) (w 0xcdc0d588111392 0x183c442888b0336 0x285e31b81c70baa 0x219a50cc45d0855)) (q (w 0x204c4e4895312b6 0xcdc1818895112e 0x6ac4aa895b8336 0x204c4e488669437) (w 0x10e42fb4a1d912e 0xcdc2e68a1b143a 0x285c307850d0336 0x9fc0d586370baa)))))) (q (q (q (q (q (w 0x17344ad44398bb6 0x183c0d58439068a 0x10e631b85d5142e 0x19b22fbc3e7112d) (w 0x34c3dc466d8e8a 0x21dc1a0895d12b7 0x235c0d588251392 0xc0c21c8a091082)) (q (w 0x179c31b819b066e 0x10e64b88a170baa 0x1412508ca111025 0x197c07c4a17865a) (w 0x286e4b581bc8cbf 0x17b24afc17312bd 0x9244e24a1d8582 0x28860e38a12943f))) (q (q (w 0x288e43283371391 0x27941e989cf10f9 0x219419b83030b62 0x5e429881c0939f) (w 0xa0c13f89e693cb 0x18cc33c89e510fa 0x5b42a385ed0e96 0x6b4160805f0336)) (q (w 0x27944af81bc8507 0xbec35686350cf6 0xb0414189cf046e 0xc0c02f8a23110a) (w 0x18dc286850f0336 0x10e44448971105a 0x21e41a288650696 0x2042141c1c71442)))) (q (q (q (w 0x71e0e382830356 0xd42141c5cd1135 0x2576025830312ba 0x24ca4afc08d0169) (w 0x254a499c95d068a 0x136a2fbc34b0bee 0x1f0204cc4370132 0xcdc2fb83e71296)) (q (w 0x17de4e380f8886f 0x10c24a5c2590169 0xa0c50449c7865a 0xcdc1a088751392) (w 0x6ac41186370336 0x34c3db42838872 0x71c14189c99266 0xa0e21c88d30c6e))) (q (q (w 0x234c141834b1391 0xa0e31b81c70872 0x10f42e185451299 0xd2c20a85db04fe) (w 0x25360e3850d0606 0x13361e384550999 0x25744e4c9d50f51 0x2774155495d8a8a)) (q (w 0x15ca155c5b90a8a 0x15142d885e503c6 0x273e0b9826e8ae7 0xcb415780c50035) (w 0x16e42a285730bca 0x10dc4d345738b76 0x53a21bc341066e 0x15cc21b81510252))))) (q (q (q (q (w 0x1c0c17d84dd046e 0x18f431986ef0d56 0x12842f787490e96 0xa04215842d08ba) (w 0xe141e583bf0556 0x16e4266895d06fa 0x12c0b684d10606 0x71c21c850d0a1e)) (q (w 0x253414182c10c6e 0x5cc282888e8253 0x1a4c33d826f13ca 0x1aac35686330c6a) (w 0x1f1402f82e505ea 0x14340cd89531026 0x1bbc47885cd0582 0x16c2155c1ab066e))) (q (q (w 0x1d2417d82371332 0xaac31e84378d52 0xaae1df82c10a1e 0x1dc221bc2c1086d) (w 0xb6c123814f02aa 0x1402266c2f505f6 0x19ec4f288bb1332 0x1ab43a6873d0e96)) (q (w 0x15ce02f82c10d56 0x23c42b984cd12b5 0xb040cd882510ee 0x10de21b87590dde) (w 0x1d943d48155029d 0xf1c12380d30556 0x186c31b834b0796 0x204c14184d10872)))) (q (q (q (w 0xbd417d82db0b9a 0x10e430d84370582 0xf2c1a5834109a2 0x143c31b83c7077e) (w 0xaae14183370a1a 0x2792266c5cd1025 0x219c447857380be 0x151c28084cd0b9a)) (q (w 0x1cf43a5867b0bda 0xaac35586ad0e9a 0xcdc0cd861b086e 0x10e4268850f0a1a) (w 0xd2c1e583bf078e 0xa0c16086370682 0x204c25688248557 0x254c2568876886f))) (q (q (w 0x6e413744cd8682 0x10dc266805f06ba 0x17cc3aa86b50d32 0x8dc30d85b10a8e) (w 0x1b0c38182fb09ae 0x134428783370d56 0x18dc1a583bf0872 0xaac18482830582)) (q (w 0x6e614182c11336 0x10de20c82670b85 0x17c4ec89cd13c9 0x3a40778624899b) (w 0x12b436888ef0e6e 0x213c458888f06f6 0x17c26688bb0fde 0x254c2e68876899b)))))))) (q (q (q (q (q (q (q (w 0x133450846258682 0x6c196801d0c4a 0x11bc2308129086e 0xaac18481b908e6) (w 0xcdc0b6819b0506 0x71c286804b0606 0x4a631b834b0756 0x27020dcc10b0189)) (q (w 0x6ac1a589710252 0x25341a841298baa 0xaae02581290606 0x2102266c2491351) (w 0x151c2f84625895a 0x1d8441d840d0b62 0xbec11b82470492 0x1c2438586b10ea6))) (q (q (w 0x11cc163862509ae 0x20e440589330f42 0x4a44b8850f105e 0xaac2ed8295068a) (w 0x34c31b45f1838e 0xd1449989c90be2 0x4a60e382ab0252 0x4a444a85cd11ad)) (q (w 0x20fa094c2ab068a 0x25c42ea81290506 0x244426e41298872 0xa0e07a8960838f) (w 0x4a4155c2970bb5 0x10e62e6888e8253 0x17aa2f8c91504dd 0xab42e146258a92)))) (q (q (q (w 0x241c37e42ad855e 0x18ce25e82af86f6 0xbea152c2a505b1 0xb044b44635848e) (w 0x18f614185da8c6f 0x1392349c2910bad 0x1ab417d4699898a 0x14dc0e1867b0e7a)) (q (w 0x924160887700be 0x66c46e88e3104a 0x9c2b581948cf7 0xc741b985010a0a) (w 0x36c445456b87fe 0x15ac4c683210da3 0x209431b88bb0cf6 0x235c286816d0336))) (q (q (w 0x238c135861511ba 0x175409488ad0c22 0xe84281450d8356 0xaac3cc456b8a0a) (w 0x1392286c50d0c6f 0x25c4420467b877e 0x10b2286c50d0ddf 0xb1c17d46fd882a)) (q (w 0x1b9e37384268e13 0x17b23a4c549061e 0x17c0e1474b8a92 0x175a483c53711e3) (w 0x13bc28a45d78c2a 0x24ce261843a922b 0x77c0bf866d0d05 0x106c25f843a82ff))))) (q (q (q (q (w 0x253620e843e8cdb 0x1b6c35cc7470d71 0x25a6025828692bb 0x4d24ccc3c90b25) (w 0x160c32c49a7840a 0x13bc28949a98b02 0x275639e872c9393 0x13aa388c73d0e21)) (q (w 0x139a39ec3f90986 0x14624eec4bf0906 0x1cc438949e7866e 0x1b164ea86c48e27) (w 0xa1211ac09f0469 0xc241d44a2185b6 0x1fe03f83709447 0x289629c852510d9))) (q (q (w 0x1452111c2231271 0x16fc13a4939808a 0x18be3178006944f 0x1dc2514c05d06c1) (w 0x53a515c8dd0496 0x26c05b4a2d813e 0x28c615182ee945f 0xa1a519c19304f1)) (q (w 0x28d612f88e90452 0x28c217bc6ab05ed 0xdc2518c8e9146a 0x275439d4a378692) (w 0x27562a489c28e77 0x4d2359c6b50d65 0x7f412e4a398056 0x28d44da8a3084bb)))) (q (q (q (w 0xdc24dac25f04ee 0x12342154a318816 0x157c18e85009477 0x28fe1848030947b) (w 0x19aa520c4ef0a21 0x1724496466b8d6a 0x28c61a48a309487 0x21c2522c94305f1)) (q (w 0x141a523c5390a6a 0x24bc3024a498b6e 0x21d418788b89497 0xac1028196949b) (w 0x15142f24a4f82d6 0x16562a085948a8b 0xd522c8c5410b21 0xc0c1a943558606))) (q (q (w 0x13c618384f086a7 0x10821a8c30306a1 0xc0419a4421860a 0xcbe180832e866b) (w 0xcca198c3010661 0x5b40d843338602 0x164e2a085928363 0x15c22b7c53f0add)) (q (w 0x5ac0cb45718a7e 0x6560b58194832f 0x88a0ccc16b0331 0x15044cc422382d6) (w 0x156e29d855a8bcb 0x155a2acc53b0ab1 0x5a40d145578a76 0xcf617f833c8347)))))) (q (q (q (q (q (w 0x162218cc2fd0631 0x14f42c345898a7a 0x5f60b3817c8b0f 0x176a4ccc291136d) (w 0x14fc4c749b7852a 0x26a629e89a8931f 0x1a315c62b000d 0x18a400346238c46)) (q (w 0x18a634181de800f 0x77a341c68503bd 0x1a6c15041df8d12 0x1a16366837a8543) (w 0xdea344c6cf06f5 0x1b541bd469b8da6 0xdee36b837a8d9b 0x19a2225c6f10895))) (q (q (w 0x1d6422546698eb2 0xa863a682a08897 0x1922323c7310c8d 0x1c2c33146498e16) (w 0x192e35a864a8cc7 0x1bea329c7450ca5 0x1d1431446b58e8a 0x1a163a286848c53)) (q (w 0x188a367c7470e35 0x1d1c34146238e8e 0x1a263a386888d07 0x19ca337c7370cdd) (w 0x1cdc35d46738e6e 0x1b4e39286de8d77 0x77a003c725000d 0x1c9434d41df8e4a)))) (q (q (q (w 0x194637f86508d37 0x1be236ac6ff0dc1 0x1bfc31546d78dfe 0x1b3637f86cc8c57) (w 0x19da333c6a70ccd 0x1a9c35046778d4e 0xe0e1c1801a8d43 0x6a182c3050035)) (q (w 0x1f7400d43018602 0xc0e181801a8d4f 0x6a183c3070035 0xe1c00d437f86fe) (w 0x1b7e428801a870f 0x6a370c8470035 0x218c00d46f190be 0x1bee42b801a8df3))) (q (q (w 0x6a37fc84b0035 0x1e0400d470b90aa 0x1c96426801a8e37 0x6a398c8290035) (w 0x641c4401b8f46 0x1cde3ef83888033 0xe22007c00f0711 0x1fe439b4015802a)) (q (w 0x13c60b884f08713 0xc1a0b2c1650d4d 0x1fc436f430782e2 0x1b7e3f286e08d4f) (w 0x1be2370c8050de1 0x1ff437d46f19012 0x1bee3f486fe8df3 0x1c6a37fc7f50e15))))) (q (q (q (q (w 0x1fb4392470b8ef2 0x1c963ed87308e37 0x13fa00dc79d0035 0x5e4137473182f2) (w 0x1d160348a308e6f 0x1d1e29c852f10d5 0x102c3a6c32106e5 0x1e0649d87368eb3)) (q (w 0x3c00a801910b5 0x1a542f6479d919e 0xbd234ac1790a92 0xe5432c47a39286) (w 0x13ec27e853b03ea 0x22ec1878876872b 0x21dc29688ba8fbb 0x138e1fc84e28fbf))) (q (q (w 0x9ba3fcc8f30e95 0x117426b4829923e 0x212e184842e908f 0xcdc1a289ef10e5) (w 0x214615982fa909b 0x215612489d505f5 0xd8242bca4f0269 0x27d41b0485f87ce)) (q (w 0x152c1f18a0290c7 0x1814100892e8a97 0x6844c4491f8c12 0x1714445419f833e) (w 0x71402680b89287 0x26260d98173149e 0xdea4eac943110d 0x10fa4fac3db07c6)))) (q (q (q (w 0x12a426b4a318b72 0xb24174846314a3 0x1a0c4fa869d0d46 0x294e14e868d0c52) (w 0x29562a6817709f5 0xbea4d6c9ad0b49 0x14f42d04a578492 0x59c0df4a598a76)) (q (w 0x177c1584a5b82d2 0x1e740f6810b04c6 0x26c050809f10b6 0x2dc044808f011a) (w 0x297646788010172 0x177c264841b08b5 0xfdc201879c88b7 0x13402f8a5d10e6))) (q (q (w 0x100e20e80c487ef 0x216a52fc10b04c6 0x2974439807100ca 0x1a9a52ec3d307ce) (w 0x2972530c08914be 0x1cd42d04a5d94be 0x1c3439a89ac94c7 0x195e0038656935b)) (q (w 0x299e01d8a6581e6 0x3e40e180d90196 0x29a63408a5b0cca 0x98c0f6809d0de1) (w 0x9ec46b880904c2 0x2e405b8089011a 0x12c41bd409d9312 0x27d426e84db08d2))))))) (q (q (q (q (q (q (w 0x32c075862e816f 0x199407c8a6901b2 0x174c33e873e9313 0x174a535c7ff14b6) (w 0x1cee4668a590e76 0x29b629a852b116d 0x135a537c45f084d 0x29ce22f8a71894e)) (q (w 0x13742d3845d1281 0x29d622f8a509283 0x189a53bc5c70345 0x262402a804f0196) (w 0xf6c53a89fd13ea 0x5cc13d498987c6 0x13f453dc25f14f3 0x29fe17e884f14fb))) (q (q (w 0xa2a540c25d04f5 0xb6c04e8a810442 0x1f5417c815504be 0x1342e287710f72) (w 0x29fc06a898914d2 0x18744a083d307da 0x1a04387890f0e5e 0x1ce43a0873f0d66)) (q (w 0x174c535873b0e86 0x29b42cb81b309a2 0x1784302409d93aa 0x6b422e8a4a8e77) (w 0x15dc30588c309ae 0x153453188cf1002 0x29cc05b868d03de 0x216446687ff0e1a)))) (q (q (q (w 0x1a0453c81be816f 0xb8c145819b016e 0x2de12f82db05be 0xa2c52e82211501) (w 0x97c2cb81b302aa 0x13ea2a6c3ed0eda 0x211c304854714f2 0x28405a484784be)) (q (w 0x180c24e82010f3a 0x292e04681550c0a 0x29762e583451185 0x7b452585b90886) (w 0x116c2a682eb05da 0x211c25184b50fa2 0x21cc3b680d50f6a 0x25041e983e707da))) (q (q (w 0x1ac4387872f121e 0x2dc17c86ab0d5e 0x165c268861d11c2 0x2de44c88cf1002) (w 0x153616481df0d3d 0x7122a5c4690a95 0x22da34fc99314f2 0x29b44ea809d016e)) (q (w 0x1e003864e813b 0x10f205bc46314e1 0x10ac22e84d70946 0x211e3a0890f082a) (w 0x70c06380d114cd 0x2756340866501f2 0x13e427d817b0631 0x13c063862e9497))))) (q (q (q (q (w 0x1a0452d89d500aa 0x2dc4fa874305ca 0x1cbc52c8741121e 0x1acc17c85d30e7e) (w 0x10544984a638e86 0x29c62e287b894cf 0x6c2531ca630ba5 0x294c1a283470422)) (q (w 0xb6c161843f0516 0x21dc17c82fb04be 0xf9c5338a7114c6 0x9ac268861d1282) (w 0x1acc2f385970366 0x1a0452d8741121e 0x1cfc3978a590e86 0x27420a8a6d0ba6))) (q (q (w 0x298e12f827a94a7 0x1ce43878a7f14a5 0x2272529ca6d0ba6 0x294e5298a718b8a) (w 0x246a540c39f0f39 0x132c3ce4a83892e 0x1f444fa8445087a 0xb0c17182e50d1a)) (q (w 0x1acc17d82f9053a 0x2a1642c88cd0ffe 0x233c278884d087d 0xcfc21f484d882a) (w 0x21342e185df0f3a 0x2a0c3da8a850d96 0x10541f388731262 0x13243ce484d84be)))) (q (q (q (w 0x2a1e21e8a858996 0x136c38686b312f9 0x2a0c5434a89896a 0x1cd44a04a87882a) (w 0x21cc02f89d50e1a 0x2a243e8861d150e 0x23844268a670f6a 0x21643ff8a6d09a2)) (q (w 0x294c04e88990b2e 0x21362e588c2813b 0x25060e284f70b4d 0x294e02f83e706c2) (w 0x174c3a186b305f5 0x2741598a6d1517 0x238452e843e951b 0x21cc06a8887082a))) (q (q (w 0x1cbc45b8a6d14a6 0x1ab4357899312fe 0x2a3444c87b505f6 0x27604e82b305aa) (w 0x2a3602f830f06c1 0x235c00780150de1 0x22403880b8951f 0x28be0328a2e9523)) (q (w 0x3e2549c3e309b9 0x1fba54ac04f01d6 0x3e254bc16709f6 0x92404e4a9980be) (w 0x2a6e2a484f8813b 0x2a7617e884f10ba 0x234254fc46b09b9 0x83a550c53b0bda)))))) (q (q (q (q (q (w 0x3c09a818d074a 0x4343538a6103da 0x26c050809f021e 0x22cc3f8814f029a) (w 0xeec26d420f94be 0x29644fa837b0b4a 0x2240c680308fe3 0x109c37081ed0612)) (q (w 0x53404d809f021a 0x297c0aa804d029e 0x26243b787d314d2 0x135c26e84a307da) (w 0x234c402868114b6 0x1a8452a82c894c3 0x9ac530845f0fe2 0x296406a87b70a96))) (q (q (w 0xbec17c82db053a 0x243c48586b31172 0x1ce43878a9d0e82 0x174c39f872f0e86) (w 0x11ac47986248a97 0x97451f86a68d43 0x2bc112809b084e 0x554026820f029e)) (q (w 0x26243e48a6914be 0x135c25185970366 0x3543d683ed0ed2 0xacc26e868114b6) (w 0x1acc17c82db05f6 0x242c2a5846b0d42 0x1c3c54e8741121e 0x1cbc52c87430e72)))) (q (q (q (w 0x1fc2057c5d30e7e 0x87c34685eb08c2 0x168415c82c507c6 0x152417d82f90b4e) (w 0x2964057888910fa 0x1a04359824914b6 0x1d0448788f30e86 0x1c3c54e873f0e5e)) (q (w 0x29b404e85d30e72 0x83e50c84d6815f 0x71427f80550631 0x97635b8a4a844b) (w 0xf8c2f584610d0a 0x152452985a707b6 0x272c39c88f30e1e 0x29643a186810e82))) (q (q (w 0x152e2e9873f0e5e 0x174a3f8c4cb0881 0x2be53680af108e 0x226c12486a10a95) (w 0x1c3c54e80af111e 0x27453685d30e72 0x2a44517885a815f 0x1a8631288de8a97)) (q (w 0x135c17c860b11c1 0x1acc397890f0b42 0x1a843aa87510ea6 0x1e72305c8df0a92) (w 0x29b430546a18932 0x92404e80af116e 0x211e49488868c17 0x182c4c4c45d08d6))))) (q (q (q (q (w 0x274057889911be 0x2be17e8426813b 0x7040b4803b0c3d 0x36406584f701f2) (w 0x1b541f7842700b2 0xebc2ac87190e3e 0x2bc26e84d70722 0x1a0433281f50c17)) (q (w 0x243c39c890b0e86 0x28be1ab85d30e82 0x7740ed8a7b0729 0x1ce438786db0d12) (w 0x77612383ee83b7 0x13c07c803b0381 0x77251fc6810cca 0x5cc51f862f0dc6))) (q (q (w 0x1d0c16a80cb14c6 0x2a5c1ab890b015e 0x26c418b83150e1e 0x135c1d78739145e) (w 0x1d04487809d09ba 0x3543d841dd8ba6 0x2bc1f786db0d12 0xc5e12387391216)) (q (w 0x77418b8a731355 0x243c26e84d7075e 0x26c418a83570e82 0x7762e98739013a) (w 0x1b6c3448a7311c5 0x135c1d7824707de 0xc540ee88d109ba 0x243c04e83571362)))) (q (q (q (w 0x1ce448580af0e82 0x1c642ac41dd8ba6 0x7d41c883178d0a 0x274430546e38a76) (w 0x29cc3ee460b83ea 0x91c1f782d503b6 0xebc18a80d50f4a 0x1c3c54b84dd09ae)) (q (w 0x182c4d8830f015e 0x1a044858741121e 0x174c39c87430cca 0x2740ee89b1149a) (w 0x7020edc5d30e72 0x14ec18b41dd80aa 0x182e01184fe862f 0xfbc36cc6850db1))) (q (q (w 0x1b6c35c8a4a9357 0x7d42ac4a2f87de 0xc6431786bc949b 0x28ba529c2fd0046) (w 0xfbc36d86cf149a 0x8d61768234945f 0x7b42c681ad0f86 0x22143f2888310fe)) (q (w 0x13e23f2c9550ec6 0x1c3c517838d0722 0x91c1ab85d30e72 0x13740ed809d075e) (w 0x174c3a0890f09ae 0xbfc17e89d883b7 0x29560d68990945f 0x28fc01e84f713b1))))))))) (q (q (q (q (q (q (q (q (w 0x1c64254865301e6 0x28bc0fa8559062e 0x3e405e87411396 0x13de3a1866500be) (w 0x13ea329c8d50c65 0xbd41598a6302e6 0x195a329c6530272 0x28fc27f80f30626)) (q (w 0x272c51787390e1e 0x17c07c80bd0e82 0x231a32bc7430cca 0x29560b688d714aa) (w 0xb6c12f828b0b8e 0x5cc53182b305ea 0x2a5c32984a90cae 0xf7c51780f909ee))) (q (q (w 0x1acc04e887700be 0x1ce438787430cca 0xebc2e987411396 0x137426b81db0b8a) (w 0x76e2e98741121e 0x76e0ed85c511c5 0x70227bc53b0bd5 0x17ca0b4c16902ce)) (q (w 0x194e2aa81f383e6 0xfba18ac3151361 0x109c345830f0daa 0xebc27b85ef0572) (w 0x298615c85ee8caf 0x8e4403865709b9 0x243c47986531216 0x174c39c83150e82)))) (q (q (q (w 0x40794657848e 0x29ce2a985ea8003 0x17bc163800101c9 0x3e432c80bd0952) (w 0x1b541f7805f145e 0x199434586510c5a 0xebc27b89cb0e86 0x1d0448784dd14e6)) (q (w 0x174c39c88f314c2 0x19464ae83ee8003 0x5a427e805f0632 0x8e4000800302ce) (w 0x194c3a1868104d6 0x243c26e8a73075e 0x1ce438788f30e82 0x1c07240018ba6))) (q (q (w 0x195c12380008007 0x135c0ed809d0b8a 0x62e98741121e 0x5ec07c80bd0c5d) (w 0xe3418c4007836e 0x76e0bd860a82d3 0x1c8430f800703b9 0x39c31140078e32)) (q (w 0xc5a0eeca9501f2 0xe5427d81d7072e 0xe4c1cb84fe862f 0x32c063847c872b) (w 0x1a6c31386f70c17 0x109427c465393fa 0x294a36aca4b0caf 0x1bd423e4721884a))))) (q (q (q (q (w 0x1c8418c80c70d76 0xd1428846bb884a 0x1b3c52686d48deb 0x1ae61f786db0d72) (w 0xb6c12f8a550515 0x1b3e53182b305ea 0x238a36ac415085d 0x4fa367c5c70d9e)) (q (w 0x1a1c16e82f5053e 0x1b3a14fca950c4e 0x1d0c0b986b30b8a 0x111c18b46cf8ba6) (w 0xc5c35c84da862f 0x1c3c1ca8741121e 0x199407c805f0e72 0x182a18bc5d30e86))) (q (q (w 0x293438f80070dae 0xc5c1bb86bb09fe 0x3e402f8055036a 0x1d0c51f86810cca) (w 0x174c39c870f072a 0x188c3388a76800f 0x29920dac1c1017a 0x3dc0da4317853e)) (q (w 0x174c3a18a3f0d02 0x1e1238239000e 0x1c0dac02309f9 0x1c3c000809d0d9e) (w 0x201c43085d30e72 0x17c1af40078b8a 0x1ae629d84fa8c17 0x211235dc2df05e9)))) (q (q (q (w 0x105442546cf9252 0x59c3f184fd0daf 0x1c7e1ea835e8db7 0x12f625e83ef09b5) (w 0x1e9a168c2d10fc9 0xb44531472192aa 0x18642da47e58e42 0x128c26d83d311ba)) (q (w 0x17b42a387e5108b 0xde4314829b0572 0x11bc2f384d1097a 0x11ac23986db08c2) (w 0xde635a817308ba 0xc2434286d51101 0xde41af89d907aa 0x3ac01e85c70da6))) (q (q (w 0x394001864d0c9e 0x91c11c80f9017a 0x9ac0f881b702f6 0x1994230846f046e) (w 0x171448788f30e86 0x1b3c39c870f0db6 0x11cc2e987411396 0xa072c45d08d6)) (q (w 0x5543b141b7817a 0x293c09a86d50f86 0x7c639082d10fca 0xc02168c04b0881) (w 0x1f940f88379805e 0x97c14582d102da 0xa6c15c82f505b6 0xbd42f484fe83e3)))))) (q (q (q (q (q (w 0x1a8c35b82e90632 0xa6e35c86830c52 0x179c268884503e1 0x9ac0da81b683e3) (w 0x1ce438786db0d9e 0x28fc22e846b08e6 0x7c20dac5d30e86 0xa6c15c85ed0a8e)) (q (w 0x11ac23986db08de 0xb7417a41f188ba 0xecc09d429b8572 0xa6c32c84b309b6) (w 0x4ec2e381f08277 0x15400180bb017e 0x9ac0da80f900be 0x1184237809d0366))) (q (q (w 0x23cc33586650d66 0x1b6c3a086cf121e 0x1ae422e846b08e6 0x1d0c51f87390e1e) (w 0x91c11c82410ba6 0x1c07285c5046e 0xd82000c09d0002 0x171445d400787d2)) (q (w 0x39653c8a3e817f 0x1a9a000c001017d 0x4ee0078019002a 0xba20dac1f503e5) (w 0x292a0f8c4b10272 0x1a8c0f884db07aa 0x196431486830d6e 0x1d0448787390e1e)))) (q (q (q (w 0xbe414e868114b6 0x174c3a186b305f6 0x86c53d81be83e3 0xacc34081f103e7) (w 0x1d0c35982f905f6 0x18a412e41f18ba6 0x7cc2e987390e1e 0x19940f880f900be)) (q (w 0xa74159868114b6 0x1acc17d82c505f2 0x13e20f8c5d30e86 0x7c40f9c8810dae) (w 0x117423784610bd2 0x1acc17d87390e1e 0x29da0f8c5d30e86 0x19d40bb81bf147e))) (q (q (w 0x296c35186a50d06 0x1714174425d8d02 0xbe417d829d04ba 0x9762e987430d66) (w 0x8940d186770d79 0x5ec02a81c4844b 0x117436781f085a3 0x18ac06382c883e3)) (q (w 0x31e314868b0d3a 0xe542e3805f0449 0x5dc0fd81bf038a 0x199412e8a95018e) (w 0xa7452d87390e1e 0xb4435982fb05f2 0x31e2e987430d02 0x245a0f9c53b03e5))))) (q (q (q (q (w 0x231c43b8225882a 0x70c02f85c71116 0xbe434082e30436 0x9762e987430d66) (w 0x7cc12e86cf018d 0x1c3c22e826b03e2 0x13ea063c5d30e72 0x1c3c2a6817703f6)) (q (w 0x1a0414e8a5b0e72 0x11b423585d30e86 0x7c429d865683e3 0x174c39c870f04d6) (w 0x13c065861e83e3 0xb841648a690d3a 0x9ac53f81f103aa 0xacc52d87390e1e))) (q (q (w 0x1acc17d82f9053a 0x174c3a1868105a2 0x4063846d08d6 0x3e401d81b6818f) (w 0x1d020f8ca5b0386 0x29ec0e241f39396 0xc6642b8a6284bb 0x2a2a1bcc16b06f1)) (q (w 0x4e44ea43958566 0x3e452d8a2f09ae 0x1a044e5890f05f2 0x1d0c3a086b30cca) (w 0x97209cc05f0ba6 0x189c36e425d8d02 0x13c02c83ef0196 0xe344d840af815e)))) (q (q (q (w 0x2bc1ca825c87df 0x135c1d783ef01b2 0x1d04485890f09ba 0x174c53587430e72) (w 0x26c439c40af813a 0xbe21cac30f0ba6 0x195407944bd85c2 0xbe4530821b0d0e)) (q (w 0xec27b8a5b0d66 0x3e405e86810386 0xe3432840f38cca 0x97402c8a7d02d2) (w 0x1ce43878a8b0566 0xebc3a1868105a2 0x1d0448784dd09ae 0x31c000809d0ba6))) (q (q (w 0x28bc09c81f082d3 0x31c135816900be 0xb443a089cb0cca 0x42e987430d02) (w 0x10b41cf84a08273 0x41ca80ae82d3 0xf42057c139018e 0x2841fe858b0696)) (q (w 0x6418140c78996 0x6fc0fb817e8273 0x97414580550336 0xa7445d82e304be) (w 0x1acc34082f905b6 0x2a2c2e982b30e86 0x1fbc458800104d6 0xe442f54001815e))))))) (q (q (q (q (q (q (w 0x429780be815f 0x2fe47280f88003 0x6dc31780b706f5 0xae435d40b7817a) (w 0x8e4120868a82ff 0xb141718658837f 0x6b4289439585f2 0x453844fb8b1a)) (q (w 0x3c00a86fa8003 0xd822f4c8950032 0x161a327c4db1302 0x23fc328c60d0b96) (w 0x262444c46558d52 0x5542a546578002 0x19de3e8867594be 0x53412c825313e1))) (q (q (w 0x1db420681550a96 0x1f440798a5f00b2 0x23cc44c88cf1002 0xbe416d82c50e06) (w 0x1acc17d82c70f6a 0x1a9417446a38e1a 0x53412c89f085d3 0x233c40081550a96)) (q (w 0x1ad600088e08d4b 0xc5435bc17f0cb1 0x1ae638687030d66 0x26ac2a9838d0dcd) (w 0x255444386b909ba 0xe3642c88cd0ffe 0x1c3418686b30d6d 0x129c25884dd10c6)))) (q (q (q (w 0x2984482817e8aa7 0x17c1ef85528d6f 0x8e4120838d0cb2 0x216446687ff048e) (w 0x129c25884a30d6e 0xbe44b581c28aa7 0x1964171819d0d73 0x3642f78627058a)) (q (w 0x16453487550196 0x67635b89fd1356 0xbe416282e30719 0xf9418a86ab05f6) (w 0x255426e8887033a 0x23343ff88730d46 0x12c425188d910b2 0x226425a8553094e))) (q (q (w 0x1a044ea81f0833b 0x1c34189830f0cca 0x7c602f84dd10c6 0x1ab447989e30d3d) (w 0xe5417d43158d56 0x7c41ef8315071b 0x12d42a9819d00be 0x1ffc13584b1094e)) (q (w 0x97c44c8859119a 0x182c439419d8d6e 0x16cc1d883b7081a 0x1c9c2e585750b0e) (w 0xbc43b6868d0c1a 0x1ffc11b82470472 0xbc616288d9119a 0x23c05981470259))))) (q (q (q (q (w 0x1a8c2068155150a 0x17c02c88730eda 0xb943e880f3009a 0x17ac2a382f105f2) (w 0x23cc47f897f0f6a 0xacc16382c50d66 0x1c3438187010e0a 0x1adc0ce84d7130e)) (q (w 0x134432b86b50c32 0x179c04e88d91132 0x266a079c001116e 0xe3453186ab0566) (w 0x1b341b681bf004e 0x216c1c58401063e 0x14542c581af0f3a 0x16f420e841b0a22))) (q (q (w 0x1adc25884a70886 0x23343ff84a311c2 0x4b64c4834510b2 0x91c2da840d0ed9) (w 0xe7c09a4147846e 0x1a940aa836d150a 0x1643b6840d0112 0x6bc0de885b009a)) (q (w 0x297c145819b035a 0xbe416d82e50fa2 0x151c27a87b5028e 0x18642f582b3058e) (w 0x1a0447988e10bde 0x135c38687030d66 0x179c268825f025a 0x262428e88c3068a)))) (q (q (q (w 0x3cc45b853110e6 0x404e88d91132 0x115c19f8a8081e7 0x3144a6842b085a) (w 0x97c21e893d10b6 0xbd2096c4151206 0xb7c15b81478d66 0x11c41af86590d96)) (q (w 0x299c22187b5066e 0x216446687ff082a 0xb540aa8318833b 0x674443846d0f6a) (w 0x91c11c82410eda 0x17c45b85310366 0x9720cec45d10e6 0x110a12ec6b310a2))) (q (q (w 0xcdc44382f1882a 0x974365835f151a 0x22dc29884d3033a 0x12c4251887300be) (w 0x67625a87d1094e 0x213218ac98309b9 0x125c242879d0696 0x25fc1ae83090daa)) (q (w 0x1ed415b82f50d5a 0xf7c32c82df14ce 0x10542218337062a 0x14c442c88cd0ffe) (w 0x90411c805f116e 0x110419b89b28633 0xe364398887061e 0xb7c17182c30d15)))))) (q (q (q (q (q (w 0x2da161c2f905f6 0x264c07c81c30076 0x1ed416186ad0c42 0x1b341ae8a670626) (w 0xcdc1ef86cb0e1a 0xc6422181f104ba 0x6741c68423082a 0x238425884a7096a)) (q (w 0x23343ff826b0946 0x14c407988df10b2 0x2264439805f116e 0x195417a40b78002) (w 0x1bcc16f847d056e 0x1a2434286590e46 0x118c53387b4833b 0xe3c1ea819d03e3))) (q (q (w 0x67436b864e833b 0x216446687ff0846 0x117445b853111be 0x17c47082390482) (w 0x364329419d90e6 0x1c5c27c42b781ca 0xb541ea86e3056e 0x117c18787b50c9e)) (q (w 0x674443846908da 0x237c42c88cd0ffe 0x21cc02f88b70a62 0xec329419d84be) (w 0x264c07c82d10386 0x11f416186ad0c42 0x14c434286cd0de6 0x1ffc21181f100be)))) (q (q (q (w 0x22dc46f8859119a 0x5dc0fd84fe83e3 0xbe417d82df0592 0xb5434e869f0d5a) (w 0x117c18787b50d0a 0xf540f8888708da 0x1c3438b84db071e 0x2334135819d04ba)) (q (w 0x22dc29888df10b2 0x238412f887300be 0x19041dc8096833b 0xc4c01e8623062e) (w 0x1acc2988863062a 0x199407c80bd0cd6 0x7c602f84d70e1a 0x196439182df0ca1))) (q (q (w 0x41c22542b78d12 0x126c13d8a4f0266 0x6b4426410785aa 0xa2c53280e51322) (w 0x1ffc40082db05ca 0x97c2988859119e 0x17c33280f9017a 0xbd408f844a81cb)) (q (w 0x39635980d101ca 0x1ed408389d1110d 0xf541ef82b701ca 0x91c11c824103e2) (w 0x1c0412e890b11fe 0x67426b870d0e06 0x6cc12f80b711c2 0x226442c88cd0ffe))))) (q (q (q (q (w 0x14c407988df013a 0x4439805f116e 0x1a9417581ec816f 0x5542a5825904a6) (w 0x3964678801081a 0xb8c0fc8005010d 0xbe417d80ad0156 0x275a002c6ad0c8a)) (q (w 0x364329827b0076 0x21e310899301f2 0x1db402c8247000a 0x18fc16a8a5f01ca) (w 0x11a423686850f6a 0x216446687ff09a6 0x129c25884a304be 0x12d43e88a87110e))) (q (q (w 0x297c072400591be 0x41e06a87b481cb 0x16408fc76d01ca 0x6763e888d91132) (w 0x3943b682470155 0x35453287b50072 0x192c07c80d90196 0x1ffc26e870d0cca)) (q (w 0x2ae3e8889910b2 0x3e208fc11f11b1 0x19fc05486630072 0x5cc2a681c503f2) (w 0x9ec31382df05c6 0x32c06c82f905f6 0x9ac34f86ad0c8a 0x12741d441f1848e)))) (q (q (q (w 0x216c2b1831f0126 0x14542c581af0f3a 0xd1422185bd0a22 0x116c0f8851d1186) (w 0x1ffc3da82d514be 0x221c12f8859119a 0x27f406a88df150e 0x2ac1e9811f07ca)) (q (w 0x2a1c4438005033a 0x12c425384b50fa2 0x226442c88cd0946 0x1832002c8df11b2) (w 0xb94065829f077a 0x1c3433586650d66 0x90411c870111fe 0x23343ff82370cee))) (q (q (w 0x181a055c7b510b2 0x676129811f925e 0x7bc54283f70ac6 0x1534072845b02aa) (w 0xb9416f82e30fa2 0x2ac17c82fb05b6 0x2004135870d0d66 0x221c46788cd0ffe)) (q (w 0x1db42068055025a 0x237c3da82d500b2 0x1acc335829e83e3 0x154065860d0eb6) (w 0x97617282410472 0x196c161c8ff0c19 0x8dc33b82e504ba 0x1db442c88cd0ffe)))))))) (q (q (q (q (q (q (q (w 0x1d5c306425d80b2 0x9640ce42c985f2 0x55454283f70ac6 0xb943e880e508b6) (w 0x1db4467880105b6 0xb220cec2d500b2 0x136c1d883b304ba 0x1643b6840d03e2)) (q (w 0x221c23687b5033a 0x97646f845d025a 0xbe411c8241056d 0x1c3438086b311fe) (w 0x67412e89ab09b6 0x117c234846d0f6a 0x216446687ff08ba 0x221c1ab88df11b2))) (q (q (w 0x1e7212ec059025a 0x7c418bc49d0912 0x7c63da88df0756 0x25c0aa829f0fa1) (w 0x8dc11c82410172 0x189c321876d119a 0x39218cc7ff10b2 0x6743e8849d150a)) (q (w 0x293c18c82f905ca 0x1ed416a827b03e2 0x199433580cb01aa 0x97426b870d0d66) (w 0x13c02c876d081a 0x97c46f804d00aa 0x6cc46c88e1000a 0x4b4443809d01e6)))) (q (q (q (w 0x445b8899016e 0x1db406c80aa80ab 0x32c14f40ab848e 0x1acc332866b01b2) (w 0x1f44172860d0eb6 0x136c1d883b30cea 0x9043b6840d0156 0x1ffc11b82470472)) (q (w 0x2ae3da8859119a 0x15340cd81770379 0xb6c16f82e30516 0x1acc34082f905f6) (w 0x6762f0860681cb 0x94c48f85ad023d 0xb943e8867504b2 0xec41ee82c90eda))) (q (q (w 0x39438684db07a6 0x11b43da82d50156 0x1ffc400826b08ba 0x97c46f88cf119a) (w 0x39208fc12d110e 0x135c38680d50156 0x23343ff826b023e 0x2ae096888704be)) (q (w 0x9044d58909056d 0x2a208fc2470472 0xbec32981f90072 0x198c35780f901b2) (w 0x6f433f867d0c92 0xa2c346819b02ee 0xdec16d82df05c6 0x26ac04386ad05f2))))) (q (q (q (q (w 0x47c072870d09b6 0x11a423687b505aa 0x23343ff826b08be 0x21e12f88df10b2) (w 0x77414f8641012d 0x103433a87d1152a 0x91c11c82410eda 0x3543da80e5046e)) (q (w 0x199433580d90196 0x21c26b870d0d66 0x4b444380550156 0x1ffc135825f000a) (w 0x238445b8859119a 0x226404e88d901e6 0x605b83570002 0xd82002ca850881))) (q (q (w 0xdc202ac6610d8e 0x10043ce4087868a 0xe7c198409787ea 0x204ec42b085a) (w 0x26c4355400192e2 0x2ae2e588ba8153 0x2a5406580d90c4d 0x396184835c816f)) (q (w 0x3ce07c8299084d 0xe7c08fc00f0661 0xbd2096c42b085a 0x129c36641bd9386) (w 0x254c28b41dd8962 0x6454741f18b16 0xb0c38041f991ae 0xa6648884d684bb)))) (q (q (q (w 0x3e214fc53711d9 0x11ac26b43198f22 0xe5619b8442871b 0xea622185bd0a29) (w 0x26c21d9c34f087d 0xd1c09c43b788d6 0x5437c4139867e 0xdca1dcc8cb0032)) (q (w 0x27fc17d43e5863e 0x112e48282fa87ef 0x10ea27ac3450881 0xdba27fc33f0996) (w 0x13722a5c937066a 0x1884507454d8e1a 0x19420683708aa7 0x13c62a184f08b0f))) (q (q (w 0x16b61b8802906d1 0x222a19ac33506d1 0x172c3d745b38b96 0x18fe2e588ae8c17) (w 0x4d2320c41d0609 0x27c05a4643811e 0x172c448464584a6 0x26e04d80b08c93)) (q (w 0x12d4327c2e50591 0x194e1e185928ca3 0x1a32ac6c10679 0xed426d400780b6) (w 0x12f232bc3d506b2 0x23cc539423d847a 0x19de25984da8ceb 0x1d02286c50d0a25)))))) (q (q (q (q (q (w 0xc840cb469d921e 0x1a8e1f484da8d3f 0x292352c3f309d5 0x1ad60a6814b045e) (w 0x25322ecc6110bb1 0x123421846b7868a 0x1af62ae86008d77 0xd72367c30f12c9)) (q (w 0x1141a946d3861e 0x1b8e02189388db7 0x6c2373c69d09b5 0x143e025822d0a1e) (w 0xc1238bc3ed0b4d 0xfb4501472180d2 0xcdc4c24723849a 0xf1c1a94757887e))) (q (q (w 0x107421f843d0ec7 0x1f962bb860c8f23 0x21162d28a0109b9 0x17ca34fc3230d3d) (w 0x2940a74851929e 0x14440948512814b 0x218e277850290af 0x10fa44ac4ef0a01)) (q (w 0x1a7c21848e5882a 0x23b60d789148d3f 0xda2488c4ef10ad 0xc84214491f868a) (w 0x25e447a85f2925f 0xbea47ac46f0a9e 0x170a0dac2c5036a 0xb0434a493989de)))) (q (q (q (w 0x254e1918430929f 0xbf417f853313f1 0x25961a0851092bb 0x23f233dc4c30cf5) (w 0xfcc27249818126 0x7cc1ae49838986 0xbfc29c835c9357 0x81c0ca49b385fa)) (q (w 0x27560f985d29387 0x26ce02f85391366 0xdba4ebc3210859 0x126c30349e3868a) (w 0xcd62d6833493e3 0x3f24ffc2fd12c5 0x13aa012c135004a 0xf1c21f44eb87f6))) (q (q (w 0x10242da4a0f887a 0x25664ac842a947f 0xbe20b4c1690855 0x122c2184a4b848e) (w 0x293e30a85d4949b 0x1412529c55d0a05 0x16c07c4a55865e 0x257429989d494bf)) (q (w 0x298e20a8a8292bb 0x24da534c3f506e5 0x151c4f84a6b868e 0x29ce262891c93e3) (w 0x10c253bc3ff09c9 0x10642154a798642 0x29f6106857094f7 0xdaa53fc41913ad))))) (q (q (q (q (w 0x55c2724a8180ea 0xfac2d24a878926 0x82c2b84a8f849a 0x2a5612485a49523) (w 0x183254bc2c10be5 0xc841b449099212 0x1b5254ec33f07ea 0xb6c1454aa38642)) (q (w 0x2a9e20d843c954b 0x2aa642c85c510c1 0xa1a555c5bd0a01 0x99c1434aad84be) (w 0x14144e18500955f 0x57c07f49c38b7a 0x2ace2ed8aa89563 0x2aa655982971551))) (q (q (w 0x712559c3d309d1 0x12342144ab5848e 0x2ae60d58286956f 0x68a55dc381099d) (w 0x8140ca4abd8ce6 0x107c08980c4957f 0xa340c489a48227 0x2aa44d9877e934b)) (q (w 0x2b0616082f49367 0x1b7a561c07106d5 0x220c00a800f0032 0x10f41a786409107) (w 0x98413a46418882 0x11ac47b42618312 0x2b16017819484eb 0x16dc28185010406)))) (q (q (q (w 0x183c2ae89250c02 0x2b2614a85dc958f 0x672486c4ef1219 0x18ba0cec1ed059e) (w 0x174a565c0cf01c2 0xaa408c4acd8a66 0x2b4615181ec959f 0xee6465800f0771)) (q (w 0x246a569cacf0295 0x7a416c491b8916 0x59c4d142d983c2 0x268e2e6880682cf) (w 0x2b5623982c7130d 0x135a56bc3e70629 0x17143ff4ad9896a 0x201a56dc80712e2))) (q (q (w 0x27223ffc7ff0b8a 0x9243fd49c9835a 0x2b7e2e0827895bb 0x3c00a801902c9) (w 0x2b8620a89d682cb 0x592571c4ef0de9 0x5963fb84c90996 0x1f623fbc3e909b9)) (q (w 0x15ba572cadb02ce 0x2a4a2b7c3a7041a 0xaac3bb4a9388d2 0x1dde56d87d901b6) (w 0x11f256ecadd14b5 0x1174494447d871e 0x18ec3aa85ef15cf 0x183c40182c102ce))))))) (q (q (q (q (q (w 0x268c3f387770fc6 0x59e2ea8adb0fb2 0xbe23ebc9b70fad 0x1fac1f387d9935a) (w 0x59c3fd8611100e 0x1eec0b289548fd7 0x1f8453182f905ca 0x1abc2ea87eb100e)) (q (w 0x1f9c52d867d0d02 0x59c3fd82491346 0x22520b2cae51006 0x1fcc1908aa30bf6) (w 0x14842ea87ef0fc2 0x200c0b2852b0a6e 0x1f9c0b387fb15ca 0x59c56e41659346))) (q (q (w 0x5960b286970cfa 0x14843f082250fe5 0x268c3f381650a6e 0x5963eb81670ff6) (w 0x59e33e869704dd 0x1ffc0b287770fc5 0x1dde017832e82cb 0x1eee2b184050b69)) (q (w 0x1dfa3ebc4151475 0xe9c53e477f9552 0x1f8606d877e874f 0x23ea3f1ca2f0efd) (w 0x11d433a47e7890a 0x1e4600887908ceb 0xfba3f5c5311519 0x11d405743ef871e)))) (q (q (q (w 0x149429788ae815f 0x117c234837a8fdf 0x15be2b781348fe7 0x6860d0804f0381) (w 0x1fee2ef84891255 0x21423ffc39f0eed 0x230a401c3e70a92 0x4ea403c5c90b9e)) (q (w 0xb4c304413b9166 0x54c08c48fb8aca 0x109a08cc14f02a2 0x12bc44e415188ca) (w 0x12b43ea492b896a 0x181a495c92b0f8a 0x124c27449a3892a 0xb142f749ad880a))) (q (q (w 0x8bc1048ad0945f 0x534491812f0262 0x8be02284408413 0x2b0a336c3450cd9) (w 0x1acc17949238646 0xfec0074a5b8eaa 0x16f42174a7d880e 0x136c1c784d6951b)) (q (w 0x26a60b289a89553 0x187a0cfc165033d 0x594311461f82ca 0x18be0b2862e8c47) (w 0x18aa313c1650c4d 0x594345462b82ca 0x1a360b2868c8d17 0x18a2343c1650d0d))))) (q (q (q (w 0x594341462982ca 0x77e0b281de8d07 0xada532c16514c9 0x59432c42b782ca) (w 0x6fe0b281be8cb3 0xa05bc165016d 0x5940db400382ca 0x5960b28aca836f)) (q (w 0xbd2561c3d50cb1 0x183c5644acb85ca 0x4fc01c862e9593 0x37409080cd027a) (w 0x4f401c813e95a3 0x33c0b281090073 0x199c3798ad108fa 0x2aa41d8837b0d0a))) (q (q (w 0x19a429e84d709b6 0x11f6358890f0d52 0x2042342c44d099d 0x244443e8179136e) (w 0x204a379c92910fe 0x24444478179136e 0x135c22e86f31122 0x17c417a86b1121e)) (q (w 0x12d4172860d0aea 0x83a379c5cb0b9a 0x105417a86b1121e 0xb943798899110e) (w 0x83e2e285cd096a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(1,25389877416327517323706372),(2,9150553446643297149048),(3,99135754568056224505602065),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(18,8117414157133615931525),(28,10551960982613777399815),(42,10367538587771379154952),(61,110511657263249),(63,515043812170821170972993831044),(65,7379454324941129851014),(67,1040449725382860936),(75,9150670547930928717944),(76,3579091736498750930966),(77,53198639737299335484866695),(78,1026937827123331204),(82,549707644132965457774102315142),(84,176477790969924),(85,15301664868),(87,1711436583582441549),(91,119996218156275477900419097),(95,194065480204296),(99,8892371093253319286929),(114,12101951378659562012680),(121,3394583752915957235720),(131,1116978477548609561),(137,120408469905555),(140,549711270910478344306996428942),(143,70730573144651400432124101),(148,1121523314164293729),(150,70730573144655249125523656),(156,579421832775745762476176982148),(157,1026940575633997924),(163,29058646076),(168,1531292598890307652),(178,1842018981268332550),(179,163281503690788),(180,9298167939327208341660),(190,10773348923201055662084),(191,175930384293947),(202,810742502202318980),(203,1026915284316102788),(204,1026919682362613892),(206,626468995135826796303411855517),(207,2150190453584585897409895756611588),(208,89464348038143194538647559),(209,1324114368627269638),(216,1035923583082487942),(218,1711543788650594349),(219,25389877416327517659250692),(220,945853788954271891),(222,68726725001276),(223,1819512527466668073),(227,176478126571600),(237,13134568226422339739653),(238,122408425186410819356295234),(239,1806001728584532012),(248,8892371088852520714312),(249,3088713),(252,119860593524862),(260,4746633559128831132593560606687385),(263,115457101683087155780821023),(273,1053947328648847525),(274,127008023158985),(279,122060220211335),(282,8781442908838572581009),(286,175925014814737),(302,1589840494832894014),(304,8449455565305607004329),(314,563009333559541845),(321,136901614051380),(332,176478126587996),(333,175930249535519),(335,1080989261941514281),(336,1878035133500973082),(338,1135011022027194523),(341,2039961),(342,124258908332187),(343,12950091770787864870978),(347,519972560421519405021911862392804667146284),(353,1860056472475123774),(356,572017632124321840),(357,8633927506343123763357),(359,9335106447525364908189),(360,89464348029139843910148101),(364,138551150149807),(372,14757962747159198941214),(376,122060220833990),(379,228702579818544),(384,887298196832829572),(385,896305396087570564),(386,950348591616016516),(387,124804368744580),(394,31435650392705809278091272),(395,9335169515514481582200),(396,163279154626568),(407,954875284611965060),(408,1026932878649892996),(409,1026937276696404100),(410,8412670175095459225798),(414,12027736550504854511622),(424,963883583378350214),(425,1035941177416278150),(426,1035945575865442438),(444,108312969494662),(445,15053020595190753755202),(447,923326993851793540),(449,932334193106534532),(451,986377388634980484),(452,119860593524899),(454,1585335794821480533),(458,122060220809287),(467,138554573168781),(468,1040453574143295654),(473,127008023134343),(475,1878069770600489028),(476,1080983771162443888),(498,936861435924906117),(503,229253879308365),(507,563009333223718960),(513,118209446625427),(528,981902380739747986),(539,137454121820307),(540,125358687903844),(549,25568968752),(552,1017935026519163058),(557,1139531116677685405),(574,436943164412007308069037257932017536245791),(606,175925082054687),(614,563012082002788393),(625,9445818456959444811983),(629,9445746397715132317841),(632,15436906723),(634,127008492937417),(635,208915598762076),(637,132506655146159),(639,968389382498754719),(646,9187550532427432124542),(647,131404995559591),(674,138555311210682),(677,8412670171246765342852),(678,237501021913168),(681,18858098736),(683,13429734148748914294828),(684,13429788193594314162220),(685,13429788191944442740780),(693,125909249663140),(694,16711589951),(695,72544293960510362747142301),(696,1135039063399170220),(697,89464237222577360865640473),(707,1085478024403624071),(708,13503584176538181550126),(712,131957436235982),(713,131957436039342),(714,131407076245678),(726,114362699792517),(729,14227923028),(747,136905372737720),(748,139104932864184),(753,124259512541371),(754,131957435981998),(756,981902380337037398),(760,34088887427108),(763,180871340670984),(773,126454307217436),(783,1751936540138848260),(784,3449113),(785,1769950938648330244),(786,1711436585461653596),(787,1787965337157812228),(788,1751958533056086060),(789,1823994134176776196),(790,3318039),(791,1842008532686258180),(792,115460868882579),(793,2555846082063747991168796903096350),(794,175925887311889),(795,16711139352),(796,10920981453922841731110),(797,3547445),(798,16711360564),(799,126459139055716),(800,1040453574143000708),(801,8117490733720645378193),(802,72845455265533977341075596),(803,3481873),(804,126458199531606),(805,3547409),(807,572017632124207135),(808,572017632325533727),(809,131957436063918),(810,15053002578593220976646),(811,106397573658627413702680644),(812,262470492037476332793191841836),(815,176473294159880),(817,3514649),(818,3547417),(819,3350811),(820,3383583),(821,3547423),(822,1040455223679312073),(823,3252517),(825,3252519),(826,1878069770868924493),(827,1585320400517718047),(829,8302025743298712887456),(830,3481897),(832,3547433),(833,1769972931565568044),(834,1008928926910234782),(835,1783483730447679532),(836,14499618272979467206722),(837,1819512527466643500),(838,1842030525603495980),(841,17181909173),(842,4612194980714644938793),(844,8302025743298779676831),(845,14794766178158820032578),(846,3088737),(847,8117526769665295319205),(848,74961555258889419034435704),(849,1585320401457192977),(850,9445746397715132653728),(851,1026900988382969956),(857,3547457),(858,67102983767833649421090950),(859,127008023060627),(860,3837202016899514548232),(861,139103322153156),(862,9445872513900143747292),(866,3023177),(867,3481929),(868,1139536614974136484),(870,14942340130748496445506),(871,4612140932572992053308),(872,116556688695321),(873,99135754586077220420763656),(874,120960709206212),(875,120960709206085),(876,12433582936723997425730),(877,1035941177416278153),(879,954843394345042004),(880,1134987379439861884),(881,127008760733831),(882,16913186940),(883,207264452165712),(885,3514709),(887,16711139380),(888,80273342496894),(890,1071983720075550921),(892,1080944183911415920),(893,963850593599782998),(894,14430150852),(895,1035908187637710950),(900,175930249445405),(901,684627416702812184),(903,3416421),(904,3449189),(905,3481957),(907,111225344855152483302244369),(909,1008886589873487968),(911,99135754568059523376398344),(912,63778253305456582278062212),(913,4169450606599229636625),(914,810728206269186100),(919,3481969),(920,107598382910851808959569961),(923,1387164214594281513),(925,1153060607593251003),(926,9445818456958974943392),(930,8892371098750474723463),(931,1026930674324283433),(932,4612194980716792684617),(933,1711436585461653564),(934,1031441426616492168),(939,532377689335602954416152977416),(940,8892362091552025682056),(942,1139534965237235890),(945,1035950523265114246),(955,954875284611965093),(959,548888),(960,1878056573977665577),(968,126458267238547),(974,1117012568181407864),(977,25300549692),(989,9445872508951267483824),(1003,139103322169557),(1004,1069676912694119686508053659696),(1006,1026930674659663941),(1007,1026930674659958889),(1008,5704802357),(1009,1477236208014221353),(1010,14093884491596093440062),(1011,16980336853),(1013,99135643833552435346219033),(1015,1035953266741813289),(1016,118211393142943),(1017,123314344747336099095494722),(1019,1585320401322975249),(1020,1878069771674361916),(1021,1153060607526084765),(1023,995412079304810661),(1025,37783101282034714921214012),(1027,16644882519),(1044,32988905996324),(1058,34156213156237184021954608),(1059,1117013668296327252),(1061,120960574963781),(1062,136354877923448),(1064,4612172460519632535612),(1066,563012082606768169),(1067,1121527164602957921),(1069,1116972980930379896),(1071,99136086640987943144554504),(1073,129757876101284),(1089,981901280825409620),(1098,129757876101316),(1138,14430150854),(1139,828761848849604741),(1140,12752191669),(1141,779213455983091866),(1142,127008962560135),(1143,3468379737509561810952),(1144,89464347903039054343880729),(1145,3416445),(1146,4612194978516762697788),(1147,563009333559541852),(1148,130857387319462),(1149,9445872508950931742893),(1150,66498963579883554308505740),(1151,3383679),(1152,123709488226505),(1153,117112082866309),(1154,3121473),(1155,89464679944432381115809817),(1156,4685968444013859700798),(1157,3416405),(1158,127008962560169),(1159,3514721),(1160,1121527164602982497),(1161,176478126587984),(1162,127008962560166),(1163,127008023134409),(1164,123709488251039),(1165,1013427028241260745),(1166,122060220735623),(1167,1040449725382860996),(1168,117111747322013),(1169,7859249834636969386117),(1170,9445872508951536042172),(1171,7933005284632488460420),(1172,14765711573),(1173,117658348167263),(1174,16643981399),(1175,1031445275242807497),(1176,139102516822173),(1177,1013428127752904902),(1178,9150310226421875671070),(1179,112713432350856),(1180,1126026915805282482),(1181,3416373),(1182,118211594494087),(1183,101166412488840),(1184,61150491679154695724429164440912732168),(1185,14228070484),(1186,123709488152735),(1187,14161477798),(1188,9445872500154973159629),(1189,72845455256526777146785932),(1190,14430027923),(1191,563012082606710825),(1192,1507491),(1193,120960574890117),(1194,14899929301),(1195,68725651185700),(1196,14295908557),(1197,85770363117593),(1198,544997683828957251),(1199,62870636653085369849487502),(1200,136901613223960),(1201,13134550210372348321833),(1202,1071983720075485385),(1203,68725651259452),(1204,109413756452999),(1205,2629929),(1206,1031448573777617060),(1207,1017933926738911410),(1208,2039989),(1209,10201260056),(1210,13134536684180303421481),(1211,138003407888597),(1212,1585329197751697481),(1213,89464348029142593159110694),(1214,175930383663135),(1215,3449161),(1216,544759511306622051278887469189),(1217,8302025743298712903840),(1218,31435650401713008532832264),(1219,563003286044246076),(1220,9150553403207352852573),(1221,1139536614974398660),(1222,76171182126845240645615812),(1223,76171182140342292813521032),(1224,9335106447525834768546),(1225,3449129),(1226,117112082825309),(1227,117657945759768),(1228,16711647413),(1229,229256563753020),(1230,194072191664188),(1231,563003285909930044),(1232,623994323983116211369488777349),(1233,9335178530961348853917),(1234,15369412777),(1235,8117414164280978440349),(1236,314470321470415540720478142508),(1237,13909313446075121041416),(1238,77380144799411770892746909),(1239,106397278614312723568787504),(1240,229254349103172),(1241,66525352976425),(1242,128655209963682),(1243,2039977),(1244,1121479878488072216),(1245,137454121795771),(1246,12080308276),(1247,16980582641),(1248,14362771508),(1249,8449559153044570308740),(1250,68726724927536),(1251,125908847075461),(1252,130857387729071),(1253,3514697),(1254,2695465),(1255,169335864131637),(1256,1531279404817883209),(1257,98966516178969),(1258,22079807592),(1259,125908377288905),(1260,99135643779503741924089881),(1261,250091696365773245791533867033),(1262,9445746396066401747101),(1263,8191210155471317229725),(1264,117659824807988),(1265,1040449724913057928),(1266,89464237222577360865640456),(1267,1071983720075149383),(1268,99136086501361510953328648),(1269,8412616116498780954676),(1270,34155733495842075683659784),(1271,99136086609449551411879961),(1272,9335178518314481852525),(1273,16711590052),(1274,123314603042287727034376258),(1275,810740297608003609),(1276,99136086640987943144570948),(1277,10603913246),(1278,14610298737421724516418),(1279,13134550210372281212969),(1280,3023201),(1281,34156139369260889183748144),(1282,8117414157133615865989),(1283,99136086627470547662479430),(1284,1157562001888608368),(1285,9445872497403442266269),(1286,16107880560),(1287,14430126287),(1288,14362673192),(1289,14227791956),(1290,117661972291668),(1291,1031448573777313925),(1292,14295908445),(1293,11843025890646184722440),(1294,208915598770229),(1295,563012083076472873),(1296,12349489215),(1297,8707854109071897624645),(1298,1035937873579024425),(1299,1022420481855627428),(1300,99135754491495030840434705),(1301,1080943083862237225),(1302,8191210148874247463057),(1303,208915598639149),(1304,16846086342),(1305,1031425481885761669),(1306,12349513903),(1307,1040445876621869191),(1308,8117414159882596360325),(1309,139103322153170),(1310,1085493419445952713),(1311,9445818463005617553553),(1312,130857387729094),(1313,2031703),(1314,25300549680),(1315,1080973869852729385),(1316,1130533264211607716),(1317,175926021529617),(1318,123709353992388),(1319,16712081633),(1320,1585320401323122719),(1321,1139543212245663908),(1322,69219342056134121580953732),(1323,175929444237353),(1324,1657386792460812336),(1325,209461126332464),(1326,9150553444994096554104),(1327,1261048029516054545),(1328,208915598639163),(1329,1139528917520589001),(1330,25994340227052891329839108),(1331,139102651064477),(1332,1085481323140251784),(1333,968386633316499591),(1334,1117018059497611305),(1335,1531277205727518788),(1336,14362288214),(1337,1013428127148531847),(1338,1585320401255964703),(1339,8302034753246612496544),(1340,125908847075529),(1341,14765695123),(1342,8634089656273022886021),(1343,125908377215123),(1344,7674750867053080682629),(1345,1139527817807634633),(1346,9150589481488032718968),(1347,8302034746649542385821),(1348,572010484359102495),(1349,66527433293872),(1350,124809335447748),(1351,13577312605488242302993),(1352,1135039063399170237),(1353,1585329197751640141),(1354,13577312605488242360361),(1355,1711436585126035509),(1356,1261048030589820950),(1357,13134644792564009181252),(1358,8892362086054467592393),(1359,1585335794821406800),(1360,208924121587772),(1361,1031445275377049801),(1362,11946737727),(1363,14899962071),(1364,193520556818509),(1365,129757741736132),(1366,12349513894),(1367,12349390995),(1368,123707407442073),(1369,9445746397716004733009),(1370,10920940888539705516040),(1371,1139534415078768836),(1372,127005942497449),(1373,1008928925903593630),(1374,1787985130246430726),(1375,810740302977540228),(1376,175930249560117),(1377,17614238560735380151456110419145769004),(1378,887308094182588581),(1379,76473745654667421699965096),(1380,139104932995241),(1381,175930383761439),(1382,206716307120201),(1383,981889732597473426),(1385,549711270947254738864305225870),(1386,68725987065885),(1387,34155991763780352061521928),(1388,1585336894333091871),(1391,116010826244260),(1392,125908511531209),(1393,1071983720276877513),(1395,14430150749)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749552,get4 s2749552 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749552 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2a379c8f9050d 0x2b4648888f98556 0x13e456882ab0f19 0x76415b859d0b36) (w 0x10941d8847d03ae 0x135c26d8aa908d6 0x1ac4387890f14ea 0x14f42ba82f50d56)) (q (w 0x36c3bf85cb0c1a 0x75e17284b5041e 0x166e41081790be1 0x22dc2de85190356) (w 0x22641a28ae3122e 0x6ac14986f28b3b 0x166e06d87950b36 0x1bce27781ab0a25))) (q (q (w 0xf9c23e81d9056d 0x136c554846b0762 0x1ac44878a7509ae 0x208417a85f102ea) (w 0x21cc2cd88b70de6 0x1dfc0eb88c30b3a 0x14f42ba820f01b6 0x173425a82e50c1a)) (q (w 0x204a0ebc5c50b96 0x1d6a107c88f02f2 0x51e17281d7028e 0x2c015811b0265) (w 0x81c0fe85b083af 0x166e1f385a488fb 0x6400780150e35 0x18bc1bd459d914a)))) (q (q (q (w 0x17c620e843c8b63 0x51609981450269 0x231a568c5bb0c01 0x1e9a56dc5c50b8e) (w 0x82c09a47a781a6 0x8bc07e420d841a 0x12ac25289fc845f 0xe941ce84e495bb)) (q (w 0xc2e18585b095cb 0x14424f3c19b13cd 0x110a574c5130096 0x59c0e24aeb869e) (w 0x140c562850082cf 0x150c29f81e5158b 0x233c2e288d683cb 0x233e52285d28a7f))) (q (q (w 0x1a32522c415156d 0x1fcc55bc2b5057a 0x22fe2e588be95db 0x258a414c1791051) (w 0x11942f54aef861e 0x2bce02f81c495e3 0x1b6e21f86db01f9 0x1962393c68d0e4d)) (q (w 0x9b417d457b8af6 0x22fe42b88be95eb 0x150430888a511ae 0x22fa57bc5d50a86) (w 0x150646b85430a82 0xb0434a82951039 0x234c2ed89711072 0x229430a88cb15ee))))) (q (q (q (q (w 0x7922a0c5d50a82 0x15044598971052a 0xa6417d41e58bb6 0x150635787d88533) (w 0x1d5a2a1c15b01fd 0x25ac0e246958946 0x1241a9475785f6 0x8e01181b68093)) (q (w 0x6fa0a8c30f02a1 0x9040e247d98c56 0x1b641f8417782ee 0x7960f2853e8db3) (w 0x10640dcc2670371 0xd841c984dc8a7f 0x188c348439387be 0x1a46127805700a2))) (q (q (w 0xd8240ec57d0b49 0x9242d3483980be 0x22ce12482f2914b 0x135c26d846113e9) (w 0x3a4077862e917f 0x232e19d862681d3 0x169a469c46909b9 0xb7c345438f871e)) (q (w 0x1e8c2e948d785c6 0x25ae18789748f47 0xf7432c49758e1e 0xc3c4d8423d847a) (w 0x2bde070862687bb 0xeee1dd83af0b49 0x282e30984951415 0x11ee34d86f708f5)))) (q (q (q (w 0x68a34dc5550bd9 0x84e0e081c50426 0x232237bc0590389 0x14ec50e4af98b3e) (w 0x1a6e162869a95f7 0x1a1a57ec40b06d1 0x6bc28a4abd957a 0x7c01081c495ff)) (q (w 0x84e33882129603 0x2342581c57f0c19 0x27f2550caa10582 0x9ba582c47508ca) (w 0xb843434b078576 0xe5c1c74b0985ba 0xac55f438f88f6 0xeec223838e872f))) (q (q (w 0xeee2b48194871f 0x26820f6c1e503d9 0x79416749a183ca 0xb2e0f282ca859f) (w 0x88a4c6c1e51319 0x7944c8422383ca 0x26d60f289b49323 0x52007c1e5001d)) (q (w 0x79400c401583ca 0x4b60f2812c8033 0x4e208fc1e5023d 0x7940ce413983ca) (w 0x29f60f28a7c833b 0x1c920f2c1e50411 0x163411a4209801e 0x7e211ac1ad04a6)))))) (q (q (q (q (q (w 0x1bfa55fc3ff07e6 0x2c2e0078019002a 0xed61da83af06b1 0x82600c80150411) (w 0x2c360b7816b04f1 0x1a2a587c0890061 0x20ea588c2b5057a 0x1df2589c79301b6)) (q (w 0x2c564e9877301be 0x7b2082c0790209 0x4d4098808d021a 0xb8432c410d859e) (w 0xbb417581ec962f 0x6400a801a9633 0x42c0f2401b801e 0x2c6e1ce836c83cb))) (q (q (w 0x2ae258ec46d0f71 0xc441854ab984be 0x32c06c862e8617 0x79600b81e48623) (w 0x243648685e50de5 0x13a630983f909d1 0x277e58c89df03d9 0x144a58fc57f0b41)) (q (w 0x3543ca4b218bca 0x173c37f40d58f6a 0x2c962e588349647 0x231a593c5cd0de1) (w 0x16342894b298b9e 0x2cae241879c8b1b 0x2cb61fd84070f39 0x26c2597c11103d9)))) (q (q (q (w 0x15a40f64b318612 0x289c36481ec9667 0x74c110899104c2 0x189c56e41d3839e) (w 0x98635987348443 0x74e0c4893f03a5 0x1b2624184930031 0x24fe2d383b10b41)) (q (w 0x3e22a9c55301f1 0xcbc4c6405580aa 0x2cae2498b2a944f 0x2cd62af831d0a11) (w 0xd5258fc23f163d 0x2cde1b78373077e 0x16c259cc3ff0f39 0x12bc26b45b18676))) (q (q (w 0x2cee4b48302895f 0x2cf623a84650cb1 0x2c2259fc3ed09b9 0xbb41454b418c4e) (w 0x2d1620284ec9687 0x2ca25a3c10f025d 0x8c41444b298b9a 0x1bce0d586f3121a)) (q (w 0x1e72256c4ad11c1 0x1c5a240c4810922 0xb943f24491849a 0x1f9615981348e2f) (w 0x16fc132858d03d9 0x1ee2486cb190516 0x280426d4b4981be 0xfa4514459f8b3e))))) (q (q (q (q (w 0xcdc0cd89149697 0xbf617e830a969b 0x1962185c58b0a2d 0x14125a7c3db0afe) (w 0x23621ddc5010776 0x14125a8c8b70a52 0x27225a9c3250326 0x2c8428a4227844e)) (q (w 0x2ce05080b296ab 0x262a185c3410615 0x162c0fc498b863a 0x16162c282c896af) (w 0x4d408780950f39 0x162c4b240958262 0x2b140fe850292cb 0x177c244860683fb))) (q (q (w 0x2d6658c814e8bbf 0x7b42c9808d0165 0x18da059c1550ca6 0xa5c07f4b5b81b6) (w 0x2d7e3c082f696bb 0x18022f0c5e11665 0x2d6a300c567093a 0x13c07c4b338b9a)) (q (w 0x17345998840809f 0x18142f086089667 0x6b45a145e1859e 0xeee19783ba9687) (w 0x217a5b0c23f1621 0x15e42bd49cd939a 0x15ee48982fa8af3 0xac406184590841)))) (q (q (q (w 0x2ae2061c2651376 0x14744b142b1851a 0x1eee30987ba88b3 0x26d22bcc53d0af1) (w 0x29641c74913961a 0x258e4b88b32871f 0x23024dac6110ba9 0x290a4ddc5370a4e)) (q (w 0x16ec145496392c6 0x2c6451689de94b3 0xffc1f9800e945b 0x162639385889573) (w 0x154a0a6c10f0299 0x27340e2405980b2 0x1c9e03680fc8aa7 0x1a324e6c57f0591))) (q (q (w 0xcba11fc245047e 0x7b2586c3630732 0xc1a39dc9910e76 0x2cce00a8019001e) (w 0x1a2a509c9631425 0xad415e88d7139a 0x26d441849cd96c2 0xd601a81a296c7)) (q (w 0xd20d1c639038a 0xaf410d86830ce2 0x17ec34f4b65856a 0x25b42ea8501040e) (w 0x8e432c469f8642 0x39619b80e496cf 0x22b25b4c2b5037d 0x2d8417c4b6b8c26))))))) (q (q (q (q (q (q (w 0x2db646b8b6185ea 0xba25b7c0a1029d 0x125c3ce41df83be 0x125c00d42e9890a) (w 0x235a00dc49b090a 0x91617a82fb048a 0x2db412281d51621 0x5400c8300848b)) (q (w 0x2db619683270712 0x47c00c8305085d 0x47e1c48015001e 0xd841af830d0b61) (w 0x14419d88ee861b 0x84e31182128677 0x16c6056864b0e19 0x188e56683e70dcd))) (q (q (w 0xcea027c0ef009d 0x2bd40e2433b81de 0x198c33e86b10dcf 0x198612480f90cc2) (w 0xa7c438852b10d5 0x105c1c48302853f 0xd24191831b0832 0xdc41b9842b0682)) (q (w 0x1b8c0b683048637 0xd942de84190a2a 0xc6c21584310052 0xd9629b88388637) (w 0x10641b18aff0609 0x10ac18d83230b7a 0xb7c0df43638862 0x1982477c2fb05ea)))) (q (q (q (w 0x1b9a330c05f0a6e 0x136a373c6b30d02 0x1b2c38689ef086a 0xf9c12486610dce) (w 0x209421ac53700be 0x21dc4da88ad136e 0x34c3dc849b06c6 0x26fc46e43639012)) (q (w 0x284c2e68a4306c6 0x2b3434e897886c7 0x17341b188408cc3 0x5d60ba86868d3b) (w 0x1dfc30f864d01c5 0x4360aa810c81c7 0x15ea30fc69d12e5 0x275a2bdc3e70492))) (q (q (w 0x19362ae83211556 0x1a7624284170851 0x284e3b6805b10e5 0xd7a555c63b0e6d) (w 0xc4c27e45f78bee 0xc120bdc53102f6 0x148443643138712 0x1cea4ddc9bb10e2)) (q (w 0xf541bd473b91f6 0xf7c56e48fb87be 0x11c426e4af589ae 0x2dc611c82f888e3) (w 0x2dc255ac05d1569 0x94c0f64b7185c6 0x77e10f81de84a7 0xdba10fc5cb1141))))) (q (q (q (q (w 0xf8c2384b738686 0x151c0b9850888e3 0x28a42d381c50612 0x141a514c24b00ba) (w 0x171443b4b758b7a 0x135c23189f496ef 0xb9c306446389b6 0x14ec29e8af885cf)) (q (w 0x2de6190836c95f3 0x21da5bdcb111515 0xe642804b7d8a66 0x2df446e4399873a) (w 0x231c291887696fb 0x5ac0b8896c8a47 0xdcc022836896ff 0x2e0e15f82f49703))) (q (q (w 0x3a5c2c5cb0f31 0xdca5c3c3f50802 0x92c37b41cb8396 0x2d402080828497) (w 0x6bc14540838172 0x7ac0f4873a8def 0x2e262e288ac8e77 0x22b25c5c5cb1049)) (q (w 0x23825c6c8a10b96 0x8d40864b8f8b96 0x9244a0885e846b 0x1cbc363867d07ce) (w 0x2e4615f88289283 0x2be646483e715f1 0x23325c9c2c1106d 0x2e5e1558b958b8a)))) (q (q (q (w 0x34c4408a670f61 0x171446a47b181b6 0x2e6e2c58a409733 0x266615989991725) (w 0x176c14880db106d 0x1e3c5ca89551102 0x2e4e44988d5172e 0x176414887b1106d)) (q (w 0x2b2a3d8c5c5119a 0x18343ad86b31332 0x1ec4468853d05ca 0x13143e68b950f1e) (w 0x23545cb8b930946 0x92432847b19126 0x17144b888cc8f9b 0x2e4e172860c9333))) (q (q (w 0x23945cac0db1101 0x25545ca4b9d906e 0x23225cfc8370946 0x206c563805f13da) (w 0x27bc4df88c893db 0x117426b870512fe 0xcdc4db881b13da 0x1174494888093db)) (q (w 0x2344440c8f704ea 0x220247bc53b13da 0x280457c453b8a76 0x23241f3852909b6) (w 0x22c429d88d1137e 0x2e744378b9f11ee 0x8945ca453b919a 0x2e6429d85cb117a)))))) (q (q (q (q (q (w 0x1ec44518999106e 0x224c46a8b970f1e 0x10042ca847c8f1f 0x38a2cac1e106fa) (w 0x189c4fe8b0508ce 0x185446d40e38efe 0x14dc2cd44679156 0x1ec61248b908b37)) (q (w 0x1682440c5cb10fd 0x168a449c5490a56 0x258c538426184c2 0x175444c48a3954e) (w 0x228e4518963154e 0x228c3f385c910f1 0x105c51d47e7954e 0x23242ea88869193))) (q (q (w 0xd7a3f3c8a30fce 0xe563a089cb072a 0xdec07380eb0c5d 0x23262e48a709147) (w 0x23460b781710b85 0x20ba025c04b0515 0x10ea47bc82d12c6 0x8145624999867e)) (q (w 0x130c4cc49ed8a06 0x17c42d683049333 0xfcc19f8999123a 0x130c352491d8986) (w 0xc0409c8afc8d4b 0x5400c800f0772 0x17a44b188828773 0x27be2de843a8bd3)))) (q (q (q (w 0xd4e1df801506a5 0x1f9a275c4c309d5 0x114c26747e7897e 0x1d5a229c441087e) (w 0x18223abc241058a 0x122c2144a018c3a 0x17044ac4a3b96da 0x107413380c495fb)) (q (w 0x2e5e2e0843a972b 0x51a514c3eb1451 0xb040a34b99857e 0x2e7e16082f2973b) (w 0x2e860b681710a29 0x25423f4c7e9068a 0x24524a8c801052e 0x25443bc4b219642))) (q (q (w 0x25462ae88628ef3 0x1bc25d1c5c51011 0xabc25d4ba58b8a 0x25543b1843e855f) (w 0x124c53b44bb882a 0x29de0678af68ec7 0x52a3bccba30ef1 0x52e22086b50796)) (q (w 0x135235ac9770a89 0x5ac2b549778966 0x5bc145456b82e2 0x1f6a57bc2db02da) (w 0x153c2f54ba784f6 0x2e8e5d1885a8a9f 0x20225d4c5c70dfd 0x2d525d5c6ff0b96))))) (q (q (q (q (w 0x79c0b8816d0b2e 0x5c6261844082db 0x5bc15982c1174d 0x5b45d541e782d6) (w 0x5b6009800d002e 0x2d5625f847f09cd 0xbea5d3c5c910b5 0x2cc42834bab849a)) (q (w 0x2eb624789289663 0xb3a5d7c5c510b5 0x2ec656886091686 0xc145d9c303087d) (w 0x153a5dbc16d176b 0x364315454f88ea 0x8b42c94bb98196 0x13525ddc5150a22))) (q (q (w 0x2edc2f44bbd88d6 0x5b41c3837f0706 0xc04182842c8bd3 0x1bc22f4c5e902da) (w 0x2f0637f8bbf8b96 0x8342838203134d 0x141e25f843c841b 0x2262011c02301f1)) (q (w 0x173c44e492d925a 0x7e41a0833f118e 0x295a4d3c47f0916 0x2f0e16385f3120a) (w 0x7e25e2c3410669 0x238a5e3c3fb080e 0xc640e24bc988d6 0x11be23784dc8633)))) (q (q (q (w 0xd2c5cd4bcb87be 0x1bbe37788e09737 0x92429b82c102cd 0x185430888dd11c6) (w 0x20940b985d500be 0x29e4017819882cf 0xc840cc4bcd8862 0x2afc4d383690b5a)) (q (w 0x59c43b8bcd08fe 0x1e620b3c26b0f32 0x5545b7495b92b6 0x12bc26b87d50946) (w 0x2a744918198895f 0x1034257889d067e 0x18d416d88dd0ee2 0x1aac3818ac114ae))) (q (q (w 0x238c0fc82c11336 0x256c24d84870932 0x59c456882504d6 0xf1c0fc440d88ba) (w 0x121c24c843f12aa 0x12be20a80d30f72 0x126c47182c11335 0x1e62491c0d30f72)) (q (w 0x117449144af895e 0x2bd426e49238f32 0x35c06480ef0c4e 0x248c32e870301f2) (w 0x218446a84af113a 0x21dc412805f08ba 0x59c4568799081a 0x10d4456440d91c2)))))))) (q (q (q (q (q (q (q (w 0x59e3cc882502ce 0x23840b389291139 0xbc2184167881a 0x248e19089c2895f) (w 0x18d4123819b1435 0x5540a187710516 0x1ee409981350236 0x106420b80d30582)) (q (w 0x10ac3cc88250b82 0x59c46e8ac711c6 0x80c102887700be 0x6640ca8bcd03c6) (w 0x9ac0b9840d095e 0x46e4708799104a 0x4ce05c83c50161 0x2a9a0a1c92313ad))) (q (q (w 0x71c31a41678992 0x9245cf419987d2 0x2384155811a838f 0x12ac1ea80988237) (w 0x1bbc4db811a8133 0x10b208dc88b11c2 0x1752102c415005e 0x10362cb83c58c36)) (q (w 0x2db2377c22515b5 0x190421f844d078e 0xf3421d4923882a 0xf34220443b8a22) (w 0x248c56d495b8792 0x2024216842b005e 0x202608d888b082a 0x269e028803b01f1)))) (q (q (q (w 0x286e24c8487001d 0x141a499c34b1265 0x1bbc04e4507882a 0x46c404802f082a) (w 0x122c5a246ef9116 0x222c37786fc9013 0x2afe20c842c8ddf 0x2272560c53915e5)) (q (w 0x46c3778ac78b92 0x7960a981e48237 0x4be09782a50269 0x1412152c4bf154d) (w 0x121c21546ef89de 0x13bc2868a4095eb 0x19640df84bc8a1b 0x29d41ef83d50d9a))) (q (q (w 0x1c3453081b509ba 0x198c33288f30d62 0x155a25ec46b0cba 0x27f40a885eb145e) (w 0x11ac1ef83e707aa 0x17ae479890b0e3a 0x1acc0da8b0905f1 0x6fc2f584dd0e1a)) (q (w 0x17ae23588f314c2 0x1c0c26e8a7511f5 0x3ac315862f0bd6 0x2dc06580d91532) (w 0x210225ec46b097a 0x23ee41e85eb8b8a 0x28be5b881dd0d15 0x2d161be83850941))))) (q (q (q (q (w 0x3a5cfc5cb1081 0x2eea09cc139067e 0x24442778bcd92b6 0x2f125e8c345179f) (w 0x14445dd837d0786 0xf041cd8208978b 0xc9c5264bd3889a 0x2e7e5cf8834949b)) (q (w 0x26061c084931301 0xb1c5eac2e512cd 0x2f662de843e97af 0x2f6e1a28bc5978a) (w 0x23dc4df84f3173e 0x2f7641f882b0846 0x2f744198bd11649 0x20ac21188f7137e))) (q (q (w 0x20fc5b18841107e 0x132409c843e97a3 0x2f7620a8a6312aa 0x20fc30f8225105d) (w 0x2c945e8882d1056 0xa0e2ed82831082 0x2552322c4090c89 0x20ec29b83e70d2a)) (q (w 0x202c20a828300be 0x26fc4de882f136e 0x1a5641f89d3105a 0x1a5431ec63d0ef9) (w 0x27464e888328d2b 0x27445e8ca671059 0x1c0c2ba890b1222 0x20bc41f84dd108a)))) (q (q (q (w 0x202c29b8695137a 0xa0c41d83e7136e 0x26dc405883b0492 0x10944d3802293a3) (w 0x1df402f883911e2 0x9241f38537104e 0x1cd434086651016 0x2a54155872d12fe)) (q (w 0xf9c29b8695023a 0x8e4db880b0506 0x281c42f80530679 0x26ba41cc3e70a6e) (w 0x1b2c36386b30e0e 0x1a2435f883890bf 0x209c22f846913d6 0x2f444198357106e))) (q (q (w 0x15d42be891110be 0x210441f89d10046 0x142c34a89bd105e 0x20ec124828307ce) (w 0x20fc4df89b71016 0x8e41f8b63173e 0x2292141c4771785 0x266410446898d8a)) (q (w 0x2eea34ac4151236 0x2f141a284ef123a 0x1f6c33683450d2a 0x2aca34ac82b0b2e) (w 0x267426a46bf88ba 0x27ac4ec46c588d6 0x20cc19b83451056 0x14dc12185a69073)))))) (q (q (q (q (q (w 0x31613480c48487 0x105421589230859 0x144313485f8016 0x13842ea405780ae) (w 0x138641885eb107a 0xe141df82f1093d 0x113c21e491b8736 0x20bc1cd891b0412)) (q (w 0x8c2f38bd3137a 0x138426885eb107a 0x181c2d48604889f 0x13862de86f50b72) (w 0x822302c4b51725 0xda248dc4c90996 0x247653183210272 0xd14277822d0a29))) (q (q (w 0xdaa116c5910b26 0x1d4390459180d2 0x248e1be8aba8e43 0xcf24cec02311f5) (w 0xcf61ac8361006e 0x13524d7c1551459 0x2de24e8c4b107aa 0x10fa503c06b0686)) (q (w 0x2612516c415008a 0x10fc21e83370946 0x17ac155883c930b 0x2aee4db880a9567) (w 0x25542268a0f0411 0x2d8e20a89590856 0x2d1a08ac1150805 0xcb436a4403890e)))) (q (q (q (w 0x2de61ea8676968f 0x26025c9c2310b25 0xcba4c0c15f0016 0x174a016c02d0746) (w 0x290c5384bc38a72 0x1e1c06987a89487 0x2d025e8c82f178b 0x3e412080e701d6)) (q (w 0x1d0c359866505f6 0x2d0629c8bc30f46 0x39e07380eb0c4d 0x2f4e17082dd0c51) (w 0x11425efc34915fd 0x2e4c2894451883e 0x97c06182770502 0x2724118828a97c3))) (q (q (w 0x28f45f04231835a 0xf24151801906a2 0x97c27785150516 0x107420c85b90022) (w 0xa0413b4011883e 0x62151c25f0546 0xe84197857112ca 0xb3413985050a06)) (q (w 0x2c27780c311d2 0x107420c85b903c6 0x4428940c3883e 0x4627780c30546) (w 0x13bc00882ad0c61 0x140c105827a8023 0x173444640c3831e 0x24b2139c8ad0417))))) (q (q (q (q (w 0x8c40f642a39486 0x13bc00b80110186 0x2c9c37d401184be 0x5b44a887fc8463) (w 0x29c444c42ad82d6 0x97c27780c2883f 0xa8e14882a28187 0x13bc0d7851512d2)) (q (w 0x8c6008823104be 0x97c11882a31465 0x141450b83008463 0x18c62f486f88547) (w 0x2eba4b4c2a30326 0x28ce5ab85a90d26 0xdfc1c385010a22 0x25a40c983790606))) (q (q (w 0xa8e27780110546 0x17c29c89ab1785 0x7ac15686b49357 0x8c420a85c30546) (w 0x2bfa151c4ef04be 0x162c2b842ad869e 0x9ec281800f059a 0x13bc18083790656)) (q (w 0xdfc51986f8859b 0x14142808193176e 0x30c0f6896f059a 0x14542888ba1035a) (w 0x8c4156801104be 0x17e42b842cd89de 0x7b42e181ad0b1a 0x9ec007896f0836)))) (q (q (q (w 0x64c28285030656 0x4412f80c30606 0xb341a584ef055a 0x15ac52a40118462) (w 0xd14008800d02d6 0x8c415682a3059a 0x5b43fe401189de 0x5ae2e288dc8187)) (q (w 0x1e620b6c41b0eb9 0x171441242318b8a 0xb3632f8a568547 0x164a2b5c3cd1725) (w 0x244a2fcc545070a 0xacc52b465f851e 0x14645c9828a8df3 0x1e144b187868ebb))) (q (q (w 0x20444b188128ffb 0x290e5b685009467 0x88a52ac4170859 0x91c384422384ca) (w 0xc0c180836e94e3 0x2d5e200837295ff 0x17cc10a83910cb1 0x6d453082fb05ea)) (q (w 0x22543ff8950842b 0x118456143918aba 0x17ce55484d709b6 0x1e723ffc5c50fa9) (w 0x2552561c47f0916 0x9a408a4ba1898a 0x9a60ae8a04822b 0x10ea369c52d0da5))))))) (q (q (q (q (q (q (w 0x13bc590443b8696 0xe261c483b8940b 0x2ca04cc3390131 0x91c02c40b38186) (w 0xee650786da80b3 0x2d0236dc5311281 0x13dc10a494180be 0xb04212899a842b)) (q (w 0x4bc101813489ef 0x99c0894203872e 0xf461fc83d08227 0x17ba590c00f0c61) (w 0x194c1b44447888e 0xd0642b83410b1e 0x1412469c3df11a5 0x172c4364b41864a))) (q (q (w 0x2f862e288c6976f 0xfee1fd84c309c9 0x1f920a6c1530299 0x58c0824be388ba) (w 0x2f964db8822820b 0x3f2344c6890fd5 0x25c40114be780ea 0x2fa6155879701b6)) (q (w 0x1edc24789290dc9 0x1e5c4b8883f01a6 0x20fe5f488890556 0x24ba5f4c3511775) (w 0x1ae25f5c41708fe 0x2c6c2804bed848e 0x2b742314b1b863a 0xe00186270c5e)))) (q (q (q (w 0x118e44885cb1139 0x2b7623284750db1 0x2fbe38987510e95 0xdea32ac3110ca9) (w 0x15541fb4bf18622 0x11ba1fbc241058a 0x12ac252837b13ea 0x2d8c416446f917e)) (q (w 0xb7c52d85ec894b 0x2d8c4e044ab8572 0x3b41664555905a 0x25fc3f5863c81db) (w 0x152429585a70e5a 0x2cbc39242cd933a 0xcc044808d0422 0x189c09881350d1a))) (q (q (w 0xdec15982b9058a 0x76c065845d160a 0x23cc4d881510bda 0x20dc3ed890b0e1e) (w 0x26742a4852b104e 0xae459e842682a3 0x13e438a8bef0dd6 0x23c40bb8893043a)) (q (w 0x152429586790e56 0x5420edc05f0492 0x1df40ed89d302c2 0xfac41887610556) (w 0xb341f383e107ae 0x209c41b882b13d6 0x546124899d09e6 0x14ac3878a9b1339))))) (q (q (q (q (w 0xc2448f89c083b7 0x76e1e9815103b6 0x846420869513c1 0x20f42aa815106ae) (w 0x27ba166c8350bd6 0xe3442b83450946 0x15d4166883111ee 0x76c381872b1126)) (q (w 0x5442118249133a 0x20d42f5883d0aaa 0xb3605b8b0883b7 0x243c54f82111061) (w 0xd5c0ed85a70e66 0x17ac41e855502a2 0x26742a4852b0492 0x12920a8c5cb106a))) (q (q (w 0x54442041db88d6 0x84619c871e82a3 0x1bba19cc3290861 0x66c0b9891501ca) (w 0x25fc4c981c315e6 0x58404140e580be 0xf4c28181fd13da 0x2a3c2d285470ec2)) (q (w 0x54441982490b42 0x94a041c80b0a6e 0xcac377425384b2 0xd2c4ef82090322) (w 0x190452089c9054a 0x1efc2ba84c502ae 0x1ab4396897d0106 0x2c545cf80e509de)))) (q (q (q (w 0x1f6c40582490a6e 0x20b44158a4f1076 0x26f4417884116c6 0x20e4db82ab0efa) (w 0x20c41981511575 0x2e7a041ca4f1076 0x293c41d83570d2a 0x20e04189bd105e)) (q (w 0x8a0a8c345173d 0x76e041883103b6 0x2254227891f13d5 0x172c0498835028a) (w 0x2ee418480330e4a 0x2dc3df891b084e 0x242c5b886870d16 0x1c3438186b30cca))) (q (q (w 0x151c0fd82b30572 0x1df413a898709ae 0x20dc56a87a11566 0x76c0418831104e) (w 0x253425189b71016 0x8c4208b63105a 0x179c20685568127 0x2c920a2c0230106)) (q (w 0xe2c0a284f31072 0x2dc38c87bf1236 0xae45b886870c52 0x7ec359866512fe) (w 0x9d43868705130e 0x209c41b877d071a 0x202c0ed80831062 0x20b404984a3136e)))))) (q (q (q (q (q (w 0xaac011884116c6 0x24c0a884408127 0x5165178840816f 0x27ac220833713b5) (w 0x80c1d2849e82a3 0x16f420d85050a02 0x76c0a8883283f7 0x18f40498b63105a)) (q (w 0x26dc40580b71056 0x29840da814482a3 0x1c0c3a9838d11a6 0x1bb448586eb0d66) (w 0x20dc5b1882d03b6 0x8c0418831104e 0x26dc40580b71056 0x4a42938834828b))) (q (q (w 0x2c641f4828b062a 0x14140aa81910ec2 0x274c18489c303f6 0x16f419b8145084e) (w 0x54421e84410b82 0x2d8c41684bd0f7e 0x2dc415863d00be 0x76c4db880b0126)) (q (w 0x179c41388370fb6 0x270401180831062 0x270c013896c8047 0x112c34d40838b7a) (w 0x1cb2049c2c50482 0x24442ba8a9501ca 0x2de29b824907ce 0x15c19d84d30bed)))) (q (q (q (w 0x252a072c0e90c5e 0x8c47d40e9811a 0x5161a581708047 0x54628083a51319) (w 0x15c07c80eb0621 0x2de4065837b13fa 0x13720b8ca7511a6 0x15441214191842a)) (q (w 0x1261e58048836b 0x4ea0edc6131291 0x18c209dc4c1098e 0x122c19c41fb8766) (w 0x97c14782788407 0xd142c886308413 0x1a431842158d6e 0xda2121cbe701fa))) (q (q (w 0x274c3d342758686 0x143c03f43118046 0x98417d407f835e 0x2dc458888ee84c3) (w 0x1734156889a862b 0x290c2438a7b06f2 0x34c06d87b71112 0x140428188e30b16)) (q (w 0x13bc42b85d50b52 0xaac3cb80110046 0xe3615587848677 0x14fc1bc82ad132d) (w 0x11ac23987850ee6 0x1e645ce877512ae 0x140c0b980110046 0x2bd43d443cb89de))))) (q (q (q (q (w 0x21e4521841701a6 0x103622a854487c3 0x99c20e8939087a 0x17341f082ad06f2) (w 0x78c1e580db0236 0x16a42808503158a 0xcec4db82ab0baa 0x215c00880230b16)) (q (w 0x2dc409433b89de 0xcb41d288948797 0x18c427789c71342 0xf121f0c4ef086e) (w 0x1e5a19dc33b09a2 0x15c4562444b8556 0x1e4c06d8884889f 0xafc0aa87a888ab))) (q (q (w 0x194413080b10f8a 0xf4c20982270466 0xdbc2f2889d0682 0x1344008802306e6) (w 0xcec4c588570aea 0x278c44a854709de 0x9c4f18a330492 0x187c1928b41072e)) (q (w 0x2c600884ef0676 0x1ff4113c0db10f1 0x44011861f0467 0xcec05886310d6e) (w 0x1bca058c4ef17be 0x1f02058c0b1052a 0x98640788770f9a 0x92441286050f79)))) (q (q (q (w 0x1c1c47f872f0b46 0x9841f384db0e02 0x3c55381670946 0x2b142a385670776) (w 0x2f3c1a585e503c2 0xcec27788570aea 0x219a130c011136e 0x98451987fd016e)) (q (w 0xcec30f80b1136e 0x36c01140b18022 0x2c43c988850022 0xf2c43340b18556) (w 0x26dc34f40b7936e 0x10dc4e3863084c3 0x78456285f50bf6 0xab420a843b0b26))) (q (q (w 0x13bc00889b70baa 0x1e1c05b8896864b 0xc94008833b0c3e 0x215c05882ab04c2) (w 0xcec4df833b09de 0x99c20e89388163 0x2de27782ad06f2 0x6541be800917d1)) (q (w 0x2254377898d040e 0x2c4c442426189de 0x81441f8a1f064b 0x151c3778207032a) (w 0x441558023112a 0x1dec06d88108677 0xaac2ea861b0676 0x81c0ca82050046))))))))) (q (q (q (q (q (q (q (q (w 0xcee3778011112a 0x21ea1a0c6110fcd 0xeee3c4839781b6 0xaac2b3800f0682) (w 0x81c0ca82050046 0xd2c3778011112a 0x2f3428842058676 0x186a102c4ef040a)) (q (w 0x3a0b6c16d054a 0x18441dd432b8656 0x170c56281e30a8a 0x18c4197841d0742) (w 0x9fc0b68b6d0656 0xaac15685d50bb6 0x1bd410280110046 0x13bc288834b0a26))) (q (q (w 0x7842f28a3082db 0x13bc2818ac5016e 0x193c3e3433b8022 0x2a9c0b388ad0946) (w 0x205445382490b3a 0x2eec0f085e48683 0xe841a08611089e 0x15d42ea895b0676)) (q (w 0x44277820502da 0x37c3cf416d8162 0x37c3d942059022 0x8c1028a1f110a) (w 0x289c03f80b502c2 0xf842e184210016 0x23b413f8385079e 0x28142c986530bf2)))) (q (q (q (w 0x7840f182010bca 0x184441f83a7089e 0x4415585db09de 0x186a100c5470baa) (w 0x802102c88d0c3e 0xc444b942018742 0x21e406f87a884ff 0x1fc05a816104fe)) (q (w 0xdf41e783e1144e 0x164c32985f911da 0x7840f185e5140a 0x140c56289ed005e) (w 0x814308820103fa 0x8c15585d509de 0xdcc130407f8022 0x9c277898d073a))) (q (q (w 0x4444a8207032a 0x184444641fd8dde 0xf8443c42018c3e 0x113c0f180db0a8a) (w 0x13bc1a8837d070a 0xaac3c380110046 0x8141908226840b 0x4401182ab0f0e)) (q (w 0x14340d785cd03fa 0x7f403f85130a22 0x13bc15585d50402 0x20fc455407f8022) (w 0x2c40b6807e83fb 0x2dc206864080ff 0x15842808503005e 0x167205bc4ef03c6))))) (q (q (q (q (w 0x7b42af826512de 0x445cd80b7158a 0x1fb44df84ef09f6 0x293c456820b149e) (w 0x1fe4db80b100fe 0x200a058c52915ad 0x232c07240b78582 0x912072c0d70192)) (q (w 0x29ec2f4416d83ba 0x101c27641e392a6 0x2d2c37386ca8403 0x14ac344420580ba) (w 0x253c155877a840f 0x82e4db89710046 0x23e2113c2c50d19 0x2842105c07f0416))) (q (q (w 0x36c408848f1252 0x239421c4261929e 0x123c0f183491176 0xb16247842a84ff) (w 0xbac37180b30a25 0x17040d786f71686 0x4ec27240b38b7a 0x2cc353820314fa)) (q (w 0x2ce0ab848f14f6 0x25fc218830906c9 0x4ee5d583eb0d5a 0x4ec20b80b30ed1) (w 0x105444780ed0f92 0x9fc435805f058a 0x21f2059c2c1091e 0x98440b80b301b6)))) (q (q (q (w 0x2ce10589b700fe 0x2cc076c9710045 0x4ee069879e8167 0x1eb2101c0d30045) (w 0x4ec0118203129e 0x2cc10589b700fe 0x20fa059c9710046 0x1eca059c0b3136a)) (q (w 0x1aac5c182039562 0xa5c16082e50f02 0x150c3e7881f11ba 0x37c101420b852e) (w 0x8c06d8793052e 0x34c3d94203910a 0x10545064261891e 0x1e4c130842a84ff))) (q (q (w 0x20fc101820b04fe 0x25c445a8023136a 0x2ce4db807f0166 0xf544fe80e506f5) (w 0x135c26d8aa908c2 0x13c1c980d70442 0x80e14b832481cb 0x34c3d98a0f1435)) (q (w 0x272105c4150856 0x82e20a820b122e 0x1974361870301c9 0x324298805f0f02) (w 0x8862de8bde81cb 0x225c130c3630789 0xa5c3c982030416 0x1fc4b880230bb6)))))) (q (q (q (q (q (w 0x10d444742038166 0x21d2105c94f10d6 0x82e105889b086a 0x169c15985b913e1) (w 0x1cd424d8a57085e 0x1b9c5e886af0612 0xf9c02f86db0aa6 0x219c1078233111e)) (q (w 0x8c124820b0c3e 0xa4414b8203136e 0x1e5a105c07f053e 0x1e2c3c3894f0c3e) (w 0x80c03f820b041f 0x82e1488023052e 0x1b0a108c2110619 0x842119c2c10ff2))) (q (q (w 0xf9c29482330192 0x84605b846101ae 0x3dc02b809913f9 0x23d423082110192) (w 0xd8c41182c1016e 0x205c3bd880f1026 0x1fc105881b101a 0x8c14b8203136e)) (q (w 0x98440940578522 0xa5c05989b70ef6 0xc6a04cc2910046 0x135c26d845d07a6) (w 0x253c1b186e4816f 0x88421540f78046 0x2f4443c849b03c6 0xa5c4a780f71136)))) (q (q (q (w 0x3de148802301b6 0x243c027862f08dd 0x295c35686b10c42 0x223c1b188b90582) (w 0x32406b80f71162 0x217207bc2910046 0x213c424894f06c6 0x80c03f80f70046)) (q (w 0x83c04c80570522 0xa5c101807f0132 0x71202bc2910046 0x295c17c863916ca) (w 0x14ac0bc86ab0cf2 0x1b9c2a640998492 0x278c48f804d07a6 0xe3418784250f06))) (q (q (w 0x1c3c27e83090dfa 0x10cc3c7850b0132 0xa44011817900ae 0x92403f878b0a56) (w 0x26dc14b877b0406 0x1b9c36d85408133 0x14ac12483e700be 0x3dc5ed886481ef)) (q (w 0x204406d887d1116 0x8c4db807f01b6 0x26410180570522 0x89407b87a483c7) (w 0x1fc06987ad0f72 0x15c14880230406 0x26dc09d81e30132 0x78c53382910046))))) (q (q (q (q (w 0x261202bc09900ae 0x2cc1e2409980be 0x4a421f405780ae 0x15e02b85da81ef) (w 0x262094c0010045 0xb7c5af413b882a 0xaac3c441e3856a 0x92441480228417)) (q (w 0x1eac5338396841f 0x187c446820f057e 0x1e24011894f1156 0x20542ed82970522) (w 0x2cc1018057113e 0x82a02bc07f136e 0x31c09640b381b6 0x2b2c3b387c702ce))) (q (q (w 0xd5c3c086ab0c6a 0x119c16088ad082a 0x21ec4df85970baa 0x15c03f889f0166) (w 0x31c1128868818f 0x2ce13980b310f6 0x3b405989b71029 0x31e52780568167)) (q (w 0x80e2498483001d 0x772059c0c70165 0xc545b885f30726 0x2ca063c05f0eae) (w 0x1e0432e40f781ee 0x269c109420b8582 0x17c29889e5041f 0x84e50d842a8423)))) (q (q (q (w 0x8862c5834b0a2d 0x286a119c31f123d 0x240c4a985bd12ca 0x9ce06d812884c3) (w 0x1fc13989b90d9d 0x259a13fc0b308d6 0xacc13b42978ada 0x27dc148825f052e)) (q (w 0x2cc235827f0ef6 0x205c139878a84ff 0xaac4db827f052f 0x203a13fc07f0166) (w 0x26dc13f878304e6 0x9fe059807f0556 0x1f0414fc1670259 0x3dc01181f1173a))) (q (q (w 0x219420a85db0522 0x2cc02b807f10ce 0x1f8c10841f184fe 0x5e432e86790d86) (w 0x243c35780c6858b 0x84433f867d1396 0x1c3c58389ff0416 0x32406b82c51276)) (q (w 0x4b2063c53102f2 0x10540b38211941e 0x2e74063887d0f92 0x1fc28580010046) (w 0xbae059827f0f1e 0x8845ce829f0f79 0x105414880f70046 0x1fc17588110bb6))))))) (q (q (q (q (q (q (w 0xbae13f80b300ae 0x8845ce829f0ee9 0x176c20a80f712c2 0x2cc03f82eb071a) (w 0x9fe0f8827f00ae 0x1e1c40980c70251 0x1fc285827f111e 0xaac0f8878f0166)) (q (w 0x84c04e40c7936e 0x105407b822103e3 0x34c06d87b71112 0x1e5c03f80010046) (w 0x1754307889b0556 0x31c5f280b300ae 0x173402b85d50c1e 0x31e15587868003))) (q (q (w 0x3de50a80db0b9a 0x17bc3bd8aab0ea9 0xb0423580db052e 0xaac21980b300fe) (w 0x84c06d844a8427 0x26dc02b85d50c1e 0xc12109c9710046 0xab444185ab0466)) (q (w 0x11042de84cb10ae 0x2e743e1891702ce 0x1fa44a682131112 0x2cc07b8433068a) (w 0x402b85d50c1e 0x2d7a07bc9710046 0xd242c38765048e 0x2f7c2df86f705b6)))) (q (q (q (w 0x1ea429f82610df6 0x2e7416087c501a6 0x226c44780c71026 0x175430780b300fe) (w 0x176c14a89710046 0x407b822500ae 0x1b8c37840018b9a 0x245c4a6854b0b7a)) (q (w 0x403f8345044a 0x9cc4db8824818f 0x10cc00080b300fe 0x222c20a809c81ef) (w 0x403f80c701ee 0x24ac0dc86f0813b 0x1c0c18580b7035e 0x2564243878103f2))) (q (q (w 0x1fc45d80b30856 0x8c16089b7104a 0x165c50485db0522 0x2de02b85d50002) (w 0x16f420c8bdf0de1 0x21dc06987b9016e 0xa4401182c101ca 0x28244db85db104a)) (q (w 0x218403f88bb0b2e 0x27444e80b311aa 0x27602b85d50002 0x3e43c080bd0589) (w 0x98443b805f0416 0x7441280d30f72 0x36c445809d136e 0xb0403f88bb0a16))))) (q (q (q (q (w 0x165c50489710046 0x18dc02b85d50002 0x2bc32c40018002 0x15e131827a803b) (w 0x3f439380610609 0x3c50d833880ff 0x2be20b8af4813b 0x23f2059c6e3146d)) (q (w 0x2ae42d640b7893a 0x31e0078312817b 0x2b7a072c2490e11 0x2c8207bc42b095e) (w 0x1b2424181f9802a 0x640fc420b8926 0x8060b0820083f3 0x8044ee84eb03f1))) (q (q (w 0x15f4484421382c2 0x31e00a80c6844b 0x7e2119c25d09ad 0x7e212ec489093a) (w 0x7e2130c485092e 0x45db426387fe 0x237213fc87704e7 0x446082978b96)) (q (w 0xb165c2878c853f 0xbae00085cb1181 0x2cd2185c0011101 0x72e200831d0396) (w 0x2062100c4930401 0x2662186c0011716 0x2db436a4311882a 0x9de13b80228627)))) (q (q (q (w 0x2f218dc33f0fe1 0x100c08f431f8cda 0x22436a8b470652 0x76a044c1551436) (w 0x1fc1dc411f880a 0x6360c6802283b7 0x8a0c0c1810045 0x239c011427984f2)) (q (w 0xce64748022864b 0x8a148c2910045 0x9f4011427b84f6 0x61e0c3802284fb) (w 0x8a146c28d0045 0x97c011428f851e 0x9c6138802284bf 0x8a0c4c1890045))) (q (q (w 0x64c011418f831e 0x65613581948327 0x8a16ac2d50045 0xb2c01142d385a6) (w 0xcee4f980228597 0x8a1a0c9910045 0x28d401143519226 0xb6613582d886cb)) (q (w 0x8a1bec26b1385 0x1fec011438d934a 0xe8650580228727 0x2c4a158c2b10045) (w 0x2d4c01143bb84d6 0x74e0e980228797 0x8a1e7c73b0045 0x9ac29d43e18d26)))))) (q (q (q (q (q (w 0x101e135861e8807 0x8a097c26b025d 0x44011440d92d2 0x104e55680228023) (w 0x8a041c26b0105 0x197c01142098412 0x15e02b80228843 0x8a0a1c26b0285)) (q (w 0x443f402381ee 0x279c1af40f7910e 0x12640fc426b8386 0x201c44c4435890e) (w 0x98e1f98262886f 0x2cac4ee8b3909d9 0xe9c5ba43f38d4a 0x216c0c98031085a))) (q (q (w 0xae411343a7957e 0xd145408214844f 0xce61478338842b 0x2ed2216cb8f1185) (w 0x293c5d744398ef2 0x7e221dc6310de2 0x122c18883890b2e 0x26b2188c92908fe)) (q (w 0x44094438982ae 0x113e2de875c8897 0x119e39e848109d9 0xbe432b8a7516cd) (w 0x11be35586c30e06 0x118a239c06901f9 0x420f44638002 0x142220fc5cb1122)))) (q (q (q (w 0x2e1c1b941898312 0x1206231889888ff 0x120e44c80010c91 0xeda242c41f1139) (w 0x1c843a643b789ee 0x1282244cb7f14fe 0xefc06344938736 0xc84280836f073a)) (q (w 0x2dfc39084170b7a 0xdbe4eb848914fe 0x1284599855d1485 0xefe20b89d6873b) (w 0xe6c20583f5073a 0x1eba1cdc32106d2 0x171c3c644898b8e 0xe7224bc36f01a6))) (q (q (w 0x2a741908a630d3a 0xd1424b8488893f 0xe6c1b785c9178a 0x1dc04189d68913) (w 0x72c0ca40838642 0x72e59a85db0b2a 0x1e5424bc0d30f69 0xdcc01381cb094b)) (q (w 0x11342508493166a 0xc441a2849f12aa 0x12241cd836f0642 0x72c244892c8397) (w 0x157430785ae86e7 0xd9c1e48a4f168a 0xdcc0008b3706aa 0x72e190839b0396))))) (q (q (q (q (w 0x1ac51e87590941 0x275c32681430b7a 0xc840e5800914aa 0x52004c3210862) (w 0xc1451e806b14d2 0x29ec2de841706fa 0xc845bf8429138e 0xc141fa8a0680d7)) (q (w 0x2dfc20c80c706fa 0xfd413a41438642 0x50c4eb41cb802a 0x240358499090e) (w 0x50c041847e8287 0xc84004806b090e 0x72c1e583828013 0x275c05785bd018e))) (q (q (w 0x2455f8b7f1242 0x102c1ce406b8642 0xe0c18283690852 0x2afc5bf830306fe) (w 0x2e02035c06b0642 0x240a041c1cb0802 0x1aa057c3cb0b7a 0x2405783210106)) (q (w 0x105c0634009877e 0x173c44c406b8832 0x2be2de898c8107 0x10c44eb89210936) (w 0x125c063c0090642 0x20820a1c36f0f2a 0x49459f41cb871a 0x1ac4323890f015a)))) (q (q (q (w 0x4961f682490d5e 0x49c09185b1167d 0x9240928bab07da 0xe23880028247) (w 0x34433f80ef121e 0x230c29081c50632 0x108c02b81730022 0x9243ca88cd10b2)) (q (w 0x13c00140578176 0x1ac4310890f01a2 0x15c1598a570d5a 0x1c4032885b0176) (w 0x108c0e581230eda 0x1ed402688cd10b2 0x23641b78795018e 0x2262001c1430012))) (q (q (w 0xe001804f95c2 0x293435d80af13ad 0xc45480090642 0x15e06987948007) (w 0x19646184ef02a1 0x12345618343074d 0x245f5826306d6 0x2cea038c0030642)) (q (w 0xdac49780230b82 0x2fac1318071157e 0xc004832116fe 0xacc25682988047) (w 0x29e422e825f04ee 0x22a400488d90492 0x263a011c04f0046 0x20840c481d3074a)))))))) (q (q (q (q (q (q (q (w 0x241908a790046 0x2a4413d40238006 0x1c65b9885a809f 0x2402785ff04f5) (w 0x2afc038404f874a 0x64c0c7857105d2 0xc0048321009e 0x9c44b6404f874a)) (q (w 0x2b8404140718b7e 0x13c28084ef1186 0x8e011832100e2 0x13e0118aa3086d) (w 0xdb458d83c300d5 0x2dfc206834915d2 0x13c20c80090642 0xc190892f151a))) (q (q (w 0x172c03240238046 0x13e004832111c2 0x13e0278aa31259 0x13c0118363100d) (w 0x1102011c36f0f2a 0xba419f836b0782 0x13c00183211546 0xc01188988007)) (q (w 0x8e01b862e8007 0xb0417d81f51439 0x174c0f98006806f 0xa8c1868820800f) (w 0x1961f38908809f 0x2ef2035c2e31605 0x1874568407187ce 0x450082cf1686)))) (q (q (q (w 0x2be11485188107 0x31e1b083ad0da5 0x34630982d50c11 0x3be3ce80011615) (w 0x412091c4bf0f39 0x934027876d0526 0x18ac18a41058492 0xedc39c412581ae)) (q (w 0x50e02e8bec824f 0x5460cd81ab009e 0xd841ac801f0045 0x8e2e28794803f) (w 0x62644589631139 0x29920c7c5b70c05 0xfc1ae4193807a 0x5645b7403f80a6))) (q (q (w 0x1d0c359819082b3 0x1d04487873911e6 0x72e5c3836a8323 0x74e3a389151449) (w 0x22da0f9c7e915fd 0x19c02741f58006 0x8a6000879080cf 0x3ba138ca190bdd)) (q (w 0x73c02742759476 0x10cc35b81f2839f 0x132c264859c83e7 0xb7c120868c8533) (w 0x2dc455b82f505f6 0x238403288d88483 0x147c29988c280cb 0x1f2c2e587d48547))))) (q (q (q (q (w 0xbd6000860a85d3 0x34624a856501a1 0x1f5414885c50fa1 0x17643ff87d08607) (w 0x13a181c7d30606 0xba4219844b0562 0x1f12158c3030f8e 0x210a158c2b113f6)) (q (w 0x27d433b42e99366 0xc0e15e8ab70cb2 0x1c9a186ca490c0d 0xe0405b431582ba) (w 0xd0e3f48ba8816f 0xc021a4c0011781 0xd2442d83330686 0x79c1384333964e))) (q (q (w 0x4a422c87130ea2 0x1c6c18489b7009e 0x437f86a70876 0x2e944008333082a) (w 0x20120f3c3010df6 0x200431881e7137e 0xc043bc8301174a 0x2c8a138c5c903cf)) (q (w 0x9c440083338002 0x9e20f3c1e70602 0x5bc3bc80db0522 0x5be1bc86df0602) (w 0x7ac20a86b511a1 0x9c619986fa83d7 0xc1c1bc8a5303d6 0x5bc318830103ce)))) (q (q (q (w 0x2eba0b7c3011746 0x2efc37887f50002 0x1e720f5cbb503cf 0x7ac37d85c9137e) (w 0xdfc1c383830c62 0x10ba13cc6e103ce 0x13a00dc0d30036 0x102c13143019592)) (q (w 0x5e00b81e684c7 0x2c3a0f3c4c50531 0x30c320429980da 0xc1e29e85888187) (w 0x1952199cb7f1239 0x11ac56e42ff85fe 0x1fe0ae807e8687 0x154a063c52d018d))) (q (q (w 0x91c10243558a6e 0x95612a804e840b 0x13a12bc257009d 0x60402741838306) (w 0xa5614a804e8303 0x13a12dc25b009d 0x1e4027425184a2 0x1f603e804e80f3)) (q (w 0x13a039c073009d 0x18c027406f80de 0x61e0c3804e80c7 0x13a149c293009d) (w 0x694027428d851a 0x69e0d3804e834b 0x13a0d5c1ab009d 0x62c0274185830a)))))) (q (q (q (q (q (w 0x1de03b804e8317 0x13a0e4c1c9009d 0x74402741a98352 0x13e0e6804e83a3) (w 0x65a0d8c1b30361 0x6cc0ca41978366 0x2060d98080832b 0x174a0d9c46114a1)) (q (w 0x17140774127824e 0xe1c1bf86f10b96 0x6ac28a40ef8706 0xd864ca899a839b) (w 0x1f621b1c7810e71 0x1de4077436780a6 0x36c38540ef81ea 0xa542ee40ef81de))) (q (q (w 0x259c57b8bb286d3 0x117413c82c104f2 0x1b7c20a816f0daa 0x2e9c13880ef81de) (w 0x216a077c0ef0df6 0x9c65d2816f8692 0x1ce447984470321 0x1d0448784dd075e)) (q (w 0x13e0d5804e8323 0x2abc138427984b6 0xa1a1a4c29300e6 0x1bc05c436b8526) (w 0x7b21b6c08b04aa 0xd52128c25704a2 0x2f8c3c043558492 0x87455e437387ba)))) (q (q (q (w 0x18e42cd857900a6 0x19e40bc824906aa 0xde615e82b50e56 0xc3c2378b79162d) (w 0x8d43e887030a62 0x25ea11ac8cd1002 0xd9e29889e506ce 0x117c1bc823511b1)) (q (w 0x37c3da830f08ba 0x14c40bc8ab50eda 0x67c46182c111be 0xad415e867906ce) (w 0xdf607088cd019e 0x23641d583170469 0x1ed4187837913fa 0x5e455a876d01be))) (q (q (w 0x230c16088df0a62 0xaf433c8367033e 0x38446680cf056a 0x1c4c2ac8730846b) (w 0x109c19e86e907ce 0xc3c1be823506ee 0x67c16086c30a62 0xad415e867906ce)) (q (w 0x1c7407088cd019e 0x8d60b286c114ee 0x8d41ba83df0679 0x14c418781650d82) (w 0x19e41b3819f0d86 0x233406782b5057a 0xad41b3803f01c2 0x33c298830f119a))))) (q (q (q (q (w 0xfe361867901c2 0x9bc34b871312d5 0x3d43bf803f02f2 0x1ac470403f92ea) (w 0x25fc4fe8687076a 0x1ca43968a7711fe 0xf9c1aa88a500a6 0xc342a3855d11b2)) (q (w 0x4d4016808d032a 0x8143b6815d04d2 0x29bc46680f50efe 0x117406f87b51216) (w 0x402035c88708d2 0x48a070c29300fa 0x36c44341238986 0x157c1938508846b))) (q (q (w 0x2e402080b484d3 0xae01581948083 0x9c2010c02102f9 0x8b41e180b30b5a) (w 0x2ce1a28ae309de 0x31205cca1b12a5 0x1cc08040c58222 0x13bc0c58a168223)) (q (w 0x62e163885482fb 0x652116c32d0df9 0x99412843178b2a 0xc9e149836b03a2) (w 0x2ca18ec31d16ad 0xa542ed433d8d6e 0xd9e0d5834886ab 0xa24143822303a1)))) (q (q (q (w 0x88e0008b8c83a3 0x73a04dc0630135 0x4c00b41cf83a2 0x69c2c6400d801a) (w 0x5400c82708027 0x1eec3bb4017801e 0x16dc128850114a6 0x3449286bd054e)) (q (w 0x130c27141d18aba 0x6400a80ee84a3 0x202400b400f801e 0x218a00ac73d16aa) (w 0x3ba00cc1850ac2 0x9f2039c06700e6 0x2be443740ef8302 0xa340d484128303))) (q (q (w 0xa3416980ee830b 0x6a611f837a81df 0x7e0678425003d 0xb042358191130d) (w 0xf544bb41918ba6 0x6e620e81b8847f 0x1d7a081c2930205 0x5c2153c16102ae)) (q (w 0xf6c33b41718302 0xc0c0d482fa85a7 0x1b345b082e105ba 0x1d0c3598a9305a6) (w 0x1d044878a750fc2 0x24fc00e85a68353 0xd9c0e7401d95e2 0x13bc15681ab0526))))))) (q (q (q (q (q (q (w 0xb4e2028016839f 0x19bc137874b0041 0xb0401b87a31612 0x1d0c31d86b30a66) (w 0x86566873911e6 0xc0e4678b690f45 0xb7417081bf16f5 0x234c5bc86cd0606)) (q (w 0xba40d4887114ea 0xd9e2e98741121e 0x7120d8c22b0361 0x29dc32c80530476) (w 0x1f8411f84a913fa 0x8fe0ae86428477 0x17bc15d826d0475 0x153c03883e7036a))) (q (q (w 0x1ce447987430d02 0x1cfc3978741121e 0x1c623585350ba6 0x9ea11dca4706cd) (w 0x24cc00b43679472 0x11e02381b086ef 0x29d44698b790d99 0x71410d80348363)) (q (w 0xbf201ac17912f6 0xb0417b42fd80a6 0x6c41814379876e 0x174c3f08741121e) (w 0xaee15d85ee8607 0x18c21bec05b0d21 0x26a1bfc06300de 0x22400b8271011e)))) (q (q (q (w 0x1b5c4fc408982aa 0x26e20a8443066e 0x25021c0c05f0dcd 0xb84113438381ae) (w 0x1b340df8a8b05f2 0x6cc14d8b7906f6 0x2f2c3a186b30a72 0x6ce5e18741121e)) (q (w 0x93c52f80d701cd 0xdc5848bd30d1e 0x1acc33288f305f6 0x1e8c3a1873905c2) (w 0x2af201bc2c10ba6 0xa740fb821b033e 0x23c456082f91602 0x7de29c824914ae))) (q (q (w 0x6a625a81a91115 0x1f0c10dca9302d9 0x86c47142278faa 0x6a4113845b1112) (w 0x243c3a186b30c46 0x1cbc57c816b0e82 0x250a0d4c5d30e7e 0x4220c8c1a90322)) (q (w 0x3060a0813f0182 0x222a084cb491115 0x17140844141963a 0x6463bf81910213) (w 0x16fc22183cd0a31 0xa4c0d5836b128e 0x5c1188adb0696 0x7e20c8cb770322))))) (q (q (q (q (w 0x18cc47183ab08b6 0x2a4c54f845f0faa 0xf9c4bc862302e2 0x10cc46e88611116) (w 0x1d0448787430cca 0x174c39f872f0302 0x21920b8c1910b8a 0x5044bc41a981b6)) (q (w 0x6a40b885c511ba 0x6442e98741121e 0xcdc4ea89f882e3 0x73c4a387dd0886) (w 0x128c56d82930356 0x171444587990c46 0x188c0b686d102d6 0x1acc0b8838b12ba))) (q (q (w 0x1cfc39781810e86 0x5c65bb816b0ba6 0x6ac1938aaf00e5 0x3456d82930303) (w 0x5c62e281710f32 0x5c40c8c0db1285 0x99c039810282e3 0x1ca0d4c293050a)) (q (w 0x1f7a085c1310216 0x17142918799039e 0x4c64a180db02e2 0x116c0fc84cb135d) (w 0x5c600685670ad2 0x3ec0ac82810a31 0x97402684cb0696 0x151c2ba808304d6)))) (q (q (q (w 0x9244528a950faa 0x1d0c34084d10476 0x1cfc39787411396 0x21dc46e83e70ba6) (w 0x1dc4277800d02ba 0x237439f872f1452 0x1a0443b87411396 0x1e6207dc5d30e86)) (q (w 0x1e3c07d815981b6 0x77c0e340fb8866 0x6d415d8071152a 0x1d0c35988e308d6) (w 0x1cfc397873911e6 0x10cc3c781310ba6 0x1c643b88dd07ce 0x1c407d8aef1175))) (q (q (w 0x174c39c870f10ee 0x1c62e28adb0262 0x42207dc00d1761 0x9b455a407180e2) (w 0xbea0e7c635036b 0xb8416e81bf1622 0x1d0c35983030362 0x6c62e98741121e)) (q (w 0x132c0958645002d 0xbb404f89af0292 0x116c0aa82cf05ae 0x132c5ac412b801a) (w 0x5541fe80a101d2 0x127411f40a1801a 0x28422d812b002e 0x3a409388e281d3)))))) (q (q (q (w 0x6c43ea80db0f32 0x1a0435981cf0ee2 0x10cc3c785d30e86 0x1714038813105d2) (w 0xf7c120837a80e3 0xac1864127894e 0x4d42db802d041a 0x2e5c145402b8c0e)) (q (w 0xbb40a7822b0092 0xd6417e835e8257 0xb416781348293 0x158c277889509f6) (w 0x1ddc44a402d801a 0xe444a8855d005a 0x26a41738658805b 0x4240388b768363))) (q (q (w 0x42631b88e080e3 0x73e14a82930f29 0x167a084c0db0211 0x235c32c81dd0afa) (w 0x7b430381ef0a8e 0x16ec13281a5059e 0xb7c16d82850512 0x8920eec00d05c6)) (q (w 0x25fc00f41df8962 0x1fcc36682450d5a 0xf9c234845f03be 0x7743bf84330f1e) (w 0x1e3c234845f08ba 0x36c3bf83e70866 0x1dd8212 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,1117018615965098104),(2,9150553446643297149048),(3,36573843402999164714557457),(4,132506520821961),(6,163),(7,119860593524789),(8,15504023604),(9,1085494518957334568),(10,9445818456958974992544),(11,14631420108),(12,1085494519158644776),(13,76472417349469880168390681),(14,34714767393885434938667962935482419152891448508460),(15,8296317647994807200082781811523637),(16,309521583996829993611907366943),(17,136349643431960),(18,8117414157133615931525),(21,344404972195081936977151843403635351789609),(22,626470506182461403436869222557),(26,6004321182859829149759622894452777),(27,170161290305797828916345393779876890402841),(28,10551960982613777399815),(31,41209171375137889150085124762339024937),(32,7674638256168252833927),(35,126455045546025),(36,126457260597391),(37,109414159106183),(39,1040428281952796712),(42,31435023117832309941911560),(43,1116976278525091869),(44,279245718563242001),(49,79723788034088),(50,614090799462439521082373906494),(51,84121834545192),(53,11512965616792792540424575731684487280604822827709928450057950634656997412),(55,79723788017704),(56,532378297340395715772730220597),(57,689131016530862120),(59,110510113595432),(60,84122371432488),(61,110511657263249),(62,110511187370024),(63,7785255668566996435089),(64,7379346223155702169641),(65,5132043912277876361743054958485661),(67,1040449725382860936),(68,296761951278108397080923275273336589000744),(73,68726255099945),(74,5030582337589516297595698359279736),(75,9150670547930928717944),(76,532377689335602946719101558809),(77,6653180061874043745981903366004809),(78,981901830580838533),(80,8892299031258013606033),(82,549707644132965457774102315142),(84,176477790969924),(85,15301664868),(87,8781690634857772212399),(88,34155881083315909804212232),(89,8855477612803018793106),(91,76472121976358328551489676),(92,959379983817744517),(94,1013429776416292997),(95,194065480204296),(96,5801467373239612149856075113529358),(97,1080990919061856388),(98,115461271560339),(99,812125239503877955159625072648),(104,9335137992513898651700),(106,1116978479696379989),(112,13490135080),(113,2535563671855190644014079054757892),(114,1441220607818932253),(115,14647012049144898576388),(116,76473450389630164900454545),(118,2039860),(119,139099831173160),(121,3394583752915957235720),(123,116556286443604),(125,77380587570814084632010909),(129,87971198992424),(130,9150598454596789477425),(131,1116978477548609561),(132,69277286309941),(133,4462595626621038352601627310333992),(134,76472675441733133778788497),(136,101165338501160),(137,14698127507),(138,118210050646163),(140,549711270910478344306996428942),(141,11073994836),(143,1139543211977195725),(145,9150598493086072537208),(146,6490685541977482450971669496479750),(147,435582533303409925842277213869775713116201),(148,8412152194057900466201),(149,69521425950593787379318943),(150,8412697199442405212360),(151,76170443977821177584386101),(152,64987585124560023427915816),(153,7637744768020833730696),(156,8043748802220925706402),(157,532378596029967657690982588441),(160,954848891366023261),(161,3837251564191997018129),(162,127008694264015),(163,572010483016966175),(164,446468079780808867878734050117595882135570),(165,67103315809226976193020038),(166,8191340761509711290521),(168,8523147920371087818769),(172,83571340124213),(178,1842018981268332550),(179,14698602655),(180,9298167939327208341660),(181,16107118704),(182,6490685544094578573011241157541941),(183,80273342496888),(184,626470204172367430310606119057),(186,119687567112829833253822501),(187,10920940921525658525704),(189,1603336997580382213),(190,1040457422299242536),(191,175930384293947),(192,72846303856294863735005224),(193,95118829854760),(194,9060122664),(195,90718635196456),(196,14363033726),(197,563012082606612509),(198,95118829854772),(199,1153060608667312316),(200,116556353151001),(201,25994524856627063637032964),(202,774709854475821097),(203,1026915284114505769),(204,3579082721601572380689),(206,76473265944715673285705885),(207,2150190453584585897409895756611588),(208,89464348038143194538647559),(209,402943173855406043971109748305002179665956),(210,11745419304),(211,127005338427432),(212,855771900398706728),(213,15503515688),(216,4259615213976105121872004117032728697103548447),(217,309521583738535044184199733279),(218,89464347903046201974792209),(219,25389877416327517659250692),(220,118208171581587),(222,68726725001276),(223,1819512527466668073),(227,11806479219254102499369),(228,101716033871912),(229,72845824317529935047622789),(230,127008761233448),(231,101712878960664),(232,5192923329040936284947638702899240),(233,7379589433477626142761),(235,544759510679549850211432243333),(237,569517405213506513366391341201),(238,23112392220877655023480427912819327258465772412968),(241,4685927890723740713001),(242,8191345248066774179987),(243,1004420928095117408),(245,118207298977924),(246,102266259734690),(248,8412674679794732433565),(249,8523364146483743998084),(250,1117009819066105956),(251,435610613549096643650375297296190088036358),(253,8855477605106101403780),(254,138555176222816),(256,1153045213423575185),(257,1013431426018943109),(258,31435650307130817945870353),(259,279807093602250689957939453977),(260,11007107124),(261,1080987620459790493),(263,27040902536523912050843964428639037241345842413572),(264,8412697200542118199496),(265,77380107905922524633079953),(266,72544072541028086879649945),(271,126458870620256),(272,1085494518219399334),(273,16711942240),(276,136903627702419),(278,125908511531141),(279,999917325514907783),(280,10201538584),(281,4685968444013859799102),(282,1117009263873925145),(286,435579043897361968613270922093486078681105),(287,8117490733720444018833),(289,1080974422226182290),(290,14906410433264648798261),(293,89464680084040120937947153),(296,9445818456959310553295),(297,1085469776657268881),(298,97318390079528),(299,132503030833192),(301,132503030603816),(303,1466420),(304,1139542661952872654),(305,123709689569481),(308,1085493418573537444),(309,446499651663900788226638423720145010892808),(312,9798992004),(313,136902620471368),(314,567044548113797287115416862822),(315,103366442500148),(316,8892371065211611840552),(317,103366039732276),(318,103366442385460),(319,16711745608),(321,4612194984564613259293),(326,12415565864),(327,12416393268),(328,16711622708),(329,12416393256),(331,16107044967),(332,7231862353554964619397),(335,16712073328),(336,1878035133500973082),(337,1117019159009239113),(338,15101288663),(339,1013398437380734992),(341,2039961),(342,127008761372807),(343,2150173131189928875084353894891550),(344,711636914335367193),(347,519972560421519405021911862392804667146284),(353,1860056472475123774),(354,15436283928),(356,572017632124321840),(357,851275997957562420),(358,5679337158002905140103077129609241),(359,1139514621251829917),(360,89464348029139843910148101),(361,1085491219885859022),(362,139100905775156),(364,138551150108725),(372,109959283499049),(373,136905304825968),(376,122060220833990),(378,136899667681308),(379,228702579818544),(383,30830781623002576042795014),(384,139104932995112),(386,950348591616016516),(387,38085258954455229361668140),(389,136903425777748),(392,123709488275657),(393,8449599697538193727694),(394,86321931624581),(395,596756619734251518143509209129),(396,31433842382078812268707848),(397,118211393167519),(398,1085493418036633736),(399,8523409190180961697925),(402,828757449729155124),(405,1031444175261311109),(407,954875284611965060),(408,1026932878649892996),(409,76473007681313984837451977),(410,8412670175095459225798),(412,12751937588),(413,16711450676),(414,1080990919531618505),(416,1139514621251829812),(417,2535578531065224425210870703341584),(420,747681659978039336),(424,1507380),(425,8486484173537817460935),(426,2039848),(432,15385543939656271241276),(433,1697912588882845737),(434,12349464628),(435,66497856856305024539598900),(436,17181909032),(438,7674624745369370665000),(439,125908377215129),(441,8458160992990821851599101795672105),(443,8523409191831168762060),(444,4612122914324648206384),(446,18610672720312785016853357644136726537),(447,1080944184649654312),(448,130870057224842852826423321),(449,2454434027395512070345725571227673),(452,77380144799411770892738717),(455,61147003104702867452716371966354128924),(456,76473450461726246140805320),(457,1153060607525888052),(458,933473892937211103989964808200),(459,1008922871206420505),(460,125909249695949),(464,9335137992513294671924),(468,1040453574143295654),(473,127008023134343),(475,1878069770600489013),(476,8486470663288422400153),(477,1080947480969519157),(482,138555177173216),(487,9445872508950931791924),(488,72846562295392469364818062),(494,1878056576125411401),(496,17181909044),(498,936861435924906117),(503,229253879308365),(505,633900261816934025358023565432),(507,563005484932898857),(509,8302025743298712567953),(513,64987142042406587627642905),(515,1139537709519003701),(521,12349390900),(527,14362337366),(528,1253428),(534,16644882552),(538,1080985420899664029),(540,968354193227153432),(551,72544072523012588657066150),(552,1017935026518900883),(553,1008924527857025182),(554,1080980469002928181),(557,1139531116677685405),(561,16711860310),(563,5192923331156999191128259740041336),(569,110511657263239),(573,2515281263158786803703400460992540),(574,1085498366040055973),(576,14362280022),(577,117656267980886),(578,1753174),(584,13577312604388730871825),(594,1116978479696379957),(597,572025879401029680),(605,1035946126091026566),(614,563012082002788393),(624,626470506182420872690228863164),(628,76473450434700800018735264),(632,15436906723),(634,127008492937417),(637,132506655146159),(639,968389382498754719),(643,123709756727509),(671,117108659953811),(685,13429788191944442740780),(693,131957436178623),(695,72544293960510362747142301),(697,89464237222577360865640473),(701,4169401061504159547433),(706,4685896376522069377071),(729,14227923028),(747,136905372737720),(751,1139540462795194525),(752,77380587539282836839481501),(753,124259512541371),(760,14899929235),(768,9445872513899338244253),(773,126454307217436),(784,3449113),(785,544997683829129289),(786,1711436585461653596),(787,1787965337157812228),(788,1751958533056086060),(789,1823994134176776196),(790,3318039),(794,175925887311889),(796,10920981453922841731110),(797,3547445),(799,126459139055716),(800,1040453574143000708),(805,3547409),(808,572017632325533727),(816,544997683829112905),(817,3514649),(818,3547417),(819,3350811),(820,3383583),(821,3547423),(822,1040455223679312073),(825,3252519),(826,1878069770868924493),(829,8302025743298712887456),(830,3481897),(832,3547433),(833,1769972931565568044),(834,1008928926910234782),(835,1783483730447679532),(844,8302025743298779676831),(846,139102919499972),(848,74961555258889419034435704),(849,1585320401457192977),(857,3547457),(859,127008023060627),(860,3837202016899514548232),(863,9445746397711977652305),(866,4612122919273994256444),(867,3481929),(868,1013431426018943123),(870,14942340130748496445506),(872,116556688695321),(873,99136381775375726545518600),(875,120960709206085),(876,2271892347914856037619194541916176),(881,127008760733831),(883,15975348771333997928456),(891,127006345150599),(892,175934544945193),(900,175930249445405),(903,3416421),(904,3449189),(907,14093884491596093440031),(912,7785431311701242953865),(913,4169450606599229636625),(919,3481969),(920,107598382910851808959569961),(923,1387164214594281513),(926,9445818456958974943392),(930,8892371098750474723463),(931,1026930674324283433),(932,4612194980716792684617),(945,8302034745000006516893),(959,548888),(960,1878056573977665577),(967,876630),(974,1117012568181407864),(984,508962286787174429),(1003,139103322169557),(1007,1026930674659958889),(1010,990879889488969789),(1011,1153060607929049303),(1013,99135643833552435346219033),(1015,1035953266741813289),(1017,123314344747336099095494722),(1019,1585320401322975249),(1020,1878069771674361916),(1038,111225861386504544165945392),(1044,454896551270416425),(1058,34156213156237184021954608),(1059,1117013668296327252),(1061,120960574963781),(1062,136354877923448),(1064,4612172460519632535612),(1069,1116972980930379896),(1071,8523427204580276191379),(1098,129757876101316),(1105,2150158270771006118226982751887364),(1113,1441214007326769193),(1124,1753209),(1127,66527433310256),(1131,1819524075560099884),(1138,14430150854),(1141,779213455983091866),(1145,3416445),(1151,3383679),(1152,123709488226505),(1153,117112082866309),(1154,3121473),(1155,89464679944432381115809817),(1156,4685968444013859700798),(1158,8892371069611067850911),(1159,3514721),(1163,127008023134409),(1164,123709488251039),(1168,117111747322013),(1169,123160269267102),(1171,7933005284632488460420),(1172,14765711573),(1174,16644751480),(1176,139102516822173),(1178,9150310226421875671070),(1179,112713432350856),(1181,3416373),(1182,118211594494087),(1183,13577312604388730724400),(1185,14228070484),(1186,123709488152735),(1187,14161477798),(1190,14430027923),(1191,563012082606710825),(1192,1139543212379906212),(1193,120960574890117),(1194,14899929301),(1196,14295908557),(1199,62870636653085369849487502),(1202,1085494518957596873),(1203,68725651259452),(1212,1585329197751697481),(1214,175930383663135),(1215,3449161),(1216,8301958157964865118341),(1217,8302025743298712903840),(1219,563003286044246076),(1220,9150553403207352852573),(1225,3449129),(1229,229256563753020),(1231,563003285909930044),(1233,9335178530961348853917),(1235,1261048030455603207),(1237,4464440867097980248089),(1239,8191129076934062088337),(1240,229254349103172),(1242,16980582625),(1245,1080990367828746281),(1247,16980582641),(1250,68726724927536),(1253,3514697),(1254,122106193763037307189305397),(1255,169335864131637),(1256,12987079838376689000521),(1260,99135643779503741924089881),(1263,67101803230257777208451229),(1266,89464237222577360865640456),(1268,99136086501361510953328648),(1276,99136086640987943144570948),(1279,13134550210372281212969),(1280,76473708756679523212951740),(1281,34156139369260889183748144),(1287,14430126287),(1289,9150485859658302169097),(1296,12349489215),(1297,8707854109071897624645),(1298,1035937873579024425),(1301,1080943083862237225),(1302,118211795296391),(1311,9445818463005617553553),(1314,1139534415213011140),(1315,1080973869852729385),(1317,175926021529617),(1319,16712081633),(1323,175929444237353),(1324,16845881510),(1326,9150553444994096554104),(1327,1261048029516054545),(1330,25994340227052891329839108),(1331,139102651064477),(1333,968386633316499591),(1334,1117018059497611305),(1336,1441220602986995729),(1337,1013428127148531847),(1338,1585320401255964703),(1339,1787975785739886598),(1341,14765695123),(1345,1139527817807634633),(1346,9150589481488032718968),(1347,8302034746649542385821),(1348,572010484359102495),(1349,66527433293872),(1355,1711436585126035509),(1356,1261048030589820950),(1360,208924121587765),(1361,1031445275377049801),(1362,11946737727),(1363,14899962071),(1364,193520556818509),(1367,12349390995),(1374,32040297616812779986280454),(1379,14362329209),(1381,175930383761439),(1382,206716307120201),(1383,981889732597473426),(1385,549711270947254738864305225870),(1387,34155991763780352061521928),(1388,1585336894333091871),(1389,1884281),(1393,1071983720276877513),(1394,1067476821644779680),(1395,14430150749),(1397,1040453574143393927),(1398,2150175606465360032561456914800686),(1405,208915598762037),(1406,14295867571),(1410,119688268305299409180672066),(1411,1387177408666705956),(1414,954878033323925636),(1416,1819512527668027438),(1420,105014904504479),(1423,13577375657532561621039),(1428,1884247),(1429,9150598491985956544632),(1430,9150598490336890331256),(1432,126039224589476452859871317),(1434,1085493418036633764),(1438,2535563671855448907461402672087084),(1441,127005539819679),(1443,1031445275377049733),(1444,85770363379765),(1446,127008961519655),(1447,172882219992887139989534888947869112811564),(1448,9150666049822886010953),(1453,136897654071349),(1454,16711418009),(1461,1157564208629399648),(1462,1031444175731146949),(1464,175930383654953),(1467,13422764104),(1470,1080973870188404841),(1473,175926021627933),(1476,15033376864),(1479,16643981415),(1480,454892702644117533),(1481,131957436039359),(1482,14429667475),(1484,572010482547023901),(1485,1085494519158989007),(1486,572025878662783007),(1488,123709488275615),(1493,175929444237329),(1494,123709488275613),(1505,206716306792489),(1507,1013429776952729726),(1508,1134976381840236629),(1514,572025878327296031),(1515,572025878327058461),(1516,15235473606),(1518,9335020892328396341407),(1520,15436030054),(1523,110511657263237),(1528,262470492295739762522475143174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749552 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7760ee80db039d 0x7740efc2eb11b1 0xd5447041098212 0xd54070879483bb) (w 0x384139887281c3 0x42608481dd01b6 0xb6c17289350351 0x85c33580c083bb)) (q (w 0x160c0d882c90eb6 0x340c040c183aa 0xf542c089088303 0x60442641b18962) (w 0x756084830111c2 0xbb4167810b0205 0x42e00681530352 0x36c0e781d50f29))) (q (q (w 0x382084c1090602 0x2bb40a340e181b6 0x77446187d10362 0x73c3ca81810216) (w 0x117442c88cd01b6 0x199c3f941a991c2 0x1f440d884b50182 0x1e540c0810b1186)) (q (w 0x11a422f811d039e 0x76422e8859119a 0x36c47081a905c6 0x30407088728183) (w 0x1e7452c86008183 0x12d4085c7d108b6 0x196268861d00ca 0x2e4c03282e50215)))) (q (q (q (w 0x1454289834b0aea 0x238430e85e1034e 0x2d4427784d108ba 0x236408488730546) (w 0xd54070800d0182 0x96c050808880cb 0x299c44340898a7e 0x172c07b406580ca)) (q (w 0x192070c88b0183 0x7d4439406586aa 0x42646182a30a36 0x11743da846d108d) (w 0x11b4305410b80ca 0x50406081410002 0x1174494810b00ca 0x306573888680cb))) (q (q (w 0x196032898911bd 0x42e160814711c1 0x506268861b06d1 0x1920c0c46b1115) (w 0x2d1c45b406586aa 0xcc4d3816f0ae6 0x35c54c80c914ca 0x216421989930c42)) (q (w 0x11744948180834f 0x11ac49480f70b96 0x24a4070418188ba 0x6a6373870c81c3) (w 0x1ed40c08a6711bd 0x9241f38a888363 0x496359812483ab 0x6c611a80d30361))))) (q (q (q (q (w 0x21cc01fc433007d 0x9b4035870283b3 0x136c15982bd056a 0xf9c29b84230af6) (w 0x10940ec88b710e6 0x1940d887950182 0x20a035c18111be 0x2ba041c00d0ace)) (q (w 0x79408c834b0b1e 0x27c0418a850f3a 0x13bc22d810d03d2 0x14c3734083801a) (w 0x1fcc00f81650d96 0x20c3e8806b0966 0x8143b681d9116e 0x2334268845d084a))) (q (q (w 0x1e540c088df10b2 0x92423687b50362 0xf9c03285370182 0x124200fc8d910e6) (w 0x574387876d0e56 0x13cc2a3856f0e62 0xacc50088d90a56 0x236412484d11052)) (q (w 0x1ae05988b680a7 0x1ed4032842500a5 0x1adc03580c108da 0x237c00f81b10f2a) (w 0x7e461845d0302 0x1db42ba82470ca1 0xacc11f839908fa 0xbc0a3832f032a)))) (q (q (q (w 0x25442ae889511c2 0x237c0ec88b709de 0x3a43b640538846 0x652035c531040a) (w 0x2254015802f05ae 0x1ac45b89510aba 0x21cc02987d102a6 0x245a017c42311be)) (q (w 0x14e0a382b309c2 0x54c2398be704e1 0x1adc47080530fa2 0x19422e8425005e) (w 0x6c43ca818111be 0x7c060846d0f6a 0x1ea00fcb8f1186 0x5740ed402f82ba))) (q (q (w 0x1e3410282290ed6 0x21b44dd80db084a 0x34000846d0f5e 0x19422e892901ee) (w 0x2e443d74053803e 0x92455188af14ce 0x2d3a035c0011182 0x2a2432882bd056a)) (q (w 0x54c5ae4083828e 0x1e3446380830f96 0x92442988bd01b6 0x1ebc234845f1182) (w 0x1ac07b800108da 0x2314032845d00a6 0x26fc00f80010302 0x7c0008181118a)))))) (q (q (q (q (q (w 0x117449485b280a7 0x172c5ad406580a6 0x7e029801f00ca 0x88a029c45d01c1) (w 0xe641a94065803e 0xa9422085bd04c6 0x131427280011232 0x27e4a783ba8107)) (q (w 0x2be00080830c7d 0x27c05780831175 0x36c3c6408382ae 0x14c0ac80010b96) (w 0x14c0af8b5c80a7 0x26d40fe405380ca 0x11dc17a40658446 0x38403284770f72))) (q (q (w 0x14e029801f08ba 0x302032c7d7110d 0x36c3ca409f80a6 0xe242748016815f) (w 0x2ce30984c502ae 0x924290838f0e2d 0x14c057809e8183 0x2be1528016813f)) (q (w 0x9c2070c40b0d31 0x2d0c095406380c6 0x170430b8607059e 0x2b94006843d0b72) (w 0xa941318017080a 0x251427384e50cf6 0x48a074c15f098a 0x184c23384e7080a)))) (q (q (q (w 0x29c0f0812e81ef 0x2d60478041016a 0x23c05a8259025d 0x13bc3718080816b) (w 0x1cdc46188b715c6 0x172c2ba893b01fa 0x292c12382c90d56 0x101417280b50eda)) (q (w 0x130c09188e11302 0xb0407487d10946 0x2d60af80f711be 0xfe42028aa70f39) (w 0x2d60af80b509ca 0x3fc03381c90691 0x27c05a815f01fa 0x14c22e801f1152))) (q (q (w 0x21cc19b89e880cf 0x3f4017894d009a 0x1ab4212897f016e 0x1f44172815f1166) (w 0x48c04780e911c2 0x84c30b8a67110e 0x27c00f88a908ba 0x1f94029806711b2)) (q (w 0x23c22e809f02be 0x14c00f88a90246 0x3dc03c810281ef 0x27c00f88a902be) (w 0x29dc0ba407980a6 0x3de49d826f0542 0x159c0fd85b91345 0x18e407888b70176))))) (q (q (q (q (w 0xad44e68abd0c5a 0xe407b82b3057a 0x11ec4438449027a 0x233421985e714ce) (w 0xe2c07a811d10b2 0x15fc35581231302 0x1ab44c986690afa 0x93416485771186)) (q (w 0x1e43b68a4b0d52 0x27c07487d105ca 0x128c03388d908ba 0x14c00f88a911c2) (w 0x146402280808177 0x21cc0a880fd09de 0x253c1f98599116e 0x2ec46f8617138a))) (q (q (w 0xb242ba85771186 0x238417284a302be 0x3a43e881231302 0x117400f88a9013e) (w 0x236403c876d049a 0x3fa03cc05300ce 0x1e4040c0f5039e 0x7c454809f02be)) (q (w 0x2a9c596407980a6 0x51427a84108177 0x30446180c31302 0x1aa435788ff0e5e) (w 0x179c05d876d1496 0x47442c82e50c2e 0x19c46c80e90fa2 0x57c03c84e709ca)))) (q (q (q (w 0x7c02988a9013e 0x20402988e108ba 0x27c00f88a902be 0x94400b406780a6) (w 0x1e6309811f0fce 0x19205dc0df110d 0x22a403387b501be 0x38a060c01f00a6)) (q (w 0x4fc01c860d077a 0x484354866911fe 0xb945c180cd01ba 0x22a425184c50fa2) (w 0x27c07a88cd003e 0x1ed406088df08f2 0x221c4aa805300ce 0x1ed406088df08ee))) (q (q (w 0xbda00fc05300ce 0x9d445b87f9020a 0x13143e882e50b96 0x105415f84c3097e) (w 0x7c470403991b2 0x2f24445401f80a6 0x19e089813880a7 0x27e25f84c30625)) (q (w 0x30633e86c704d5 0xc8c1c2833f0395 0x5ba03bc0b900ee 0x14fc45b810902fa) (w 0xf43e880b115ae 0xcc02880f901d6 0x18ac12288e080a3 0x1ed406b80c900a2))))))) (q (q (q (q (q (q (w 0x1c34359866501a6 0x22a443988d912f2 0x8d400f88cd10b2 0x2c65cc88e080a3) (w 0x243c26b816d11c1 0x1d543a983e30d66 0xb042a48a9710a2 0x299c00188df116e)) (q (w 0x236442c88cd003e 0x15c3da82351152 0x222001c79500a2 0x64c1ad405188b6) (w 0x1c14332897f14be 0x284c3fb83e90e1a 0x10cc09b80510eda 0x3e202bc87310b2))) (q (q (w 0x8641be868701ce 0x1c34359866512fa 0x2b6415e82b50466 0x3360a382e5096a) (w 0x15e24d86d700ad 0x24a43b684870111 0x237c160899f07d2 0x32406687d100ae)) (q (w 0x2164466801f01ae 0x238443985971152 0x1e5400184a5046a 0x10fc490806680af) (w 0x105403b893d04e2 0x8d400680d30f6a 0xe3ca800300ae 0x24f427f80b904e1)))) (q (q (q (w 0x2b6202bc4150a7e 0x27440934067817e 0x1ab438284d709ba 0x126c470853f034e) (w 0x21cc42c88cd003e 0x1acc0934077826e 0x267c4c3875507aa 0x2384044c2c10bde)) (q (w 0x233400f807711be 0x49203bc87310b2 0x2b64033870d01d6 0x17c03b87d111c2) (w 0x2164466801f10e6 0x15c5ce87d080cf 0x19c49888e111be 0x1e5420a84a50192))) (q (q (w 0x5a001c0031152 0x1de050806782ce 0xe3ca80030469 0x110c2e080470515) (w 0xa943ce40478092 0x240405740b99202 0x2fe00681ec815f 0xd02066c00d0595)) (q (w 0x3418240dd801a 0x3c6006813881c7 0x67207bc00d0c81 0x3458c4103801a) (w 0x42600689de820b 0x26ba086c00d1219 0x3442f4113801a 0x47600687208233))))) (q (q (q (q (w 0x2f7208fc00d04a5 0x3403f4121801a 0x36006892680ff 0x129411a8bad0005) (w 0xd1418f40038f2a 0x46608c816e8247 0x9c2023c047029d 0x1462088c34f0222)) (q (w 0x16fc08884430ad6 0x2abc1448287128e 0x10b400182930356 0x8b43d888b68223) (w 0x243c26c84a30186 0xbec06f86b1110e 0xf9c21681110492 0xafc46c801f10e6))) (q (q (w 0x1f42061c8a90f6a 0x24dc4708b99000a 0x161a2800300fa 0x1ec445b836f0175) (w 0x22a4061842d000a 0x1646c87b50006 0x6ac55780730201 0xc21680738526)) (q (w 0x56c569804680fb 0x110402485f1054a 0xe43eb88de8093 0x238405d800312aa) (w 0x4b2002c0050f6a 0x8b408c4039882a 0x192061c4150766 0xf1c01c40658846)))) (q (q (q (w 0x255406188e502ce 0x51c06f87d1110e 0x22a43da82bf11c2 0x2f5446f4039885a) (w 0x2e8403287d111c2 0xe43da82bf003e 0xc5a01cc7b50176 0x19618e8b3500ea)) (q (w 0x245c04b811d010d 0x2592043c6b702ce 0xd1448b84530b7a 0x22a405887b4812f) (w 0xe421680870fa2 0x1ed2002c003000a 0x14188888701be 0x5343ce40058072))) (q (q (w 0x107403f4039950a 0x54c07e40b18772 0x22dc2ae85de8177 0x13143b180b88187) (w 0x283c21a40b982be 0x302080c4151252 0x1fdc42287070aea 0x92429b83e700ba)) (q (w 0xdcc0b888b680bb 0x1274047870301f6 0x3dc2518a8509aa 0x23641f3801f062a) (w 0x10b4080888702a6 0x63a060c003000a 0x1c8c02e82b30a8e 0x14dc060876d0332)))))) (q (q (q (q (q (w 0x17600f842d11b2 0x1db4251831501ed 0x237c16081990d8a 0x404443861d00ba) (w 0x10b40028003003e 0x17645488d907ce 0x1c641ba80350ab5 0x1a0c31483070ce2)) (q (w 0xb7417082c1057a 0x1acc34082f914ae 0x13744228a030e1a 0x92429b83e703aa) (w 0x7c46c805d0fa2 0x21cc216850b119a 0x1a8201ac07d1152 0x59c20a8929141e))) (q (q (w 0x10b401688b680bb 0x145338153006a 0xfc001402d8006 0xfe454887300fa) (w 0x145338887005a 0x5240dd835a805b 0x16d419b830907a6 0x158447584430a12)) (q (w 0x44c222841b021e 0x8dc4668a850f3a 0x3042af8a3e8183 0x273c14c40c1846e) (w 0x454097885b073e 0x23c2da811f04b2 0xb6c01c855f0812 0x1d5431d80c106f2)))) (q (q (q (w 0x54c2f789d10c32 0x1c0c3618b9b019e 0x6643b682ad076e 0x221c00f88a90582) (w 0x237c001800500ba 0x22dc470842d09de 0xb402e8887007e 0xd403e8873000a)) (q (w 0x299c08588de805b 0xb43e888a9000a 0xcac586847c8073 0x144427d88950206) (w 0xe444a8855d0186 0x8cc46f82b30aea 0x12d41728b9d028e 0x2e6c47088b709de))) (q (q (w 0xe4443803f116e 0x22a42168005003e 0xb601687d1006a 0x221a01ac34b1655) (w 0xe60168005175a 0xc016815f0101 0x2cc4355403f800a 0xacc16b82f3032a)) (q (w 0x1e744c085670056 0x22dc2778145054a 0xe4211815f003e 0xb9446c803f0492) (w 0x3a43e8842d11c2 0x140168003092a 0x71402680fc8057 0xac0bc83dd0cf2))))) (q (q (q (q (w 0xc002815f003e 0x21cc29b802d0072 0xae46c803f0492 0xc07480351289) (w 0x71a01ac42d000a 0xb0417285ef120a 0xd43e888e10073 0x7c01f802b11be)) (q (w 0x2caa015c8d9005a 0xac01f80b5028a 0x10b40028003005a 0x2ec08e89168057) (w 0x19cc0d1402d8d6e 0x15fc35686871326 0x51c328897d057a 0x5e40f1802d0fa2))) (q (q (w 0x238419e88b714da 0xc2858005119a 0x2364124842d0056 0x1332016c8a900fa) (w 0xe8c05b40358582 0x185c24a89830f3a 0x57c1f980b90d6e 0x19b41318215000a)) (q (w 0xac001842d005a 0x140438096800b 0xb6001802b085a 0x19b43a280bd10b5) (w 0x1adc1a28005005a 0xe001842d0056 0x17c4bc82490351 0x299c3d7400588aa)))) (q (q (q (w 0x21fc1e2800101a6 0xae268800101b6 0xcdc130884b13f1 0x1c144bf88e5141e) (w 0x16cc28f841512f2 0x36c001802b003e 0x504001802b052e 0xc00082c50006)) (q (w 0x36c185888a8057 0x44dd8004805b 0x44dd83e70276 0x7c01582c5053e) (w 0xa002c0030002 0x1f22002c00504fe 0xd54001402b9742 0x17606d887e807f))) (q (q (w 0x130c04f848b002d 0x231c01c87ca80fb 0x1f603e89548073 0xc0028223054a) (w 0xe44a780aa8103 0x25e1608bd4810f 0x2e8404388dd0f9e 0x20411189b503fa)) (q (w 0x401f8005003e 0xb400140058006 0xc00082c5000a 0x1f3a002c0030556) (w 0xbc2040c7b31732 0x98419980f10782 0x2a0c1908aa30d3a 0x126c0354087882a)))))))) (q (q (q (q (q (q (q (w 0x34c46287af00ba 0x172c000878d006a 0x4845338080806b 0x15c3d9405d800a) (w 0x236c5ce80d30f9e 0x1e4c22a800500ba 0x1401f801f006a 0x21c36840358006)) (q (w 0x1e6426885d50c36 0x1ee453386d080bb 0x22ec4a780d311c6 0xd43cc88dd00ba) (w 0xd60018005007e 0x17540008611043d 0x1ebc105808280bb 0x172c000803910fe))) (q (q (w 0x17bc3aa86b30e12 0x186c16083111202 0x9242ea805d03fa 0xc002803f003e) (w 0xe600182eb006a 0x1e6445683110da1 0xaac00280350072 0x22446240058006)) (q (w 0x133a01ac853118e 0x255403b8a0f090e 0x9a406989290f72 0xfa42e5811b0ee2) (w 0x401a85270132 0x26fc20a8423149e 0x5a01cc4330f1e 0x59c507804b15fa)))) (q (q (q (w 0x259c16d88e50976 0x21d45ce82c10f82 0x1054000803910ee 0x79a01cc355137e) (w 0x2b2c3e3895512b2 0xb042f787550d66 0x26fc01c88ad03fa 0xe60168a4f082a)) (q (w 0xb1201fca4f072d 0x1201cc0010072 0xd2025c003137e 0x400f84030b96) (w 0x68431540358006 0x35c06488d70cf2 0xfdc16089671336 0x21ac43a81790a3a))) (q (q (w 0xd4421886f10da 0xd5401c80010096 0xd600f8003000a 0x34c3dc8a0f03e1) (w 0x1401c8415006a 0x1b4202ec01f0006 0x1f2a01ac05d006a 0x227a02ec8a11742)) (q (w 0x27fc0cf402b8056 0x5dc58380c902f6 0x149c01581790ae6 0x18ec3888acb00ba) (w 0x1d3c3c786b30d02 0x7f416085ef0eaa 0x7c219805f0096 0x7f2015c0030002))))) (q (q (q (q (w 0x2e843e089b5012e 0xd5401c802b10d2 0xd400f8003000a 0x24a426f89548057) (w 0xac4568615002a 0xfc01a8003000a 0xb140018005006a 0x5a200ac0030002)) (q (w 0x10544df805702ce 0x99c22884ce8057 0x9c44aa8a0f14f6 0x105449e84d11206) (w 0x400484f10056 0x1f1a016c02d09a2 0xc4401588ad17aa 0xfc4df81fd0582))) (q (q (w 0x1400a801f005a 0xc00082c50006 0x24b4001c0030556 0x560d5810c800b) (w 0x7e030806d01c5 0x4cc0188329081d 0x9541b6808b0306 0x257c02080a68057)) (q (w 0x4bc16c81ff011a 0x4594402d826a 0xe002800308c6 0xe52002c06f00c5) (w 0xa018c6a30946 0x26c09840358b8a 0x272c4718407113a 0xd5c5be85d30e82)))) (q (q (q (w 0xc31184a308ba 0xac138403991ba 0x14fc0aa811306fe 0x1f543b8841515d6) (w 0x840298bab113a 0xe42f382c10b92 0x34c31187b90946 0x174c3a186b30cc2)) (q (w 0x2df446e88c711aa 0x171c0018357006a 0x8c40018b890006 0x1c4445402b8006) (w 0x9b41b040398006 0x269c13881c1065a 0x10cc20a8a650066 0x1ce41ab82e90a72))) (q (q (w 0x199406b805f0d02 0xc0648bc30e86 0xe04124816a8067 0xac29c8bc30e86) (w 0x171c001402b8006 0x1061188002807f 0x1724001402b8056 0x17143eb88e28097)) (q (w 0xa029c02b0006 0x232402980578322 0xcdc47240538006 0x291402ec3091356) (w 0x1ae5d0879a80c7 0x84c27384c50ebd 0x34c03582a7091e 0x1acc1608bab0042)))))) (q (q (q (q (q (w 0x185c0018acd0e86 0x23242f380030ba2 0xac02980570006 0x15e02e84308043) (w 0x123c24583770f5d 0x250c20a850700ae 0xac00180db01a6 0x2a8400188c90042)) (q (w 0x1ce447980530bce 0x8601f8003159a 0xa015c7d71115 0xc118802102d6) (w 0xc61f480308043 0xc43d813110f1 0x14e22d80b2807f 0x222c45680711139))) (q (q (w 0x64c1ae40578006 0x248c1d4405d81f2 0xa41ae8331066e 0x1dc40288279009a) (w 0x1ee400d8309000e 0x22b408d895101a6 0xd5c20a822111c6 0xc2e987411396)) (q (w 0x15c44e84230356 0x1b42003c357118e 0x1c44e88e30fae 0x1212003c021006a) (w 0xe440e8401b8fae 0x46c4a840298c26 0x4c445640518fbe 0x238c02884230312)))) (q (q (q (w 0x1f7a028c00306ae 0x144471801b0052 0x17141ab8003118e 0x17240018021000e) (w 0x2d344d540078006 0x22540b983090382 0x17c29c855d12a2 0x6e5e187430d02)) (q (w 0xba429c80d7041d 0x15cc332805f06ae 0x1d0c0bc80c90d02 0x22ec014c0031786) (w 0x238c46380210036 0x1e0018007006a 0xc200dc0190029 0xc63a0890f00b6))) (q (q (w 0xc402780050ee1 0x5429f85d304ae 0x10543dc811b0fbe 0xfc00d889d06ae) (w 0x231c1ab80d301b6 0x1b42002c8ad0006 0x1444e80159742 0x2fc2f18b6c800b)) (q (w 0x222c08d80190a0a 0x36c27780131736 0x218446a80370fbe 0xd5c00287d5113a) (w 0x1600188c70b2e 0xa429f80331175 0x15c06987b91532 0x1f54332853906ae))))) (q (q (q (q (w 0x540018bc30e86 0x8444e87d5000a 0x2bec1c18035000e 0xba45e1873911e6) (w 0x841ab82c1000a 0x172401a80070006 0x123403c40058006 0xc2e38004800f)) (q (w 0x4e1568270800b 0x1600180050461 0x222a00ac8a3055d 0x36c44e87b914ce) (w 0x172401a88e301a6 0x2ddc00140198006 0x86082828a8037 0x2272014c763015d))) (q (q (w 0x2f640e640318622 0x21dc44e8adb068a 0xc002804b006a 0x14bc1b185d28067) (w 0xb0400180091176 0x6446e80db1116 0x1401a88770066 0x1acc1608a56800b)) (q (w 0x1429a85d30e86 0x10400180330032 0xa004c073000b 0xc6c03340199192) (w 0x1cf416984ec8067 0x2b6a01bcb6b0fce 0xbba004c0030012 0x2abc0628285034a)))) (q (q (q (w 0x3201fc267083a 0x1a1422b8953172a 0x10e2006c955099e 0x7aa020c53f013a) (w 0x54c5f384730372 0x28b450780408097 0x21da020c167082a 0x283c471800d0366)) (q (w 0x1dfc20a88e51262 0x1e3c002800901ea 0xc45684330faa 0x136c554823c801b) (w 0x13e00280f50efe 0x2a9c366838b01e1 0x13c25184b30882 0xb7415e8b1114ea))) (q (q (w 0x2a2c359890f05c2 0x91c3a18741119e 0x222c01787710ba6 0x3d43bf800d0072) (w 0x1f543c780050012 0x3600188ad0866 0x255450786850855 0x37c445402f882a)) (q (w 0x343dc802f0073 0x114c1e08370801b 0x3f40208056805f 0x1407a81530096) (w 0x10601a8433001a 0x10545078959002d 0x59c02087b90072 0x3a006c035001a))))))) (q (q (q (q (q (q (w 0x140af83fb047e 0x1dbc0da8874802f 0xacc1608025092a 0x96002815f0012) (w 0x90c01cc6b715b5 0x106002815f0006 0xfac3a1864b0159 0x1dc402088771786)) (q (w 0x5c46e8a2b010a 0x238c24a8037026a 0x134400482b30582 0x57c07e804d054a) (w 0x10e201bc003000a 0x3d40348be70072 0x14001815f01fa 0x17f45114039801a))) (q (q (w 0xcdc00b802d06ba 0x2534364808f0402 0x1840a28439001e 0x1dc45e383150162) (w 0x1d0435989cb0c6a 0xe443b8bc30e86 0xc00480f5006e 0x57c07e804d054a)) (q (w 0x3e01a8005001a 0x940cd8aa505e5 0x91c35986810386 0x1fc5e187710e86) (w 0x17c42e0887704e2 0x131448c804b008a 0x13401a800f128a 0x57c001800901fa)))) (q (q (q (w 0x22ea007c005001a 0x24ec445873700fa 0x2453886ab1692 0x5e3dc82bf054a) (w 0x1e040cd867913c9 0x45c15488bb0516 0x222c1338b9500fa 0x18403680df04e2)) (q (w 0x1ec07e8877009a 0x58c15287b90012 0xafc00b8771000a 0x2d2401540178f72) (w 0x3401a801711c6 0x2d0c0524017801e 0x52c0248acf028a 0x3f4117801f023a))) (q (q (w 0xa942f8815b0012 0x14262843d0b82 0x36006800f002e 0x114034804303a5) (w 0x3e00480050006 0x3c1a3802f0881 0xd3c5cd8452802f 0x5c5238a250e8e)) (q (w 0xa00bc0030012 0x9c435b801f97c2 0xc292800500ea 0x1adc13840258012) (w 0x48c0f9402b80ea 0x149400f402d8056 0x13d200fc0090006 0x9400f8345005e))))) (q (q (q (q (w 0x3c5354017802e 0x1fbc03288c0801f 0x2bc007802d003f 0x2400185250a6a) (w 0x7c0024025800a 0x2400185250a6a 0xac1a28936803f 0x5c019800f003e)) (q (w 0x6a002c005004a 0x2400180050a72 0x1084001c019001a 0x2600180ec800b) (w 0x2b6a006c0111099 0x34007c0030022 0x3b400788e10006 0xc0c6400d8006))) (q (q (w 0x460018324801f 0x9f200bc00304f5 0xc12f40198006 0x7e00182d48037) (w 0xcea012c0030199 0xc06e402b8006 0xbe0018364805b 0x4a2019c003036d)) (q (w 0xc13b40358006 0xe60018392806f 0xd42020c0030741 0xc1e740438006) (w 0x12600183e0808b 0x822025c0030825 0xc147404d8006 0x1460018290809f)))) (q (q (q (w 0x34202bc0030561 0xc0c3405b8006 0x196001828c80c3 0x612033c00301dd) (w 0xc1b340698006 0xe001833880d7 0x162c051834d07a1 0x7f446f406d898e)) (q (w 0x1c61eb881c80df 0x10a039c24912f9 0x1e5401a804380ca 0x1d600685c5000a) (w 0x1d603a85c51151 0xa1413880110209 0x1a4032801b0372 0x1de00d8a208023))) (q (q (w 0x1e613880610031 0x2fc203ac00900e9 0x1d203dc47508ca 0x75c0cb40758b9a) (w 0xcfc10140418082 0x2a1c0708271066a 0x29cc20581570372 0x293c45b407d801a)) (q (w 0x3445a80750b8a 0x14e24a805280ff 0x143c98a4f0f29 0xda040c0750b8a) (w 0xb201bc01b00ca 0x15c01b8021034a 0x4a010c01b00ce 0xd1448b894d0b7a)))))) (q (q (q (q (q (w 0x11402040138246 0x125400f805b0072 0x221a01cc00d0c26 0x1160248041820e) (w 0x1bc30980390fae 0xe603a804309a2 0x131402980070089 0x134403786130072)) (q (w 0x12042e2808100ea 0xfc13840078b8a 0x9201cc06900ca 0xe40308019005e) (w 0x4c426401980ca 0xf643f5403f80ea 0xc3c0548a4a808b 0x25fc02282b68093))) (q (q (w 0x1aa4356821d11fe 0x91c0a18a4b0592 0x52022c2e500fe 0x16402280d90972) (w 0xb94040807509a2 0x18341d887ea808b 0x1aa435688ff12fe 0x39c03d868702fe)) (q (w 0x14e172809301d6 0x196c1a183b10585 0x1fc18780f900aa 0x2c1411c858480af) (w 0x1fc02b80e700a6 0x152029c2e500be 0x14c25c8343002a 0x119423a804501b2)))) (q (q (q (w 0x17c42c807509a2 0x1714439830f0102 0xb2200ac07f0126 0x1a1c0df86b9043a) (w 0xb9407580e70c56 0x11606580d901e6 0x26c434386ab16e1 0x259c15c809301ce)) (q (w 0x19d436c405385ca 0x14c07c80550cba 0x36402284b9096e 0x544b380490572) (w 0x1d4268809305ca 0xc3c040805f10b2 0xfc03f85c510e6 0x1d45d688870032))) (q (q (w 0x17143e8878f000e 0x117423b8846802b 0x354443403f97ae 0x5401f87b4808b) (w 0x293c00385c50fa2 0x1314014401580ea 0x244138402982ae 0x42404a813500da)) (q (w 0x172c4618b43004a 0x117403a81570036 0x12603a81b9098a 0x50c02c803b14c9) (w 0x44c595809480a7 0xacc029876d0142 0x4dc42c84c512ce 0xa4439801102ae))))) (q (q (q (q (w 0x3c00b405380ea 0x6b413880250212 0xb6c14580470dee 0x12406c80cb00a6) (w 0x6e40ab80110052 0x2e84443801b098a 0x2e8444380d500ea 0x54527807501ea)) (q (w 0x1c2e2808100ea 0x21cc00988c2801f 0x3c00c85310a3a 0x562e2807500fe) (w 0x1f443985310021 0x1d45d68015098a 0x3e2e2800f00fe 0x563da803f0fa1))) (q (q (w 0x3c00a8ba10089 0x171404080f500ea 0x120c03a8a4f000e 0x17140ef40078b8a) (w 0x8a003c5cd000e 0x2b2a007c009000a 0x5601b80210566 0x17c41ff83e504e1)) (q (w 0x1d426280af14e6 0x9c401380168033 0x6c53980190be2 0x17200cc075098a) (w 0x36406586631396 0x17c483830f0cfe 0x221c0cd801910e6 0xacc16d8ba10516)))) (q (q (q (w 0x1cc52b82f90fa2 0x1c00a8a6d0492 0x216445b801b001e 0x1d426885c500de) (w 0xbc0164015801a 0x113a00cc065006e 0x165c49e81af1202 0x8603a801b000e)) (q (w 0x5840b9824b0ed9 0x1d424a806b002e 0x7c006800714da 0x230c010827101aa) (w 0x264c00d80f50b96 0x29744a68311110e 0x1bc00a86ad0032 0x1d42e2800f09a2))) (q (q (w 0x863eb8074803f 0xc3c4d382ff13b1 0x21cc45b8021110e 0x241c03885cb001a) (w 0x29b4124801f10e6 0x264c310872f0032 0x5435686af12fe 0x1d426885c500de)) (q (w 0x56006800f000e 0x4401c800b00f1 0x6f415982c70f6a 0x1524032806900ee) (w 0x2e0068007116e 0x189458f893f1679 0x1aac35788f30e5e 0x1ed401487d100e6))))))))) (q (q (q (q (q (w 0x1d418888870506 0x12ac0498a6d10b2 0x22dc2a4800b0492 0x72008c00d000e) (w 0x23cc3978887163e 0x1ed435586af175a 0x216403a803f00e6 0x924255809314da)) (q (w 0x1c45b85490016 0x55c35f4019801a 0x221c02082070e92 0x643e88ba1098a) (w 0x1524005801110e6 0x179c30b85c5116e 0x165c03a878f002a 0x24006800f000e))) (q (q (w 0x2372003c5cd083e 0x2e00388ad0bae 0x1c3cc811b0099 0x462e48034801f) (w 0x238200ac00d0086 0x1c00780150012 0x21dc1888ac6802b 0x1440054019800e)) (q (w 0x54456801911c2 0x2e003888b000e 0x1c02680110f31 0x2382008c00d0086) (w 0x22b400380110056 0x842008c0070236 0x23240068415054a 0x293c470401586ae)))) (q (q (q (w 0x44005888b002a 0x2e00388dd000e 0x14ac2908001115d 0x6006804314da) (w 0x10c00680351159 0x1be400b4015800e 0xc6433181730d62 0x10c124800101f2)) (q (w 0x17240038030802f 0x1c47040198022 0xaa00cc019003b 0x21dc00380190236) (w 0x66003888b000e 0x7e003800d1175 0x22645d6818b0f69 0x2384031889c8043))) (q (q (w 0x8e003804311c6 0x241c168803b0065 0x1acc340801701ca 0x456688610e86) (w 0x7c02f801b0492 0x44445800f0046 0x1c021800b0032 0x2c00f80230042)) (q (w 0x3c44580110032 0x742e480070086 0x143cc40018012 0x1c47085c9002a) (w 0x2e0098ada800b 0x50c3b8816301fd 0xb6c0cd800b10ee 0x227402780030096))))) (q (q (q (w 0x238445d852f0b92 0x340218007000a 0x1c00588768007 0x1b7452583f08017) (w 0x299431381f7059a 0x3e406380cb007a 0xc3c1f786d302ee 0x36400587eb00be)) (q (w 0x1acc33286811396 0x174c3a187390e82 0x1426880030f32 0x238429785c9113a) (w 0x10c46a88611176 0x2400680070002 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  intro h10 h16 h28 h32 h44 h58 h59 h64 h75 h91 h108 h116 h122 h127
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749552 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4012,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1106 85),Z2049,(R Z3205 u122 122)⟩,⟨⟨Z190,Z4118,Z190,Z190⟩,(R u91 Z1372 91),Z2358,Z3515⟩,⟨(R (R (R Z615 u74 74) u75 75) u108 108),(R u101 (R u65 Z1692 65) 101),(R (R Z2588 u116 116) u122 122),Z3758⟩,⟨Z920,(R u101 Z1891 101),Z2823,Z3927⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4031,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u85 Z1156 85),Z2112,Z3318⟩,⟨⟨Z335,Z4134,Z335,Z335⟩,(R (R Z1470 u25 25) u61 61),Z2379,Z3604⟩,⟨(R u10 Z678 10),Z1752,Z2654,Z3817⟩,⟨Z946,(R u101 Z1937 101),(R Z2881 u64 64),Z3944⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4049 u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1193 32),(R (R (R Z2221 u75 75) u108 108) u123 123),Z3384⟩,⟨⟨(R u1 Z417 1),Z4150,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1513 32),Z2412,Z3651⟩,⟨(R Z749 u16 16),Z1797,(R u101 (R u85 Z2742 85) 101),Z3863⟩,⟨(R Z1013 u28 28),(R u101 Z1986 101),(R u121 Z2944 121),Z3969⟩⟩,⟨⟨⟨Z172,(R Z4101 u127 127),Z172,Z172⟩,(R u121 Z1268 121),Z2332,Z3436⟩,⟨⟨(R u10 Z479 10),(R Z4166 u127 127),(R u10 Z479 10),(R u10 Z479 10)⟩,(R u32 Z1561 32),Z2475,Z3694⟩,⟨Z818,(R Z1844 u44 44),Z2792,Z3901⟩,⟨(R u85 Z1060 85),Z2023,(R u121 Z3138 121),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4016 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1110 85),Z2053,(R Z3210 u122 122)⟩,⟨⟨Z284,Z4122,Z284,Z284⟩,(R (R u91 (R Z1392 u75 75) 91) u123 123),Z2365,Z3522⟩,⟨(R Z643 u5 5),Z1712,(R (R Z2593 u116 116) u122 122),Z3762⟩,⟨Z924,(R u101 (R Z1904 u69 69) 101),Z2832,Z3931⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4037,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1166 85),(R (R Z2164 u108 108) u122 122),Z3323⟩,⟨⟨(R Z374 u16 16),Z4138,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u85 Z1487 85),Z2386,Z3614⟩,⟨Z701,Z1756,Z2659,Z3826⟩,⟨(R u91 Z970 91),Z1957,Z2887,Z3951⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4083,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1200 32),(R u37 Z2285 37),Z3397⟩,⟨⟨(R u10 Z462 10),Z4154,(R u10 Z462 10),(R u10 Z462 10)⟩,Z1525,Z2421,Z3658⟩,⟨(R Z771 u75 75),Z1801,Z2764,Z3873⟩,⟨Z1023,(R u101 Z1996 101),(R u59 (R u57 Z3002 57) 59),Z3973⟩⟩,⟨⟨⟨Z176,Z4105,Z176,Z176⟩,(R u121 Z1280 121),Z2340,Z3460⟩,⟨Z516,(R Z1579 u27 27),Z2485,Z3712⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1865 u108 108) u116 116),Z2797,Z3910⟩,⟨(R u85 Z1066 85),Z2029,Z3178,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4023,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,Z2060,Z3302⟩,⟨⟨Z290,Z4126,Z290,Z290⟩,(R u91 Z1424 91),Z2369,Z3546⟩,⟨Z650,Z1727,(R (R Z2641 u116 116) u123 123),Z3778⟩,⟨Z928,(R u37 Z1908 37),(R Z2853 u127 127),Z3935⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4041,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1170 85),(R (R (R Z2169 u74 74) u108 108) u122 122),Z3328⟩,⟨⟨Z400,Z4142,Z400,Z400⟩,Z1496,Z2390,Z3618⟩,⟨(R Z720 u74 74),Z1761,Z2663,Z3830⟩,⟨Z985,(R u37 Z1961 37),(R Z2908 u116 116),Z3955⟩⟩,⟨⟨⟨Z150,Z4088,Z150,Z150⟩,Z1215,(R u101 Z2310 101),Z3418⟩,⟨⟨(R u10 Z470 10),Z4158,(R u10 Z470 10),(R u10 Z470 10)⟩,Z1543,Z2435,Z3665⟩,⟨(R Z776 u75 75),Z1813,Z2768,Z3877⟩,⟨(R Z1040 u116 116),Z2009,Z3052,Z3978⟩⟩,⟨⟨⟨Z180,Z4110,Z180,Z180⟩,Z1316,Z2344,Z3500⟩,⟨(R Z536 u27 27),(R u32 Z1608 32),Z2537,Z3733⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1869 u108 108) u116 116),Z2803,(R Z3917 u127 127)⟩,⟨(R u21 Z1077 21),Z2035,(R (R Z3182 u61 61) u64 64),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4027,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1133 21),(R u121 Z2100 121),(R (R Z3313 u96 96) u127 127)⟩,⟨⟨(R Z326 u5 5),Z4130,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1435,Z2373,Z3570⟩,⟨(R Z669 u69 69),Z1734,(R Z2646 u123 123),Z3810⟩,⟨Z933,(R u101 Z1932 101),Z2860,(R Z3939 u127 127)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4045,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1187 32),Z2207,Z3337⟩,⟨⟨Z405,Z4146,Z405,Z405⟩,(R u32 Z1504 32),Z2402,Z3633⟩,⟨Z743,Z1770,Z2667,Z3859⟩,⟨Z1002,(R u37 Z1971 37),(R u121 Z2940 121),(R Z3960 u127 127)⟩⟩,⟨⟨⟨Z158,Z4097,Z158,Z158⟩,Z1224,(R u101 Z2320 101),Z3428⟩,⟨⟨(R u10 Z474 10),Z4162,(R u10 Z474 10),(R u10 Z474 10)⟩,(R Z1548 u96 96),(R (R Z2459 u16 16) u64 64),Z3689⟩,⟨Z808,(R Z1839 u44 44),Z2777,Z3881⟩,⟨(R u21 Z1050 21),Z2018,(R (R (R Z3101 u108 108) u122 122) u123 123),Z3983⟩⟩,⟨⟨⟨Z184,Z4114,Z184,Z184⟩,(R (R Z1338 u74 74) u122 122),Z2349,Z3509⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R Z2562 u49 49) u58 58),Z3747⟩,⟨Z898,(R u37 Z1880 37),Z2812,Z3921⟩,⟨(R u21 Z1084 21),Z2045,Z3193,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4013,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1107 85),Z2050,(R Z3206 u122 122)⟩,⟨⟨Z191,Z4119,Z191,Z191⟩,(R u91 Z1378 91),Z2359,Z3517⟩,⟨(R (R Z616 u75 75) u108 108),(R u101 (R u65 Z1698 65) 101),(R (R Z2589 u116 116) u122 122),Z3759⟩,⟨Z921,(R u101 Z1894 101),Z2824,Z3928⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4032,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u85 Z1157 85),Z2117,Z3319⟩,⟨⟨Z344,Z4135,Z344,Z344⟩,(R u85 Z1475 85),Z2382,Z3608⟩,⟨(R u10 Z688 10),Z1753,Z2655,Z3820⟩,⟨(R Z962 u27 27),(R u101 Z1938 101),(R Z2883 u64 64),Z3948⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4079,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1195,(R (R Z2222 u75 75) u123 123),Z3385⟩,⟨⟨(R u65 Z450 65),Z4151,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1514 32),Z2413,Z3653⟩,⟨Z753,Z1798,(R u101 (R u85 Z2745 85) 101),Z3864⟩,⟨(R Z1014 u28 28),(R u101 Z1987 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3970⟩⟩,⟨⟨⟨Z173,(R Z4102 u127 127),Z173,Z173⟩,(R u121 Z1271 121),Z2333,Z3437⟩,⟨⟨(R u10 Z481 10),(R Z4167 u127 127),(R u10 Z481 10),(R u10 Z481 10)⟩,(R u32 Z1562 32),(R Z2482 u108 108),Z3696⟩,⟨Z821,Z1845,Z2793,Z3907⟩,⟨(R u85 Z1062 85),Z2025,(R u121 Z3150 121),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4017,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1111 85),Z2054,Z3231⟩,⟨⟨Z285,(R Z4123 u127 127),Z285,Z285⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2366,Z3524⟩,⟨Z645,Z1723,Z2594,Z3763⟩,⟨Z925,Z1905,Z2838,Z3932⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4038,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1167 85),(R (R (R Z2166 u74 74) u108 108) u122 122),Z3325⟩,⟨⟨(R Z378 u16 16),Z4139,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u85 Z1488 85),Z2387,Z3615⟩,⟨Z705,Z1757,Z2660,Z3827⟩,⟨(R u91 Z971 91),Z1958,Z2893,Z3952⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4084,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1201,(R (R Z2299 u41 41) u61 61),Z3399⟩,⟨⟨(R u10 Z463 10),Z4155,(R u10 Z463 10),(R u10 Z463 10)⟩,Z1532,Z2426,Z3660⟩,⟨(R Z772 u75 75),Z1808,Z2765,Z3874⟩,⟨Z1029,(R u101 Z1997 101),(R u59 (R u57 Z3010 57) 59),Z3974⟩⟩,⟨⟨⟨Z177,Z4106,Z177,Z177⟩,Z1288,Z2341,Z3467⟩,⟨Z517,(R u91 Z1591 91),(R Z2486 u108 108),Z3713⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1866 u108 108),Z2798,Z3911⟩,⟨(R u85 Z1069 85),Z2030,(R (R (R Z3179 u58 58) u61 61) u64 64),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4024,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1130 21),Z2061,Z3304⟩,⟨⟨Z291,Z4127,Z291,Z291⟩,(R u91 Z1428 91),Z2370,Z3564⟩,⟨Z651,Z1728,(R (R Z2642 u116 116) u123 123),Z3780⟩,⟨Z929,(R u37 Z1910 37),(R Z2856 u127 127),Z3936⟩⟩,⟨⟨⟨Z88,Z4042,Z88,Z88⟩,(R u85 Z1171 85),Z2170,Z3331⟩,⟨⟨Z401,Z4143,Z401,Z401⟩,Z1500,Z2391,Z3619⟩,⟨(R Z722 u74 74),Z1762,Z2664,Z3831⟩,⟨Z989,(R u37 Z1962 37),Z2909,Z3957⟩⟩,⟨⟨⟨Z151,Z4089,Z151,Z151⟩,Z1218,(R u101 Z2313 101),Z3422⟩,⟨⟨(R u10 Z471 10),Z4159,(R u10 Z471 10),(R u10 Z471 10)⟩,Z1544,Z2437,Z3666⟩,⟨Z804,Z1814,Z2770,Z3878⟩,⟨(R Z1041 u116 116),Z2011,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z3979⟩⟩,⟨⟨⟨Z181,Z4111,Z181,Z181⟩,Z1325,Z2345,Z3501⟩,⟨(R Z538 u27 27),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2541,Z3742⟩,⟨Z883,(R (R Z1870 u108 108) u116 116),Z2804,Z3918⟩,⟨(R u21 Z1078 21),Z2042,(R (R Z3184 u58 58) u64 64),Z4003⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4028,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1140 21),(R u121 Z2102 121),(R (R Z3314 u96 96) u127 127)⟩,⟨⟨Z331,Z4131,Z331,Z331⟩,Z1447,Z2374,Z3591⟩,⟨(R Z670 u69 69),Z1749,Z2648,Z3811⟩,⟨Z936,(R u101 Z1933 101),Z2862,Z3940⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4046,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1189,(R (R Z2217 u108 108) u123 123),Z3339⟩,⟨⟨Z406,(R Z4147 u127 127),Z406,Z406⟩,Z1507,Z2404,Z3635⟩,⟨(R Z746 u16 16),Z1774,(R u37 (R u21 Z2710 21) 37),Z3860⟩,⟨Z1008,(R u37 Z1972 37),(R u121 Z2941 121),Z3961⟩⟩,⟨⟨⟨Z159,Z4098,Z159,Z159⟩,Z1227,Z2325,Z3432⟩,⟨⟨(R u10 Z475 10),Z4163,(R u10 Z475 10),(R u10 Z475 10)⟩,Z1553,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3690⟩,⟨Z810,(R Z1840 u44 44),Z2778,Z3886⟩,⟨(R u21 Z1052 21),Z2019,(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),Z3984⟩⟩,⟨⟨⟨Z185,Z4115,Z185,Z185⟩,(R (R Z1339 u74 74) u122 122),Z2353,Z3510⟩,⟨(R (R Z612 u74 74) u75 75),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R Z2563 u49 49) u58 58),Z3750⟩,⟨Z899,(R u37 (R Z1888 u5 5) 37),Z2813,Z3922⟩,⟨(R u21 Z1085 21),Z2046,Z3198,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4014,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1108 85),Z2051,(R Z3207 u122 122)⟩,⟨⟨Z247,Z4120,Z247,Z247⟩,(R (R u91 (R Z1390 u75 75) 91) u123 123),Z2361,Z3519⟩,⟨(R (R Z617 u74 74) u108 108),(R u101 (R u65 Z1703 65) 101),(R (R Z2591 u116 116) u122 122),Z3760⟩,⟨Z922,(R u101 Z1895 101),Z2826,Z3929⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4033 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1158 85),(R u10 Z2135 10),Z3321⟩,⟨⟨(R Z349 u69 69),Z4136,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1481 85),Z2383,Z3610⟩,⟨(R u10 Z689 10),Z1754,Z2656,Z3823⟩,⟨(R u91 Z967 91),(R u101 Z1939 101),(R Z2884 u64 64),Z3949⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4081,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1197 32),Z2276,Z3394⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4152,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,(R u32 Z1515 32),Z2415,Z3654⟩,⟨Z754,Z1799,(R u101 (R u85 Z2746 85) 101),Z3866⟩,⟨(R Z1015 u28 28),(R u101 Z1988 101),(R u59 (R u57 Z3000 57) 59),Z3971⟩⟩,⟨⟨⟨Z174,Z4103,Z174,Z174⟩,(R u121 (R u91 Z1274 91) 121),Z2335,Z3439⟩,⟨(R u10 Z484 10),(R u32 Z1563 32),(R Z2483 u108 108),Z3708⟩,⟨Z830,Z1848,Z2794,Z3908⟩,⟨(R u85 Z1064 85),Z2026,(R Z3155 u127 127),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4020,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1112 85),Z2056,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z287,Z4124,Z287,Z287⟩,(R u91 Z1422 91),Z2367,Z3525⟩,⟨Z647,Z1724,Z2636,Z3764⟩,⟨Z926,(R u37 Z1906 37),Z2839,Z3933⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4039,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1168 85),(R (R (R Z2167 u74 74) u108 108) u122 122),Z3326⟩,⟨⟨(R Z379 u16 16),(R Z4140 u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u85 Z1490 85),Z2388,Z3616⟩,⟨(R Z718 u74 74),Z1758,Z2661,Z3828⟩,⟨(R u91 Z980 91),(R u37 Z1959 37),Z2900,Z3953⟩⟩,⟨⟨⟨Z141,Z4086,Z141,Z141⟩,(R u32 Z1202 32),(R u101 Z2304 101),Z3412⟩,⟨⟨(R u10 Z465 10),Z4156,(R u10 Z465 10),(R u10 Z465 10)⟩,Z1533,(R Z2429 u127 127),Z3661⟩,⟨(R Z773 u75 75),Z1810,Z2766,Z3875⟩,⟨(R Z1038 u116 116),(R u101 Z1998 101),(R u59 (R u57 Z3011 57) 59),Z3975⟩⟩,⟨⟨⟨Z178,Z4107,Z178,Z178⟩,(R u10 Z1305 10),Z2342,Z3488⟩,⟨Z519,(R u91 Z1596 91),(R Z2487 u108 108),Z3715⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1867 u116 116),Z2799,Z3915⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2031,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4025,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1131 21),(R u121 Z2093 121),Z3307⟩,⟨⟨Z293,Z4128,Z293,Z293⟩,(R u91 Z1429 91),Z2371,Z3566⟩,⟨Z656,Z1729,(R (R Z2644 u116 116) u123 123),Z3782⟩,⟨Z930,(R u37 Z1911 37),(R Z2858 u127 127),Z3937⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4043,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1180,Z2188,Z3333⟩,⟨⟨Z403,Z4144,Z403,Z403⟩,(R u32 Z1501 32),Z2392,Z3620⟩,⟨(R Z723 u74 74),Z1763,Z2665,Z3832⟩,⟨Z995,(R u37 Z1969 37),(R Z2911 u116 116),Z3958⟩⟩,⟨⟨⟨Z155,Z4090,Z155,Z155⟩,Z1220,(R u101 Z2316 101),Z3425⟩,⟨⟨(R u10 Z472 10),(R Z4160 u127 127),(R u10 Z472 10),(R u10 Z472 10)⟩,Z1545,(R (R Z2456 u44 44) u64 64),Z3668⟩,⟨Z805,Z1817,Z2771,Z3879⟩,⟨(R u21 Z1044 21),Z2016,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),(R Z3980 u127 127)⟩⟩,⟨⟨⟨Z182,Z4112,Z182,Z182⟩,(R Z1336 u122 122),Z2346,Z3503⟩,⟨Z565,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2554,Z3745⟩,⟨Z894,(R u37 Z1873 37),Z2806,Z3919⟩,⟨(R u21 Z1080 21),Z2043,Z3186,Z4004⟩⟩⟩,⟨⟨⟨⟨Z35,Z4029,Z35,Z35⟩,(R u21 Z1142 21),(R u121 Z2106 121),(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z332,(R Z4132 u127 127),Z332,Z332⟩,(R u21 Z1449 21),Z2375,Z3598⟩,⟨Z671,Z1750,Z2651,Z3813⟩,⟨Z942,(R u101 Z1934 101),Z2865,Z3942⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4047,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1190 32),(R (R (R Z2219 u75 75) u108 108) u123 123),Z3341⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4148,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R u32 Z1511 32),Z2408,Z3641⟩,⟨(R Z747 u16 16),Z1791,(R u37 (R u21 Z2716 21) 37),Z3861⟩,⟨(R Z1010 u28 28),(R u37 Z1974 37),(R u121 Z2942 121),Z3963⟩⟩,⟨⟨⟨Z160,Z4099,Z160,Z160⟩,(R Z1230 u96 96),Z2329,Z3433⟩,⟨⟨(R u10 Z476 10),(R Z4164 u127 127),(R u10 Z476 10),(R u10 Z476 10)⟩,(R u32 Z1556 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3691⟩,⟨Z814,(R Z1842 u44 44),Z2790,Z3895⟩,⟨(R u21 Z1057 21),Z2020,(R (R (R Z3103 u108 108) u116 116) u123 123),Z3990⟩⟩,⟨⟨⟨Z187,Z4116,Z187,Z187⟩,(R (R Z1340 u74 74) u122 122),Z2354,Z3512⟩,⟨(R (R (R Z613 u74 74) u75 75) u108 108),(R u37 (R u1 Z1666 1) 37),(R (R Z2565 u49 49) u58 58),Z3752⟩,⟨Z906,(R u101 Z1889 101),Z2814,Z3923⟩,⟨(R u85 Z1103 85),Z2047,Z3199,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4015 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1109 85),Z2052,(R Z3209 u122 122)⟩,⟨⟨(R Z272 u5 5),Z4121,(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R u91 (R Z1391 u75 75) 91) u123 123),Z2362,Z3521⟩,⟨Z618,(R u101 (R u65 Z1704 65) 101),(R Z2592 u122 122),Z3761⟩,⟨Z923,(R u101 Z1898 101),Z2829,Z3930⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4036,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1159 85),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3322⟩,⟨⟨(R Z352 u69 69),Z4137,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1482 85),Z2385,Z3613⟩,⟨(R u10 Z690 10),Z1755,Z2657,Z3825⟩,⟨Z969,(R u101 Z1941 101),(R Z2885 u64 64),Z3950⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4082,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1199 32),(R u37 Z2278 37),Z3395⟩,⟨⟨(R u10 Z460 10),(R Z4153 u127 127),(R u10 Z460 10),(R u10 Z460 10)⟩,(R u32 Z1516 32),Z2417,Z3656⟩,⟨Z765,Z1800,Z2753,Z3868⟩,⟨Z1017,(R u101 Z1995 101),(R u59 (R u57 Z3001 57) 59),Z3972⟩⟩,⟨⟨⟨Z175,Z4104,Z175,Z175⟩,(R u121 (R u91 Z1277 91) 121),Z2339,Z3449⟩,⟨Z513,Z1573,(R Z2484 u108 108),Z3710⟩,⟨(R u21 (R u1 Z836 1) 21),Z1851,Z2796,Z3909⟩,⟨(R u85 Z1065 85),Z2028,Z3158,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4022,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1128,Z2058,Z3301⟩,⟨⟨Z288,Z4125,Z288,Z288⟩,(R u91 Z1423 91),Z2368,Z3545⟩,⟨Z648,Z1726,Z2639,Z3776⟩,⟨Z927,(R u37 Z1907 37),Z2851,Z3934⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4040,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1169 85),(R (R Z2168 u74 74) u122 122),Z3327⟩,⟨⟨Z382,Z4141,Z382,Z382⟩,(R u85 Z1493 85),Z2389,Z3617⟩,⟨(R Z719 u74 74),Z1760,Z2662,Z3829⟩,⟨(R u91 Z982 91),(R u37 Z1960 37),(R Z2906 u116 116),Z3954⟩⟩,⟨⟨⟨Z149,Z4087,Z149,Z149⟩,Z1205,(R u101 Z2307 101),Z3417⟩,⟨⟨(R u10 Z469 10),Z4157,(R u10 Z469 10),(R u10 Z469 10)⟩,Z1536,(R Z2432 u127 127),Z3663⟩,⟨(R Z775 u75 75),Z1811,Z2767,Z3876⟩,⟨(R Z1039 u116 116),(R u101 Z2000 101),(R u59 (R u57 Z3013 57) 59),Z3977⟩⟩,⟨⟨⟨Z179,Z4108,Z179,Z179⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2343,Z3491⟩,⟨Z521,(R (R Z1603 u96 96) u127 127),(R u121 Z2516 121),Z3716⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1868 u108 108) u116 116),Z2802,Z3916⟩,⟨Z1076,Z2034,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4026,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1132 21),(R u121 Z2096 121),(R (R Z3312 u96 96) u127 127)⟩,⟨⟨(R Z323 u5 5),Z4129,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u91 Z1430 91),Z2372,Z3568⟩,⟨(R Z668 u69 69),Z1732,(R (R Z2645 u116 116) u123 123),Z3783⟩,⟨Z932,(R u37 Z1913 37),Z2859,Z3938⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4044,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1182,(R (R Z2192 u41 41) u44 44),Z3335⟩,⟨⟨Z404,Z4145,Z404,Z404⟩,(R u32 Z1503 32),Z2398,Z3632⟩,⟨Z724,Z1765,Z2666,Z3854⟩,⟨Z1001,(R u37 Z1970 37),(R u121 Z2939 121),Z3959⟩⟩,⟨⟨⟨Z156,Z4096,Z156,Z156⟩,Z1221,(R u101 Z2317 101),Z3427⟩,⟨⟨(R u10 Z473 10),(R Z4161 u127 127),(R u10 Z473 10),(R u10 Z473 10)⟩,Z1546,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3670⟩,⟨Z807,Z1818,Z2776,Z3880⟩,⟨(R u21 Z1046 21),Z2017,(R (R (R Z3100 u116 116) u122 122) u123 123),Z3981⟩⟩,⟨⟨⟨Z183,(R Z4113 u127 127),Z183,Z183⟩,(R (R Z1337 u74 74) u122 122),Z2348,Z3506⟩,⟨(R u10 Z567 10),(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2560,Z3746⟩,⟨Z896,(R u37 Z1879 37),Z2811,Z3920⟩,⟨(R u21 Z1081 21),Z2044,Z3187,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4030,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u21 Z1144 21),(R u121 Z2109 121),Z3317⟩,⟨⟨Z334,Z4133,Z334,Z334⟩,(R u21 Z1455 21),Z2376,Z3602⟩,⟨(R u10 Z677 10),Z1751,Z2653,Z3816⟩,⟨Z943,(R u101 Z1936 101),(R Z2880 u64 64),Z3943⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4048,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1191 32),(R (R (R Z2220 u75 75) u108 108) u123 123),Z3372⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4149,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R u32 Z1512 32),Z2409,Z3644⟩,⟨(R Z748 u16 16),Z1796,(R u101 (R u85 Z2736 85) 101),Z3862⟩,⟨(R Z1011 u28 28),(R u101 Z1985 101),(R u121 Z2943 121),Z3964⟩⟩,⟨⟨⟨Z161,Z4100,Z161,Z161⟩,(R u121 (R u91 Z1265 91) 121),Z2330,Z3434⟩,⟨⟨(R u10 Z478 10),Z4165,(R u10 Z478 10),(R u10 Z478 10)⟩,(R u32 Z1557 32),Z2465,Z3692⟩,⟨Z816,(R Z1843 u44 44),Z2791,Z3897⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2022,(R u121 Z3137 121),Z3992⟩⟩,⟨⟨⟨Z188,Z4117,Z188,Z188⟩,(R u91 Z1369 91),Z2356,Z3514⟩,⟨(R (R (R Z614 u74 74) u75 75) u108 108),(R u37 (R u1 Z1672 1) 37),(R Z2567 u58 58),Z3756⟩,⟨Z908,(R u101 Z1890 101),Z2815,Z3926⟩,⟨(R u85 Z1104 85),Z2048,Z3204,Z4011⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
