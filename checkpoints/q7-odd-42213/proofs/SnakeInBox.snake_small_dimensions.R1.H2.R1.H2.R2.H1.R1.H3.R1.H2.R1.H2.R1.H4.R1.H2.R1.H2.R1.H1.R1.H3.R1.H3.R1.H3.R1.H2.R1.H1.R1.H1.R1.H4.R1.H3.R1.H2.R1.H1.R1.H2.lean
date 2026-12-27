import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s2720569 : Store4 := (node (node (node (node (node (lf 548869) (lf 1107986125593821334) (lf 2023655) (lf 13423370312)) (node (lf 1220629) (lf 12953575613) (lf 3424565) (lf 1220629)) (node (lf 12953297049) (lf 129756131000460) (lf 3187075) (lf 12953297049)) (node (lf 11879686309) (lf 1108012517094375590) (lf 983070) (lf 11879686309))) (node (node (lf 13221568645) (lf 16845873339) (lf 8389369917) (lf 13422477384)) (node (lf 117108525670547) (lf 46734143692805) (lf 3457353) (lf 117108525670547)) (node (lf 10773132750418740527108) (lf 1531270608053633044) (lf 9664659472) (lf 10773132750418740527108)) (node (lf 16040452239) (lf 68726792429645) (lf 12215189558) (lf 16040452239))) (node (node (lf 13356032135) (lf 139100906021045) (lf 3260675) (lf 126459138850916)) (node (lf 47830836387863) (lf 1630279) (lf 3424599) (lf 47830836387863)) (node (lf 56628540137479) (lf 51133398294557) (lf 15771828248) (lf 56628540137479)) (node (lf 3959857203) (lf 1958063) (lf 13087703092) (lf 3959857203))) (node (node (lf 7379382255801213173892) (lf 35738356211743) (lf 3440925) (lf 7379382255801213173892)) (node (lf 1261038683667218440) (lf 110514274869385) (lf 3457383) (lf 1261038683667218440)) (node (lf 97318121808009) (lf 13134568224772871192612) (lf 10469859356) (lf 97318121808009)) (node (lf 103915996881045) (lf 13651140118577370775602) (lf 126456051843126) (lf 103915996881045)))) (node (node (node (lf 1597573) (lf 31339772813337) (lf 1693419988264484920) (lf 1597526)) (node (lf 15944596496389) (lf 565315) (lf 3408183) (lf 15944596496389)) (node (lf 1253521) (lf 1513254010252525584) (lf 3416479) (lf 1253521)) (node (lf 15906218149) (lf 57731273498697) (lf 12214255651) (lf 15906218149))) (node (node (lf 7231862348606289805445) (lf 1548349) (lf 16980590780) (lf 13422755912)) (node (lf 117108257235077) (lf 117111747322053) (lf 3244363) (lf 117108257235077)) (node (lf 125905692598437) (lf 14295908500) (lf 11275534360) (lf 125905692598437)) (node (lf 1369121227842879504) (lf 15906676941) (lf 13423149128) (lf 1369121227842879504))) (node (node (lf 40133852209157) (lf 139101174472885) (lf 3416479) (lf 15435915366)) (node (lf 47832446984211) (lf 47833655336967) (lf 3178845) (lf 47832446984211)) (node (lf 96218610196615) (lf 12839492372788972978204) (lf 10469269532) (lf 96218610196615)) (node (lf 12282405043) (lf 15973843120) (lf 125356405981236) (lf 12282405043))) (node (node (lf 918828892453732493) (lf 106115691405495) (lf 3178789) (lf 918828892453732493)) (node (lf 10268876937) (lf 13490503816) (lf 3211631) (lf 10268876937)) (node (lf 92919873962120) (lf 125909249589412) (lf 1376286) (lf 92919873962120)) (node (lf 846776247694688404) (lf 2056419) (lf 12885450816) (lf 846776247694688404)))) (node (node (node (lf 106662426886276) (lf 66524279136281) (lf 16980598971) (lf 15436636262)) (node (lf 46730922074117) (lf 1614019) (lf 3375425) (lf 46730922074117)) (node (lf 303139) (lf 6107619411) (lf 3342721) (lf 303139)) (node (lf 3288719399) (lf 909419) (lf 14227767331) (lf 3288719399))) (node (node (lf 2617368583) (lf 68723839311925) (lf 137455464202430) (lf 15772319828)) (node (lf 117110136348821) (lf 117111478853765) (lf 3375445) (lf 117110136348821)) (node (lf 125906229502117) (lf 1540295949585891398) (lf 10201096216) (lf 125906229502117)) (node (lf 106114751766697) (lf 15906480301) (lf 15436415078) (lf 106114751766697))) (node (node (lf 92919001325703) (lf 139100905971885) (lf 3211529) (lf 1925240)) (node (lf 100615582834835) (lf 109964519030918) (lf 3162467) (lf 100615582834835)) (node (lf 127004935774343) (lf 15504023779) (lf 105563585773596) (lf 127004935774343)) (node (lf 12282388627) (lf 974931) (lf 138550545711156) (lf 12282388627))) (node (node (lf 1543675923) (lf 12953575599) (lf 3309863) (lf 1543675923)) (node (lf 1286173) (lf 12175328519692063703106) (lf 3359091) (lf 1286173)) (node (lf 1433773) (lf 57731273252903) (lf 548894) (lf 1433773)) (node (lf 93694038668630720082395158) (lf 1859763) (lf 12885606464) (lf 93694038668630720082395158)))) (node (node (node (lf 2483200005) (lf 66524816023577) (lf 8389615677) (lf 1597560)) (node (lf 83417800140907063963435012) (lf 1613893) (lf 3178821) (lf 83417800140907063963435012)) (node (lf 1351717) (lf 1744981) (lf 100065222246416) (lf 1351717)) (node (lf 12819243183) (lf 1958123) (lf 1925155) (lf 12819243183))) (node (node (lf 11208302727) (lf 68723570810909) (lf 3187075) (lf 15435874390)) (node (lf 7822230220957683957892) (lf 125908377182341) (lf 3490133) (lf 7822230220957683957892)) (node (lf 1026915284316102788) (lf 1540295949585793046) (lf 10201251864) (lf 1026915284316102788)) (node (lf 12953460905) (lf 1957999) (lf 16912810108) (lf 12953460905))) (node (node (lf 110511187370117) (lf 9298023808194401632412) (lf 3375385) (lf 110511187370117)) (node (lf 1253401) (lf 57729259970569) (lf 3457381) (lf 1253401)) (node (lf 1035923583082487942) (lf 57731139018789) (lf 116558702215196) (lf 1035923583082487942)) (node (lf 11363464596172608782356) (lf 1007667) (lf 109963377180726) (lf 11363464596172608782356))) (node (node (lf 14161191059) (lf 1581121) (lf 3326251) (lf 14161191059)) (node (lf 12684861589) (lf 1679437) (lf 3408249) (lf 12684861589)) (node (lf 3288703013) (lf 108203214782563847118569510) (lf 704542) (lf 3288703013)) (node (lf 105015642742935) (lf 8121147479) (lf 15772155968) (lf 105015642742935))))) (node (node (node (node (lf 9518817198302440767492) (lf 1107989974220062870) (lf 2023607) (lf 14227767363)) (node (lf 15944596496403) (lf 12953559217) (lf 3506485) (lf 15944596496403)) (node (lf 1286297) (lf 5436465223) (lf 3219847) (lf 1286297)) (node (lf 12685025453) (lf 1108016365720617126) (lf 16912449566) (lf 12685025453))) (node (node (lf 11074183301) (lf 12819325083) (lf 14020088513050138345532) (lf 125357748158536)) (node (lf 117110136283283) (lf 55530236715013) (lf 3490121) (lf 117110136283283)) (node (lf 10773348923200854310916) (lf 12544200348022960848916) (lf 85772107743256) (lf 10773348923200854310916)) (node (lf 1450033) (lf 68726792429613) (lf 12886278208) (lf 1450033))) (node (node (lf 1122313) (lf 139100906021021) (lf 3293443) (lf 15772450916)) (node (lf 47830433718279) (lf 47834058006599) (lf 3473751) (lf 47830433718279)) (node (lf 10846928735012479320070) (lf 68725718556749) (lf 10201530392) (lf 10846928735012479320070)) (node (lf 3557187603) (lf 16040911023) (lf 109963242962996) (lf 3557187603))) (node (node (lf 15944059559941) (lf 35738356146207) (lf 3522845) (lf 15944059559941)) (node (lf 1261038683667202056) (lf 13490503876) (lf 3506535) (lf 1261038683667202056)) (node (lf 792726454291169416) (lf 13134568226422339960868) (lf 10469965852) (lf 792726454291169416)) (node (lf 103366241173668) (lf 2056439) (lf 12214689846) (lf 103366241173668)))) (node (node (node (lf 1204359) (lf 66524279136309) (lf 8389615675) (lf 15301640259)) (node (lf 29139004497941) (lf 581699) (lf 3506487) (lf 29139004497941)) (node (lf 1581209) (lf 1728595) (lf 3441021) (lf 1581209)) (node (lf 12684992653) (lf 66527500755017) (lf 12885426211) (lf 12684992653))) (node (node (lf 1543577607) (lf 68723839311931) (lf 16980476092) (lf 138551887888456)) (node (lf 117110136316053) (lf 125907840344261) (lf 3293515) (lf 117110136316053)) (node (lf 99517145063557) (lf 117112082825364) (lf 98966247473176) (lf 99517145063557)) (node (lf 106114751783081) (lf 15906676909) (lf 14228455508) (lf 106114751783081))) (node (node (lf 40133852274697) (lf 139101174472877) (lf 3547567) (lf 15436021862)) (node (lf 47832447049751) (lf 56630687948871) (lf 3277149) (lf 47832447049751)) (node (lf 127005338443943) (lf 1859683) (lf 11275567132) (lf 127005338443943)) (node (lf 12550840499) (lf 1949872) (lf 126455917625396) (lf 12550840499))) (node (node (lf 11678113926) (lf 12953575611) (lf 3309861) (lf 11678113926)) (node (lf 84122707067016) (lf 13490487432) (lf 3285391) (lf 84122707067016)) (node (lf 96768366002312) (lf 1062975421309026468) (lf 12080021534) (lf 96768366002312)) (node (lf 103366241058964) (lf 2056403) (lf 13087801408) (lf 103366241058964)))) (node (node (node (lf 1089541) (lf 35737953542169) (lf 2056379) (lf 1925187)) (node (lf 46732801155093) (lf 1630403) (lf 3408193) (lf 46732801155093)) (node (lf 319523) (lf 5839151123) (lf 85771570872336) (lf 319523)) (node (lf 4228243495) (lf 876643) (lf 704547) (lf 4228243495))) (node (node (lf 4764917767) (lf 68723839311917) (lf 8389599297) (lf 14228062292)) (node (lf 117110136283269) (lf 125907571875973) (lf 3391829) (lf 117110136283269)) (node (lf 125905692565637) (lf 1540278906820018198) (lf 13087473688) (lf 125905692565637)) (node (lf 97318390276241) (lf 139104127590605) (lf 1376363) (lf 97318390276241))) (node (node (lf 110511187370119) (lf 139100905971869) (lf 3522833) (lf 16912449643)) (node (lf 100615582834823) (lf 126457193447558) (lf 3309923) (lf 100615582834823)) (node (lf 100617059360903) (lf 1053968771944571074) (lf 10469531676) (lf 100617059360903)) (node (lf 1482805) (lf 974899) (lf 105565330604086) (lf 1482805))) (node (node (lf 1812111379) (lf 12819325111) (lf 3162411) (lf 1812111379)) (node (lf 51129237069845) (lf 1679555) (lf 3391859) (lf 51129237069845)) (node (lf 1532077) (lf 108203214782563847118798918) (lf 1597470) (lf 1532077)) (node (lf 93696104730989123407855638) (lf 1728691) (lf 125357211287616) (lf 93696104730989123407855638)))) (node (node (node (lf 4630814725) (lf 8254890043) (lf 68727732019293) (lf 16912449603)) (node (lf 99516071190675) (lf 46734412161093) (lf 3227973) (lf 99516071190675)) (node (lf 55528894341157) (lf 51132995510293) (lf 105562780467216) (lf 55528894341157)) (node (lf 12819226791) (lf 1925347) (lf 983075) (lf 12819226791))) (node (node (lf 13355786375) (lf 106115557187765) (lf 3195139) (lf 1925206)) (node (lf 1237015) (lf 7822338331541218279556) (lf 3539285) (lf 1237015)) (node (lf 1026919682631049348) (lf 12618104419007622332438) (lf 125354526933016) (lf 1026919682631049348)) (node (lf 11879653521) (lf 1648378493627121710) (lf 100067638165556) (lf 11879653521))) (node (node (lf 110512261111941) (lf 9298010295745849426076) (lf 3408153) (lf 110512261111941)) (node (lf 1261021641035644936) (lf 12101532530700077023300) (lf 3506533) (lf 1261021641035644936)) (node (lf 1035927981531652230) (lf 13134568226422340206660) (lf 10469687324) (lf 1035927981531652230)) (node (lf 11363446580124630417428) (lf 811091) (lf 116560447045686) (lf 11363446580124630417428))) (node (node (lf 10403111059) (lf 4362592317) (lf 3309873) (lf 10403111059)) (node (lf 846763051944411276) (lf 6241755205) (lf 3449251) (lf 846763051944411276)) (node (lf 7315267629) (lf 131407143297191) (lf 15301640222) (lf 7315267629)) (node (lf 855784546461073558) (lf 8121147447) (lf 12885884992) (lf 855784546461073558))))) (node (node (node (node (lf 1106053) (lf 9076653868811560468630) (lf 16577781943) (lf 14228676692)) (node (lf 46730922074131) (lf 106115624304816) (lf 3522869) (lf 46730922074131)) (node (lf 1286289) (lf 7449747535) (lf 3342715) (lf 1286289)) (node (lf 15906250925) (lf 9076870067985174806694) (lf 1376291) (lf 15906250925))) (node (node (lf 13221666949) (lf 16845889723) (lf 16980590828) (lf 126457259802696)) (node (lf 99516339658901) (lf 55531042086981) (lf 3162443) (lf 99516339658901)) (node (lf 99517413531813) (lf 1531274456545656852) (lf 10200793112) (lf 99517413531813)) (node (lf 35737416622097) (lf 13429788191944845393964) (lf 1376323) (lf 35737416622097))) (node (node (lf 40133852209159) (lf 106115557138605) (lf 3326211) (lf 15301804132)) (node (lf 47832447000599) (lf 56630151028807) (lf 3490135) (lf 47832447000599)) (node (lf 10847144907794593103878) (lf 51132995575837) (lf 138548666662936) (lf 10847144907794593103878)) (node (lf 3959873587) (lf 1949932) (lf 116560312827956) (lf 3959873587))) (node (node (lf 42333143965709) (lf 34638576148511) (lf 3440927) (lf 42333143965709)) (node (lf 10268893333) (lf 110514207752328) (lf 3539303) (lf 10268893333)) (node (lf 96768366002340) (lf 129757741859012) (lf 138548935098396) (lf 96768366002340)) (node (lf 103366241173652) (lf 2023635) (lf 12214796342) (lf 103366241173652)))) (node (node (node (lf 1597575) (lf 35737953558553) (lf 13946297033705294348346) (lf 15302418532)) (node (lf 46731190542357) (lf 680003) (lf 3522871) (lf 46731190542357)) (node (lf 1581201) (lf 5839167571) (lf 3506557) (lf 1581201)) (node (lf 15906349229) (lf 66527500738633) (lf 1597475) (lf 15906349229))) (node (node (lf 2617319431) (lf 35738221977645) (lf 2023663) (lf 14227783764)) (node (lf 99516339626117) (lf 112713432342661) (lf 3342667) (lf 99516339626117)) (node (lf 125906229469349) (lf 117112082825364) (lf 100065759117336) (lf 125906229469349)) (node (lf 11879702697) (lf 16980484301) (lf 1376342) (lf 11879702697))) (node (node (lf 9740205138888510980100) (lf 139101174472861) (lf 3383707) (lf 138553901154406)) (node (lf 47832446984199) (lf 56630687883271) (lf 3318163) (lf 47832446984199)) (node (lf 100616656707719) (lf 6913040483) (lf 98966515908636) (lf 100616656707719)) (node (lf 12148170899) (lf 1933488) (lf 12080472116) (lf 12148170899))) (node (node (lf 10035389090457605750792) (lf 106115691372719) (lf 3326245) (lf 10035389090457605750792)) (node (lf 17044376608787) (lf 630851) (lf 3342703) (lf 17044376608787)) (node (lf 96768365985928) (lf 129757741613220) (lf 12214255646) (lf 96768365985928)) (node (lf 1499191) (lf 2056371) (lf 109964048269376) (lf 1499191)))) (node (node (node (lf 1409359877) (lf 66524816023605) (lf 2072701) (lf 1597547)) (node (lf 46731190509573) (lf 1728707) (lf 3522881) (lf 46731190509573)) (node (lf 417827) (lf 14295916691) (lf 11275468816) (lf 417827)) (node (lf 7449468967) (lf 1007723) (lf 15301640227) (lf 7449468967))) (node (node (lf 4765048839) (lf 68723839311901) (lf 25770819648) (lf 138552693194836)) (node (lf 6641530511650192507012) (lf 125908377247941) (lf 3424597) (lf 6641530511650192507012)) (node (lf 125906229436549) (lf 1540295949585891350) (lf 109961363914776) (lf 125906229436549)) (node (lf 11879686313) (lf 139104127590573) (lf 1925288) (lf 11879686313))) (node (node (lf 110512261111943) (lf 139100905906333) (lf 3178773) (lf 16912449656)) (node (lf 83573018345606) (lf 1646665) (lf 3375461) (lf 83573018345606)) (node (lf 127005875364007) (lf 1876069) (lf 13087506460) (lf 127005875364007)) (node (lf 29140480991253) (lf 1007715) (lf 12214362166) (lf 29140480991253))) (node (node (lf 1812127763) (lf 12819292335) (lf 3244331) (lf 1812127763)) (node (lf 10478164998020038606868) (lf 1925325) (lf 3252619) (lf 10478164998020038606868)) (node (lf 1532079) (lf 108203214782563847118798886) (lf 13422362654) (lf 1532079)) (node (lf 93696104703966975552176150) (lf 1126035161941164210) (lf 126456722931776) (lf 93696104703966975552176150)))) (node (node (node (lf 10000343173) (lf 12819341499) (lf 68727731888189) (lf 16913031292)) (node (lf 117108257235091) (lf 55530505183301) (lf 3260741) (lf 117108257235091)) (node (lf 55528357404677) (lf 1531274456545771588) (lf 109960827043856) (lf 55528357404677)) (node (lf 16040452263) (lf 2056427) (lf 16912449571) (lf 16040452263))) (node (node (lf 11208417415) (lf 139101174472891) (lf 3227907) (lf 983126)) (node (lf 47830433718291) (lf 8412634141899923931268) (lf 3359063) (lf 47830433718291)) (node (lf 1368103) (lf 8255152219) (lf 126454038577176) (lf 1368103)) (node (lf 1466419) (lf 1958119) (lf 105565196386356) (lf 1466419))) (node (node (lf 110512261177481) (lf 1564735) (lf 3490073) (lf 110512261177481)) (node (lf 1261038683667218452) (lf 12101532526851584983048) (lf 3359079) (lf 1261038683667218452)) (node (lf 97318121824421) (lf 13134568226422340206628) (lf 125354795368476) (lf 97318121824421)) (node (lf 11363464594523139899412) (lf 811059) (lf 12214517814) (lf 11363464594523139899412))) (node (node (lf 14161207443) (lf 4362592313) (lf 3375413) (lf 14161207443)) (node (lf 1288063580369010710) (lf 15906480325) (lf 3506553) (lf 1288063580369010710)) (node (lf 4094009381) (lf 1108016365720846534) (lf 15435874334) (lf 4094009381)) (node (lf 1107989974220161190) (lf 7986798679) (lf 138551351017536) (lf 1107989974220161190))))) (node (node (node (node (lf 1204357) (lf 35737953558581) (lf 8121032761) (lf 704579)) (node (lf 46731190509587) (lf 1597507) (lf 3359031) (lf 46731190509587)) (node (lf 1581213) (lf 5302181903) (lf 3391869) (lf 1581213)) (node (lf 12684992677) (lf 66527500755045) (lf 12080021539) (lf 12684992677))) (node (node (lf 13221798021) (lf 9224227824150620029082) (lf 139105000063164) (lf 13422649416)) (node (lf 99516071190661) (lf 97926681079912863791333380) (lf 3195211) (lf 99516071190661)) (node (lf 95119098552453) (lf 14295908548) (lf 10200834072) (lf 95119098552453)) (node (lf 35737416605713) (lf 16980484325) (lf 1597608) (lf 35737416605713))) (node (node (lf 13745036271621) (lf 106115557138589) (lf 3350935) (lf 138553766936676)) (node (lf 47830836371475) (lf 56630687899719) (lf 3539287) (lf 47830836371475)) (node (lf 100617059377319) (lf 68725718556701) (lf 10469228572) (lf 100617059377319)) (node (lf 3691405331) (lf 15973843120) (lf 12080300084) (lf 3691405331))) (node (node (lf 774704907479523460) (lf 34638307647519) (lf 3522847) (lf 774704907479523460)) (node (lf 10268893321) (lf 110514207752328) (lf 3342701) (lf 10268893321)) (node (lf 792726454291169416) (lf 129757741858980) (lf 286750) (lf 792726454291169416)) (node (lf 99517749035156) (lf 2023603) (lf 138550679928886) (lf 99517749035156)))) (node (node (node (lf 1597587) (lf 66524816023607) (lf 2072827) (lf 15435874371)) (node (lf 29138736029701) (lf 811075) (lf 3350935) (lf 29138736029701)) (node (lf 105563586494608) (lf 5704933395) (lf 3383707) (lf 105563586494608)) (node (lf 15906218125) (lf 893035) (lf 13422362659) (lf 15906218125))) (node (node (lf 4764803079) (lf 35738221977629) (lf 1958079) (lf 126458065109076)) (node (lf 117108525670533) (lf 125908377215173) (lf 3293521) (lf 117108525670533)) (node (lf 125905424130181) (lf 14295793812) (lf 105563317338136) (lf 125905424130181)) (node (lf 12953460911) (lf 16980484269) (lf 15302197348) (lf 12953460911))) (node (node (lf 9740205143286557491204) (lf 103915996946589) (lf 3178761) (lf 983147)) (node (lf 84022336846697872777953286) (lf 127007083520135) (lf 3514795) (lf 84022336846697872777953286)) (node (lf 127005875314855) (lf 106993846205060452603936802) (lf 100066027552796) (lf 127005875314855)) (node (lf 12550856883) (lf 974947) (lf 12080578612) (lf 12550856883))) (node (node (lf 792713258540826760) (lf 12953575607) (lf 3211559) (lf 792713258540826760)) (node (lf 50029859676187) (lf 647235) (lf 3482023) (lf 50029859676187)) (node (lf 10994736881380318609442) (lf 1892455) (lf 12885426206) (lf 10994736881380318609442)) (node (lf 31339772698647) (lf 1859795) (lf 116561118134336) (lf 31339772698647)))) (node (node (node (lf 2483101701) (lf 66524279119897) (lf 8389615709) (lf 983107)) (node (lf 46732801187861) (lf 1859779) (lf 3547567) (lf 46732801187861)) (node (lf 811043) (lf 116562394103954) (lf 98965710602256) (lf 811043)) (node (lf 11879702695) (lf 1941739) (lf 15435874339) (lf 11879702695))) (node (node (lf 10134560903) (lf 33538661785629) (lf 3162371) (lf 15301640278)) (node (lf 7822122132367603810436) (lf 117111747289221) (lf 3473749) (lf 7822122132367603810436)) (node (lf 810742502202318980) (lf 12618104419007622332438) (lf 116558433779736) (lf 810742502202318980)) (node (lf 12953460909) (lf 9298226494919463764140) (lf 1376376) (lf 12953460909))) (node (node (lf 92919001325701) (lf 7084401006900703232156) (lf 3277079) (lf 92919001325701)) (node (lf 100065692762246) (lf 57729259986953) (lf 3391845) (lf 100065692762246)) (node (lf 127005875298439) (lf 55531981545509) (lf 109961632350236) (lf 127005875298439)) (node (lf 11363464596172608782372) (lf 1007699) (lf 13087719478) (lf 11363464596172608782372))) (node (node (lf 10134659219) (lf 864796144299327662) (lf 3309867) (lf 10134659219)) (node (lf 10478164998020038557708) (lf 15705145538) (lf 3375481) (lf 10478164998020038557708)) (node (lf 128655344124076) (lf 108203214755541699262988326) (lf 14227767326) (lf 128655344124076)) (node (lf 93696104730989123407757334) (lf 8121147495) (lf 12885778496) (lf 93696104730989123407757334)))) (node (node (node (lf 11074084997) (lf 12685107355) (lf 8389501021) (lf 116561655005256)) (node (lf 99516339626131) (lf 55531042054213) (lf 3375433) (lf 99516339626131)) (node (lf 55528894275589) (lf 1531274456545771540) (lf 9664380944) (lf 55528894275589)) (node (lf 16040583343) (lf 1941613) (lf 12080971828) (lf 16040583343))) (node (node (lf 13355901063) (lf 103916399665309) (lf 3252619) (lf 16912449622)) (node (lf 30238650343447) (lf 8412670172895966150788) (lf 3408215) (lf 30238650343447)) (node (lf 56628540203047) (lf 68725718605909) (lf 10201423896) (lf 56628540203047)) (node (lf 3691421747) (lf 16040911023) (lf 12080144436) (lf 3691421747))) (node (node (lf 110512261243017) (lf 35738356244511) (lf 3522841) (lf 110512261243017)) (node (lf 10330428896601853558792) (lf 12101532530700077023240) (lf 3408231) (lf 10330428896601853558792)) (node (lf 97318121824393) (lf 13134550210374361710628) (lf 126454307012636) (lf 97318121824393)) (node (lf 11363464596172608667668) (lf 679987) (lf 125356540198966) (lf 11363464596172608667668))) (node (node (lf 7748434236364146507923) (lf 11806208975238779568176) (lf 3391797) (lf 7748434236364146507923)) (node (lf 1288063580368977934) (lf 15906480269) (lf 3539321) (lf 1288063580368977934)) (node (lf 7315234853) (lf 1108016365720846502) (lf 876574) (lf 7315234853)) (node (lf 1107989974220161174) (lf 7986667575) (lf 13422362691) (lf 1107989974220161174))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1682206c3950819 0xf9c1014657841e 0x7240ff41fb83f6 0x2b409581ea8407) (w 0x196e18683348cb3 0x1976135827102ed 0xcca26bc50909ad 0x12f4199c33907a2)) (q (w 0xce60708459089a 0x197e0df809303b1 0x121a330c50f0979 0x198e22c84878a1e) (w 0x24c0df80dd03e6 0x199e28485068ccb 0x10dc21c84690245 0xfc41bf41238006))) (q (q (w 0x31406e43e787ce 0x19ae33084588cd3 0x12c070866d866a 0xf4c1ef83348cdf) (w 0x10941f583288ce3 0x32c0df81f28ce7 0x19de20784248ceb 0xcda33cc30d063d)) (q (w 0xac4195467b8196 0xe9c2e4467d8166 0xd341b9467f8ba2 0x1a0e20784288d03) (w 0x12c2342c0ab0651 0x124a343c4bd0a1e 0xe9c33b46898a12 0x1a3612486828d17)))) (q (q (q (w 0x1a3e19886870641 0x13c41f04691861a 0x944214444d889a 0x13ec24044f1881e) (w 0x1a4e085856e8903 0x1a5627084ef0985 0x12ca34bc48708f9 0x82c0ed46998a12)) (q (w 0x9fc344847e8d37 0x12d627d84b48d3b 0x118607b832308c2 0x109a34fc2a9064d) (w 0xfe434846a1881e 0x1a8e24384908d23 0xcba352c1b102ed 0x6fc34d46a78552))) (q (q (w 0x1aa61d3842a8d37 0xbc423b84cd0955 0x7340f246ab82de 0xa12357c0a30d5b) (w 0x4940f546b18372 0xe9c1e083c68d67 0x5bc22384788d6b 0x11fc28484f888f3)) (q (w 0x1ae620181fe8d6f 0x924092865d0509 0x1af612984288d77 0x11fa35fc18102ed) (w 0x186400846c18a12 0x12e426784828c33 0x136427784b68d87 0x1b1e1af83210d8b))))) (q (q (q (q (w 0x1b2615480a1065d 0x5da365c14703f5 0x133c25c46cd84e6 0x1b3e08585bc8973) (w 0x1372368c10b0be1 0x1b5626a86d38a1e 0xc8236bc4030401 0x11dc0b746d987be)) (q (w 0x1b6e0a8816a88ef 0xf3236ec2fd0789 0x1b861d786df836a 0x5aa2b9c5730021) (w 0x120428546e38372 0x141e34485068903 0x123419d844b098d 0x1b9615783688d13))) (q (q (w 0x1b9e120825102ed 0x12a2374c1bf03ad 0x7240f344f589ea 0x90c12a81768dd7) (w 0x95622384448487 0x131203fc1cd00fd 0x111e2458445899e 0x5da262c09f0d59)) (q (w 0xa7c2f646ad839e 0x6141e246ed8be6 0xffc33a46ef8796 0xf1437783b68ceb) (w 0x1bce20981768de3 0x128a223c44703e9 0x112c22f44a3899e 0x1bd614f831c88bf)))) (q (q (q (w 0x142a37bc08d0a99 0x10f400144b5896a 0xa7c2ab443d887e 0xa7c2e4443f8aba) (w 0xa7c2ec450b8b86 0x7240f146f98bbe 0x1bf611283f48df7 0x5da246c44b0919)) (q (w 0x6fc0ed46ff8296 0x1212380c0930412 0x11d40b7444b8896 0x121625482f088eb) (w 0x5da254c23b02ed 0x1544381c24f047e 0x142422d47058bf2 0x61c0f2447f88fe))) (q (q (w 0x1c2604981da8e0f 0x1bda250c4ef0941 0xed41b346f78126 0x1c3634c845a8e17) (w 0x10dc001470f8642 0x12cc18f44378872 0x19ac19b44398892 0xc341ff80c50cd2)) (q (w 0x111e22383368893 0x3721cec39d0de5 0x1c4618f86f38e1a 0x1c22389c70d063d) (w 0x168a384c111022a 0x9840fb4715829e 0x103c218471787fe 0x7dc1e981f08e33)))))) (q (q (q (q (q (w 0x7de060856c83e3 0x1c6e19b83df03e9 0xcda38ec2b906d1 0xae4197471f87be) (w 0xc540e883f48e43 0x1c5638a85d28e47 0x111a24fc50f093d 0x914254444787fe)) (q (w 0x1c960c382588953 0x135234bc69703b1 0x2342a747278a1e 0x1cae1a386788e53) (w 0x19ac06d472d811a 0x1cc604080da8e5f 0x352399c347063d 0x5da39ac007000a))) (q (q (w 0x1a1c18f47378786 0x1c4c06d47398cb6 0x1bb637683208e27 0x15ba39dc695066d) (w 0x142426f473d8182 0xfc02082008e7f 0x1d0e08c81ea8e83 0x19e43a2c687066d)) (q (w 0x19e618683fd058e 0xc8c25ac4b50845 0x1b16362835a8e8f 0x13823a4c0ef01e9) (w 0x1cfc25944e189de 0xc3428583208e7f 0x12c418e474b85aa 0x1d3e05d82008e9b)))) (q (q (q (w 0x135418e841f06c5 0x13bc26c43638962 0x79410e872489b3 0xfb40f244ef83ce) (w 0x1d4633084f68e4b 0x9bc0fe47538666 0xa641af47558806 0x7400f81ea8eaf)) (q (w 0x109e1d384268eb3 0xcdc1af87270979 0x1c9e1a682c7053e 0x158a35fc1990d7d) (w 0x1d6e04080a50e66 0xda23aec03b0701 0xfc40f1475f8042 0x1d8e1f881e68ec3))) (q (q (w 0xcc212ac2550005 0x12ce2598509097e 0x962366c2750d99 0x4d40f3476582ea) (w 0x1da61dc84308ecf 0xc8418e80f301f9 0x143c27d84b108ca 0xa7c19a84bd0982)) (q (w 0x6740fe4465861a 0x103c13a8431097b 0x66c10044c18806 0x5dc0cdc1c90406) (w 0xdd21f1c3e30822 0x101410144fb869a 0x1dae16782e88a1f 0x35a383c70703cd))))) (q (q (q (q (w 0x1252003c007000a 0x1b3410140d7892e 0x1db61a68376892b 0x100c24a476f858e) (w 0x1dbe1fe876e892b 0x1dc613784030405 0x1dce0e484c10dcd 0xb723bac39d0861)) (q (w 0x2da24fc4dd093e 0x5da26ec00b000a 0x1cca3bbc24b047a 0x5d412d4779812e) (w 0xfb4218477b82e2 0x1ce618687388efb 0x119a3bfc2c70661 0x13d424d4467892e))) (q (q (w 0x179a24dc2a705e2 0xdaa27ac5830196 0x191a1b5c42507d2 0xb4a3c0c62b053e) (w 0xa5c1a942d38526 0xb4614982d086a7 0xafa18bc295062d 0xa4415d42bf8522)) (q (w 0xaf614882bc8577 0xe921dbc397076d 0x44c0a143a5871e 0x51608981448287) (w 0x482153c289054d 0xe441dd41218222 0xd3e1c9834e8777 0x1b6a32fc2090cbd)))) (q (q (q (w 0xe243b746db80aa 0x1c5e06587168edf 0x1c9a332c2090cc9 0x444091472787fa) (w 0x110e22180028247 0xa21dc43b0005 0x11cc0b740038882 0x110625282f082df)) (q (w 0xbc2239c4a705e1 0x12b417844a58956 0x129e269834e85e3 0xf821a7c4d1069d) (w 0x141420643e189e6 0xf8628483e0881b 0x118a22ec4cf08b9 0x125c2294463892e))) (q (q (w 0x5be280816e88a7 0xd3a220c5010881 0x140c21d434f8a02 0x11ce28184728877) (w 0xa24bc4eb0939 0x1334257400389d6 0x110e2668442893b 0x11b2252c4cd0949)) (q (w 0xa54008446d891e 0xa461488010852b 0x42247c58d0021 0xa1c00844ab8c2a) (w 0xa4e1498010850f 0x4214bc2970021 0x169c00842f385e6 0x12be3068010895b))))))) (q (q (q (q (q (q (w 0x42266c6010021 0x17ac00844cf8c0a 0x134e30e801089a3 0x42275c6090021) (w 0x184400844f38bae 0x140e29980108a03 0x42282c5c10021 0x3c17b40118aaa)) (q (w 0x2600482f6801f 0x129a006c00d05ed 0x45c1a742f7822e 0x129e1c48726869f) (w 0x142600680090529 0x14ce06980d109a1 0x98433a86a304fd 0xe5c1d685088aab))) (q (q (w 0x14261948673062a 0xbaa2c6c0530ed5 0x3c30c45a7855e 0x17063288009001a) (w 0xa422ebc4d706b9 0x18622f5c0d301a2 0x7ca300c0d301a2 0xe02302c2610196)) (q (w 0x7ca304c14f080a 0x6d412b460d891a 0x10ac21283cd0822 0xeac12c4611874e) (w 0x7ac0f383670396 0x1de230ac12d0ec6 0x12ce163830d0966 0x4ea30ec3a90789)))) (q (q (q (w 0x54436d81690302 0x1c1c12c81e48ca3 0x762351c3ed0826 0x7340f346b78d6e) (w 0x1b3435c46db825a 0x83c10a85ba8e4f 0x170c16385ca8f07 0x1e1e1de83c68f0b)) (q (w 0x102421982150ba1 0x1e2e09581e68f13 0xfe432d478d8392 0x170c1c685c88f1f) (w 0x191c1c6862a8f23 0x7f413986be8f27 0xef41f3816b02d2 0x12ca3cac14f0806))) (q (q (w 0xef41f344b387fa 0x8bc10385548f2f 0x6fc34b86748aab 0x141234bc261040e) (w 0x78a3ccc0d301a2 0x1c34192479b8046 0x1b640ec432581c6 0xc8236cc6c10d32)) (q (w 0x15b23cec6990102 0xf440f9479f84de 0x1a64243831f07be 0x2fc06e845b08b2) (w 0x1e861ef81f287a3 0xa1a3d1c4110851 0x110a3d2c0a30166 0x3c26840838106))))) (q (q (q (q (w 0xe923d3c009001a 0x7240f247a982f6 0xe640ce86e68f57 0x1ebe22f84fe8f5b) (w 0xf2a3d8c40901c2 0xd341ad47b3877a 0x1ede12486fa8f6b 0x139a3dcc26f0509)) (q (w 0x1ea61c787a908f2 0xa423b6c3f70ed9 0x3425747bb804e 0x134a3dec009001e) (w 0x17e43d347bf8166 0xe3c1c9835a8bf3 0x1e9e09e8204871f 0x13aa3e0c3bd06fd))) (q (q (w 0x18ec0078009001a 0x1f0e13682848c77 0x1dd23e2c2a905c9 0x6be0db81af0cba) (w 0x1eea151c2a305b9 0x2415e4775801a 0x139624684e48f8f 0x198e070866303e1)) (q (w 0x19723e4c261017e 0x135c1ad47cb89e2 0xd4e1cd83528f9b 0xe6e174802105c5) (w 0x7923e7c0a30655 0xf04218479b8f36 0x1f4e1d686768fa3 0x1f56058870303c9)))) (q (q (q (w 0xd6a3ebc0bf0af1 0x7ca1d0c29d0742 0xaf23ecc0bf04c2 0x4640b342bd85fa) (w 0xc14181837282cf 0x13a627483ba860b 0x1f6e0a3827503f9 0xa2c14482db0bfd)) (q (w 0x1f7e0a381fc8fbb 0x33a3f0c03f05a1 0x1c62001c00308ae 0x10cc2db40cf8806) (w 0x1c9c0c486a088af 0x79407286fb0392 0x16d43b981c90b6a 0x1a861d384248313))) (q (q (w 0x8543f1c10b0b45 0x6260c4859f0b6e 0x42c2d186570b6d 0x115c2d141898312) (w 0x6260c485b90216 0xf561ea83db0e8d 0xc8a22bc3d70845 0xd6c1eb84db0972)) (q (w 0x6ba191c3d50846 0x1d720d7c401077a 0xea41e643d58072 0x195e029829489b7) (w 0x16c23a3c0cb0f1d 0xda23aec5a90716 0x126415347e58ec6 0x1c1c09c47e7886e)))))) (q (q (q (q (q (w 0x4c41b3413983ce 0xd441b347e98756 0x12f60cf84bc8fd7 0x1dba3f6c3fd0cb5) (w 0xb1c19947ef827a 0xf0c3be87548fe3 0x93434143c382aa 0x1dc01e84ac8efb)) (q (w 0xdca3f9c1ff03fa 0xdda3fac3330d2a 0xa7c36347f78d2a 0x1e6c3f987aa8ff3) (w 0x23439c47f38392 0x1dc19485ab068e 0xfdc2d680d507d6 0x12f40a985b10862))) (q (q (w 0x100c3aa83c30176 0x16e4123854b0ee2 0x168413681c90492 0x12a40c485290422) (w 0xabc19341538b6a 0x54e0a985b68b6b 0x1fce13784030fe5 0x1fcc2d082110b6d)) (q (w 0x54e0c4852902a6 0x16da0acc19702b1 0x14a40a9859f042e 0x1b1419041538312) (w 0x168c10c85b68fe7 0x54e0c4852902a6 0xcda0c4c0ad0ecd 0x121c27b47fb818a)))) (q (q (q (w 0x1ffe08185528ffb 0x1eea400c45f01b9 0x1eee0f581e5039a 0x14c2401c08b01b9) (w 0x1b0c0ec48058216 0x198427b8408900f 0x197c11484289013 0xac4197480b8896)) (q (w 0xa2c33d480d815e 0x17c2d2467b851a 0x2046284861a901f 0x204e0078009050d) (w 0x3aa40ac09703b1 0xabc195481780be 0x206e0d787b29033 0x131a40ec40f0d79))) (q (q (w 0x1e7427c460d8c1a 0x19d41ff86888f3b 0x15c430382610196 0xd9a40fc28d0516) (w 0x24c1904821874e 0x382411c289051a 0x81c0ec48258096 0x8bc0ec4827837e)) (q (w 0x20ae0df81d89053 0xba2416c1b90f65 0xa1c15d81690082 0x26c05380ab01d2) (w 0xda417e83a70c2a 0x42c081812d06ce 0x1c3c06e482f8b4a 0x17a2387c289051a))))) (q (q (q (q (w 0x154c08388318866 0x84405f870f011a 0x182387c5710baa 0x4340b681650072) (w 0x1c7421985e90372 0x186c38786030dca 0x16940968367074e 0xbaa372c82f0a62)) (q (w 0x34169470f901e 0x184c2d2805f05d2 0x1c3c37282ab06a2 0x79c3ce84088e1f) (w 0x16942f4812d041e 0x1c3c2ff838b0216 0xa2414686850c06 0xfbc1f885d507f6))) (q (q (w 0x1c3e37283510c1e 0x181a3cec08103cd 0x1694096879d0892 0x84437283f10516) (w 0x1e762ea870f0a62 0x15c427f80bf1001 0x17fc040838b0812 0x1e7430185b50652)) (q (w 0x183c38785310422 0xfec37283ef06a2 0x19ec2b846e58baa 0xd7c08c81688cf7) (w 0x181c33d84bf09ae 0xe1c2d282e90082 0xa3c144876b0c1e 0x1b9c341460f87f6)))) (q (q (q (w 0x6b42f484330c36 0xd82387c6130372 0xf2c1cf837b02ce 0xb4c1478289079a) (w 0x135c30782e90e1e 0x16941fd867b097e 0xc5419443618c0e 0xf32307c7a506f7)) (q (w 0x183c15f82fd0e1e 0xd840108055050e 0x16942ea86e50c16 0x181c062833886c3) (w 0x10c02f85310422 0xa2c1b085a505d6 0x20142f443618baa 0xfec204820f0422))) (q (q (w 0x183e08588308b4b 0xc241d2804b0a62 0x11ac236849d09ce 0x5fc09082ed05de) (w 0xd7c1ad87dd05ba 0x13e427e84d70946 0xd842ff838d0b4a 0x414586e50c16)) (q (w 0x74c2ea828f0512 0x184c00688128003 0xbb60cc83c882ff 0x181a177c3151031) (w 0x14c2184c3fb0cf6 0xd8604980970ffe 0xc8425886610611 0x16fc144828d06c2)))))))) (q (q (q (q (q (q (q (w 0xa262ea80010c06 0x37421980811021 0x1f6405f848b08ba 0x41c29885e90ae2) (w 0x82c0df83fb0206 0xa2400085bf0baa 0x131c04588008513 0x42c33d80cb0a62)) (q (w 0x207c2f486070ae2 0x42df820b07f6 0x614485530baa 0x1222144c6c103b1) (w 0x430b428d87c2 0xc2611881d68003 0x5a21b0c15102d1 0x27417743a5829e))) (q (q (w 0xeee0ca83ba85df 0xbaa0eac1d507c1 0x183c30b446b80be 0x19dc1d6817e88db) (w 0x8020bfc46d0c36 0x2ac0f3446d829e 0x8401280ea893b 0x4b404d81e689cf)) (q (w 0x15c61d586de8aa7 0x5a22d2c12d0dd5 0xbf415f45d580b6 0x7d21cdc2e30736) (w 0x3c26745e98ce2 0x133e318800d0012 0x17fe09681cb03c5 0xf1a301c1ab0d49)))) (q (q (q (w 0x10ac12183bf035a 0x52c0d6816a8c0f 0x183e20281fc8c17 0xb8c175803b05a5) (w 0x186e200837c8c27 0xef41c1c4010705 0x4de01381368c63 0x7840b6819702d1)) (q (w 0x6540a141e18dce 0x18220a1c37306ee 0x3c281467b86a2 0x1a962a08009001a) (w 0x1022067c6cd019d 0x19c40f946df842e 0x198424380c507fe 0x63410e81768dcb))) (q (q (w 0xa387c429084a 0x77c0df81c30036 0x1a7a001c31b03b2 0xd419b479d87de) (w 0x13dc246866103ea 0xc2201ac0cd09fe 0x196a184c111022a 0x32c3d2c48b088a)) (q (w 0x1b6c24747d98cea 0x10223eec05100ae 0x129a3ffc0dd0f5e 0x1a5419944a7861a) (w 0xdda400c2c70ede 0x9b43ef473b8e76 0x203e219859a900b 0x1e32408c29f06bd))))) (q (q (q (q (w 0x344247478d814e 0x10cc2c5481381a6 0x1e363c68812903f 0x204e254881f0b39) (w 0x166437581250929 0x29c247481f8f1a 0x53440f882f8136 0x724201878d0402)) (q (w 0x5dc1a986fc8f1b 0x1bf62cc8125025a 0x207e0e4821d03c5 0x204a3d7c7af01c5) (w 0x207c0bb81e304a2 0x66c2cc80790dfa 0x724100814f0406 0x60c3cd42518b36))) (q (q (w 0x740b6881f02ee 0x534128848f0256 0x1664100819b0406 0x740b442518392) (w 0x49436646fd8256 0x1bf4247803702d2 0x204e03b859903f2 0xe9c40fc4330b39)) (q (w 0x1ffc1c3859506da 0x162a418c3f70432 0x740b688310372 0x123c2cb812b004a) (w 0x204c0fe803d029e 0x72412880bb00ee 0x2043c685270b36 0x1e3613686ca84a3)))) (q (q (q (w 0x207a128c40304a1 0x204e2cd85990dce 0x207e0a6807b01a9 0x9440e4881303c9) (w 0x1f6e0e484030fb6 0x7242cc84a903c9 0x9463ed858b04a2 0x162c12881470ea9)) (q (w 0x9462c281c90fb6 0x10cc3edc10b0b15 0x3c004848e9027 0xe9c3f54831801a) (w 0xe2c2ca8597025a 0x32c2b347eb871a 0x10243fe81f48acf 0x16223fec1150226))) (q (q (w 0x1ff22b3c2510ace 0x166c128858907fe 0x1f6a2b3c5930ace 0x9442c48567041e) (w 0x20bc3dd45678b36 0x182c2c682eb0dce 0xe1c2c7859700be 0x159c2cd8599071a)) (q (w 0x1d8402f81e08b1b 0x1fac1b3858f0ec6 0x16540968599074e 0x16142b3859b0b1a) (w 0x7d4062859283c3 0x8441fd81150226 0x23433485928227 0x84420786bd0a92)))))) (q (q (q (q (q (w 0x149c089848b08ba 0x159e128858903c2 0x2042c6c30b0651 0x164c06280dd066a) (w 0x111422e821107f6 0x78429381130916 0x159c2c882510b12 0x100438c41138b36)) (q (w 0x3143fe41e1877a 0x1eee17e82ba8acf 0x1fae089880f0b39 0x159a3eec82f0fb9) (w 0x166c128858907f6 0x1fac416858a8acf 0x42c29347fd8b0a 0x8ee11d85fe901f))) (q (q (w 0x123a3eec0510fb9 0xe436d87630ebe 0x8ec301816502da 0x4b43f5858b0b32) (w 0x1ccc1cf84568db7 0xa6434c866706da 0xd1c071832508b6 0x27c0f185490452)) (q (w 0x123c0e680a30b22 0x84436d8081003a 0x10c01c87dd0a4e 0x8ec301816d02ca) (w 0x9442c48599025a 0x162c089859d0b36 0x164a071c5850fd6 0x165c2ca83870ace)))) (q (q (q (w 0x16242cd82110ffa 0x162c40780e304a2 0x8543ed40e38fd6 0x44e07185870b36) (w 0x162a0f1c1b90b09 0x75c11c85490202 0x1b0408881130612 0x40608a80e30b0e)) (q (w 0x38c2c382130611 0x44c083858a8227 0x85c0ed808b0a92 0x44408a86c10b36) (w 0x38c2c381010a4e 0x10cc40d858a8203 0x16642c7838b0b2e 0xe1c15785948223))) (q (q (w 0x44e1de85970c26 0x162c08981e30795 0x44608885910866 0x85410b880f0b15) (w 0x44420480e30b0e 0x4062cd810109f2 0x7f2088c20b0811 0x204c2cd4113839e)) (q (w 0x12e420b831e83af 0x1c2423e8483089a 0x149c049859b042e 0x454080830d03ae) (w 0x38e0718587022e 0x20c2080c3c10eed 0x167433b83ad0b32 0xfe42cd40e381c6))))) (q (q (q (q (w 0xeb41e640e381c6 0x38e0718592822b 0xbda08bc17f0a61 0xa3c1a7417f851e) (w 0x78e411811683af 0x1022128c3870ed9 0xffc302428f87f2 0xc2620786a285ef)) (q (w 0x1942192c3ff0ff5 0xfe439c434f800a 0xf0e20283c288af 0x17a201ac3ff0069) (w 0x7342a9447d87fe 0xd3e02a834e891f 0xf0a17ac2f51035 0x15430c43c384ea))) (q (q (w 0x4943db45278b6e 0x38c04480828a63 0x22600787748107 0x152612987250d79) (w 0x1ada0eac1d50641 0x76a2a9c6df042e 0x38c3f34567823e 0x161e17e842a8b0b)) (q (w 0x11f6243866108f9 0xb1c18980bd066d 0x19ac32d458987fa 0x29c299458b81ba) (w 0xfe41fe864a8b1f 0xdce16383728b23 0x190c3de4593869a 0x103c21283ad0b2b)))) (q (q (q (w 0x1440a681688b2f 0x2c00280b88b33 0xff416383368173 0x3240e381f48b37) (w 0x10dc22a80988b3b 0x1d44147409981c6 0xfec2ee44558f1e 0xffc31e45e987f2)) (q (w 0x1cda2f4c5e90bca 0xe1620083850732 0x382302c3b50849 0x38c21b46438182) (w 0x10ee071843a886f 0x10f212ac0e304a9 0x38c221443d81c6 0x11de07184768887))) (q (q (w 0x11d223cc0e308f1 0x38c0b7447581c6 0x194607186aa82df 0xa333c0e30f51) (w 0x1804100400381c6 0x53c1d283e700ae 0xe1c2f040e3880a 0x1cc07e466b8bbe)) (q (w 0xf9c100407180e2 0x13421b844e80e7 0x10de1a687f8809b 0x113e1ff80c50b15) (w 0xeb41e246a3811a 0xbc612a82f08d57 0x15043e586b10a51 0xfec08845418492))))))) (q (q (q (q (q (q (w 0x40608087188223 0x7e0b5801f02c9 0x156235bc3ed0849 0x4cc1b646db8116) (w 0x1c26060858a8267 0x5d60b8817504ad 0x7ec39381470d59 0x1ab6053876684af)) (q (w 0x11b238cc22f1029 0x2a4197446d880a 0x7417247258562 0x7ca00ec2b1065e) (w 0x6fc1ff8209018a 0xe5c1cc83c48e6f 0xe6601d82d0872f 0x37a3a8c09301bd))) (q (q (w 0x1004218475f88be 0x1dd606483348edb 0xc923d4c09d0525 0xb0417447a18f42) (w 0x138c22283308f6f 0x5923edc2c70f7b 0x110c23847dd8232 0x4640ef41438286)) (q (w 0x2f4061825488e3 0x2be05787208187 0xba2170c2e106d9 0x4f40b3472180be) (w 0x1f9e06087fe82cf 0xb3419b47eb87f2 0x1932061c0c304aa 0x191a3fcc55f103a)))) (q (q (q (w 0x41c2ae45978b2e 0x1a3634685e68ff7 0x198432d80c10ad1 0xfe40a9828f09ee) (w 0x8b408d81de8ffb 0x174c27884948237 0x1722116c3970bfa 0xbc2407c5d10d16)) (q (w 0x1512150c2a10586 0xf8a2a0c52b0a82 0x55c1c043e3872e 0xd041a282f09027) (w 0x1af42a74095812a 0x72436b4815881e 0x10cc411c5e71037 0xe541c9844c905f))) (q (q (w 0xef41a8861a9063 0x125c16182a69067 0xd2426484cb0882 0x12940bf434985f6) (w 0x75a0bfc2c3058e 0xa9c24d84990596 0xd2420e844d02fe 0xe5c067417f85f6)) (q (w 0x75e1cb86cc819f 0x97e12f826308e9 0xc7c19082fb0b09 0xcf410d840c84c7) (w 0x1bd41c780948437 0xa9e18682c3053e 0xcf62fe868b0be5 0x1aa4114847106d5))))) (q (q (q (q (w 0xb241504349874e 0xef43b6429b8536 0xb2608185508543 0xdae20083510f81) (w 0x3441c7c0d309a5 0x7243b38707092a 0x17442a286470bce 0xfa41b2440d872e)) (q (w 0x21e04380948883 0x197204ac35106c9 0xe5c0bb4471872e 0x11d61cb86ba82ef) (w 0x1c0a121c3970485 0xe5c2544497872e 0x126e1cb86f08933 0x1dda252c3970d7d))) (q (q (w 0xe5c37344a9872e 0x132e1cb87728993 0x1c9a24ac3970929 0xe5c3ca4585872e) (w 0x261cb80088cbb 0x3a006c3970019 0xe5c3e3400f872e 0x1aee1cb87d48d53)) (q (w 0x6ba35fc3970f95 0xe5c38741af872e 0x180e1cb86028d9b 0x222303c3970c0d) (w 0xe5c37f4089872e 0x4061cb81008dcf 0x113212bc39704ad 0x14921cbc40b038a)))) (q (q (q (w 0x2428246f18216 0x21e04383208dff 0x1c0e004800f09e5 0x1402387c00f09a5) (w 0x1c9e004800f001a 0x14ba3b9c7fd0a51 0x41c2a347778de2 0x1f060a786308f2b)) (q (w 0xd23e3c4130c05 0x166a01ac1bf0416 0xa6423546878d0e 0x1bd418e85ed0f97) (w 0x1f9609687e48fab 0x12623fec3c10795 0x3437f4835828e 0xeac1b346ff801e))) (q (q (w 0xeac1b648378252 0x72c30148398252 0x9240f581e508ea 0x92435f86b088eb) (w 0x2400784ac8d7f 0x20f626587aa9077 0x73c113881f03f9 0x207e201825702ee)) (q (w 0x1c3e004800d0e1d 0xb0416387c10c99 0x21060de83e0907f 0x1bdc29180970a55) (w 0x1724049853a9087 0x211e0818546908b 0x212610c820f0a59 0x14ba425c1070ba5)))))) (q (q (q (q (q (w 0x8443ff484d8866 0x174a427c08d018a 0x10cc2a848518866 0x215621984d090a7) (w 0x1c143efc1d70fbd 0x1c1620181c9049e 0x1eac12787df092d 0x1faa127c4030392)) (q (w 0x125c35947df8432 0x1b5a359c27503ae 0x132c3414857829a 0x216621985bc8997) (w 0x5da42dc0c101b9 0x200a42ec1ad036a 0x41c29748038182 0x85c3f3485f8a46))) (q (q (w 0x42c16447e787f2 0x21860d8839c8593 0x9fa431c12d0df5 0x150429748658346) (w 0x219e3b8873c8a83 0xa140d581b1103d 0x84422a41ab84de 0x2ec3b8481f818a)) (q (w 0x167c2d085a308aa 0x20f42de486982a6 0x95a435c5fd0ba6 0xebc33b425783ae) (w 0xd5c10d844c90db 0x76c0ec856704aa 0x1acc101421b8642 0x15942e88403014a)))) (q (q (q (w 0x1bea12ac5b90bce 0x340084567824a 0x1e9a359c009001e 0x16c40bb84fb039e) (w 0x33c0f083b90782 0x1a2c43685af03ae 0x61c21544fb8806 0x61e0da83af02da)) (q (w 0x16f23d3c7fb0be5 0x1ca4296486f820e 0xa1441a87548e53 0x154441ac26f0372) (w 0x1c143d548718392 0x21bc439c0f1020e 0x14ba43ac0811096 0x724438808d106a))) (q (q (w 0x1dcc43a88430e52 0x2ec433472988ae 0x21c60fb852c90cf 0x2ec3b888670a5d) (w 0x21d6060856a90cf 0x219e43888670a56 0x1d0c1b147298e52 0x41c078886b0e0a)) (q (w 0x20418d85a50f4e 0xa1218dc84b01e2 0x9bc12381ab0f8e 0x1d0402a82e686c7) (w 0x1bb4439809f09a2 0xd8c38288630cb2 0x72418d83210532 0x212c20180f1061a))))) (q (q (q (q (w 0x1a3218dc86f0ee6 0x174c2a785bb068e 0x6ac430828486c7 0x9bc3aa81470932) (w 0x132c2fe46598392 0x196632c8551068e 0x95c172803f05a5 0x12a412585c30786)) (q (w 0x6ac28b80430096 0xa64207810d01b6 0x153439583210ba2 0x196429585bd1086) (w 0x117c34c831b06c6 0x196c26384bf0cc2 0x219c3b983f9061a 0x4641ae42e58e52))) (q (q (w 0x14f424c834d03d6 0xf2c1cf83bd0782 0xa643f2853b079a 0x1ccc0dc831d0102) (w 0x1a6426b8523068e 0x1ddc3a384bf020e 0x207c29585410a5e 0xb96186877305ca)) (q (w 0x17ca18dc10b0ba5 0x169408583638faa 0x115c25f80810d32 0xc6c1fc830d0cb6) (w 0x1c1c0eb43c390d2 0x145e0e484030406 0x145c04d80a709a1 0x2ec36b8771029a)))) (q (q (q (w 0x21a418d81c90786 0x21ac2c7822c8787 0x42c0818551068e 0x8b636783c30636) (w 0xc7414c87e506c5 0x12fc04086990216 0xfe4186865b08ae 0xc6c06586928637)) (q (w 0x10941d685f88637 0xb241a385fd081e 0x8b43f1831b0216 0x8b617286cf05ca) (w 0x13c42c180c10a89 0x1512172c87104ae 0xc6e10c88490996 0xc6c22a80bb05c9))) (q (q (w 0xb963b9822d0866 0x14ac10c887508a9 0x1492172c22d05ca 0x83c18dc4550196) (w 0xb96172881f045a 0xa643f282eb0df1 0xbac3c0436381ce 0x169441e80e70532)) (q (w 0x1f9437c436386c6 0x20f43c043c38532 0x205a1e1c3c30b4a 0x1a6418e83c306c6) (w 0x54c10784bf0102 0xc3422a865b08ae 0x13c424a436387f2 0x1c0a291c5a10b72))))))))) (q (q (q (q (q (q (q (q (w 0x15463e98541801a 0x20fc315458f8bce 0x1984198858f107a 0xc341e1831d0962) (w 0x196605d881707f2 0x8040a684f109a5 0x163c20181c9092a 0x19642c7c09b014e)) (q (w 0x148e1b180bb0a46 0x1f942ba86f50af5 0xa642b48817061a 0x1a6418f831d0102) (w 0x83c065828f09f2 0xc341b180bb0a46 0xd8e11682e50866 0xd5418e87cb0a15))) (q (q (w 0x196c25f880f0d32 0x142e2cf83f9061a 0x170c18686f5101d 0x11b40a787968a47) (w 0x198419887850cb3 0xfe418685230962 0x1edc19845238b3e 0x20418f84b10cc2)) (q (w 0x2ec291805f102e 0xfe418685bb0a16 0x32c2b5450b8b3e 0x142c10784550a47) (w 0x8b4172843306c6 0x66c366820286c7 0x1154201840f0176 0x66e0a985a10b72)))) (q (q (q (w 0x344069878b09a5 0x1ff2101c5e70392 0x1a0c12084c910ba 0x1a360cd82030a17) (w 0x1a321c7c38f0bcd 0x1194315468d81ca 0x3642c18255081a 0x3cc07e856c84ab)) (q (w 0xc8412a883d102a 0x66c18688170786 0x12fc34c84c708ce 0x3ce34683f90cb6) (w 0x179c417814d09a5 0x3cc04d80a70a16 0x66c22a827d0d1a 0x19343ed876e81e7))) (q (q (w 0x208c315813d029e 0x3641fc85e7081a 0x3f441e855081fb 0x2ec0cd830d102e) (w 0x8b4219836301e6 0x3cc05d858f05ca 0xb9421983630336 0xa9c19040f3845a)) (q (w 0x151c2ba857b053e 0x103c35e830d0d42 0x3f606c8117102e 0x151c2ba83410535) (w 0x1af406c811708d6 0x2041908299081e 0xcc42b484f501fa 0x33434c84d70cc2))))) (q (q (q (q (w 0x13dc05d80cb0192 0x83c147845509f2 0xfe418680f303da 0xd8c11682e50866) (w 0x1c4018809881e7 0x170c232874b1002 0x19742e582d305d2 0x1e64069801300ae)) (q (w 0x12fc34c80d9022e 0x196c263846701fe 0x17c0c3403187f2 0xc4436825680e3) (w 0x9f42b5880f0d42 0x103c2cf84550f06 0xa6c04340318ba2 0x21e1a0830d0586))) (q (q (w 0x170c3c287bd0edd 0x4f403885cb07f2 0x203c35b87870402 0x100c12b83af036a) (w 0x17442cf830d0b76 0x10cc07980310176 0xc4291822d05ca 0x8b4172843301e6)) (q (w 0x1c600d82628063 0x1c2079c24b0509 0xc8418f81db0436 0x4ec01b816280e3) (w 0x1adc39a80d50766 0x51c260825703a2 0x6ac254824b0506 0x1de42a2840f0d4a)))) (q (q (q (w 0x14bc42f852d0d32 0x115432d8217097e 0x1dcc0e983f9061a 0x24c04b885e81fb) (w 0x14d4156830081ff 0x6340c582c70d4a 0x53c14285030a7a 0x7ec0d881d1029a)) (q (w 0x14b413782570d72 0x153a0c3c2170a5e 0xd5c226419b9096 0x8b62a981db083a) (w 0x2ec39e879f0d71 0x6c0bf42558182 0xfe42a981db045a 0x9540cd417f8516))) (q (q (w 0xcfc42f817f037a 0x13dc27f844b0ef2 0x13e434c8321063e 0x3f405d8187051e) (w 0xc43b980ff061a 0x3043ca856e82ff 0x6f4038419b90be 0xfe405e8255010e)) (q (w 0xc3418f80330516 0x103c12581aa845b 0x95c116852f0a8a 0x2ec0c380ff10e2) (w 0x112c34c817f0336 0xa3c27f84f909ee 0x1dcc07e80bb030e 0x6c407940ff8062)))))) (q (q (q (q (q (w 0x9bc3bc82570a8a 0x1b7c297885f0a5a 0x12fc330869909ee 0x3f405d80ff0662) (w 0x1dcc01883f9061a 0x115406586f081e7 0x3cc40f820b0a5e 0xeb435240f38062)) (q (w 0x24c2a280fd8cee 0x3fe01880f30866 0x4f40a783750a79 0x75c06782050772) (w 0x21b41ee81bd0806 0x764114868282ff 0x15140bf8545030f 0x112c05d87730a5a))) (q (q (w 0x13dc21986d309fe 0xa3c07f845507f2 0x5fe01880f3042a 0x66e10a887108a9) (w 0x4f40a783750af9 0x75c06782050772 0xebc1ee81bd0806 0x78c369821500e2)) (q (w 0x15f433d857a80e3 0x19dc03882c7053e 0x112c05d87730b06 0x10cc01982c109fe) (w 0xfe427b86610662 0x13e434c830d0642 0x115405e80c1051e 0x3fc0bf819b042a)))) (q (q (q (w 0xc6a038c03101e6 0x207c01880f3042a 0xe743b4407180e2 0x3ce0e8846c817b) (w 0x1c401880970591 0xb0c39085ec81ff 0x1d4077843d090a 0x146c2b7806500c6)) (q (w 0x42c08480f701ea 0xcc16080d9022e 0x13e4198828f02a6 0x1a6422b84630cc2) (w 0xd1c11c84bb0962 0xfe418682c90ef2 0x18e07f80710062 0x39c08582eb0bd9))) (q (q (w 0xecc1da806880eb 0x1bb409784250052 0xc8414c807505aa 0x39432d84bf0d32) (w 0xc3405d80e70a66 0x103c084810b07f2 0x1c8432e82d28053 0x1a602f88170172)) (q (w 0x1d608585d30632 0x7ea05cc6050dd9 0x17d438a817f8d9a 0x12c43308331058e) (w 0x5c403a85ed0172 0x17f4207802904ae 0xfe4186810b0ba6 0xa616480f10fc6))))) (q (q (q (q (w 0x6c0be821b0245 0x1a6c0ec831f0642 0x13dc064844b0d32 0xd422a84ff09f2) (w 0xa410581bf0222 0xfe418680ff00c6 0x36408b803103a6 0x13ec2dc402980e2)) (q (w 0x157a01ac3f90b42 0x205c2ab82c70f82 0xd416081030a9e 0xa3c27b86d30176) (w 0x25c0408433042a 0xef40da83c6806b 0xd4065884680c7 0x13dc3308331012e))) (q (q (w 0x115418683f9051e 0xc40388029042a 0x11dc0d2806c806b 0x46c0278303060e) (w 0x10f41318451090a 0x77c00d843b0886 0x8bc1a080870382 0x152c28a80c70e32)) (q (w 0xcc10a81170ad2 0xc34190831f05f6 0xd24235843e809f 0xa6427f844b0aca) (w 0x13e434c830d0642 0x1b60818215051e 0x9fc0d2846b0a39 0x98c08d847704be)))) (q (q (q (w 0xa6c00d8443087a 0x70c0e081df0006 0x1b438c822f0682 0x45c0818109009e) (w 0x114c22580d701b2 0xc7c219803309fe 0x1a6418683210532 0xe10a828f09f2)) (q (w 0xcc200dc00d1075 0xfe427b86610006 0xc3401a807108aa 0xc40148215051e) (w 0xa613481768007 0x6e4018c2850f86 0x1822019c5310492 0x51201ac46d07e2))) (q (q (w 0x53c307404f8326 0x1c6108866880db 0x1102014c26d0051 0x59203ac6a1074e) (w 0x1922043c01f0276 0xe4409e814f06ea 0x19c43a780b98726 0x13dc1f086610da6)) (q (w 0x3c61c9839509f2 0x3fe21984f10ca5 0x1d540fe85f703ae 0x17da08dc1c90806) (w 0x2ec3b8849501fe 0x2e427184450f1e 0x16cc1fc85e30236 0x14fa05cc0030b9a))))))) (q (q (q (q (q (q (w 0x41c0858561109e 0xc1fc84330bee 0x32c2bf40ff8172 0x11d42fb820f08aa) (w 0x173405c80ff0ca6 0x3208dc0030b66 0x12ac07f86530fa6 0x173408d80a70136)) (q (w 0xc05c881f0a7e 0x44441884f68173 0x40c2b040ff837e 0x2e404980970a7e) (w 0x2104078411b8006 0x854147840309f2 0x178c2d98393072a 0xc341fc80b901fe))) (q (q (w 0x1f9c29f40f18006 0x12d207fc10b0afe 0x48e3bc83470472 0x46c07880ff0bed) (w 0x1dba001c0030172 0x150a05cc59b0d2a 0xe02078c563011a 0xa6417340ff8e82)) (q (w 0x58c0c181d68237 0x125209dc40303fa 0x201424c41458c02 0x64e24b856682fb) (w 0xd14152806508c1 0x49409581448337 0x180442b8618828b 0x13ba0d2c0a70136)))) (q (q (q (w 0x5f20d8c1e50992 0xe640b5417d8392 0x6960e481a48383 0x664293807703f5) (w 0x169437e816502d2 0xb9a0e1c147025a 0x70c26441e385a6 0x1954322862910c6)) (q (w 0x8161df837e8387 0xf0410dc1ad0795 0x314186866e845b 0x1c343344255841a) (w 0x98e186832104bf 0x1cca136c7f70649 0x83412f427d8de6 0xc3407885430e66))) (q (q (w 0x59c05c425f8ac6 0xc34305864b094e 0xefc1e540b9835a 0x464253864b02cf) (w 0x18640e6809b03ce 0x6b405c805700a2 0x5aa05cc6290992 0x6b402f83cb0f5a)) (q (w 0x1bd205cc4c90172 0x1602147c30d0d0e 0xe430c429b84c2 0xb1c3908628854b) (w 0xd8419b80410c96 0x12c4028866102d2 0x1854053875b0c32 0x1054096830d0206))))) (q (q (q (q (w 0x1c2c0bb42a7891e 0x11ac3e982be8587 0x17fc3b082c2857f 0x5a40b681970992) (w 0x15c02884d28587 0x29424b81ea8593 0xb0e09682c285cb 0xbee2c983b90789)) (q (w 0x1eea183c75f098d 0x961b48367004a 0x7ac0e5812502ed 0xc7218dc49703ca) (w 0xeb42e0431f8d8a 0x95429043458856 0x150c12f8629020a 0x40c2b142558006))) (q (q (w 0x6940a281e68693 0x17ea0a2c1c90006 0x5142a141a58216 0x75a0a2c0030bca) (w 0x64e0fe82750326 0x2b430c814d0806 0xd1c2b1824f013e 0x16021abc1c90006)) (q (w 0x5340c943618182 0x93c04f80ad0c32 0x64e00184030392 0x10c32e85910e71) (w 0xd840c980f10e26 0xc06c830d06ae 0x93e12983448327 0x192c1a584050409)))) (q (q (q (w 0x191414f84370d8e 0x51c0b28119025a 0xc3412084c910ba 0x1dc1f142538006) (w 0x1eac3cd8429016e 0x175c22d40b78392 0xe7c32580db069a 0xf341df81190086)) (q (w 0x70c1e5816502d6 0x21740a3836104a6 0x3c405b82410992 0x36418c84f1049e) (w 0x17940c980030caa 0x1f3205bc1450006 0x1d1418e4145883e 0xb042c083470196))) (q (q (w 0x11ac39085630532 0x64e1ff830d0206 0x70e052822d0635 0xd3417d839f063d) (w 0x1bd425886d3053e 0x52c13b4253861a 0x10c427781cb0f2e 0x9de1de84010612)) (q (w 0x204191839f0789 0x94c32583bd04ee 0x8d437a84b90a1a 0xa7c0e18563068e) (w 0x7b4001830d0c8a 0x70e13c841507fe 0xa9c129c0cb0b01 0x2dc13c83ff0386)))))) (q (q (q (q (q (w 0xffc12a80030c52 0xb0408d41c3816e 0x2b422482630a4e 0x8b418d8081013e) (w 0x64c2a1825f041a 0x64e00180b70386 0x150c07880c50e71 0x158c1a383ff0216)) (q (w 0x42c2a141c3820e 0x64c0e185fa84ab 0xa5a0c9c003016e 0xb0c410805700a2) (w 0x1a0a0e1c12d091e 0x2e60e186450172 0xfa4350425f84a6 0x9de09682639042))) (q (q (w 0x195212fc00304bd 0x834351424f849e 0xb0e2a18563054f 0x906120885d0799) (w 0x195412f824f0585 0x1c273424f8006 0x70e23581c3057e 0x195412786bf0bf5)) (q (w 0x2de00180b70326 0x64e1d482ab06d9 0x173a0a2c145097d 0x166a05bc0b70006) (w 0x5161a6828f028a 0x93e0bb86e70409 0x129c25f869903a9 0xd3414f830d0b36)))) (q (q (q (w 0x73c42e81c083ab 0xd60a7846d006a 0x192a0e0c0970691 0x97e09e814f0ede) (w 0x56a15fc6c30e31 0xcfc32842c3832e 0x106c1ad42fb8686 0xd3414f81d5051e)) (q (w 0xc342cd84bf09ae 0x6d405e837883ab 0x5b409e814703f2 0x754322812f02d2) (w 0xb1c2cd84c309c2 0xc3432e85910c96 0x2f605d84030006 0x2f431482d30e41))) (q (q (w 0x34c30080570cba 0xc2a18655016e 0x192c2598348817b 0x97a0eac0030cba) (w 0xa3e001829f093e 0xa3c32283ab0799 0x11b4100864b058e 0x15c028861903a2)) (q (w 0x100c0da81d50086 0x195405b800304ae 0x40c03441d58006 0xc6405e81d50c52) (w 0xc2a180b703a6 0x81c15f877880d3 0x1a42f28349037e 0x2dc32a85fb061a))))) (q (q (q (q (w 0x762034c0030a86 0x116436086610ce2 0x8c405ec0dd08b6 0x2dc1b082130126) (w 0x17ec03486550006 0xc12a40698006 0x41c2b141d580d2 0xafe1a38738851f)) (q (w 0x160406081070ac6 0x24c1e583bd0b22 0x1a400186550372 0xb9a034c0b703aa) (w 0x19920eac0430582 0x9cc252431b84c2 0xb3416582f0863f 0xb0414c868e85e3))) (q (q (w 0xd16306865a8647 0x77636383dd03b9 0xc2a181c1016d 0xa7c23586288697) (w 0x15c30043578532 0x10ac35b846d0276 0x1b1c3f98119073e 0x196c12f83cf0b22)) (q (w 0xc8425886610da6 0x4ee001830d053e 0x196c08c83a50b21 0x12c4225866103ba) (w 0x97e18683210976 0x8bc12f829905d5 0x18a402f81030ac6 0xd2c03480b70276)))) (q (q (q (w 0xd2209dc0030a86 0x196c263844b0e32 0x17942f481bf040e 0xc2a180b70276) (w 0x4ee0018543034a 0x3d20e0c1c10a85 0xcc417880ef0682 0x5fc0a785910c96)) (q (w 0x118c33081dd023e 0xc8425d84b10896 0x185c03480b7061a 0x14840cd83570006) (w 0x40c2b1822f0212 0x95c2c08171018e 0xc2a180b7061a 0x103c1a5813b0176))) (q (q (w 0xebc0bb40c780d2 0x47e12985e481df 0x69409d8003018e 0x98a063c0030a86) (w 0x150c2f28601025e 0x181412b413b8006 0xc2f2813b081e 0xffc14d83448277)) (q (w 0x5fe1298207037e 0x31c32280b70276 0x150c0d2800300d2 0x2ec12b40c78006) (w 0x198433881868277 0x37422d84590d82 0x24c03485810182 0xc05b80c70426)))))))) (q (q (q (q (q (q (q (w 0x6e41d7803080d3 0x2de20781aa8063 0xc3419a880b098d 0x1dc10040c787fe) (w 0x66e183865a830f 0x11c20d2c3fd06e5 0xd6419041ab875e 0x12fc22586990e02)) (q (w 0xc34062865b098e 0x92c2c341dd8126 0xd9c01381370576 0x4de1a883a706ca) (w 0xef40f081ab078d 0x4d41b441ab835e 0x161c15d425f8566 0x14f215dc13504c7))) (q (q (w 0xaac04443078356 0xc1a044c36706ca 0x73c30743078216 0xd2e301816a8683) (w 0xe9c21383e90111 0xd5e10587d88113 0x16c21adc6cf0a55 0x92415d43618356)) (q (w 0xe9c09b836706ca 0x4de3ae85af06a2 0xe9c097826306c9 0x14ea131c3511042) (w 0x16ba15dc5350112 0xaea1b1c5a90112 0x95400183870216 0x180c35a42bb860e)))) (q (q (q (w 0x8f4294853b0952 0xc1c382bb0216 0xa15dc30704aa 0xc1c15d82550716) (w 0xaee0d5864a84ab 0x173a063c0c5018d 0x2dc2f280c70d7e 0x95406c85b7081e)) (q (w 0x1b2c05d858a860f 0x11c406385e506e7 0x1bdc254824b081e 0x9242e78255049a) (w 0x10c39787ec818f 0x51c365816b0176 0x31c10485e50052 0xaec1fe85b70c06))) (q (q (w 0x1bdc254823d0496 0x9242e78255049a 0x2242ef40c7860e 0xdc03040898bb2) (w 0x3426642bb803e 0x16c2183c00f0012 0xd8c0d58375870e 0xde60d585ca86c7)) (q (w 0x1e7a0d5c1ab0bc1 0x24c0ee82850e12 0xfe41c38379042e 0x113a1c9c1b90006) (w 0x109c04488450422 0x3641c9840f016e 0x31c00183630d7e 0x51c043408984aa))))) (q (q (q (q (w 0xdca1b1c5df010f 0xe1c1bc43738052 0x120c22e807086f3 0xde40d580718cbe) (w 0xe1c1b08603010e 0x167a0d5c00306aa 0x1bdc2548071045a 0xd561148249049a)) (q (w 0xd862d083c1019d 0xdce1fc821706e5 0xd8430186b506c5 0x8a425481ab06aa) (w 0x93437b823d0496 0x95406380890492 0xb6416b86908113 0x31410880030336))) (q (q (w 0xf1c1df84a88337 0x19fc0dc81ab84c6 0x8f620a87910b96 0x177c2f083a70355) (w 0xfe40cd41ab8372 0x4dc1c5823d0126 0xb540638003071a 0x66e12a83190112)) (q (w 0x3640cd80b70355 0xe3409b838b04aa 0x31c001808905aa 0x24c03840b78632) (w 0x1c41b981aa80e3 0x2dc114824b0952 0xe2c12a823d0126 0x22416a838d026e)))) (q (q (q (w 0x1afc18c80c70006 0x31c001838d026e 0x22618c808905aa 0x112c36c835903bd) (w 0x184205bc4c7097e 0x17cc2fa83a70c0e 0x31e2d1838d0716 0x174a09bc3f906ad)) (q (w 0x9742b781370cba 0x14bc02f85bd03c2 0xc06385ed0b46 0x20aa063c0890bf6) (w 0xe1c19e419b8416 0xc20a80c70bea 0x18a063c0890bf6 0x174c0678063875e))) (q (q (w 0xe1c2fa83bd03ba 0xc2d185bd07f2 0xcf406380890bf6 0x93a063c089082a) (w 0x4542fc41ab8802 0x168c214841110ba 0x45410d84c8822b 0xe1c2d185f5077a)) (q (w 0x31c04485fb0006 0xfa41208426822b 0xe9c2d1812d06ce 0x31c04481150be6) (w 0x1ce20280728113 0xa22063c8650791 0x1c2442d845b07a6 0x7761fe877e822b)))))) (q (q (q (q (q (w 0x167210dc1c90d59 0x5ec333423d87fe 0x26608b80988483 0xbc2124c3fd0b25) (w 0x2fc18d424d8516 0x9561fe87f4849f 0xd12131c08b0fcd 0xff4061428987fe)) (q (w 0x9261c482488187 0x3ba145c29f0641 0x3be214842b0822 0x1a0c2c082290229) (w 0x173c2a180890426 0x1c84191846a822b 0x81c14442d7861a 0xa260df82610196))) (q (q (w 0x1b84169803f04ad 0xb6602f87210cba 0x180400f831f01c5 0xd40a783bd03c2) (w 0xb6431483890c96 0x7e2f2868b0c8a 0x7c34b822f0691 0x16dc08a80690b02)) (q (w 0x7e044864f0b9e 0x47a034c4e506ed 0x2e42a140e38996 0x132c2f48709022b) (w 0x7c2db858101c6 0x17941068114823f 0x47c2db84cb01c6 0x111a00fc089003e)))) (q (q (q (w 0x3141ff826d07ba 0x172c04b855e822b 0x172404b855c823f 0x14f4046855e84db) (w 0x7c04981c085b3 0x2042a441c18b9e 0x2e2178c1c1003e 0x3c40e085b701c6)) (q (w 0x16ba00fc01f05e2 0x1aac00d40b986ea 0x7c00180b9077a 0x18c0eb40e38d16) (w 0x4dc282406383c2 0x34004800f0ae6 0x97403186ab0a82 0x38c00f81e1077a))) (q (q (w 0x17241c385ca826f 0x1b8409d83348383 0x38c00f83f9061a 0x90c08f80b68277) (w 0x1c9c1d6842b0452 0xe1c37080cf0782 0xb5c384853a816f 0xeb4215824304da)) (q (w 0x1b8406783c10b2a 0x19042bd838b0c46 0x38c1fc813b016e 0xc09b81c1042a) (w 0x157a05bc01f0112 0x122408186c10e32 0x6fc12786750a7a 0xe1c2f0857d04c2))))) (q (q (q (q (w 0x22410a800307f2 0xa242ef40cf803e 0x70405b80cf0af6 0x7c0448003026e) (w 0x33e0608710816f 0x1c9a05bc68b016d 0xe1c29e411f8fa6 0xe1c2ae41378a76)) (q (w 0xe1c031811e8277 0x7c00184150b2e 0x1e8c0bb406381c6 0xe1c312411f8992) (w 0xe2c3204243871a 0x186a121c2430c46 0x3c00482970526 0x93e1de87d3001a))) (q (q (w 0x113a09dc13b0ff1 0x18c33580891092 0x7c001824f026e 0x105440e813a8113) (w 0x93c09b8089011a 0x22605b801f0006 0x13c408f81ad02cd 0x70c12180b701c6)) (q (w 0xc18c80630112 0x9dc05b80e3003e 0x6aa00fc0e3016e 0x75c30783f1039e) (w 0x19b406e4063829e 0x8e011832e8113 0x5da05bc2b90e3a 0x1b340f040e38332)))) (q (q (q (w 0xa5c1498608823f 0x3400782908277 0xcb20b3c2b9056a 0x24354800f052a) (w 0x3140fb4199801a 0x78618987748387 0xcba079c0d101e5 0x8dc0ec41f78102)) (q (w 0x1b94133826508f2 0x200c22d84590d82 0x8de04581bf0412 0x44606587530221) (w 0x93e290804b0c51 0x40612584710201 0x92e06580c50a49 0x7fc09e80bb1001))) (q (q (w 0x59c03a426583fa 0x7d41ed806880eb 0x1a608a83df088e 0x2d208ac2fd065d) (w 0x6a0fac009001e 0x3ba133c677075a 0x12ac11b40ef8952 0x3c35985410ae6)) (q (w 0x3435286ff0012 0x1df434181010806 0x144408587d30d7e 0x40613c8415086a) (w 0x21a11bc08b0335 0x99a043c1710372 0xeb40cc41018202 0x103c08f41998ce6))))))) (q (q (q (q (q (q (w 0x1b0427c84090486 0x5d40cc80810336 0x82c08186830452 0x1ea208fc3f901fa) (w 0x1c941548509001a 0x3f40bac72108d6 0x1f4c37f411f823e 0x150208fc11f0337)) (q (w 0x3943e9886d04ae 0x47c07e81750332 0x85c10c85bc81fb 0x142407c81f4823f) (w 0x2f207cc7d30d06 0x36407c41758182 0x170207cc50b01fa 0x40413380f90fa6))) (q (q (w 0x31403440f980ea 0x3f603b80b480d3 0x103c21283ad099d 0x1e8207cc0f9003e) (w 0xe0c24386610582 0x198c070813d08b2 0x1d4a080c0c507fe 0x9243244199818a)) (q (w 0x65427441f58722 0x7d4124876f08e6 0x7d61638198832b 0x17ca023c0470499) (w 0x17b2136c5f5070e 0x170a13bc5f3071a 0xd02144c5cb0716 0xb8a134c34b04d2)))) (q (q (q (w 0x1ffa01dc2eb0076 0xa8a15cc2170116 0x16240a142a38092 0x1041684143858e) (w 0x50a16bc37d06fe 0xf2a0a1c6610da6 0x1d9a178c3bd035e 0x1ebc204431b8166)) (q (w 0xc141ed8330863f 0x76424084228643 0xc8e11c8097068e 0x25e04b88070ef1) (w 0x82e10b820b0a59 0xcb610c82110ba5 0xcf629c82170c79 0x99c019808701dd))) (q (q (w 0x1d607c862d00ea 0x21e14086cb0951 0xc7a077c29f0f69 0xc42154281867a) (w 0x1b043ee81de8063 0x18f410b80dd08b6 0x12a404381470176 0x171c01882290506)) (q (w 0x41c2ad808d0066 0xc603a801f0a72 0xc403a801f0b59 0x8e411b40318216) (w 0x38400a80dc8067 0x5041668068802b 0x4741ae407587fe 0x20cc020836a810f))))) (q (q (q (q (w 0x77e1f98328823b 0x8de09a87630e39 0x4ea141c07701a9 0x53c0b4859900ae) (w 0xb1416d40f381e6 0x24422142c5860a 0x3e432a42db810a 0xcae054832a863f)) (q (w 0x7243b8803d0ea9 0xd0605581e4867b 0x50a04bc239012d 0x116024804507fa) (w 0xd92011c0270045 0xc543e740498752 0xcae158832a8287 0x48e1ec83df0245))) (q (q (w 0x48c04b83d70645 0x81c33a4097842e 0xec41e6412384c2 0xad615a832e8647) (w 0xa32035c1a100d5 0x6860e3823d0626 0xf2c0c6819f02ed 0x1f420cfc21d079a)) (q (w 0xea404a423d84e2 0xb42138c167012b 0x1e4408ec833023a 0x10cc2e843138512) (w 0x46e08d831c868b 0xc821a5c0590cad 0x60c07143038606 0x22c2ad40e3843a)))) (q (q (q (w 0x6520c1c5c70a72 0xb3c409419586de 0x8743d54321880a 0x87403e850e843b) (w 0x1dc287407980f2 0xfd411082250f56 0x7241a8840500f2 0x5543f4817680f3)) (q (w 0x61a0aac07906a2 0x61e20281550392 0x4c41b3818d03d1 0x4c425e81768263) (w 0x1e40aa837f030e 0x1e60e48351080a 0x4d412f80250ecd 0x10140ab80fe8263))) (q (q (w 0x12b207fc1c906a2 0x1e407f813b8276 0x3fe0e483510262 0xb440b380490019) (w 0xa42098c0ff06a2 0x12b20aac3690e3a 0x55c0aa81350cf6 0xd4403c81310702)) (q (w 0x4ea07fc40501fe 0xd4407f832104be 0x75c089407980f2 0x173c00185c681ff) (w 0x7c31e41318b8a 0x73c25241358c66 0x55615482ea8277 0xffc017802d0e35)))))) (q (q (q (q (q (w 0x13dc33084ff091a 0xfa420981aa805b 0x9441dd8680805f 0x85c3a8415787ee) (w 0x31434481f0830f 0xffc0f041ab861a 0x876059823683c3 0xc0a0cfc0e3033d)) (q (w 0xffc0d0422587fa 0x1a61fe80688343 0x8de315838b0c99 0x191a128c4070005) (w 0x1782168c64d070e 0xcda181c5d90716 0xc341fc818703aa 0x1b20c3c4bf08b6))) (q (q (w 0xaac04a41d58052 0x241498832812b 0xc8604a800f001a 0x153403884210e21) (w 0xeac0bb823b1086 0x152c11681b9079a 0x31406c8251061a 0xd1c046871086ab)) (q (w 0x314128830d06aa 0x157c16c827c86ab 0xb66083835484fb 0x20e442e815d01fd) (w 0x1c3c155819309b6 0x3fe00f85b90806 0x11ac16982ab0019 0x9ec39b43558e42)))) (q (q (q (w 0x6e42e885fd00e2 0x1c3c0c984db025a 0xd542a280c50f4a 0xfe42dc80ff0bce) (w 0x16f207fc321003e 0x131c219844b0e02 0x2144426830d064a 0x6e40b082e70582)) (q (w 0x64c09681190556 0x61c210843882c3 0x8ec37f80710126 0x17e40bb80c50522) (w 0x15040078009001a 0xeac26d830d045a 0x1a9407f8433079a 0x10cc2fc407189b6))) (q (q (w 0x1c407f81610372 0x10cc16c85a280e3 0x1c42d0852901fe 0x6040c9801a80e3) (w 0x5861d583cd036a 0x5dc06a81cf0d71 0x21720c0c00d001e 0x64c26d815d0226)) (q (w 0x8b40b084030302 0x57615586128227 0x5840eb81130036 0x17e2038c0710642) (w 0xc84219815d0216 0x17d2038c07101fe 0x126435840ff8866 0x41c2af80970b96))))) (q (q (w 0xb441d883c108e2 0xf2c0858137003e 0x2e40dc83cd073e 0x9f2089c00300e2) (w 0x6343dc81c3020e 0x9441868113076e 0x42c09b801f05a2 0xc05c81b9079a)) (q (w 0x33c2bd411380e2 0x9441868347011a 0x42c09b801f05a2 0xc089838700e2) (w 0xc08983870ff6 0xcf80e2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,66527433515093),(3,12215050373),(4,1671301),(6,1671303),(7,1671315),(8,702641815212294172),(10,1261038683667218437),(13,1671336),(14,117111478861957),(15,16979255381),(17,14295539845),(18,8449626715836416032917),(20,106115691372716),(22,113944468484379442357018631),(23,138004212842665),(24,16980123831),(25,93091900341310668878880793),(26,1040441477367668886),(29,13490487431),(34,68623504908040331697814292930874253321),(35,17614360255194815450199046304487841801),(36,125909249663172),(38,21763099804354644795244548),(39,1324114369768120326),(49,127005875339433),(52,257522661221262925469661315097),(53,16040190086),(54,1040435979809603753),(56,1031434823707320405),(57,1071983717189468310),(58,31435871731103500307996679),(60,127008962437301),(63,7748447747163028619411),(65,14942159953224739758086),(67,107598382910851810972770309),(68,35666521781426343563673620),(74,127008962617545),(75,37783396461458491978260505),(76,15717068780756244143063044),(87,125908376854661),(91,125909249728645),(92,1035953269896061033),(94,26296350438137747564838932),(97,8296352310013454361379438493581316),(99,96722847282234670071644216),(103,8486407603542488178773),(107,3547457),(113,12819341489),(119,107598382910852910686052425),(120,702645112807268373),(121,1040432130579267737),(124,2072663),(126,6641530511650326749316),(127,1035933475801079910),(128,589329277375936478479198134280),(136,36573843357961518301224991),(138,130306423758996),(139,548888),(141,102766111150148610274533458),(142,15504023752),(143,864790092622274585),(144,1315079681447600132),(145,11437373174605322559519),(152,116560312991796),(153,1062975419295572101),(154,16980279416),(155,8486529178192438960152),(156,8412530547011919970436),(157,860288146155643045),(161,117111143178387),(162,20771297059784266967696001725559767062),(169,1376313),(170,117111747321992),(171,906280312082334367367880622150),(172,1035925232349929606),(179,15369674949),(183,1751958533056086060),(186,26296350438137747967516692),(187,12483674284),(190,9076667382909313130665),(191,4427610437591480328245),(193,810733705034907669),(196,1031423832416821381),(201,125907840344228),(202,7261357684284088551168453196193858),(204,1697904892972556313),(205,16980017204),(207,1564861),(208,36875853451928594498764819),(210,108202919607636519910301769),(213,2393539760489989256428764312944665),(215,15503728817),(216,58035486812987758201766036),(224,8486529193585601749044),(225,100061396803607),(234,8523265057399156080809),(235,12819292332),(238,1540287703248683081),(239,14295654548),(240,188022327271443),(241,1035938428368257158),(248,11437260579666835849238),(250,13909308950172276285465),(251,14295793685),(253,104465886920854),(257,623976489928857851199191220278),(258,1108012517094187174),(261,819738703185780789),(269,1031424932129742981),(270,125908377051269),(274,108211478896886720404004943),(278,1433769),(283,9298194951023394496617),(285,1031430430090764457),(286,137455463833775),(288,4575283464424686755886),(289,1035953272043544681),(292,13208364209366677250121),(293,83568722632727),(294,262474421489161483201370275844),(295,900799098364567561),(296,66526292647993),(297,65976536588311),(298,33249297426094277419122710),(299,100616858050710),(303,1031448572972146821),(305,36573843357952170841579545),(306,609123930057148818479163039817),(307,2072744),(308,8523265057398552051848),(310,8486529200182671515712),(312,127008962683085),(315,8412616123098266935360),(320,3083225876911709955204106713989128),(321,83573018370182),(323,80273342496835),(324,8486403092796035375156),(325,12544240880419607224340),(326,11474424317879643684914),(327,12952993820),(328,108311694327940),(329,109411205955716),(330,116008275722372),(331,124804368744580),(333,65975060258871),(336,16779108542),(337,99135754586070623149301765),(338,752181411314696312),(339,3210116310531607601177),(346,125908377247892),(348,36574359943347428240072726),(349,495229214685962331668327039113),(350,1067478469435760772),(351,37783285686418455935500308),(353,1035927981732978822),(354,7261914762440218286556985017573444),(356,9297920205609078169724),(360,9298194966416557285481),(361,15436669062),(363,1108016365720846536),(365,14942245541958624911366),(368,8707894637619850805385),(370,815247201072816281),(374,130857722962095),(375,1031441426146336915),(376,1892545),(377,112709740839044),(378,15503827137),(379,93694961046367352297766943),(381,2535563671855448907461402672087084),(385,8486403093895547002934),(386,108203214755541699263078479),(387,13691846728),(388,1130509071734243476),(393,900818889641631796),(395,14228807826),(397,1031441424804364421),(399,8322482263),(401,13758759085),(405,959382182840967301),(406,864791192133902361),(409,188022327394326),(412,3210048751587381395464),(414,106115154485383),(416,959370086871089305),(418,1135006070264569908),(420,10268639260),(421,950370032562618505),(423,8523422693281852891271),(425,15436906723),(429,98960341893144),(445,14295400595),(449,130857387475110),(450,8523413684433733386406),(455,76167972019532010070442038),(459,124826203092707527279206455),(461,1067478470241099974),(462,16845750444),(464,107599010100150317097787465),(466,1040432130579267720),(475,1135037413527748780),(488,227806659189825278409168855060),(490,1108012517093875847),(499,130857387319462),(541,1769950938648330244),(546,3514711),(548,26297272838393479106338836),(549,3547445),(550,15237560108916392214578),(558,3514649),(559,3547417),(561,3547421),(562,2393574423416105608748880187596822),(565,110514073313433),(568,12953575596),(571,1819512527466643500),(574,15237402448841687744534),(575,2531609),(579,3383607),(582,3547447),(583,1031423831812808851),(587,103915996954781),(588,106115557138606),(589,138554438877388),(590,959366238378950809),(592,3481929),(593,3514697),(599,1026900988382969956),(601,37782732284096247601995805),(610,103366241001619),(614,900800198816596040),(616,864771401797632064),(617,1134987379439861884),(619,3416421),(620,3481957),(621,15369609392),(622,954848893111279751),(624,3481959),(629,80273342496854),(633,819735405523927094),(640,1035908187637710950),(641,684627416702812184),(642,810728206269186100),(643,3121473),(651,100617461874836),(665,7084373967159050666048),(672,13691699254),(682,26296534901074886576562205),(696,15369347241),(697,80273342496798),(706,100617260728470),(708,12618036865012607426579),(709,35666521794937142445785108),(710,14295400531),(712,15436013655),(717,12618036865013211799574),(723,125908377215112),(730,125908377288905),(736,1671288),(746,905316444975431813),(757,887309742174822532),(764,13691781184),(768,824242854582845560),(775,1040435979809603750),(777,15436685508),(778,76170776109298042581254292),(780,80273342496888),(782,15973785805),(792,15503769766),(797,1671254),(801,10330568525233336295432),(812,127005875314838),(814,127005875314824),(816,3383639),(828,31133234447846165530722324),(829,1040457421293019305),(830,959382182841196677),(834,117112082702489),(844,3416405),(846,11400380605617169432624),(847,117112082899145),(850,13691453464),(851,117111747322004),(855,117110606307475),(856,106115624304809),(860,104465887019158),(861,959366238379032733),(864,3416373),(868,959379434061930643),(872,10268360768),(873,3383655),(874,2941285),(877,7822122094977765023765),(878,15973589189),(879,13872496543862660440089),(881,106114214838408),(882,15237402452140289875993),(884,11363464596172743024676),(885,100617461989524),(887,1949869),(890,12544240884268099321929),(891,810733700538114069),(893,103366375415972),(895,13691682868),(899,99517749108884),(903,16913105020),(904,27808430166954959089877012),(905,27808430166937916458303496),(907,93694961046367352297668639),(911,12618104419006816870422),(913,9224480046622218576019),(915,15436709990),(918,12544348967910376710169),(920,1261089810957910024),(925,2393581855892524277896355246293014),(927,2941269),(932,85837127803408787481796628),(934,1855533629716447300),(938,106115154460838),(939,13134969046789176180772),(940,103366240837765),(942,1035937876733272169),(944,124807187701924),(945,124806717800596),(946,9298023808193663434908),(949,127007083004039),(950,137454927274174),(951,13208332683068834390054),(952,106115154485398),(957,1135011022027219100),(962,8486403092793753395252),(964,113648325013502753336262721),(966,869295345141883030),(968,8412616116501197168692),(969,9298185943824139755625),(972,6752319063033396625460),(974,124808865620169),(984,36574359943349077239054344),(985,1892528),(988,106115490046128),(991,76170185763930494244798588),(994,959379434062266504),(996,19647110851792851865640968),(1001,2072781),(1003,47282691186711),(1007,36573843357958767911313428),(1008,13423403159),(1012,125909249466541),(1013,36573843357953820108988436),(1015,13208620914545437368393),(1016,1540287703248609302),(1022,1441967),(1023,36574359943349077239054356),(1028,1544801200561258552),(1030,117111478526085),(1032,107598235323386772274618404),(1036,1031441426750709908),(1037,100617462005910),(1042,10330505474838150430737),(1043,11363487116369903132692),(1044,93089686439286748240650260),(1046,15503728809),(1050,869295345544609961),(1051,125909249401001),(1065,864776898751701020),(1066,7084207323526202368121),(1068,864790092891234356),(1070,12483698857),(1073,1031427681043259561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720569,get4 s2720569 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720569 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xb44067843304d9 0x33e038801f0006 0x10cc3d981af0b45 0x1b7424d41138b72) (w 0x44c23583bd02bb 0x10cc178852e82c3 0x1c400f81610a8a 0x20b40674181819e)) (q (w 0x3ec4298564830f 0x70c2c58081011a 0x1db40eb819f0446 0x1bbc42e82ff005e) (w 0xef43d9849b078a 0x7c1fc8113030e 0x604067807104a2 0xe740cb837e805f))) (q (q (w 0x3fa038c40107d2 0x193439384db0372 0x6e421985ec819f 0xe2c315830709b6) (w 0x33c017801f0006 0x7c001875d0486 0x10cc13b40cf805e 0x4743c983cb035e)) (q (w 0xbc00f80cf077a 0xe2c2af402f8006 0x5c43b240cf8aae 0x3fe0bc835c81f7) (w 0x44e0df820903b1 0x17ec2f7802f0be1 0x5e6159836882e3 0x5da0c3c0a106f5)))) (q (q (q (w 0x65e1f881cf106e 0xa2a111c0f90ac9 0x6642044251861a 0x64414e824084db) (w 0x191c13f835f06ba 0x185411481190c56 0x18d41a0849d05d2 0xc0de83dd038a)) (q (w 0x98431f81f303e2 0xe3c01f83fb041e 0x123406b827909a6 0x2ec27c84d709fe) (w 0x50c08c875681af 0xc1ee8635093a 0x191c31f820f05ee 0x3440e6848f0bce))) (q (q (w 0x40c072858301ae 0x13e426b84ff091a 0xbc32a40038ba2 0x396097816c81af) (w 0xffc16680cd0e75 0x1e4c0b082d0819b 0x4bc0018408825f 0x17f430a820f01ce)) (q (w 0x1c32a83f903a6 0xe085820303da 0x1c1c10f80fb02ed 0xc540e6807f0d5e) (w 0x1c16480ea800f 0x42c06b86350006 0x1e015802c8007 0xadc08180030271))))) (q (q (q (q (w 0x77c15a832f0c7e 0x18fa001c70f0156 0xc015c63501ae 0xb60a782688007) (w 0x1fe0c782ff076d 0x7ca073c19b0689 0xffc24386610e3e 0x4be15b832e81f7)) (q (w 0x175209cc2db08ed 0x4a40794161824e 0x184010813281e7 0xe940d9818505c2) (w 0x18c09480f302ca 0x860a7867b007e 0x3ce0a781b502c9 0x1d541fc811f0f61))) (q (q (w 0xdc28281d10b8e 0x14ac05d85cf0086 0x3cc093865d0f32 0x19640108791029e) (w 0x1f841c240f38b9e 0x75c03683f1039e 0x1b632c814f01e6 0x14140e8875510b1)) (q (w 0xd3c2e8806302c2 0x1964010806d0336 0x862cf814f0b9e 0x7fa031c0e70b9d) (w 0x392036c78d032e 0x20642e240e580b6 0x171c06a802f00fa 0x1b40fe80fd007a)))) (q (q (q (w 0x1dec0cb80e50216 0xa242b88029050a 0x16f401881070372 0x842cf81c100c6) (w 0xcca014c4030b9e 0xa4098406d8182 0x396154861280fb 0x172c1dc82550f0a)) (q (w 0xec41ce40e78b8e 0xd3407383c90862 0x30437f84db0b92 0x1ee43bd807d0b8e) (w 0x100c01085cb0372 0x41c018802904de 0x16f42b5810b0a56 0x171a010c59f00c6))) (q (q (w 0xa601085bb0dca 0x16f2018c03902b5 0x934027406380c6 0x10ec18882f908de) (w 0x11f419983350dfe 0x54003802903c2 0x3142df85cd0f62 0x198427f845f0b8e)) (q (w 0xfec108840909ee 0x1e2e780210b76 0x39200ac3130b9d 0x1c00a86ff05ea) (w 0xbc2e3400780c6 0xd6c00385cf0b8a 0x1ec2003c06304f2 0x20b42d640158096)))))) (q (q (q (q (q (w 0xa624c80068043 0x18ea027c7d30c75 0x52031c32f0552 0x18b403186210716) (w 0x41c2ad8081011a 0x8441fb810d0a3e 0x1b4429c8579017e 0x8ec003406384f2)) (q (w 0x15c4116803302ee 0x116c2d686370d82 0x156c3ff80dd070e 0x2fc10883f7020e) (w 0x1b4429c857900c6 0x18e027863f04f2 0xf3431d82fd0c25 0x1f61b785ad0372))) (q (q (w 0x5f400381830501 0x12c2d681b90f72 0x100c03e86210716 0x41c1fb80630bba) (w 0x147c13c86d10a72 0x8431c4063821a 0x1f4c31f402180c6 0x8601085f10866)) (q (w 0x6fc117869d03b1 0x86010863a80c7 0x1fa203ec0a30f7d 0x8840bb408d86a2) (w 0x3ce13885f881cf 0x127208fc309000d 0x2ac35341278392 0xcbc04080888253)))) (q (q (q (w 0x1bdc36d40898552 0xfdc31c4131800e 0x6dc191413387f2 0x16b401785aa82c3) (w 0x16c01681e28307 0x14e20c2c2ad000a 0xbaa0c0c5370302 0x60a02cc2ad00b2)) (q (w 0xbd41694185830a 0x240028185003a 0x156c0178558803b 0xbc41488612830b) (w 0x7ea0c7c00d001e 0x63a0c8c039006e 0xbc317418f803a 0x7540c141978c72))) (q (q (w 0x1dc353819702c2 0x1f140cb419b83a2 0xbcc01f80370ed6 0xcf406a403f8336) (w 0x1a9c085807701fa 0x1b8c0c14077820e 0xf3201ec03d006e 0x60c0dc84db0736)) (q (w 0xfc1b7803d05a6 0x58412b403d80ee 0x1a7a01fc03d0306 0x42c3b880b5062a) (w 0xf401f81070d4e 0x20d200ec01d031e 0x90c13180070392 0x155c2d481b909b6))))) (q (q (q (q (w 0x188408581070a6a 0x53c15d403d8aea 0x16a40dc8035005a 0x7401e810b021a) (w 0x56200ec01d060e 0x1d5414286b1035e 0xd607c804e805b 0x7a201ec18d076d)) (q (w 0x1daa01fc1cd0146 0x3143eb404f87aa 0x37423f811280ef 0x156411c80fd8412) (w 0x1a089c1d30262 0xbc43ae4131848e 0xfe4060801482b3 0x15a40a985ad02b2))) (q (q (w 0x42c294810d0a2a 0x16b200ac5b70b52 0x50409c4159805e 0x5642db4139827e) (w 0x1fac2da80b882b3 0x1a9c04480810616 0x5642d585ad0036 0x42c2948569017e)) (q (w 0x742d885a107ee 0x54c00a82d505e2 0x2c400340158b6e 0x10cc00a85a28037) (w 0x5413385b8802b 0xbb421840158b6e 0x29400340898782 0x2c60e68006814b)))) (q (q (q (w 0x1a05cc0a9025d 0x79c00340bf824a 0x4be0f28006824b 0x1a0a9c245000d) (w 0x7a400340ab8156 0x5860f5800682b3 0x1a05ac1d30169 0x27c00340ad815a)) (q (w 0x26e04d8006813f 0x1a051c0a3000d 0x2cc00340a7814e 0x4ae09580068167) (w 0x96a0c1c1c9000d 0x72c003418d83a6 0x66e11f8006831f 0x1a096c12d000d))) (q (q (w 0x1bec00341af8d0a 0x6de24b80068367 0x1a0dec771000d 0x1c1c00341c18eb2) (w 0x72e3b080068393 0x1e220e6c763000d 0x19f400341d383a6 0x76635d800683ab)) (q (w 0x1a0c4c189000d 0x1bac00341e3893a 0x79e10d800683cb 0x1a0f4c81b000d) (w 0x6c4003417d82fa 0x7ae43180068363 0x1a0f8c2e5000d 0x97c00341ff898a))))))) (q (q (q (q (q (q (w 0x82610e80068407 0x1a107c341000d 0xcf400341438286 0x8763f480068437) (w 0x1a10fc31b000d 0xc003407980f2 0x49e09380068007 0x1a110c517000d)) (q (w 0x1f4003403f807e 0x4a6094800680fb 0x18f2003c08d000d 0xd440bc408d8042) (w 0x104c0c783f482f3 0x63c0cd81588453 0x203405082f282b3 0x66e15882908143))) (q (q (w 0x35a07fc17b01fd 0x6142b1401f803e 0x126155804881af 0x5ee177834b0b4d) (w 0xbac17180530525 0xabc177817b0656 0xc5405b80b480a7 0xabc193832f07de)) (q (w 0x124006405380a6 0x2bc0c383ef052a 0x12602982af064e 0x1240a1829305c5) (w 0xfbc0ea4053855e 0xec02940af8406 0x12602480af055e 0x14e0e180770bb9)))) (q (q (q (w 0x10c203bc0a30249 0x69c02640af83ae 0x18a43f8863c816f 0x5ee09581608287) (w 0x8c19785eb0441 0x14d2011c1270156 0xdbc09b838b0092 0x4de0f58014824f)) (q (w 0x3ba0a7c14f0029 0xbc2ee40ef8712 0x4ac00a41858bb6 0x5b60b680148257) (w 0x520bdc17b0029 0x14400a40bf817e 0x5460a8801480a3 0x520eac6b10029))) (q (q (w 0xfc4097412d825a 0x26c058812483d7 0x8860c782268407 0x520b1c1630029) (w 0xfb4097414b8296 0x89e05f8470825f 0x136a0bec17d0029 0x52116c0150372)) (q (w 0x1b8c00a416982d2 0x5360a680148477 0x8fe27580f909a5 0x20a2120c72d003d) (w 0x100c0574215842a 0x916259801e815f 0x3320d5c3ff0355 0xe1c0ab40cd8282))))) (q (q (q (q (w 0x18e103806282af 0xfb40e480e7025d 0xe24186814481cf 0x52097c29f003e) (w 0x6e400a4145836a 0x6e60dd8014836b 0x520d6c1ad0029 0x17400a415f82be)) (q (w 0x17e02f801480bb 0x5202bc0570029 0x51c00a405580aa 0x5260a48014828f) (w 0x5202dc05b0029 0x5ac00a416582ca 0x5ae0968368802b 0x1342093c1270a6d))) (q (q (w 0x20420ddc5d3029a 0x7261a6876f0daa 0x1342123c4330c31 0x186411f84330216) (w 0xef4149837c84af 0x5d42b9425b852e 0x95c281808b09d6 0x186410b823f0472)) (q (w 0x95c28181070022 0x4412384d08023 0x100412d4011847e 0x18641c38501048f) (w 0x1984062833284b7 0x30c276425f858e 0x1b4c0ca81570622 0x30e3308589058e)))) (q (q (q (w 0x97c02282df060a 0xa1c16383a10546 0x128c36984f909ae 0x91c280834d09fa) (w 0x140c12d840909ee 0x13ac1fc823f04ae 0x7442a41578c32 0xa4416082e284bf)) (q (w 0x10240cc8157099a 0xfe412b850304b6 0x13ca0ccc61909d6 0x8fc0ab819904be) (w 0x6f20abc4af0c32 0x86427984d101aa 0x95c28181570422 0x440b586190022))) (q (q (w 0x76a06ac291052e 0x23e04780df002e 0x37e2b180f10e91 0x5da0abc14502d9) (w 0x209a0b5c145035a 0x17c17441998462 0x17843f885d8837b 0x3e42a241db8bba)) (q (w 0xb3c0a88382847f 0x29e053817a82a3 0x5ee0b682c302d1 0x7ec100813b0029) (w 0x7ec0a381768277 0x96e2c281d7039e 0x520f2c12d03c9 0x4ec0b44015829e)))))) (q (q (q (q (q (w 0x97e0a680550277 0x9bc0c1821b0059 0x75613781d4805b 0x86e02a814d0475) (w 0x5b20a8c3bd02a1 0x52401c8177017e 0x8ee05f81648073 0x754142815b08e2)) (q (w 0x8da0adc1b50052 0x5820eac2d10092 0x812113c285044e 0x3e4010414b8296) (w 0x99e0b583c8840b 0x5161d581450799 0x5c2134c12d06d9 0x9c6102802b0866))) (q (q (w 0xcc40b3830b064d 0x198432682c704e2 0xc01081d309ee 0x9de10281330866) (w 0x88c14c81f70429 0xbe40ca8103058a 0xcc438783df0622 0x128c13b8647069a)) (q (w 0x13f422586610da6 0xb1c0e984ff09ee 0x193431582370006 0x4cc01082050866) (w 0xe06c811704e2 0xea4180814500cd 0x40c05c810902ce 0x7ec0e881ba80cf)))) (q (q (q (w 0xec4133842f0d72 0x174c299825b02e6 0xe2c01082c70222 0x2e42b785ed0bea) (w 0x42600182710bf2 0x2241dc81b10861 0xcbc06582bd04aa 0x174c1f283eb07e6)) (q (w 0x42401181af0156 0x40c03385f3069a 0xe2c2b785f90172 0xc2f685f5058e) (w 0x1022001c02104e2 0x2024036402383ea 0x8fc16382190b06 0x10cc326862b046e))) (q (q (w 0x840018133040a 0x174c196802280cf 0x89406140238716 0x128c1d082a305be) (w 0x135c33086d3008a 0xb1c27c84f709fa 0x9a2044c34d0716 0x99a061c1670752)) (q (w 0xee413981d70762 0x30c2f9824904ca 0x138427b86df0306 0x17e403684c30cc2) (w 0xe2c01184030ade 0x17b42fa852f058e 0x84138800300ce 0x3a40aa40038266))))) (q (q (q (q (w 0x1a9c04087df0a8a 0x10cc0ea85830e1e 0x81413880030042 0x8c07285f88047) (w 0xaa001c2710006 0xc9a011c2050866 0xef416b815d07de 0x8c033c11d0802)) (q (w 0x1592011c2050006 0x204050807d00c6 0x1c3c353879d009e 0x2bc12e85e70056) (w 0x1bbc0d180710542 0xef421980230f66 0x8e10280030802 0xef43d986ef00e1))) (q (q (w 0xc0338270809f 0x57c1bf4063840a 0x17e40ae879d05d6 0x18c3d9817101e6) (w 0xc1de84010046 0x8441364003840a 0x3c00680108047 0xcc2af40638012)) (q (w 0x8a019c64d0a7a 0x187c29b82c70716 0x4cc0cb8185005e 0x8e001810b0042) (w 0x2242ef822d00c5 0x179c29685d90bc2 0x82c01084090002 0x4cc10280030216)))) (q (q (q (w 0xce083803280cf 0x189c29a808f0499 0xccc19a82c70622 0x13fc225845f03c2) (w 0x6fc20484f70cc2 0x18c125803305f2 0x102427f844b00ce 0x42c10580210266)) (q (w 0x3f2019c2050006 0x19e06280638116 0x14f2036c239024e 0x33c11c806d00ce) (w 0xcc0ea8303020e 0x8c08580210632 0xcba019c2050006 0x131c17e845f0e62))) (q (q (w 0xf040ed85410792 0x14640e180290096 0x19e086852d0bb2 0xc9c1f283eb0479) (w 0xf0435283c905fa 0x163419a406d8052 0x1ffc27b80810cc2 0x1c6108824b0812)) (q (w 0x5940b6814900c1 0x90c09682090052 0x434033806d00e2 0x42c0da8133050a) (w 0xc01980210046 0xe601c816480c3 0x89c01f80b301aa 0x11c41358153017e)))))))) (q (q (q (q (q (q (q (w 0xc0da803300c2 0x2406a40238046 0x8a004c00f001a 0xa011c00305e2) (w 0x98c29b40338216 0x8406b802f0aee 0x241168243020e 0xb2019c0330006)) (q (w 0xfe201802d82fa 0x18629e82650a75 0xae43d8804b0a25 0x73c025c061042e) (w 0x81412d818d0176 0x100c13781330042 0x77a030c003021a 0x12a033c1d1016a))) (q (q (w 0xadc03386b90176 0x1841d8818b0602 0x41c0998021003a 0x42c116810d0806) (w 0x90c001826f0012 0xfc019822d050a 0xc011826f0012 0xc1788003036a)) (q (w 0x176c04b854e8047 0x44a019c5e70a5a 0xac0c08053005e 0xf341cf80330042) (w 0xb5410281b5003a 0xc08581070046 0x184c1548008803b 0x8c001801d05e2)))) (q (q (q (w 0x89c26e815a803b 0xf2c1e08029020e 0x7408581b505e2 0xe40ad40218006) (w 0xaa41db8173017e 0x12417883c10c26 0x840da83cd0796 0xc011801d040a)) (q (w 0x14402b80108007 0x35200ec1d10023 0x6b401c816d00ae 0x80c05281f102b2) (w 0x136c0044021825a 0xce05f81568047 0xe60fc80e302c5 0xfe0b4804102f5))) (q (q (w 0x52014c7fd0051 0x344139801102d6 0x53c1f380730c1e 0x63c0924015877a) (w 0x4b40a5802502ee 0x91a003c351000e 0x4b404a8179001e 0x1e200800702a2)) (q (w 0x9cc0eb816b0475 0x3e0c1814f0c1e 0x1060e3830f0899 0x12e1de861d0011) (w 0x18c2029c0a904ad 0x4142904061829e 0x1b602e82ea80cf 0xc60b2803102d9))))) (q (q (q (q (w 0x18f2038c24f01b5 0x8e40314073863e 0x150c2c080c1051e 0x18f42fd80350caa) (w 0x1164330814280c7 0x4342b1808b00e2 0x1604060864b020e 0xbc42fd85430c7a)) (q (w 0xbf417140718bf6 0x86c1e682d30b82 0x179403885fb036a 0x18e2fd82f100c6) (w 0x30404582390179 0x48c03085e480e3 0xb0416384870c96 0x304321833908b2))) (q (q (w 0x18a4109863d0b02 0x1602030c0630a86 0x84c31e856300e2 0x4142a1806300e6) (w 0x1862a18061049e 0x84c31e81750b01 0x18c03982310a86 0x18cc35385c080c7)) (q (w 0x18403180810126 0x7409d40618a86 0x76202814f0402 0x182029c09d00a5) (w 0x42031c5fb0216 0x664040806106f6 0x195409184890d82 0x1794031858101f2)))) (q (q (q (w 0x4640b640718c7a 0x48c24486c10dd2 0x179403182070c7a 0x16042aa81a300e2) (w 0x1794031863d045e 0x18a038c0610692 0x1c431985e502fe 0x100c09d40638c7a)) (q (w 0x18c0758053029a 0x2e42e0405380c2 0x18403180530c02 0x4404e837a80a7) (w 0xd22008c06100a6 0x18c00a864b048a 0x18a4008863300c2 0x97c16940118c7a))) (q (q (w 0x6f4031801d0806 0xb4a00ac0610022 0x34c0138169029e 0xbac0de80150c02) (w 0x184031801100be 0x16c02a80d48023 0x7602282dc802b 0x7f2008c0030021)) (q (w 0x6d41e54027828e 0xbac3b5819a808b 0x1b240874015802a 0x1ecc00a80090372) (w 0xc039401585e2 0x16e10685e480a7 0x44010821d04b1 0x18e001854280c3)))))) (q (q (q (q (q (w 0x42c0f1818f00c1 0x7340b08053082a 0x18c00880ab025a 0x44058807680c3) (w 0x5b4152816480e3 0x4b403881b50412 0x8a039c5fb0022 0x116441285210372)) (q (w 0x31431482c701f6 0xa6c0308049011a 0x12c32540238006 0x1cc00180230093) (w 0x83403940238006 0x8e03080230422 0x5940b480e30321 0x87c30c804b829a))) (q (q (w 0x60c096813700e2 0x4400180230bca 0x35402b817a8047 0x7fc0e080d480af) (w 0x92030c0110262 0x72c0b6806100aa 0x8c09881b502c2 0x18ca012c011025a)) (q (w 0x1c601180618006 0x582039c0110249 0x4400d40778022 0x1f6008809a8037) (w 0x2ca044c0110145 0x44090408b8022 0x24e0088182811f 0x6ca04ac011031d)))) (q (q (q (w 0x440db40978022 0x276008811e8137 0x622050c01103b1 0x4404c40a38022) (w 0x2a600881e68133 0x7c2057c01103d1 0x4410740b18022 0x1e600880788167)) (q (w 0x27a05ac0110251 0x44052409f8022 0x2ae00880aa814b 0x8a2056c0110159) (w 0x4409640b98022 0x30e00880e6817b 0x7aa067c0110441 0x4409540d18022))) (q (q (w 0x2fe00880be81a7 0x8206dc0110405 0x4409b40218022 0x39600881e481c7) (w 0xa2053c011014d 0x4401940298022 0xb6008802c8067 0x1a007c011001d)) (q (w 0x7c04640078022 0x94c33c401180e2 0xbc1a382e90c52 0x1cc040808d01ae) (w 0x5b401f816b012a 0x8406d805700a2 0x8605e836f0046 0x8429c802f0a85))))) (q (q (q (q (w 0xc024801100e2 0x8605680d48023 0xbe10687c90b01 0x4fc09c82fb0e21) (w 0x38405b827e807f 0x244042845d0922 0xf4409c848b090e 0x106420b840b03e6)) (q (w 0x504130820d07b2 0x2f40c985c08093 0x117c412806680a3 0x192c06b859b098e) (w 0x3141868007054e 0x144319863d0c52 0x44001820d0046 0xc40ce8164800f))) (q (q (w 0x5c2018c1b5008a 0xd1c38940458046 0x35c078830d0086 0x18f4319824b02da) (w 0x36405e81b5004a 0x11401180350056 0x1e00880070006 0x1c01181850bc9)) (q (w 0xfc1658448800f 0x314186801f0272 0x2a406d80d48023 0x12c0318007017a) (w 0x9600380e3017a 0x24c051809f01a9 0x18a2015c00701ca 0x12c4330805103ba)))) (q (q (q (w 0x12c01580d70482 0x8c31e864b061a 0x1c07180bd00f2 0x1e01280710006) (w 0x8e044808b01a9 0x9604580d300e5 0x6a2010c09f0041 0xc322402b81fe)) (q (w 0x2605a8008806b 0x23a01fc21900b5 0xd2022c16f08d2 0x77c0594035800e) (w 0x1ac03f806e8097 0x1b40dc815d079a 0x146003810f00ba 0xf202bc1030a85))) (q (q (w 0xcea01ec007022a 0xca4271830b088a 0xdbc2c883b9034a 0xf1402dc629058e) (w 0xc004854280bb 0xa6407d874c8013 0xbac06582610582 0x158c1a38581037a)) (q (w 0x24030830d0206 0x1794046805300be 0x15a031c0030a86 0x16c06340578006) (w 0x32c13080fb0922 0x2ac0258581007a 0x150c2f28415069a 0x158c11a82c70712))))))) (q (q (q (q (q (q (w 0xc031862900ae 0x16e01a8053011a 0x4fc00b83a30089 0x1dbc16e881101de) (w 0x1b4c1cb84a109b2 0xd1c18e84b1096e 0x16c030830d053e 0xe2416380570ac6)) (q (w 0x14c1a680630c52 0xdbc0468591006a 0x5e00185e50c9e 0x5dc18b842d0171) (w 0xb4c0ae800b0782 0xd4c0de803305d6 0x150c20a800700be 0xf4065805c8017))) (q (q (w 0x2a019c04b0b02 0xc029836f0012 0xd3405580328013 0x17940468053082a) (w 0x2431483890a86 0x262005c0350006 0x94437a8019068e 0x1dbc0e484df0d32)) (q (w 0x4bc06680c903de 0xe240058061061a 0xd3400b80090c52 0x17940468053006a) (w 0x1a9c00640098006 0x20340c3801b01aa 0x1704154803a8017 0x1054005827900a2)))) (q (q (q (w 0xc004805301b2 0x6ac0d080468017 0x36130864f005e 0x135c1b880870499) (w 0x124424980fb0082 0x5e1a681a704fe 0x440e2828d05ed 0x107c00680170033)) (q (w 0x108419f84170686 0x98418680c5069a 0x361b785910c9e 0x10c16086990235) (w 0x1c5c01781ab0912 0x4200bc261061a 0x9fa008c22b0466 0xe8c0d384230a0e))) (q (q (w 0x5c02480110032 0xb54062834d001a 0x2c0308261061a 0x193c2f28009007e) (w 0xd4029836f0b22 0x19c04680030002 0x2c03082a70ac6 0xc00485e5011a)) (q (w 0xaa005c0030b02 0x8d4041827f08f6 0x37429081050ac6 0x124422c84d5104a) (w 0xd34000826101f6 0x4fc062807500a6 0x2401f82c700d2 0x2c3148389011a))))) (q (q (q (q (w 0x160400185e5006a 0x27439140018006 0x9d4013400981aa 0x22005c4030126) (w 0x25a004c4030046 0xdc0eb80bf0072 0x240a6820103fa 0x100c04980250142)) (q (w 0x26c03b40098016 0x17c075400d8042 0x1dbc39f86f48023 0x158c1a380110c52) (w 0x2fc06a80b100fa 0x2bc12d813d029a 0x7c00586450c02 0xd4c0048061061a))) (q (q (w 0x1702008c00706de 0x2342a1801100b2 0x5e13c80010006 0x12c405786d30fdd) (w 0x18a409786f50176 0x26c2b18347002e 0x19142a18011014e 0x234186801f0016)) (q (w 0x4001800900c2 0x1c13c836f06a6 0x2fc0a6800c8023 0x100c049825b0402) (w 0x5ac0b140178016 0x7f413981d7017e 0x100c049814d00aa 0x1914046812f0c52)))) (q (q (q (w 0xd4c000800900c2 0x1c001827906de 0x75c06781768033 0x34061807b017e) (w 0x5c00c828301aa 0x30406c800b0136 0x4400180010b02 0x3c415f4017811a)) (q (w 0x160406080170ac6 0x4406c801f0b22 0x4001800900c2 0x23413c836f06a6) (w 0x1940264017800e 0x1c4c19b824d059a 0x193c06080df01da 0xc341b785910c2e))) (q (q (w 0x3dc07a84b10cc2 0xd1c12084bb08c6 0x364078801f0ac6 0x8d400982d50b02) (w 0x34c0068563003e 0x1840058017000a 0xd4c00080030012 0x44046827906de)) (q (w 0xa7c00e4013800e 0x4c3148389058e 0x90425884b70942 0x14069800d0ac6) (w 0x1840468011002e 0x19141a6800b0012 0x40f680030c2e 0x1c13c836f06a6)))))) (q (q (q (w 0x10c40cf804a8003 0x2740558401077a 0x9e42a181030156 0x1600180010c96) (w 0x160412782610201 0x543d983bd0372 0x179400280d9007e 0xc04680010c96)) (q (w 0x2602f82ea800b 0x119406880a50ac5 0x67c004862905ae 0x13c06582610542) (w 0x19141de815d0b02 0x17941ff864b0802 0x1409a80010c66 0x1c0018543011a))) (q (q (w 0x10c175824e8013 0xa6c0ae81b90202 0x2401f83bd0f66 0x192c0468005026a) (w 0x1c00080030bca 0xc007864a800b 0x11c2000c001000a 0xa40188285017e)) (q (w 0xc2fd82f1036a 0x100c01640058002 0x400185fb000a 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h44 h58 h64 h80 h81 h92 h111 h112 h116 h120 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u109 := (R u127 (R u112 (R u111 Z2411 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2414 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2416 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2418 111) 112) 127)
  have u48 := (R u112 Z2435 112)
  have u110 := (R u112 (R u111 (R u80 Z2465 80) 111) 112)
  have u108 := (R u112 (R u111 (R u80 Z2468 80) 111) 112)
  have u104 := (R u112 (R u111 (R u80 Z2470 80) 111) 112)
  have u128 := (R u112 (R u111 (R u80 Z2471 80) 111) 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R (R (R (R (R Z3104 u92 92) u108 108) u116 116) u122 122) u128 128)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720569 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z1391 u92 92),(R u127 (R u121 Z3036 121) 127),Z4080⟩,⟨Z459,(R u80 Z1635 80),Z3566,Z459⟩,⟨(R u80 Z815 80),(R (R Z1957 u104 104) u110 110),Z3866,(R u80 Z815 80)⟩,⟨(R u85 Z1103 85),(R Z2644 u116 116),(R (R Z3978 u79 79) u124 124),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1482 85),(R u64 Z3174 64),(R Z4104 u107 107)⟩,⟨Z492,Z1727,Z3656,Z492⟩,⟨(R Z904 u20 20),(R (R Z2141 u44 44) u58 58),(R Z3915 u124 124),(R Z904 u20 20)⟩,⟨(R u85 Z1171 85),Z2770,(R Z4018 u20 20),(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1533,Z3323,Z4141⟩,⟨Z519,Z1765,Z3719,Z519⟩,⟨Z956,Z2336,Z3935,Z956⟩,⟨(R u57 Z1242 57),(R u127 (R u120 Z2841 120) 127),Z4037,(R u57 Z1242 57)⟩⟩,⟨⟨Z189,Z1559,Z3454,Z189⟩,⟨(R (R Z590 u16 16) u44 44),Z1848,Z3789,(R (R Z590 u16 16) u44 44)⟩,⟨Z1027,(R Z2566 u58 58),Z3955,Z1027⟩,⟨Z1331,(R (R u57 Z2929 57) u58 58),Z4058,Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1397,(R (R Z3076 u44 44) u58 58),(R Z4084 u107 107)⟩,⟨Z470,(R u37 (R u1 Z1666 1) 37),Z3574,Z470⟩,⟨(R u112 (R u80 Z821 80) 112),(R (R Z2035 u48 48) u56 56),Z3875,(R u112 (R u80 Z821 80) 112)⟩,⟨(R u85 Z1109 85),Z2650,Z3985,(R u85 Z1109 85)⟩⟩,⟨⟨Z87,Z1500,(R (R (R Z3207 u110 110) u122 122) u128 128),(R Z4111 u124 124)⟩,⟨Z500,Z1749,Z3665,Z500⟩,⟨Z922,(R (R (R Z2166 u108 108) u110 110) u122 122),(R Z3922 u20 20),Z922⟩,⟨(R (R Z1205 u20 20) u56 56),(R u120 Z2791 120),(R Z4022 u20 20),(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨Z156,Z1539,Z3331,Z4148⟩,⟨Z528,Z1774,Z3742,Z528⟩,⟨Z968,(R Z2353 u48 48),Z3941,Z968⟩,⟨(R u121 Z1265 121),(R (R u120 (R Z2909 u104 104) 120) u128 128),Z4042,(R u121 Z1265 121)⟩⟩,⟨⟨(R Z297 u69 69),Z1580,Z3488,(R Z297 u69 69)⟩,⟨(R u80 Z602 80),(R (R (R Z1869 u104 104) u108 108) u116 116),Z3820,(R u80 Z602 80)⟩,⟨(R (R Z1039 u92 92) u116 116),(R (R Z2591 u116 116) u122 122),(R (R Z3963 u20 20) u79 79),(R (R Z1039 u92 92) u116 116)⟩,⟨(R Z1339 u122 122),(R u121 Z2939 121),Z4065,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1404,(R u121 Z3138 121),Z4090⟩,⟨Z474,(R u101 (R u65 Z1692 65) 101),Z3614,Z474⟩,⟨(R u21 (R u1 Z836 1) 21),(R u57 Z2076 57),Z3892,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1130 21),(R u37 (R u21 Z2716 21) 37),Z3995,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z100 1),Z1513,(R (R u127 Z3259 127) u128 128),Z4119⟩,⟨Z504,Z1753,Z3707,Z504⟩,⟨Z927,(R (R Z2191 u44 44) u47 47),Z3926,Z927⟩,⟨Z1219,(R u120 Z2795 120),(R Z4027 u20 20),Z1219⟩⟩,⟨⟨Z175,Z1544,Z3352,(R Z4157 u124 124)⟩,⟨Z541,(R (R Z1813 u103 103) u107 107),Z3765,Z541⟩,⟨Z972,(R u121 Z2516 121),Z3946,Z972⟩,⟨(R u121 Z1277 121),(R u57 Z2921 57),Z4048,(R u121 Z1277 121)⟩⟩,⟨⟨(R u1 Z408 1),(R u127 Z1588 127),Z3505,(R u1 Z408 1)⟩,⟨Z671,(R u37 (R Z1888 u5 5) 37),Z3833,Z671⟩,⟨(R u85 Z1060 85),Z2604,(R Z3967 u79 79),(R u85 Z1060 85)⟩,⟨Z1362,(R u121 Z2943 121),(R Z4069 u107 107),Z1362⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1413,(R u64 Z3162 64),(R Z4098 u124 124)⟩,⟨Z480,Z1712,Z3632,Z480⟩,⟨Z883,Z2117,Z3902,Z883⟩,⟨(R u85 Z1157 85),(R u101 (R u85 Z2742 85) 101),Z4006,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1519,Z3318,(R Z4126 u107 107)⟩,⟨Z510,Z1758,Z3713,Z510⟩,⟨(R Z932 u81 81),(R (R Z2195 u44 44) u47 47),(R Z3930 u107 107),(R Z932 u81 81)⟩,⟨(R u120 Z1226 120),Z2806,(R Z4032 u20 20),(R u120 Z1226 120)⟩⟩,⟨⟨Z182,Z1550,Z3432,Z182⟩,⟨Z565,Z1834,Z3780,Z565⟩,⟨(R Z985 u81 81),Z2557,Z3950,(R Z985 u81 81)⟩,⟨(R Z1311 u58 58),(R u57 Z2925 57),Z4053,(R Z1311 u58 58)⟩⟩,⟨⟨(R u65 Z441 65),Z1606,Z3525,(R u65 Z441 65)⟩,⟨(R u80 Z709 80),Z1905,Z3859,(R u80 Z709 80)⟩,⟨(R u21 Z1077 21),Z2619,(R (R Z3971 u79 79) u107 107),(R u21 Z1077 21)⟩,⟨Z1384,(R u57 Z3002 57),Z4074,Z1384⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1392 u92 92),(R u127 (R u121 Z3038 121) 127),Z4081⟩,⟨Z460,(R u80 Z1646 80),Z3569,Z460⟩,⟨(R u112 (R u80 Z816 80) 112),(R u37 Z1959 37),Z3868,(R u112 (R u80 Z816 80) 112)⟩,⟨(R u85 Z1104 85),(R Z2645 u116 116),(R Z3979 u79 79),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1487 85),(R Z3183 u58 58),Z4106⟩,⟨Z495,Z1728,Z3658,Z495⟩,⟨(R Z906 u20 20),(R Z2142 u58 58),Z3918,(R Z906 u20 20)⟩,⟨Z1182,Z2771,(R Z4019 u20 20),Z1182⟩⟩,⟨⟨Z141,Z1536,Z3325,Z4143⟩,⟨Z521,Z1770,Z3721,Z521⟩,⟨(R Z957 u20 20),Z2346,(R Z3937 u124 124),(R Z957 u20 20)⟩,⟨(R u57 Z1245 57),(R u127 Z2850 127),Z4038,(R u57 Z1245 57)⟩⟩,⟨⟨Z258,Z1561,Z3458,Z258⟩,⟨(R (R Z591 u16 16) u44 44),(R (R (R Z1865 u104 104) u108 108) u116 116),Z3791,(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1036 u92 92),(R Z2567 u58 58),(R Z3958 u124 124),(R Z1036 u92 92)⟩,⟨(R (R Z1336 u92 92) u122 122),(R u121 Z2935 121),Z4059,(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1398,(R u57 Z3112 57),Z4087⟩,⟨Z471,(R u37 (R u1 Z1672 1) 37),Z3578,Z471⟩,⟨(R u112 (R u80 Z822 80) 112),Z2064,Z3876,(R u112 (R u80 Z822 80) 112)⟩,⟨(R u85 Z1110 85),Z2655,Z3987,(R u85 Z1110 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1504,(R (R (R Z3210 u110 110) u122 122) u128 128),Z4112⟩,⟨Z501,Z1750,Z3668,Z501⟩,⟨Z923,(R (R Z2167 u108 108) u122 122),Z3923,Z923⟩,⟨Z1213,(R u120 Z2792 120),(R Z4023 u20 20),Z1213⟩⟩,⟨⟨Z159,Z1541,Z3339,(R Z4151 u124 124)⟩,⟨Z531,Z1782,Z3746,Z531⟩,⟨Z969,Z2488,(R Z3943 u20 20),Z969⟩,⟨(R u121 Z1268 121),(R (R u120 (R (R Z2910 u104 104) u116 116) 120) u128 128),Z4043,(R u121 Z1268 121)⟩⟩,⟨⟨(R (R (R Z352 u69 69) u79 79) u103 103),(R u127 Z1583 127),Z3495,(R (R (R Z352 u69 69) u79 79) u103 103)⟩,⟨(R (R Z615 u92 92) u108 108),(R (R (R Z1870 u104 104) u108 108) u116 116),Z3823,(R (R Z615 u92 92) u108 108)⟩,⟨(R (R Z1040 u92 92) u116 116),(R Z2592 u122 122),(R Z3964 u79 79),(R (R Z1040 u92 92) u116 116)⟩,⟨(R (R Z1340 u92 92) u122 122),(R u121 Z2940 121),Z4066,(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨Z35,Z1406,(R u127 (R u121 Z3144 121) 127),Z4092⟩,⟨Z475,(R u101 (R u65 Z1698 65) 101),Z3615,Z475⟩,⟨(R u21 (R u1 Z842 1) 21),(R u57 Z2080 57),Z3896,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1140 21),(R u37 (R u21 Z2719 21) 37),(R Z3997 u107 107),(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1515,(R u64 Z3277 64),(R Z4121 u124 124)⟩,⟨Z505,Z1754,Z3708,Z505⟩,⟨Z928,(R (R Z2192 u44 44) u47 47),Z3927,Z928⟩,⟨Z1220,Z2796,(R Z4028 u20 20),Z1220⟩⟩,⟨⟨Z176,Z1545,Z3399,Z4158⟩,⟨Z546,(R (R Z1817 u103 103) u107 107),Z3773,Z546⟩,⟨Z979,(R Z2537 u81 81),Z3947,Z979⟩,⟨Z1288,(R u57 Z2922 57),Z4050,Z1288⟩⟩,⟨⟨(R u1 Z411 1),(R u127 Z1592 127),Z3517,(R u1 Z411 1)⟩,⟨Z678,(R u101 Z1890 101),Z3835,Z678⟩,⟨(R u85 Z1062 85),Z2615,(R Z3968 u79 79),(R u85 Z1062 85)⟩,⟨Z1364,(R u121 Z2944 121),Z4071,Z1364⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1456 21),Z3166,Z4099⟩,⟨Z488,Z1723,Z3635,Z488⟩,⟨Z901,Z2135,Z3903,Z901⟩,⟨(R u85 Z1166 85),(R u101 (R u85 Z2745 85) 101),(R Z4011 u124 124),(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1527,Z3319,(R Z4128 u107 107)⟩,⟨Z512,Z1760,Z3715,Z512⟩,⟨(R Z934 u81 81),(R Z2196 u47 47),Z3932,(R Z934 u81 81)⟩,⟨(R u120 Z1227 120),(R (R Z2830 u56 56) u63 63),Z4034,(R u120 Z1227 120)⟩⟩,⟨⟨Z183,Z1551,Z3433,Z183⟩,⟨(R (R Z587 u16 16) u44 44),(R Z1839 u44 44),Z3782,(R (R Z587 u16 16) u44 44)⟩,⟨(R Z988 u81 81),(R Z2562 u58 58),(R Z3951 u107 107),(R Z988 u81 81)⟩,⟨(R Z1312 u58 58),(R u57 Z2926 57),Z4054,(R Z1312 u58 58)⟩⟩,⟨⟨(R u65 Z443 65),(R u64 Z1610 64),Z3550,(R u65 Z443 65)⟩,⟨(R Z722 u110 110),(R u37 Z1910 37),Z3861,(R Z722 u110 110)⟩,⟨(R u21 Z1080 21),Z2639,(R Z3973 u79 79),(R u21 Z1080 21)⟩,⟨(R Z1388 u92 92),(R u57 Z3003 57),(R Z4076 u124 124),(R Z1388 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1393,(R u121 Z3040 121),Z4082⟩,⟨Z463,(R (R Z1654 u92 92) u128 128),Z3570,Z463⟩,⟨(R u112 (R u80 Z818 80) 112),(R u37 Z1961 37),Z3872,(R u112 (R u80 Z818 80) 112)⟩,⟨(R u85 Z1106 85),Z2646,(R Z3981 u20 20),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1488 85),(R (R (R Z3205 u110 110) u122 122) u128 128),Z4107⟩,⟨Z497,Z1729,Z3661,Z497⟩,⟨Z920,(R (R Z2143 u44 44) u58 58),(R Z3919 u79 79),Z920⟩,⟨Z1190,(R Z2777 u56 56),(R Z4020 u20 20),Z1190⟩⟩,⟨⟨Z150,Z1537,Z3327,(R Z4145 u124 124)⟩,⟨Z522,Z1771,Z3722,Z522⟩,⟨(R Z959 u20 20),Z2347,Z3938,(R Z959 u20 20)⟩,⟨(R u57 Z1248 57),(R (R u120 (R (R Z2906 u104 104) u116 116) 120) u128 128),Z4039,(R u57 Z1248 57)⟩⟩,⟨⟨Z262,Z1565,Z3463,Z262⟩,⟨(R u80 Z592 80),(R (R Z1866 u104 104) u108 108),Z3792,(R u80 Z592 80)⟩,⟨(R (R Z1037 u92 92) u116 116),(R (R Z2588 u116 116) u122 122),Z3959,(R (R Z1037 u92 92) u116 116)⟩,⟨(R (R Z1337 u92 92) u122 122),(R u121 Z2937 121),(R Z4062 u124 124),(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1400,(R Z3129 u63 63),Z4088⟩,⟨Z472,(R u37 (R u1 Z1677 1) 37),Z3579,Z472⟩,⟨(R u112 (R u80 Z823 80) 112),(R u57 Z2067 57),Z3878,(R u112 (R u80 Z823 80) 112)⟩,⟨(R u85 Z1111 85),Z2661,Z3990,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1511,(R u127 (R u111 Z3254 111) 127),(R Z4114 u107 107)⟩,⟨Z502,Z1751,Z3670,Z502⟩,⟨Z924,(R (R Z2168 u110 110) u122 122),Z3924,Z924⟩,⟨(R u120 Z1215 120),(R u120 Z2793 120),(R (R Z4024 u20 20) u107 107),(R u120 Z1215 120)⟩⟩,⟨⟨(R Z164 u20 20),Z1542,Z3341,Z4152⟩,⟨Z532,Z1785,Z3756,Z532⟩,⟨Z970,(R u57 Z2490 57),Z3944,Z970⟩,⟨(R u121 Z1271 121),(R (R u120 (R (R Z2911 u104 104) u116 116) 120) u128 128),Z4044,(R u121 Z1271 121)⟩⟩,⟨⟨(R Z378 u16 16),Z1584,Z3496,(R Z378 u16 16)⟩,⟨Z619,(R u37 Z1874 37),Z3825,Z619⟩,⟨(R (R Z1041 u92 92) u116 116),(R (R Z2593 u116 116) u122 122),(R Z3965 u79 79),(R (R Z1041 u92 92) u116 116)⟩,⟨Z1341,(R u121 Z2941 121),Z4067,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1407,Z3158,Z4093⟩,⟨Z477,(R u101 (R u65 Z1703 65) 101),Z3619,Z477⟩,⟨(R u21 (R u1 Z847 1) 21),(R u121 Z2100 121),(R Z3900 u20 20),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1142 21),(R u37 (R u21 Z2720 21) 37),Z4001,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1516,(R u64 (R (R (R Z3288 u48 48) u56 56) u63 63) 64),Z4122⟩,⟨Z506,Z1755,Z3710,Z506⟩,⟨Z929,(R (R Z2193 u44 44) u47 47),Z3928,Z929⟩,⟨(R u120 Z1221 120),Z2797,(R Z4029 u20 20),(R u120 Z1221 120)⟩⟩,⟨⟨Z177,Z1546,Z3412,(R Z4165 u124 124)⟩,⟨(R (R Z560 u79 79) u107 107),Z1818,Z3775,(R (R Z560 u79 79) u107 107)⟩,⟨Z980,Z2541,Z3948,Z980⟩,⟨Z1296,(R u57 Z2923 57),Z4051,Z1296⟩⟩,⟨⟨(R u1 Z417 1),(R u127 Z1597 127),Z3521,(R u1 Z417 1)⟩,⟨(R Z694 u16 16),(R u101 Z1892 101),Z3854,(R Z694 u16 16)⟩,⟨(R u85 Z1066 85),Z2616,(R Z3969 u79 79),(R u85 Z1066 85)⟩,⟨Z1365,(R (R u121 Z2945 121) u122 122),Z4072,Z1365⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1475 85),Z3168,Z4100⟩,⟨Z489,Z1724,Z3637,Z489⟩,⟨Z902,(R (R Z2138 u44 44) u58 58),Z3906,Z902⟩,⟨(R u85 Z1168 85),(R u101 (R u85 Z2746 85) 101),Z4013,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1530,Z3321,(R (R Z4130 u107 107) u124 124)⟩,⟨Z516,Z1761,Z3716,Z516⟩,⟨Z936,(R u37 Z2284 37),Z3933,Z936⟩,⟨Z1235,(R u127 (R u120 Z2837 120) 127),Z4035,Z1235⟩⟩,⟨⟨Z186,Z1553,Z3437,Z186⟩,⟨(R (R Z588 u16 16) u44 44),(R Z1842 u44 44),Z3784,(R (R Z588 u16 16) u44 44)⟩,⟨Z1016,(R Z2563 u58 58),Z3953,Z1016⟩,⟨(R Z1313 u58 58),(R u57 Z2927 57),(R Z4055 u107 107),(R Z1313 u58 58)⟩⟩,⟨⟨(R u65 Z447 65),(R u64 Z1613 64),Z3563,(R u65 Z447 65)⟩,⟨(R (R Z747 u16 16) u47 47),(R u101 Z1937 101),Z3863,(R (R Z747 u16 16) u47 47)⟩,⟨(R u21 Z1081 21),(R Z2641 u116 116),(R Z3974 u79 79),(R u21 Z1081 21)⟩,⟨(R Z1389 u92 92),(R u57 Z3013 57),Z4077,(R Z1389 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1395,(R u64 Z3070 64),(R Z4083 u107 107)⟩,⟨Z466,Z1659,Z3572,Z466⟩,⟨(R u112 (R u80 Z819 80) 112),(R u37 Z1971 37),Z3874,(R u112 (R u80 Z819 80) 112)⟩,⟨(R u85 Z1107 85),Z2649,Z3983,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1496,(R (R Z3206 u122 122) u128 128),Z4108⟩,⟨Z499,Z1735,Z3663,Z499⟩,⟨Z921,(R (R (R Z2164 u108 108) u110 110) u122 122),Z3920,Z921⟩,⟨Z1196,(R u120 Z2790 120),(R Z4021 u20 20),Z1196⟩⟩,⟨⟨Z152,Z1538,Z3328,Z4146⟩,⟨Z525,Z1773,Z3724,Z525⟩,⟨Z967,Z2348,(R Z3940 u79 79),Z967⟩,⟨(R u57 Z1251 57),(R (R u120 (R Z2907 u116 116) 120) u128 128),(R Z4040 u107 107),(R u57 Z1251 57)⟩⟩,⟨⟨(R Z294 u69 69),Z1570,Z3467,(R Z294 u69 69)⟩,⟨(R u80 Z596 80),(R (R Z1867 u104 104) u116 116),Z3817,(R u80 Z596 80)⟩,⟨(R Z1038 u116 116),(R (R Z2589 u116 116) u122 122),(R Z3961 u79 79),(R Z1038 u116 116)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u121 Z2938 121),Z4063,(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1401,(R u127 (R u121 Z3132 121) 127),Z4089⟩,⟨Z473,(R u37 (R u1 Z1678 1) 37),Z3613,Z473⟩,⟨(R u80 (R Z824 u79 79) 80),(R u57 Z2074 57),Z3881,(R u80 (R Z824 u79 79) 80)⟩,⟨(R u85 Z1112 85),(R u37 (R u21 Z2710 21) 37),Z3993,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1512,(R u127 (R u111 Z3257 111) 127),Z4117⟩,⟨Z503,Z1752,Z3694,Z503⟩,⟨Z925,(R (R (R Z2169 u108 108) u110 110) u122 122),Z3925,Z925⟩,⟨(R u120 Z1217 120),(R u120 Z2794 120),(R Z4026 u20 20),(R u120 Z1217 120)⟩⟩,⟨⟨(R Z165 u20 20),Z1543,Z3351,(R Z4156 u124 124)⟩,⟨Z533,Z1801,Z3763,Z533⟩,⟨Z971,Z2511,Z3945,Z971⟩,⟨(R u121 Z1274 121),(R u57 Z2920 57),(R Z4047 u124 124),(R u121 Z1274 121)⟩⟩,⟨⟨(R Z402 u104 104),(R u127 Z1586 127),Z3500,(R Z402 u104 104)⟩,⟨Z622,(R u37 Z1878 37),Z3830,Z622⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2594,(R Z3966 u79 79),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1349,(R u121 Z2942 121),Z4068,Z1349⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1410,(R u64 Z3161 64),(R Z4097 u124 124)⟩,⟨Z478,(R u101 (R u65 Z1704 65) 101),Z3620,Z478⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z2112 u107 107) u109 109),Z3901,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1156 85),(R u101 (R u85 Z2736 85) 101),Z4003,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1517,Z3317,(R Z4125 u107 107)⟩,⟨Z507,Z1756,Z3712,Z507⟩,⟨(R Z930 u81 81),(R Z2194 u44 44),Z3929,(R Z930 u81 81)⟩,⟨(R u120 Z1223 120),Z2804,(R (R Z4031 u20 20) u124 124),(R u120 Z1223 120)⟩⟩,⟨⟨Z181,Z1547,Z3427,Z181⟩,⟨(R (R Z564 u79 79) u107 107),Z1828,Z3776,(R (R Z564 u79 79) u107 107)⟩,⟨Z982,Z2551,Z3949,Z982⟩,⟨(R Z1310 u58 58),(R u57 Z2924 57),Z4052,(R Z1310 u58 58)⟩⟩,⟨⟨(R u65 Z434 65),(R Z1600 u79 79),Z3524,(R u65 Z434 65)⟩,⟨(R Z697 u16 16),(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u109 109),Z3858,(R Z697 u16 16)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2618,(R Z3970 u79 79),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1366,(R u57 Z3001 57),Z4073,Z1366⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1481 85),(R u64 Z3172 64),Z4103⟩,⟨Z491,Z1726,Z3652,Z491⟩,⟨Z903,(R (R Z2140 u44 44) u58 58),(R Z3908 u107 107),Z903⟩,⟨(R u85 Z1170 85),Z2753,(R Z4017 u20 20),(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1532,Z3322,(R Z4131 u107 107)⟩,⟨Z518,Z1763,Z3718,Z518⟩,⟨Z954,Z2335,Z3934,Z954⟩,⟨(R u57 Z1239 57),(R u120 Z2839 120),Z4036,(R u57 Z1239 57)⟩⟩,⟨⟨Z187,Z1556,Z3439,Z187⟩,⟨(R Z589 u44 44),(R Z1843 u44 44),Z3786,(R Z589 u44 44)⟩,⟨Z1021,(R Z2565 u58 58),Z3954,Z1021⟩,⟨(R Z1314 u58 58),(R u57 Z2928 57),Z4057,(R Z1314 u58 58)⟩⟩,⟨⟨Z455,(R Z1627 u16 16),Z3564,Z455⟩,⟨(R (R Z749 u16 16) u47 47),(R u101 Z1941 101),Z3864,(R (R Z749 u16 16) u47 47)⟩,⟨(R u21 Z1083 21),(R Z2642 u116 116),(R Z3975 u79 79),(R u21 Z1083 21)⟩,⟨(R Z1390 u92 92),(R u57 Z3015 57),Z4079,(R Z1390 u92 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
