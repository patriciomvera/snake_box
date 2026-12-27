import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2751470 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11274616867) (lf 57349) (lf 57349)) (lf 88859811084653856798556166) (lf 1925339) (lf 1024053)) (node (node (lf 6198790635083801870468) (lf 876611) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906218149) (lf 1540282755446259734) (lf 3227913)) (node (lf 99516339658901) (lf 846777897163571364) (lf 15101321435) (lf 3547567)) (node (lf 10478164980977407000588) (lf 4228341791) (lf 68727060930637) (lf 85771570872336))) (node (node (node (lf 2483101701) (lf 100066832859176) (lf 2483101701) (lf 2483101701)) (lf 1384489) (lf 5436465223) (lf 1711436585126035516)) (node (node (lf 927837190414786694) (lf 138552693194836) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819243183) (lf 1745049) (lf 3293467)) (node (lf 30238247673863) (lf 855785096552530070) (lf 193520556802128) (lf 3391829)) (node (lf 10551960982613777367054) (lf 21475328048) (lf 62129856897103) (lf 86871619387416))) (node (node (node (lf 2617319431) (lf 116560312827956) (lf 2617319431) (lf 2617319431)) (lf 101716705222793) (lf 62128917192781) (lf 16040845503)) (node (node (lf 7674638256168252833928) (lf 126459138850916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7583703085) (lf 53332555817045) (lf 3424553)) (node (lf 118208171532423) (lf 1116994424628641944) (lf 1612349146718330950) (lf 3408231)) (node (lf 1008894837687255184) (lf 125908377247941) (lf 62129856716849) (lf 138548666662936))) (node (node (node (lf 13745036271623) (lf 126456051843126) (lf 13745036271623) (lf 13745036271623)) (lf 1925307) (lf 8043744303020015894674) (lf 3187075)) (node (node (lf 46731190509587) (lf 16913358972) (lf 46731190509587) (lf 46731190509587)) (lf 12550840499) (lf 139103322218701) (lf 3408183)) (node (lf 10404369013426501148690) (lf 4094074909) (lf 62129454243881) (lf 3375481)) (node (lf 125906229502117) (lf 8486466157489704943750) (lf 9445818464107209818288) (lf 138548935098396)))) (node (node (node (node (lf 286727) (lf 1597475) (lf 286727) (lf 286727)) (lf 127005338443943) (lf 7315529805) (lf 2039929)) (node (node (lf 95118293082253) (lf 16643981379) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488437388) (lf 999917328870719638) (lf 3293455)) (node (lf 99516339626117) (lf 846777897163456660) (lf 14967070935) (lf 3227975)) (node (lf 88521223397525) (lf 11732412989545260630046) (lf 139104396091621) (lf 98965710602256))) (node (node (node (lf 4630814725) (lf 117659019165736) (lf 4630814725) (lf 4630814725)) (lf 57727112224777) (lf 7449862223) (lf 141304224653501)) (node (node (lf 10035389090457605750796) (lf 14362173526) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 16040452263) (lf 1117015867253227672) (lf 3522845)) (node (lf 47832447049751) (lf 101717107974313) (lf 1876069) (lf 3539287)) (node (lf 122606352326807) (lf 1614019) (lf 16175194343) (lf 100065759117336))) (node (node (node (lf 4764917767) (lf 126455917625396) (lf 4764917767) (lf 4764917767)) (lf 828755251310133384) (lf 12396716465226540220432) (lf 140753462083774)) (node (node (lf 1234000593027235859) (lf 136354743648356) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 7583703057) (lf 68725987057749) (lf 3162411)) (node (lf 7896026205551489900690) (lf 12819341499) (lf 1612349146650951718) (lf 3178861)) (node (lf 29140078370853) (lf 1630279) (lf 13577312605488510795824) (lf 98966515908636))) (node (node (node (lf 9739988966106397196292) (lf 136351656640566) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4094042157) (lf 14295916741) (lf 3260675)) (node (lf 29138736029701) (lf 12550824083) (lf 139103053717661) (lf 3277117)) (node (lf 120409073885339) (lf 95509714816837451367415836) (lf 66527500738601) (lf 3473785)) (node (lf 1026915284316102788) (lf 1712325) (lf 2056403) (lf 100066161770526)))) (node (node (node (node (lf 1597573) (lf 15301640227) (lf 1597573) (lf 1597573)) (lf 100617059360903) (lf 7315496973) (lf 2072827)) (node (node (lf 9961593105864873598982) (lf 117661971955796) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3288719375) (lf 16711950551) (lf 3178773)) (node (lf 7822122132367603810436) (lf 170428463505446) (lf 122609976598687) (lf 3195211)) (node (lf 6936696433977169445004) (lf 105015642808479) (lf 139104396091565) (lf 117657408552976))) (node (node (node (lf 11074084997) (lf 11275165736) (lf 11074084997) (lf 11074084997)) (lf 10920940888539839889416) (lf 16040714439) (lf 1153060609606910140)) (node (node (lf 97317584773263) (lf 138552827412566) (lf 97317584773263) (lf 97317584773263)) (lf 8781505959783715618958) (lf 6376087579) (lf 3227941)) (node (lf 87421443301511) (lf 136901614297257) (lf 129757741859012) (lf 3375457)) (node (lf 8191210140627843104910) (lf 1613893) (lf 16175194287) (lf 117657945423896))) (node (node (node (lf 13355786375) (lf 136351522422836) (lf 13355786375) (lf 13355786375)) (lf 876589) (lf 14027432081) (lf 17249050849)) (node (node (lf 10403111059) (lf 131956831289446) (lf 10403111059) (lf 10403111059)) (lf 132503030849681) (lf 68725987057693) (lf 3309867)) (node (lf 153933305790484) (lf 12819325107) (lf 130857387704486) (lf 3309935)) (node (lf 55528088969221) (lf 14430101703) (lf 132507192107217) (lf 116558702215196))) (node (node (node (lf 11342520455) (lf 14362001475) (lf 11342520455) (lf 11342520455)) (lf 4094009357) (lf 14832803989) (lf 3350935)) (node (lf 46732801187861) (lf 4094074901) (lf 1826911) (lf 3326271)) (node (lf 981886983818403986) (lf 103915996946589) (lf 1941739) (lf 3219847)) (node (lf 56628003282983) (lf 12175328519692063703106) (lf 1728691) (lf 117658348077086)))) (node (node (node (node (lf 106662426886276) (lf 16107044899) (lf 106662426886276) (lf 106662426886276)) (lf 819750800968704134) (lf 15906611405) (lf 2056379)) (node (node (lf 113810124972175) (lf 14227955796) (lf 113810124972175) (lf 113810124972175)) (lf 4228243471) (lf 1843413) (lf 3424537)) (node (lf 47830433718291) (lf 101717107957927) (lf 1843297) (lf 3342667)) (node (lf 8117414155484147122316) (lf 860289795624386718) (lf 139104127393965) (lf 131951059927056))) (node (node (node (lf 13221666949) (lf 138549740404776) (lf 13221666949) (lf 13221666949)) (lf 101716168335525) (lf 16040714383) (lf 17248936159)) (node (node (lf 7674566190327676371080) (lf 15772418144) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288719377) (lf 16846151899) (lf 3227943)) (node (lf 100615985488019) (lf 136901614280857) (lf 129757741613220) (lf 3490145)) (node (lf 88521357631633) (lf 15369609413) (lf 131407143362735) (lf 10201423896))) (node (node (node (lf 13355901063) (lf 116560447045686) (lf 13355901063) (lf 13355901063)) (lf 1532077) (lf 14295916691) (lf 141304224751857)) (node (node (lf 1220629) (lf 16108052592) (lf 1220629) (lf 1220629)) (lf 797232803100295312) (lf 139103053766869) (lf 3391797)) (node (lf 6789122479188201341064) (lf 4094124085) (lf 62129454243941) (lf 3457393)) (node (lf 125905692598437) (lf 14430036103) (lf 132507057660081) (lf 126454307012636))) (node (node (node (lf 92919001391241) (lf 15301640259) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 52232641372183) (lf 3547567)) (node (lf 99516071190675) (lf 103916265447589) (lf 53332690001951) (lf 3440961)) (node (lf 51129237020685) (lf 851282596235411612) (lf 1941613) (lf 3506557)) (node (lf 30239724199943) (lf 1925325) (lf 991317) (lf 10604077086))))) (node (node (node (node (node (lf 155653) (lf 12080021539) (lf 155653) (lf 155653)) (lf 88859811120685952352403462) (lf 1053962173398220994) (lf 827477)) (node (node (lf 9887797121270329483268) (lf 1925187) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12684992653) (lf 1540282755446259734) (lf 3326217)) (node (lf 117108525703317) (lf 846777897163571348) (lf 15101321431) (lf 3178821)) (node (lf 10478164998020038606868) (lf 4228309039) (lf 68727060930605) (lf 86871082516496))) (node (node (node (lf 4630585349) (lf 11274838056) (lf 4630585349) (lf 4630585349)) (lf 22542605918217) (lf 6376005711) (lf 141304224768237)) (node (node (lf 927837191354310790) (lf 123159664394326) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040468655) (lf 2040033) (lf 3326235)) (node (lf 47830433718279) (lf 828762948696850582) (lf 15101321437) (lf 3359063)) (node (lf 88521357615255) (lf 1597507) (lf 62129856897071) (lf 10200834072))) (node (node (node (lf 4764803079) (lf 117659824472116) (lf 4764803079) (lf 4764803079)) (lf 6789194545579406164104) (lf 53331750395921) (lf 140754267521246)) (node (node (lf 1204243) (lf 15301697636) (lf 1204243) (lf 1204243)) (lf 3288670225) (lf 68725987057755) (lf 3457321)) (node (lf 118209782210711) (lf 1116994424494424216) (lf 1612349146718330918) (lf 3424615)) (node (lf 303139) (lf 125907840311429) (lf 62129454063665) (lf 86871887822876))) (node (node (node (lf 22541666164743) (lf 12214689846) (lf 22541666164743) (lf 22541666164743)) (lf 128655344124076) (lf 1744981) (lf 3195139)) (node (node (lf 15944596496389) (lf 136355548954736) (lf 15944596496389) (lf 15944596496389)) (lf 12148170899) (lf 139103322218653) (lf 3473719)) (node (lf 87421711769747) (lf 4094009373) (lf 66527500754985) (lf 3408249)) (node (lf 125905692565637) (lf 1630405) (lf 1153054011731607728) (lf 10603487262)))) (node (node (node (node (lf 9518817198302440767492) (lf 14227767331) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100616656707719) (lf 7315497029) (lf 25233924200)) (node (node (lf 112710479126669) (lf 16644595832) (lf 112710479126669) (lf 112710479126669)) (lf 1433647) (lf 1761493) (lf 3457297)) (node (lf 117108525670533) (lf 1499191) (lf 122610245099679) (lf 3293511)) (node (lf 121506840682651) (lf 105015911309471) (lf 132507057823949) (lf 100065222246416))) (node (node (node (lf 78582687194285503361908741) (lf 123156577386536) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 57727649128457) (lf 14966989007) (lf 141304224522429)) (node (node (lf 10035389090457605750792) (lf 15772336214) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12819226767) (lf 1794139) (lf 3359007)) (node (lf 47832446984199) (lf 101717107974297) (lf 130307497681093) (lf 3277149)) (node (lf 105014032031887) (lf 1630403) (lf 132507192058063) (lf 10201096216))) (node (node (node (lf 4765048839) (lf 12080472116) (lf 4765048839) (lf 4765048839)) (lf 828759099802173576) (lf 16174948559) (lf 137454927200446)) (node (node (lf 10134659219) (lf 138553766936676) (lf 10134659219) (lf 10134659219)) (lf 91882494582086001678942224) (lf 53332555767837) (lf 3195179)) (node (lf 7896026202252887867526) (lf 12685107379) (lf 127008828350631) (lf 3309933)) (node (lf 55528357437477) (lf 56630687948871) (lf 13577312605488242360368) (lf 100066027552796))) (node (node (node (lf 9740061023700435124228) (lf 138550679928886) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7315267629) (lf 14295916693) (lf 3293443)) (node (lf 46730922074117) (lf 837769598330101906) (lf 139103053652125) (lf 3326269)) (node (lf 120407194820755) (lf 103916399665309) (lf 66528037642281) (lf 3506553)) (node (lf 1026919682362613892) (lf 1613961) (lf 2056371) (lf 10603749406)))) (node (node (node (node (lf 1204359) (lf 15435874339) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 14832771277) (lf 16980599003)) (node (node (lf 87420906365063) (lf 123159530176596) (lf 87420906365063) (lf 87420906365063)) (lf 7449485359) (lf 15101255833) (lf 3277077)) (node (lf 1237015) (lf 170428463505430) (lf 14967038111) (lf 3244363)) (node (lf 8117288054694580748428) (lf 12819292335) (lf 139104127590605) (lf 123154966773776))) (node (node (node (lf 13221568645) (lf 15771959336) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331929608) (lf 13893165199) (lf 1153060609606779068)) (node (node (lf 97316510998665) (lf 125359358771296) (lf 97316510998665) (lf 97316510998665)) (lf 1450033) (lf 14967087323) (lf 3309861)) (node (lf 100615985504407) (lf 136901614297241) (lf 129757741858980) (lf 3408225)) (node (lf 8191210140627843072142) (lf 11953940565911115702338) (lf 132507191861423) (lf 123155503644696))) (node (node (node (lf 10134610055) (lf 138550545711156) (lf 10134610055) (lf 10134610055)) (lf 385059) (lf 16175079633) (lf 17249018097)) (node (node (lf 14161207443) (lf 136354877866086) (lf 14161207443) (lf 14161207443)) (lf 97318390276241) (lf 68725718556701) (lf 3326251)) (node (lf 153933305790472) (lf 16845889723) (lf 127008761233574) (lf 3342703)) (node (lf 88255274378863047984037892) (lf 15503843527) (lf 141303419363537) (lf 117658213859356))) (node (node (node (lf 9731907717) (lf 14362894422) (lf 9731907717) (lf 9731907717)) (lf 7315365933) (lf 14295802005) (lf 3482023)) (node (lf 83417800140907063963435012) (lf 1387141674136010772) (lf 53332690034775) (lf 3350935)) (node (lf 981886983952621714) (lf 139100905971885) (lf 1958123) (lf 3375485)) (node (lf 30239321546759) (lf 1695949) (lf 137454121795762) (lf 123155906297886)))) (node (node (node (node (lf 1089541) (lf 16643981347) (lf 1089541) (lf 1089541)) (lf 1035923583082487942) (lf 15906480269) (lf 16846119099)) (node (node (lf 96217938911367) (lf 15772319828) (lf 96217938911367) (lf 96217938911367)) (lf 7449600047) (lf 16711950549) (lf 3473689)) (node (lf 17044108140551) (lf 105015777091751) (lf 53332690051153) (lf 3178833)) (node (lf 8117414157133615890572) (lf 4228358193) (lf 8855504637150434525356) (lf 136349106503696))) (node (node (node (lf 13221798021) (lf 100067638165556) (lf 13221798021) (lf 13221798021)) (lf 101716705222823) (lf 8781650092566125265038) (lf 17248936127)) (node (node (lf 7674638247921714299016) (lf 131956428636256) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7583703087) (lf 14698569883) (lf 3309863)) (node (lf 118208171532435) (lf 136901614182553) (lf 1892455) (lf 3514795)) (node (lf 88521357598865) (lf 15369674949) (lf 16040714415) (lf 15771828248))) (node (node (node (lf 13356032135) (lf 117659958689846) (lf 13356032135) (lf 13356032135)) (lf 1925293) (lf 14698602707) (lf 141304224686305)) (node (node (lf 15944596496403) (lf 16643981419) (lf 15944596496403) (lf 15944596496403)) (lf 1080961229026328744) (lf 121510733455517) (lf 3506485)) (node (lf 1269787) (lf 4094124061) (lf 66527500755045) (lf 3482023)) (node (lf 99517145063557) (lf 15503777927) (lf 1153054011731837136) (lf 10469859356))) (node (node (node (lf 10268844169) (lf 15302418532) (lf 10268844169) (lf 10268844169)) (lf 11879686285) (lf 188022797295686) (lf 3383707)) (node (lf 99516339626131) (lf 103916265447573) (lf 53332689936415) (lf 3473729)) (node (lf 51131384569877) (lf 1135011022429847708) (lf 68727060930661) (lf 3539325)) (node (lf 56628540203047) (lf 1695939) (lf 991285) (lf 131951999451166))))) (node (node (node (node (node (lf 286725) (lf 12214255651) (lf 286725) (lf 286725)) (lf 100617059377319) (lf 1679437) (lf 827445)) (node (node (lf 86321394720901) (lf 16107044931) (lf 86321394720901) (lf 86321394720901)) (lf 15906349229) (lf 14967038151) (lf 3178765)) (node (lf 99516071190661) (lf 828761849185206420) (lf 15101321423) (lf 3195205)) (node (lf 10478164998020038606860) (lf 4228309023) (lf 62129722466349) (lf 9663963152))) (node (node (node (lf 2483134469) (lf 13087604776) (lf 2483134469) (lf 2483134469)) (lf 26940786663433) (lf 7449747535) (lf 141304224768221)) (node (node (lf 26939175854089) (lf 125358687682646) (lf 26939175854089) (lf 26939175854089)) (lf 12819226791) (lf 1843353) (lf 3391773)) (node (lf 47832447000599) (lf 855785096552431766) (lf 15504023779) (lf 3473751)) (node (lf 105014166282395) (lf 565315) (lf 13503521126143666798638) (lf 92369177608216))) (node (node (node (lf 4764852231) (lf 123157382692916) (lf 4764852231) (lf 4764852231)) (lf 828759099802173604) (lf 62128917192721) (lf 140754267521214)) (node (node (lf 1543675923) (lf 15772450916) (lf 1543675923) (lf 1543675923)) (lf 7583703081) (lf 53332555816989) (lf 3506473)) (node (lf 118209782145159) (lf 4228358203) (lf 1612345848116068390) (lf 3457383)) (node (lf 319523) (lf 125908377182341) (lf 13577312605488510992464) (lf 10469269532))) (node (node (node (lf 22541666164741) (lf 15772074038) (lf 22541666164741) (lf 22541666164741)) (lf 1417261) (lf 1531274456545656852) (lf 3227907)) (node (node (lf 29139004497941) (lf 138554572243056) (lf 29139004497941) (lf 29139004497941)) (lf 12550856883) (lf 139103053717709) (lf 3506487)) (node (lf 102815008792731) (lf 8389107757) (lf 66528037642341) (lf 3424633)) (node (lf 125906229436549) (lf 1712327) (lf 1153054011597390000) (lf 92369580261406)))) (node (node (node (node (lf 1106053) (lf 14362001443) (lf 1106053) (lf 1106053)) (lf 127005875314855) (lf 7315628109) (lf 17249018041)) (node (node (lf 112710479093893) (lf 16912449603) (lf 112710479093893) (lf 112710479093893)) (lf 3288719399) (lf 16711868629) (lf 3522833)) (node (lf 117110136348821) (lf 34638307581975) (lf 14967070879) (lf 3342663)) (node (lf 121508719730843) (lf 12819325111) (lf 132507057823917) (lf 9664225296))) (node (node (node (lf 9463472261) (lf 125355600674856) (lf 9463472261) (lf 9463472261)) (lf 10920688686960707141640) (lf 16040730831) (lf 139104127525053)) (node (node (lf 10035389090457605734408) (lf 131955757547606) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 16040583343) (lf 6376104027) (lf 3490079)) (node (lf 87421443301523) (lf 136901614297269) (lf 130307497681061) (lf 3211615)) (node (lf 8191075032088930599054) (lf 1728707) (lf 132507192058031) (lf 13087473688))) (node (node (node (lf 10134560903) (lf 15772057652) (lf 10134560903) (lf 10134560903)) (lf 828759099802157192) (lf 14027448465) (lf 17249050873)) (node (node (lf 10403094675) (lf 15435915366) (lf 10403094675) (lf 10403094675)) (lf 97318524493969) (lf 68725987057741) (lf 3244331)) (node (lf 7896026205551489900678) (lf 12685107355) (lf 131407143297191) (lf 3342701)) (node (lf 29139809902597) (lf 56630687883271) (lf 13577312604388730732592) (lf 10469531676))) (node (node (node (lf 9731907719) (lf 14227767363) (lf 9731907719) (lf 9731907719)) (lf 4094009381) (lf 121510330785941) (lf 3318163)) (node (lf 46732801155093) (lf 1482805) (lf 8265136760400524181660) (lf 3211583)) (node (lf 120409073901723) (lf 139100906021045) (lf 893035) (lf 3539321)) (node (lf 1026919682631049348) (lf 1712265) (lf 1859795) (lf 13087522846)))) (node (node (node (node (lf 1597575) (lf 876579) (lf 1597575) (lf 1597575)) (lf 127005338427527) (lf 15906513101) (lf 16980598971)) (node (node (lf 113809185431687) (lf 125358553464916) (lf 113809185431687) (lf 113809185431687)) (lf 4228243495) (lf 2040023) (lf 3375385)) (node (lf 17044108140563) (lf 170427993604118) (lf 14966972575) (lf 3260747)) (node (lf 8117414157133615939732) (lf 12819292319) (lf 139104127590573) (lf 125353990062096))) (node (node (node (lf 11074117765) (lf 131952670539816) (lf 11074117765) (lf 11074117765)) (lf 10920940892388331913224) (lf 16040845519) (lf 1139548160517701820)) (node (node (lf 97317584773257) (lf 126458870415456) (lf 97317584773257) (lf 97317584773257)) (lf 3288719401) (lf 14832853203) (lf 3326245)) (node (lf 100615582834823) (lf 101716973658265) (lf 125909249589412) (lf 3440993)) (node (lf 8191210140077751713934) (lf 11953940561512599404548) (lf 16040911055) (lf 125354526933016))) (node (node (node (lf 11208351879) (lf 12214362166) (lf 11208351879) (lf 11208351879)) (lf 10994736881380318609442) (lf 16174948497) (lf 17249018081)) (node (node (lf 14161240211) (lf 138553901154406) (lf 14161240211) (lf 14161240211)) (lf 132503030833321) (lf 105181121517887267174711324) (lf 3178801)) (node (lf 153933305774088) (lf 9224227824150620029082) (lf 130857387475110) (lf 3375473)) (node (lf 88255274414894044026257412) (lf 13893165191) (lf 141303419347153) (lf 123155772080156))) (node (node (node (lf 92919001325701) (lf 15033172035) (lf 92919001325701) (lf 92919001325701)) (lf 7315234829) (lf 990909030104334484) (lf 3514795)) (node (lf 83418980840616371454885892) (lf 101716973740197) (lf 53332690034719) (lf 3375425)) (node (lf 1286173) (lf 139100905971869) (lf 1925347) (lf 3391869)) (node (lf 56628540153895) (lf 1679555) (lf 1024121) (lf 125354929586206)))) (node (node (node (node (lf 872488965) (lf 16912449571) (lf 872488965) (lf 872488965)) (lf 1035927981128999046) (lf 8707854109071898083468) (lf 2072701)) (node (node (lf 113811198828687) (lf 131955623329876) (lf 113811198828687) (lf 113811198828687)) (lf 7449468943) (lf 15101239449) (lf 3490073)) (node (lf 30238650343447) (lf 105015642742935) (lf 193520556818524) (lf 3244369)) (node (lf 1302559) (lf 21475344444) (lf 9298240007368015970476) (lf 138548129792016))) (node (node (node (lf 1105927) (lf 12080144436) (lf 1105927) (lf 1105927)) (lf 101716705222821) (lf 1712209) (lf 17248805055)) (node (node (lf 7674638256168252850316) (lf 136354475212896) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288703017) (lf 9224371956933029675162) (lf 3326247)) (node (lf 118209782145171) (lf 833265998702641304) (lf 57731273252903) (lf 3539297)) (node (lf 88521223381137) (lf 14295801989) (lf 8855513644349823500462) (lf 131951596797976))) (node (node (node (lf 7305658333200028598407) (lf 123157516910646) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532079) (lf 14430134419) (lf 1157563659344281824)) (node (node (lf 29138736029715) (lf 16644923512) (lf 29138736029715) (lf 29138736029715)) (lf 1080961229026328720) (lf 139103053766813) (lf 3522869)) (node (lf 50029859676187) (lf 8389107771) (lf 57731273498665) (lf 3539313)) (node (lf 125906229469349) (lf 127007486173319) (lf 1153054011731837104) (lf 131951865233436))) (node (node (node (lf 11342585993) (lf 15435874371) (lf 11342585993) (lf 11342585993)) (lf 15906250925) (lf 188022797295638) (lf 3178761)) (node (lf 117108525670547) (lf 101716973625493) (lf 52232909938719) (lf 3506497)) (node (lf 51131384569869) (lf 1564735) (lf 62129722662989) (lf 3383707)) (node (lf 56628540137479) (lf 1925327) (lf 1024101) (lf 136350046027806))))) (node (node (node (node (node (lf 155655) (lf 548899) (lf 155655) (lf 155655)) (lf 96218610196615) (lf 6241787981) (lf 696373)) (node (node (lf 95117487743109) (lf 16107724912) (lf 95117487743109) (lf 95117487743109)) (lf 15906218125) (lf 14430036119) (lf 3244301)) (node (lf 117110136316053) (lf 846776247694688404) (lf 15101321375) (lf 3227973)) (node (lf 10478164998020038557708) (lf 4228243487) (lf 110016824868412175078228012) (lf 92368640737296))) (node (node (node (lf 2483200005) (lf 116559507521576) (lf 2483200005) (lf 2483200005)) (lf 57727112241161) (lf 6375989319) (lf 141304224653533)) (node (node (lf 44533509398537) (lf 126458199326806) (lf 44533509398537) (lf 44533509398537)) (lf 11745419407) (lf 2039961) (lf 3490077)) (node (lf 47832446984211) (lf 855784546461073558) (lf 1053968771944571074) (lf 3490135)) (node (lf 122606352326811) (lf 581699) (lf 13503516619794991923246) (lf 98966247473176))) (node (node (node (lf 2617434119) (lf 125356405981236) (lf 2617434119) (lf 2617434119)) (lf 792726454291169416) (lf 12396644407632502292496) (lf 140754267390142)) (node (node (lf 1812111379) (lf 131956697071716) (lf 1812111379) (lf 1812111379)) (lf 62125695639569) (lf 53332555767885) (lf 3522857)) (node (lf 7895918115861830975622) (lf 4228341787) (lf 13208364209916567142438) (lf 3539303)) (node (lf 1351717) (lf 8412670172895966150788) (lf 13577312605488510992432) (lf 92369446043676))) (node (node (node (lf 22541666230281) (lf 131953610063926) (lf 22541666230281) (lf 22541666230281)) (lf 3288703013) (lf 14832804051) (lf 3252619)) (node (node (lf 46731190542357) (lf 138555109113976) (lf 46731190542357) (lf 46731190542357)) (lf 12282388627) (lf 121510330736797) (lf 3522871)) (node (lf 120407194837147) (lf 8389107741) (lf 62129454227497) (lf 3449251)) (node (lf 810742502202318980) (lf 1630345) (lf 2056419) (lf 98966650126366)))) (node (node (node (node (lf 1204357) (lf 15033172003) (lf 1204357) (lf 1204357)) (lf 127004935774343) (lf 6241755149) (lf 17181909176)) (node (node (lf 918828892453707908) (lf 16913031292) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228259887) (lf 1843415) (lf 3391763)) (node (lf 117110136283269) (lf 1396149973036613654) (lf 14967038159) (lf 3162443)) (node (lf 121508719763613) (lf 12819325087) (lf 139104396091597) (lf 116557896908816))) (node (node (node (lf 10000343173) (lf 126455112319016) (lf 10000343173) (lf 10000343173)) (lf 10920940892388331929636) (lf 14966972615) (lf 1153060609606910172)) (node (node (lf 88520417992845) (lf 136353804124246) (lf 88520417992845) (lf 88520417992845)) (lf 16040452239) (lf 6241869851) (lf 3522847)) (node (lf 100615582834835) (lf 101717107875993) (lf 130307497435301) (lf 3318163)) (node (lf 8191210140627843104918) (lf 1859779) (lf 16175194319) (lf 116558433779736))) (node (node (node (lf 11208302727) (lf 131953475846196) (lf 11208302727) (lf 11208302727)) (lf 385069) (lf 16174948557) (lf 17249050865)) (node (node (lf 14161191059) (lf 15772467302) (lf 14161191059) (lf 14161191059)) (lf 132503030849705) (lf 53332555702301) (lf 3260715)) (node (lf 1253401) (lf 16845873339) (lf 130857387704518) (lf 3285391)) (node (lf 55528894308389) (lf 12027736546106338197510) (lf 141303419363565) (lf 13087506460))) (node (node (node (lf 92919001325703) (lf 14228676692) (lf 92919001325703) (lf 92919001325703)) (lf 7315234853) (lf 117112149942421) (lf 3326211)) (node (lf 46731190509573) (lf 33538661720085) (lf 9298167940976811278492) (lf 3277119)) (node (lf 981871590655615122) (lf 139100906021021) (lf 909419) (lf 3187075)) (node (lf 1368103) (lf 114362498449544) (lf 1859763) (lf 116558836432926)))) (node (node (node (node (lf 1597587) (lf 1925155) (lf 1597587) (lf 1597587)) (lf 127005875298439) (lf 15906480325) (lf 2056411)) (node (node (lf 96217938927759) (lf 126458065109076) (lf 96217938927759) (lf 96217938927759)) (lf 7449468967) (lf 1761433) (lf 3408153)) (node (lf 30238247673875) (lf 1396149973036613654) (lf 8265145767599913156766) (lf 3293515)) (node (lf 8117414157133615939724) (lf 12819226783) (lf 130307497500845) (lf 9664552976))) (node (node (node (lf 11074183301) (lf 136350717116456) (lf 11074183301) (lf 11074183301)) (lf 97318121824421) (lf 14966972559) (lf 1153060608667254972)) (node (node (lf 6493974569610265067656) (lf 15033262176) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695688745) (lf 16846135515) (lf 3162407)) (node (lf 118209782161559) (lf 136901614280873) (lf 1062975421309026468) (lf 3473761)) (node (lf 88521357631641) (lf 14295867589) (lf 16040911023) (lf 126454038577176))) (node (node (node (lf 11208417415) (lf 13087719478) (lf 11208417415) (lf 11208417415)) (lf 1433773) (lf 14698586323) (lf 17248952545)) (node (node (lf 7748434236364146507923) (lf 16107044971) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833297) (lf 139103322218715) (lf 3244337)) (node (lf 10268893333) (lf 1548349) (lf 1071983720075411622) (lf 3441009)) (node (lf 99517413531813) (lf 15503909063) (lf 141303419347121) (lf 125354795368476))) (node (node (node (lf 11342520453) (lf 15033983072) (lf 11342520453) (lf 11342520453)) (lf 11879686309) (lf 1761367) (lf 3522821)) (node (lf 86321931657363) (lf 99517816152213) (lf 53332690001999) (lf 3408193)) (node (lf 33537050976269) (lf 139100905906333) (lf 2056427) (lf 3416479)) (node (lf 56627600613383) (lf 1794253) (lf 991333) (lf 126454441230366)))) (node (node (node (node (lf 1409359877) (lf 98967321215016) (lf 1409359877) (lf 1409359877)) (lf 1035927981531652230) (lf 1695823) (lf 68726792364093)) (node (node (lf 783713206245908614) (lf 136353669906516) (lf 783713206245908614) (lf 783713206245908614)) (lf 11879702695) (lf 2040021) (lf 3522841)) (node (lf 47830836387863) (lf 855785096552530086) (lf 193520556818512) (lf 3293521)) (node (lf 10551960982613777399830) (lf 21475344432) (lf 1957999) (lf 85772107743256))) (node (node (node (lf 1006706695) (lf 13087703092) (lf 1006706695) (lf 1006706695)) (lf 101716168319113) (lf 62128917192783) (lf 16846282943)) (node (node (lf 7674638256168252850312) (lf 138553498501216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288702993) (lf 1810525) (lf 3375401)) (node (lf 100615985488007) (lf 1116994424628740248) (lf 61029808136231) (lf 3359079)) (node (lf 1008894837821505688) (lf 15369543813) (lf 1974385) (lf 136349643374616))) (node (node (node (lf 1122313) (lf 125356540198966) (lf 1122313) (lf 1122313)) (lf 1925295) (lf 14698569875) (lf 3162371)) (node (node (lf 46730922074131) (lf 16912449643) (lf 46730922074131) (lf 46730922074131)) (lf 12282405043) (lf 139103322218709) (lf 3359031)) (node (lf 10404369013426501156891) (lf 4094074925) (lf 66528037642343) (lf 3252619)) (node (lf 125905424130181) (lf 127008023044231) (lf 1085498367919390896) (lf 136349911810076))) (node (node (node (lf 11342651529) (lf 15436636262) (lf 11342651529) (lf 11342651529)) (lf 12684992677) (lf 188022327394326) (lf 3211529)) (node (lf 117110136283283) (lf 103915996881045) (lf 12913148743045081579550) (lf 3522881)) (node (lf 10478020865789331144716) (lf 4228341815) (lf 62129722662957) (lf 83572547584016)) (node (lf 88858040197222780681601030) (lf 1794243) (lf 1024085) (lf 138549069316126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11ea474c3850739 0x219a475c3cb09ee 0xfc2476c8610abe 0x148428e844109e6) (w 0x18d427487de91df 0x1cd2478c35706c2 0x23ce34c87358ece 0xc2247ac2df0641)) (q (w 0x120247bc10903b6 0x23e634a867b0e46 0x23f627c88fb82a6 0x1c8a47fc4f90901) (w 0x1d142a249018efa 0x1b7a339c7250ce6 0x241634a89038efa 0x24260a889078626))) (q (q (w 0x1ddc3ba490b81da 0x243e0928150921b 0x100c04780950175 0x24464808694812b) (w 0x4a4189491388fa 0x245e308862e922b 0x8fe183823f0605 0x246617382e502e1)) (q (w 0x245a47fc11f11fd 0x1624423491b8c9a 0x210248ec84f10a6 0x227a48fc851093e) (w 0x1eba490c4a70942 0x24963df8923893e 0x77429c49219242 0x129445e49278776)))) (q (q (q (w 0x128c3d94929894e 0x24b649487bf1257 0x1ccc352c7770d49 0x24c63bb86f6925f) (w 0x18ca388c7710e21 0x1df439849338c22 0xcd419c8836926b 0x24e62af85ca926f)) (q (w 0x1c8249dc3950641 0x162429847218eee 0x1c8a49fc3bb127b 0x250e23d8941926a) (w 0x154a4a2c20d0aa5 0x1cec39c494787ae 0x147c4a5c6fd1293 0x207c19d8850929b))) (q (q (w 0x1844318494f926e 0x774462826292a3 0x1944499495383ae 0x255e48186f492ab) (w 0x1f424acc39f0622 0x21424adc7c9020e 0x6dc0d6495d894e 0x12fc2bc8634835b)) (q (w 0x25862c4863692bf 0x1c5a353c6750d4d 0x9541f886d10e5e 0x25962d8826292c7) (w 0xb8c18149678ae6 0x624b5c0ff12d3 0x19c4369496d87b2 0xdd431946d384aa))))) (q (q (q (q (w 0x25c61be839e92df 0x256c08081031081 0x25ce3bb86d892b7 0x18da445c88b0031) (w 0x22ba4bac4eb0b1e 0x1ed24bbc497094e 0x15524bcc7bd0aca 0xdd4181497b841a)) (q (w 0x25fe1c6826292fb 0xeec18385f108e9 0x1934307498183ba 0x261619b860e9307) (w 0x1d924b6c3ab12d9 0x1cfa3b2c6f90ece 0x1a9c0bf49878efa 0x12fc31949898db6))) (q (q (w 0x26264c482f29317 0x9524c6c4dd0805 0x83c125498f8da2 0x264e271896e9323) (w 0x25f23f6c7ed0031 0x255c1ce497d85be 0x265e04280b6932b 0x1ea2187c957061d)) (q (w 0x20ea4ccc7a7065a 0xcce4cc83330672 0x1be23bac9310ee9 0x1672498c6c10ece) (w 0x19e43944999882e 0x14d2241c6e70906 0x186c2f9499b8776 0x19d4393847a933b)))) (q (q (q (w 0x11ea4cfc3110dca 0x190a4d0c67b0e46 0x4a43d049a38c22 0x1b343af8664934b) (w 0xa042ce49a78016 0x9324d4c5310a6a 0x26ae2ce827d0502 0x1b024d6c37304c5)) (q (w 0x26c63ab89af8ece 0x26b24d9c4bf08e9 0x6e448c49ad86da 0x26d619081b3036a) (w 0xc5249ac9350dbd 0x1c4a4dbc67b0dbe 0xb7c18249b98ebe 0x26f62ff87c09377))) (q (q (w 0x180c3da49bf8f5e 0x59c26e84bc9383 0x27162c985309387 0x17ca4e3c5930a65) (w 0xc0a4e4c2e90c2a 0xddc13149cb86ae 0x13ac4c6436f86de 0x19be338866e931b)) (q (w 0x2662338c2e301ad 0x93429a827d0bae 0x266619b81dd0a66 0xc0c1c5827f04c5) (w 0x273616f88f5060a 0x17ca4e7c0fb0031 0x1cec39349d185ca 0x26fe24f89be93a7)))))) (q (q (q (q (q (w 0x644b4c0fb12d1 0x73c11748f791ee 0xb9413149d58ace 0x26fe32689be93af) (w 0x98a4ecc6130be5 0x184c30a84030b32 0x26341b786370c66 0x267e1be899e931b)) (q (w 0x276e28e894b0739 0x13c43d8899f0f51 0x190c32284850636 0x7bc1e486110c1e) (w 0x127c3d789bf137a 0x250c28e499f8a9a 0x178c13e85da9287 0x27764a0851c937f))) (q (q (w 0x121432449df91fe 0x27863008840890b 0xc6c10c8337091a 0x16c3078485054a) (w 0x279624f889093c7 0x1c9c23f49e393c6 0x7bc18b86e50cea 0x1b9418a49e7824a)) (q (w 0x120433ac7270cea 0xdf432484f10e4f 0x7bc42c812513ce 0xcb4300891e93cf) (w 0x1824307849f13ce 0x278e2a689e30792 0x8ee14f823b0431 0x278e4cf85ff13c5)))) (q (q (q (w 0x1c9a4f3c61904c5 0x127c42c4727824a 0x23f608f88fc93d3 0x27ae3c681b90f99) (w 0x147a34fc6790d3d 0x39c3e449ed888a 0x27c621e852093df 0x199633386650015)) (q (w 0x54a333c165035d 0x116c4ce49f380ce 0x27de089815093eb 0x275e10989d70641) (w 0x1b024fcc2df0601 0xd4c2f946c18e6a 0x84c13189d705ca 0x1b1e33c86c686a7))) (q (q (w 0x98a373c6790dcd 0x19e436e47358412 0x269e4d382548dbb 0x9524fdc1e113f1) (w 0xdf432546cd8d9a 0x1c4e38983f093fb 0x27fe1b8836b04c5 0x1cdc3acc75b0eb1)) (q (w 0x280e29085cd1403 0x232a502c6031195 0x194c4724a078c9a 0x59c25e4a098c9a) (w 0x283630b850d1417 0x1a5a507c2d304c5 0x275236cc6d90eee 0x180c46349d5858a))))) (q (q (q (q (w 0x173433c875c9423 0xdc18146798dfe 0x285613f83029427 0x285e3018607108d) (w 0x20ea4f7c0ed13dd 0xcb44fc4a198c0e 0x287637c839e9437 0x23d250fc8f30a41)) (q (w 0x16542994a21865a 0x289608e83169447 0xc5c513c90502a5 0x28ae39086969453) (w 0x197e330865f0015 0x23da330c1670369 0x181c42948f7866e 0x28be33a847e945b))) (q (q (w 0xf244358a31824a 0xdc4e74a3383de 0xcb44ff8a1b0606 0x78450249cf85be) (w 0x6406780cb06a6 0x152c50d8303006e 0x16c470832d05be 0x34c2f943538756)) (q (w 0x98c1a4834f1442 0x14d40f281e10032 0xf8c1a986031196 0x16c1d5821305be) (w 0x267c51988e10a96 0x1b0a1a7c3d71162 0x152e34d83538eb6 0x1b0e487891108fd)))) (q (q (q (w 0xd3c5164a33824a 0x277e27c89de869f 0x192a4f3c57713cd 0x28de30b8a358a1a) (w 0x273a1a7c5ff069d 0x4840a949cf8426 0x28ee0b384029473 0x1be434cc7670d31)) (q (w 0xe7c51fc151147b 0x290e1c283169483 0x1912522c64d069d 0x29261528a478c22) (w 0x292e02d89850432 0x292c526c6071085 0xd3c522854d024a 0x2862525c99f07ae))) (q (q (w 0x19141528219066e 0x153402d8a4b0c22 0x292e1a78a450c1e 0x292c527c31b148d) (w 0xd3c522860f0a9a 0x183c1968a4c9497 0x29461be8316949b 0x7bc5268a4710b6)) (q (w 0x1b7c3918a4b08fe 0xd3c522854d0792 0x132c3e546df87ae 0xa94278898d0a3a) (w 0x293c4328a471346 0xf4c2a683ab0c1e 0x19ec398834f148a 0x132c3e94a4b8dbe))))))) (q (q (q (q (q (q (w 0xa94278898d0a3a 0x28c44558a471346 0x153439883d30756 0x291436f867b1496) (w 0x7bc4cf83d7069e 0x47c3f4434f8792 0x26361eb89e48dbf 0x8624f2c54d1491)) (q (w 0x183c02d89e5149e 0x13c44d149e58a9a 0x83424f88590e4e 0x15340f783c913ca) (w 0xd3c4c6834f133e 0xf1429a49e58c9a 0x2926391847e948b 0xe84525ca3d02a5))) (q (q (w 0x24ec089847e949b 0x19ec391832d05be 0x1c8e1b383a10dea 0x2164527c1251491) (w 0xe8437a867b0e46 0x13444ef87ef06ce 0x277e329889c8e47 0x2252391c723058a)) (q (w 0xf5c4484a538bfa 0x267c4f183c90e46 0x27941a7849f1142 0x19ec527898c8e47) (w 0xd3c4cf83c90dea 0x147421188ee949f 0x292433d87310a42 0x1c5c4c68423824a)))) (q (q (q (w 0xdfc12a86d10cda 0xe841ce82c10576 0x2164329889d149e 0xd9c3918827041a) (w 0x21b440583c909a2 0x127c45089e31132 0x1c8e4cf89e5069e 0x23be10489ff11ed)) (q (w 0xe841b2835d04a9 0x19ec33686f50da2 0x4942118a490e2e 0xf2416283d71122) (w 0x277c44c886d1016 0x27941a788a113c6 0x22c51d4423933e 0x1e3c0dc819b032a))) (q (q (w 0x194c4f1466d8fde 0x127c1a789e51142 0xe141ab866c8da3 0xe7c1d0806701b2) (w 0x1a5437a815302a2 0x22440928a490cf6 0x227416283d707a6 0xa2c21184bf0da2)) (q (w 0x216447788270432 0xeac39187d1139e 0x226c4cf805b0792 0x22844f0834f093e) (w 0x192a1a7c34f13ca 0x28c44584423872a 0x12044a0851e8cdb 0x116417385f28cf7))))) (q (q (q (q (w 0x3f40b180d68da3 0x23be22c82e70e47 0xd3a47bc38f0c95 0x252c290434f893e) (w 0xd3a4cfc39f131b 0x1df435f434f894e 0x277e32c85e2939f 0x6524f1c6071121)) (q (w 0xe144ac49e582ce 0x28ee2ff885892b3 0x13fc1f887110e59 0x1c4630c88f689ff) (w 0xe82050c2a70141 0x148439c873b0dfa 0x1ce616183a08e5b 0x228a47bc27f06f5))) (q (q (w 0x128c3d9885d1462 0x7bc10c82a5090a 0x2112242c05b0792 0x17fc4f04a318c02) (w 0x21aa24dca310936 0x184424d87c10cda 0xe7a24dc3c903de 0x1c9c451430f861e)) (q (w 0x13c425187b310ba 0xf240f7849b0c86 0x15341a78485130a 0x211430388928937) (w 0x261424d848d0922 0x12161a7854d090a 0x128c4228601117d 0x121418d832d148e)))) (q (q (q (w 0x1216307834f0a9a 0x1212246c32d0c1d 0x15e42e34485894e 0x126e0738a328923) (w 0x224a336c9b10465 0x127c44947278bfe 0x28c651f83a093c3 0x1c9a51fc3670741)) (q (w 0x195432688bf093e 0x2892242c34f090a 0x28a32ac11d144e 0x39c3e54a25854e) (w 0x292604b80be944f 0x293e007800d028d 0x286a52ac5b704c5 0x191a509c2df1426))) (q (q (w 0x1dc43824a578a0e 0x16402d83228e0b 0x296e292855094b3 0x1d0c2e387670ead) (w 0x1d6c3a247438a86 0x1cfe4e7873e8e8b 0xc14181834911ed 0x1d9e08083088eaf)) (q (w 0x23de0f783c90aa5 0xd524e7c213063d 0x17e44504a5d82ca 0x18c2530c5f514bf) (w 0x1442a94a638b12 0x29962f3864480a3 0xc12533c5ef0601 0x114c2f14a698bde)))))) (q (q (q (q (q (w 0x29b620d808e94d7 0x231a337c66f0015 0x6ca537c56b0ad2 0x24c05f4a71812e) (w 0x25fe1c9897e94e7 0xc1253ac25d06f5 0xaa418f4a7783ca 0x18441c9864514f3)) (q (w 0x23d4152832294f7 0x28541824a7d85be 0x29fe2cf864a942b 0x2a0616282c30f31) (w 0x23d237fc7010dfd 0xd40cd4a8392fe 0x2a1604c843a806b 0x2a1e16f8a7b1359))) (q (q (w 0x5260a680130291 0x536009800d0221 0x14c2544c057063d 0x234a545c58b0772) (w 0x14942a74a8d8ac2 0x1abe38086ae951f 0x279a548c765073d 0x2a4e32486470b62)) (q (w 0xed41f889b90e0d 0xb7c099893a8e0f 0x98c1c786468267 0x15451249b993ce) (w 0x28602a80a0944b 0x16f21f0c3ab07c1 0xebc29345bd8ae6 0x11861d684608a4f)))) (q (q (q (w 0x166a1e3c3a9078d 0x15c42ce459b8ae2 0x4ce19581328b3b 0x7fa2c3c56d0b0d) (w 0x71410141ff838a 0x8060e282008407 0xed21d9c3a50765 0xe9c1e743b5874a)) (q (w 0x16962b785a4879f 0x74a2d3c56f0b4d 0x70c0ea41d38386 0x2646038899083ab) (w 0x290a509c32d1425 0x15c44d54a438252 0x273653e89cc9357 0x2a04ac0150129))) (q (q (w 0x198c005466b8cd6 0x2e334800a8cc7 0x322015c6770055 0x1b2412a40c98d1e) (w 0x19de36582548cd3 0xfc212ac6cf04a9 0x1c541f8468f8e1e 0x1b2e38b83f08d93)) (q (w 0x1aaa1f8c71907e1 0x1ddc06446ab8efa 0x1a2e3ad868a8193 0x1ab234ec73b0d39) (w 0x1c0435446ad8e76 0x1a36380868c8d53 0x1ada015c7010055 0x1dbc33446b78ede))))) (q (q (q (q (w 0x1a3e3b7868e8cd3 0x19da331c7710cc5 0x1d7c34046778ee2 0x1ac63af86b08d03) (w 0x1c2235cc75f0d71 0x1d3c00546cf8ebe 0x9563a782548017 0x1a22364c74f0d91)) (q (w 0x1cbc35046898e5e 0x1c06397870a8d43 0x19aa384c72f0e3d 0x1cbc365466b8e5e) (w 0x1bc637986f08d97 0x1a8a35ac6f30d69 0x1bcc35e46a38de6 0x1a0e37986828d7b))) (q (q (w 0x62375c6f30dd5 0xeb400c43fb87f6 0xea61d48018875b 0x62379c8090031) (w 0xeac00c43a38746 0xebe1d780188757 0x621fac3f50031 0x209400c43ff87fe)) (q (w 0x1c3e43d80188e17 0x6238ac86f0031 0x221c00c4717911e 0x1c7e43980188e33) (w 0x62397c8570031 0x1eb400c473b90fe 0x1d6e43b80188e9f 0x623afc83f0031)))) (q (q (q (w 0x5c20140198f9e 0x460088402802f 0xc9200ac0150805 0x3404a440393ae) (w 0x5400b888a812b 0x222a3b7c8dd0022 0x24523b8c135025e 0x1b9c1894777870a)) (q (w 0x1eb614286328efb 0x9dc0f647cf8b36 0x7b610789910492 0x186450a837b0605) (w 0xb8c18248098bd6 0x25fc190482583ba 0x1d963b2839c907f 0x215e2fc85f71129))) (q (q (w 0x268c32382ad0731 0x76c182486f8c22 0x213c2b2884690e7 0x217c2b2886690ef) (w 0x22542b2889c90f7 0x156c2b288d090ff 0x1f3e3e7862e910f 0x223e2fa85f71195)) (q (w 0x26462fb85fb108d 0x8d44ebc9b10b99 0x2a561638067088a 0xe8254bc4bf0a39) (w 0xdc1804a9986ae 0x28ae51584649537 0x269a54ec5fd1161 0x191a4d3c1f103ee)))))))) (q (q (q (q (q (q (q (w 0x167c2e34a9f8c22 0x45c3324aa18af2 0x2a960fa85429547 0x2a9e21f844107e1) (w 0x552554c0fb0e29 0x257c2e64aab81c6 0x13d428e495f8a42 0x2abe1708a5c955b)) (q (w 0x2ac60a9830d0465 0x227a559c2c50741 0x15bc2e34ab590ae 0x70c1174ab78ada) (w 0x116c4e14ab9838a 0x35a4e1c6130a16 0x58c171845d0276 0x1a7c55840d781f6))) (q (q (w 0x1d2c2c34ab18d8e 0x45c189474b8d96 0x15ac2b388c89577 0x2afe2898a9e957b) (w 0x542556c4c11559 0x166a560c0df022a 0x14243b74ac38832 0x2b1e0e38306958b)) (q (w 0x18ca564c05f0469 0x26405e4acb8c2a 0xda412a86e8959b 0x2b3e30188c88dd3) (w 0x1a4a55acab510ae 0x17dc43c400b8016 0x2b462fb88a48d27 0x1dba569c4190c65)))) (q (q (q (w 0x19aa285c5110a16 0x1bfc1d0451181b6 0x2b5e305876d15ab 0x180c56cc48b113d) (w 0x2b760f9831495b7 0x2b7e04280730181 0x1482539c06d14e5 0x46c0a94ae18882)) (q (w 0x4845514ae380c6 0x26ce06c89b28243 0x2282551c22502a5 0x29cc4454ae594a6) (w 0x5044454ae795be 0x17f4464413b8276 0xd02575c8e715d3 0x2bb6184830705be))) (q (q (w 0x1c6a334c6690da9 0x221436ac4490d1e 0x193c4d14aef91ae 0x2bce1ca8a9e95e3) (w 0x26b257ac64f153d 0x112257bc5730552 0x2c07a47098e12 0x3d602485448017)) (q (w 0xa36149828d0a85 0xa4e03280eb02a9 0x10a621384290a81 0x1db2023c04701e9) (w 0x199436b40f58d3e 0x37c06d84d48daf 0x1c4c36486650e56 0xc1c2f5863295f3))))) (q (q (q (q (w 0x3d607a860a95f7 0xe7257ec03b0751 0x28e257fc35d0702 0x122c42b4a3980c6) (w 0x5c00a870e9603 0x16a432e4b038022 0x192a582c6470c96 0x19411a4b078b52)) (q (w 0x43c38b41d183a2 0x1a6c1a982329613 0x5542a582349617 0x2c3e2d48554961b) (w 0xe7a588c35715ad 0x47418a4b13870e 0x2c5e2d789a2962b 0xdcc58cc59112a1))) (q (q (w 0x2c7632789329637 0x263a58fc0170755 0x2bb2590c2b5057a 0x1542591c10d06ea) (w 0x2c6a592c5ad0426 0x2c045684b278c9e 0x4400a871e95a3 0x2b9a580c8ab002e)) (q (w 0x1bbc1c44ae78372 0x2ca62f3864a8ddf 0x193c58d897f0c8d 0x1be41ce4b2b8c22) (w 0x13743b74b2d8d32 0x185431a4b2f89d6 0x22bc56d88c89663 0x1ab40d04adb95a2)))) (q (q (q (w 0x2cd648183129667 0x1dba59bc69f1471 0x26e259cc44b089e 0x2c6c54f89a3055a) (w 0x27e450981e89637 0x16443184b3b865a 0x199259ec263135a 0x2b065718ac10526)) (q (w 0x1542571c01515f9 0x16a43218b3f8bce 0x179c2a74b418ca6 0x2d042d4834f0c86) (w 0x1b9c3a34b418ca6 0x2d1637383109687 0x1fba482c905062d 0xe1432a4b478a26))) (q (q (w 0x2d264a5851c8cab 0x2d2e32c837512e9 0x54a5a6c64d12a1 0x2d3e119854b8a96) (w 0x192a5a8c64d153d 0x132428e4b538862 0x2d5e221852096ab 0x147a5acc4d10a39)) (q (w 0x2d760aa8b5b91e6 0x625afc1c71529 0x2c7a5b0c10d021e 0x217a58fc3d107b2) (w 0x2d9642c8b638c06 0x236400b80150e31 0x2da6553852096cf 0xeaa59acb350de9)))))) (q (q (q (q (q (w 0x180c4504b6b81fe 0x2dbe2fe870e96db 0x8625b0c0ff16c1 0x2dc62a9854f0552) (w 0x149a50ec6991439 0x125456d45278aea 0x2dd60fa830e96e7 0x16f254dca9b0605)) (q (w 0x2b4c5a64b77855a 0x2dee2cd8b4c96f3 0x19125bec385061d 0xb444f38263071e) (w 0x2a744524b7f85ae 0x163c2728916953b 0x16c41cb86449703 0xcb45438b3a9707))) (q (q (w 0x273e1c889ce9677 0x2e1608689ff0605 0x2e1e24f86031121 0x2cec31882811435) (w 0xcb43268611150e 0x2b6c5c388a49677 0x2dfc2f14b7396e6 0x2e1e08e87f096ff)) (q (w 0xc4a146c28d073d 0x147a5c4c11d070a 0xe140d044298852 0x19a416541a1823a) (w 0xe0c0fd83108cd3 0x2e360fe83149717 0x263c366866b0242 0x10942108540971f)))) (q (q (q (w 0xe82214c429084b 0x13ec28f42bf857e 0x2e46102831e89f7 0x12162a784850aa1) (w 0x23a5c9c9490ed5 0xb605e80bf005a 0x18ba5cac42f07c1 0x13c0284b978b12)) (q (w 0x2e662c585e480a3 0x2e6e28e894108f9 0x2e7641685651069 0x16c154854d0435) (w 0x2e7e22285cc8a9b 0x2e8616484451405 0x28062e58a010a41 0xfba5d1ca690a69))) (q (q (w 0x1c0c1da4ba5887a 0x165431a43b58cbe 0x2e9e22b84748e07 0x191a5d4c5fb103d) (w 0x7842994bab89e2 0xd3c2a84bad8b1a 0x13e428f434f8a9e 0x2ec62928532975f)) (q (w 0x183a5d9c90108f9 0x14942984bb58ca6 0x29e61568a78976f 0x2a2616f8a891441) (w 0x17825dcc6590c1d 0x15c10d4bbb887a 0x2efe292834e977b 0x60a5e0c6b10e25))))) (q (q (q (q (w 0xa7c10d4bc382b6 0x27ee1b889fa978b 0x2e6a5e3c10914ed 0xc425e4c4c309e6) (w 0x49423f4bcb838a 0x2f3e4818760979b 0x21b25e8c5250be5 0x28ac0a84bd38bfe)) (q (w 0x2f5607384cb1457 0xc2418182e315f9 0x2f66072815097af 0xe7a5edcbd708e9) (w 0xe9c5e64bdd870a 0x1df63be872897bf 0x2e6a5f0c5b10c91 0x2f960948be389f2))) (q (q (w 0x1eaa5f3c5f910d9 0x122c2508871179a 0xe9c3b0890117d3 0x17dc1dd887897d7) (w 0x17ec41e4bed88ea 0x2fa61d38be897df 0x2fc62fc849910d9 0x153a5f9c6110c95)) (q (w 0x2fde2da8bf587a6 0x7741844bf98a4a 0x16a43214bfb866a 0x5c00883a297fb) (w 0x2ffe29784748747 0x30062d785150c91 0x74a601c4e90c69 0x14944cd4c058d62)))) (q (q (q (w 0x30261dd8538980f 0x21e2605c49510e1 0x18445c14c0d8c06 0x11fc4888150981f) (w 0x30460768a329223 0x1fac32685150c8d 0x562609c37d070a 0x1f320acc1bb00f2)) (q (w 0x181c41e83750936 0xe9c361449b874e 0x2cd41ce46c3824a 0x305e161839e982b) (w 0x245260cc6f511d1 0x120e1c281290906 0x67c356c6ad0dc9 0x306e08e8b89070a))) (q (q (w 0x122260ec20f0aa5 0x16242994c1f8282 0x308e17c85329843 0x2dde3218b770c8d) (w 0x2f4a612c3bb0a61 0x19344468bd3893e 0x30a60ee8822984f 0x30ae2fc848b10d9)) (q (w 0x21b2616c5f91111 0x1d843054c2f8942 0x30ce24588709863 0x30761ed85251839) (w 0xe8e44180150745 0x14d2441c2a10bc1 0x10b43244c358a4a 0x22c0cb4c378856))))))) (q (q (q (q (q (q (w 0x30e6142859c832f 0x2fc65f884a31111 0x127c3d58c1110d9 0x183c4c2833b107a) (w 0xe8a608c855074e 0x2d445bc8c130a1a 0xdf41c287eb0c22 0x22341ba82c5073e)) (q (w 0x2f542ff883d0f9a 0xe9424f886d0c0e 0x1bfc42a8bf110ea 0x1eac5ef81250e52) (w 0x30444118855094e 0x304e16285ca9823 0x302e6138c111815 0x19643088a631819))) (q (q (w 0x127c3d5886d0936 0x21545e9888d094e 0x12544388c0b110a 0x2f4e04580c08937) (w 0x302e308837514c5 0x178a606c49b1859 0x2fa442a4c118896 0x126c2fa888897d3)) (q (w 0x303e3278c0e984f 0x19a644088070cd1 0x2fa2440c64f1635 0x2c6e606886d1202) (w 0x158c43e83bb176d 0x21e42c489271046 0x182c2fa85f7111a 0x126c4448b1b0ec2)))) (q (q (q (w 0x22245f78c0d10da 0xf4c43e4b1b8936 0x17c21e855f07de 0x1d840a985210c16) (w 0x1ca4480869f0e62 0x30ac4388bdf024a 0x12fc26c84e50746 0x21b41dd8c27111a)) (q (w 0x215458d88850bf2 0x126c4448bf110ea 0x15ac61485348747 0x2fb42f68beb0c16) (w 0x21b41dd85fb107a 0x215458d88850bf2 0xe8e1d1849b1112 0xe8c06c86c31865))) (q (q (w 0x222442a85f910da 0x126c44486930936 0xe8c25087aa8747 0x10bc21886428747) (w 0x1b0e27c851c8d27 0x2f9a42acc370bc1 0xe8e24d88890746 0x30ba24dc20f0491)) (q (w 0xd841ce4b1b8bf2 0x2fa6106824897cf 0x222256ac2c515a9 0x193c3174beb894e) (w 0x2faa5f6c6110b12 0x194448b4b1b9636 0x13e423d4beb89be 0x3e41824bef874e))))) (q (q (q (q (w 0x141458b4bf183ba 0x303635c8202962f 0xc9a613c589124d 0xca41814c29872a) (w 0xca40ee89ba9857 0x11ce2398534985b 0x5400880170e29 0xe3c5574c2f9136)) (q (w 0x7741708300955f 0x824167824a9867 0x103425683f09877 0x30fe01d81e6987b) (w 0x14cc620c53104fe 0x16244b0862f0bce 0xa7c12449618cb2 0x310e4d682ff049a))) (q (q (w 0x15042a2829703fd 0x311e2928944988b 0x2cc2542c44d1509 0x1d3a598c26306de) (w 0x1eec0088015002e 0x9f414380bc8e9f 0xe5c1c7842d04c6 0x26428a8b511346)) (q (w 0x116407f86709893 0x295e3288a568ce3 0xc4a625c97f148d 0x313e4818c4d824a) (w 0xa14628c34904c5 0x2d9a629c6330c5e 0x28525b3c8d90022 0x2b740e94c55820a)))) (q (q (q (w 0x1b3433586b10256 0x10e42de4add931e 0x10841e74c57855e 0x127c301880a98b3) (w 0x1b944e9847c98b7 0x317e48a812918bb 0x2002630c5ff1015 0xb24162878500f2)) (q (w 0x318e1628ab880f3 0x29da632c20d063d 0x4d409786f3020a 0x19342464c6785be) (w 0x2cb6596815098d3 0x318640e849f18c1 0x127c4054c6b98d2 0x21ce087887298db))) (q (q (w 0x2042637c5f51035 0x17e44054c718bee 0x31ac2fc881a98e7 0x31de6168c7098eb) (w 0x206c63cc10718e5 0x4143794c7b98d6 0x3fc6394c7d81f2 0x202a63fcc6b1036)) (q (w 0x31fc379887318ea 0xca416f83230416 0x76c017824898eb 0x9240eb897e98ff) (w 0xc7463f86f3009a 0x32060658329102e 0x15c379887318e5 0x31d40658c81063e)))))) (q (q (q (q (q (w 0xca4635881b05be 0x32062fa881c98eb 0x31da641c2a10489 0x31d6635881b18ea) (w 0x11f2633cc6718e1 0x84c52d4c7189e2 0x31de2fb881a94b7 0x3202642c0f502a1)) (q (w 0x32062fb88110b12 0x20643c284550bbe 0xacc16282c30b3e 0x1b1c4c38ab90a86) (w 0x206c0e2876d0ec2 0x207449f880a990f 0x204429285f50bf2 0x158c4098569127f))) (q (q (w 0x20042b588191913 0x322e635881b18ea 0xdf463d89cb0739 0x1db437f82df11ea) (w 0x322c635881b0c16 0x206c1958c670656 0x16a42ef49cb98d6 0x8c4033878508aa)) (q (w 0x206415981c3038a 0x1db43638ab9058a 0x1e8c3058c871026 0x20044e5881b1916) (w 0x20624e5cc6b18ea 0x2ae44e582c51902 0x206c305876d0d8e 0x31d44008c8b18d6)))) (q (q (q (w 0x319e2a188129397 0x318a635c06702a9 0x1d142a14c758ad6 0x17c41824c7b8dc6) (w 0x26b463e8bd6990f 0x299c03f8c4297af 0x205c2c4853314d2 0x83c5eb4c4383ba)) (q (w 0x149412485350412 0x30c64818c3097af 0x14940ee899b18e5 0x1594639c8131022) (w 0x12644054c8b8abe 0x128c40d4c8d8bf2 0x19d423e4c8d991a 0x2ddc6248b4c8ceb))) (q (q (w 0xdd40dc86111816 0x13c427c87c50fc6 0x203c40b847d01ce 0x272c4028125191a) (w 0x54c033878518da 0x1b9434e89d302a2 0x1e8c0e28125062a 0x183c62d88110672)) (q (w 0x272c40289851002 0x323e24a880c9893 0x7845114c499892 0x2d342ca89b89923) (w 0x1f143f183750b6e 0x11f407384f109f2 0x127c408880b177e 0x1a744e9815118b6))))) (q (q (q (q (w 0x323c09283150dca 0x183c19c87a31892 0x272c4028817038a 0xd02624cc8d101e) (w 0x30c418a4c5b8442 0x17e4245880a9863 0x323e624881b101a 0x2f2c3f1837d157d)) (q (w 0x266a649c1c5162a 0x18cc23a82f90bda 0xfbc21e8521097e 0x5440a980d900be) (w 0x202c40883c90776 0x203c2fc85f7179a 0x25244e9869d191a 0x323c09283150dca))) (q (q (w 0x2014624881b0f46 0x323e30881c51396 0x2064644cc890c15 0x240c1a9876118ea) (w 0x15ac40c4c958dc6 0x291a644c60b1912 0x1a0c0344c978b52 0x2ae42d282c30ea6)) (q (w 0x150c2a283cb0462 0x325c40985a58ac6 0x1b1c4c38c751032 0x2034644876d0ec2) (w 0xdf41c287e3157e 0xcd44008c951796 0x140e28c8f029e 0x206c12981c30012)))) (q (q (q (w 0x2ae64e588051892 0x2400281c50b49 0x1db436382530386 0x147a002c761130e) (w 0x32042ed4009887a 0x15142cf84790012 0x1d844c381c50a86 0x20420e1c76b1292)) (q (w 0x20040e1855b1886 0x203409287a3000a 0x203c1c287e3157e 0xdf42df8ab9191a) (w 0x206c3b686e7062a 0x7144e588051892 0x2044493880a800b 0x156c2fc8c811002))) (q (q (w 0x140e1c60b1912 0x2f2a002cc491036 0x206c00281c3179e 0x164e588051892) (w 0x1440985f7127d 0x2002002cc491036 0x15ac2af856518e6 0x1440c860b0387)) (q (w 0x2f5a129cc491036 0x204c408807f03ba 0x15ac2af85651002 0x2ae4624881b102e) (w 0x20622d2c0051032 0x1db4363800518ea 0x249e624881b04a6 0x56249fcc4918ed))))))))) (q (q (q (q (q (q (q (q (w 0x90c3c2820718fa 0x2b5c15980790592 0x2ae440b8357135a 0xc5408980051032) (w 0x20440ee85a5038a 0x1f8c4938801127e 0x1db43738bcb070a 0x2014624881b04a6)) (q (w 0x31e45fd40799396 0x206c493880100f2 0x1e649f88111892 0xc540928c931019) (w 0x322c3054159838a 0x20040ac89030ec2 0x201403c87a3124e 0x206c00288191396))) (q (q (w 0xd5c31a40059892 0x173456b84bf0af2 0x1e616484450a42 0xcdc40c8c631001) (w 0x1d84305881b0cb2 0x14371890306a6 0x122402d824282b3 0x1bcc406805f0a26)) (q (w 0x3fc2f8812502aa 0xc043d180d9021e 0x1f8c0ee81bb0612 0x1e141c281131002) (w 0x1e45e5831518ea 0x1a7c36389490eb2 0x1dac3b486110dce 0x182c40588110eda)))) (q (q (q (w 0x20140e285f90bee 0x94e646880f1396 0x14129864d1035 0x30cc1668a0e84a7) (w 0x31d403c88010f0a 0x1da436389490eb2 0x182c408876d0ed6 0x1844326881b0bee)) (q (w 0x14646880f102e 0x144c0d9425384a6 0x1bcc0928093101a 0x41c08780ff0f46) (w 0x1e143f181dd0612 0xdf41c281131002 0x2f2c18a8c7500f2 0x1b9c36389490eb2))) (q (q (w 0x20443b6876b0ed2 0x17e42fb860b1016 0x94c308864d1036 0x203c4e58805038a) (w 0x319a129c005191a 0x16960e2859f0b6e 0x11e425684cf09fd 0x10a42e0851f0a42)) (q (w 0x82440985430a8a 0xdf404b85a50562 0x23a41ce83150fc6 0x261c4a488010f0a) (w 0xb1416486ff0dce 0x1db43b0876b0566 0x193440d860b15ae 0x1f1440a8807038a))))) (q (q (q (q (w 0x94c1ab89ad06ea 0x203c4e58805102e 0x2032129c005191a 0xcd43d181250916) (w 0x1db43638c751002 0x206c2fc860b1016 0x94c0ac83150c9a 0x144e58805038a)) (q (w 0x564327881882b3 0x70c40d4159800a 0x564327864d1032 0x13c43244005800a) (w 0x17a424441598b3e 0x1463041c38c96 0x16002881d18de 0x30420e2c3bb08e9))) (q (q (w 0xf6c2a942538b5e 0x13fe4db86be895b 0x166a2d2c5a90909 0x1e1620d86f3850e) (w 0x200a3d1c4c715c1 0x2a9a3e2c0050c0e 0x31b23f1c06b0d06 0xb3452447c58f8a)) (q (w 0x201620384d49003 0x206a403c2e514b9 0x1440187c50bf6 0x1f162c88636800b) (w 0x2a223d5cb1b0f55 0x2f7c3d54803865a 0x20363278c969017 0x11a407c55b0a85)))) (q (q (q (w 0x193c60548118ab6 0x20562b68c3c9027 0x202240bc33517e1 0x18445bc48098c22) (w 0x7b600681ec9033 0x205a3a5c56d0e95 0x1574552481785c6 0x206632688189037)) (q (w 0x1e6a0f6c07103d9 0x222a40ec83700fa 0xfc2493c83700e2 0x144249fc4c1098e) (w 0x2ffa288c00501c6 0x18cc31b8afb0bd2 0x272e086837509d2 0x16cc507c01715c5))) (q (q (w 0x166c11e83e90bc6 0x98c01d841703d2 0x184c14084750606 0x15dc2f485eb0c2a) (w 0xdd44b78afb0c6e 0x66a01dc4e9021a 0x18c118423d8f0a 0x141da41f783ee)) (q (w 0x2a2632889a2876b 0x179255cc3310c1d 0x13744b74abf85ae 0xfa42ed4ae18c26) (w 0x2bee08c847e95c7 0x1b5a489c91302a1 0xb2e00282cb0cd2 0x17ca334c8c51605)))))) (q (q (q (q (q (w 0xdcc31b46d78c22 0x4cc3ff4b038b22 0x2c6e42987c110d6 0xc4a5bcc11908f9) (w 0x43c5b54bcb979e 0x2f3e1f1847496d7 0x116c2444bd796d6 0x6d40db817097bf)) (q (w 0x49c18a4bf18366 0xa5e14b85a697f7 0x1432f869101e5 0x1a462db855481e7) (w 0x2ffe3c084d10f39 0x1202605c5b70c95 0x15cc52a49419282 0x19344d14a558aae))) (q (q (w 0x49c09580f29823 0x9ac3a540f3824a 0x30aa61ec5c50b96 0xa0c6284c2b85be) (w 0x6b40c981950556 0x13f423e4193835e 0x1c341e741ad823e 0x13f63288af28507)) (q (w 0x54a386c5ed08e9 0x101c28e4c43823e 0x144d34c498a3e 0x197e002865e934f) (w 0x19ba331c0050cc5 0x14332466f800a 0x19ae002866a8ccb 0x1b4a4c7c005131d)))) (q (q (q (w 0x1436646d3800a 0x19de00286768d9b 0x258a12ac00504a9 0x145904963800a) (w 0x1ba600286e89643 0x2be2560c0051581 0x140054af9800a 0x48600281208017)) (q (w 0x2b725c7c005171d 0x10f42f24005800a 0x196444e4add8566 0x1aec1004c519142) (w 0x1b243954c618cd6 0x229a395c8050d93 0x19f2402c8a5180e 0x319e0358c638cbe))) (q (q (w 0x39c636c1251225 0x4400a875a98df 0x176a3adc8b9002e 0xfc2639c58f089e) (w 0xdfc5904c758cde 0x66a63bc39d0742 0x1f420d3c199034e 0x66a63cc0ed01ca)) (q (w 0x29f263ec287050a 0x12ec0b84c818656 0x78c29c417181aa 0x322608f891283c7) (w 0x1c4a645c32913f1 0x29da646c4f709e6 0x192a647c1050656 0x255c4744c9392fe))))) (q (q (q (q (w 0x255e1c2831311d3 0x11d2439c32910e5 0x17bc1aa4c95821e 0x15dc3184c978bce) (w 0x15c46124c998ae2 0x16c2a74c258aea 0x15d42b98c9b8aa2 0x1c4c36783ce993b)) (q (w 0x8bc0e38532993f 0x1192650c5750ae2 0x17e444d4ca38762 0x329e2c18962994b) (w 0x2e92654c1f50465 0x2ef41904ba58792 0x4944db4bbd863e 0x32b603382329957))) (q (q (w 0xa0a40ac66f1029 0x17dc33442838cde 0xfe42fc889b184a 0x14c21fcc40107fa) (w 0x96c1fec533187e 0x11f2200c5750ae2 0x10044624c3f824e 0x2a46548860a8803)) (q (w 0x14ca657c5f71189 0x98412f88c512a6 0x17dc42685750ae2 0x2d143b649538bf6) (w 0x32c61c18962968b 0x242a462cc251189 0x1eec455889b024a 0xde419d851309d2)))) (q (q (q (w 0xdf44328399109a 0x18bc55c89850c1e 0x2d34608864d148e 0x97c2b9857704b6) (w 0x226a130c57104c2 0x17f446248ab8bfe 0x2384455826111c2 0x9864a988dd04c2)) (q (w 0x2132462c5ff11c1 0x1964462490b8c0a 0x127c22a889b0bb6 0xb6c16c85710ae6) (w 0x96e130825f04b6 0x32ba130c36512c5 0x329412d88dd184a 0x1a212dc25b11ba))) (q (q (w 0x4ac23f42d998c6 0x269c117489b879a 0x8de11b8538918b 0xe824a9c5a312c5) (w 0x123448542ef85de 0x100624683310802 0x148c1be89db1171 0x15cc608864509e2)) (q (w 0x18bc25f8c9906ae 0x862291c5770ae2 0x238245cc551193a 0x15cc45c45238a46) (w 0x313212fc57504be 0xdf43224575932a 0x21322bbc5730aee 0x148c19b884d8c02))))))) (q (q (q (q (q (q (w 0x32840928b729173 0x1be448189af062e 0x1eec162839f0dea 0x7d42b0884d0672) (w 0x22e4419825f119e 0x100443285230aee 0x15cc12d85dd11b2 0x96e326860f0ae2)) (q (w 0x280a12fc2c112c5 0x127c45544018afa 0xe8212dc25b11c2 0x15f44b145239692) (w 0xaf411a45718afe 0x4e439141cb8396 0x23722b9c45905ce 0x11ea12dc25b07f2))) (q (q (w 0x19433543f98842 0xb142e6457782aa 0x147c2618aa68afb 0x48c337457f8a3a) (w 0xf2423d47238232 0x20ce19488f48f77 0x1b32426caa70a3d 0x10418a46818d02)) (q (w 0x13345ab4865824a 0x22e621f893e9157 0x150a467c12b0cc9 0x182a46cc2950536) (w 0x9cc2e647658eca 0x10c025823291bb 0x141c27e48e1879e 0x242e3288a9e89fb)))) (q (q (q (w 0x1c8c33783cd08fd 0x2d261ca880c932b 0x30a25abc0670469 0x21ac3ff8c2585be) (w 0xed601183b498c7 0x25f6080832b12f9 0x8ba64cc32b0645 0xb1455b4c9d83aa)) (q (w 0x329610b85529943 0x9e00f80270469 0xbca64cc2df1931 0x1720e4c1c906be) (w 0x16a4547405d8126 0x32be2c48538951f 0x32ce1c083870d99 0x612048c2990121))) (q (q (w 0x2fb44274299868e 0x22ea65ac84710a6 0x259265bc6510c9e 0x9fc54989a30692) (w 0x96c3088a63195e 0x32e657987a092cb 0x173265dcaf30ff5 0x102e55383f10816)) (q (w 0x32f629285a90aa1 0xc4a65fc5b71511 0x8c1184cc1824e 0x8e5fd866f0052) (w 0xe72014c59503cd 0x24745db423182f6 0x98a48ec8471092 0x96c04a426384b6))))) (q (q (q (q (w 0x100e12d8402812b 0x26624e6c25b1399 0x96c1b7499984b6 0x27fe12d89fe86df) (w 0x25fa4d4c25b1351 0x96c4d6497f84b6 0x26e612d89b8935b 0x2a0a543c25b150d)) (q (w 0x96c41f4a8384b6 0x4612d8010907f 0x5a00ac25b0029 0x96c595401784b6) (w 0x220612d88809657 0x2e1259ec25b1679 0x96c5bf4b8584b6 0x2cee12d8b3a96ff))) (q (q (w 0x314a58fc25b163d 0x96c6254c5384b6 0x2cc612d8b309897 0x283a0c9c25b0325) (w 0x96c6494a0f84b6 0x96e12d87349927 0x9be117826f03a9 0xc9239ac0110ebd)) (q (w 0xe0c4c74cc3827e 0x106c63e859a998b 0x331e0cd8b1d0c6a 0x1cbe00880170e5d) (w 0x331a664c0170e2d 0x1cea663c3750c22 0x1cee0088017002a 0x1cd25d1c1dd1745)))) (q (q (q (w 0x14e239ac017002a 0x171a665c1d90b1a 0x5c3854ccd8eb2 0x2e0c4dc4ccf8022) (w 0x334e1cb8be099a3 0xe5c1314cd5935a 0x33665438c2a99af 0x1ea266dc2e110dd)) (q (w 0x1f9a66ec83b01da 0x311266fc7a101da 0x546644c45808e 0xd7c4c74cc98022) (w 0x3b44224ce186b2 0x16c44d64ce38f66 0x339e103824899cb 0x1922674c5950c61))) (q (q (w 0x193c4b24ceb872e 0x1ef4076884e92cb 0x1e7c07887a699db 0x3b43da40f193de) (w 0x22c2cd4cef908e 0x33c60cd86350112 0x1e02605c3971815 0x1e0a3c0c1b70376)) (q (w 0x1e063c087c3037a 0x1e0e3278cd51639 0x2e4266ac1dd1869 0x25c05b4b9192fe) (w 0xb3c16a826299e7 0x2f6267bc24719eb 0x5941314cf9823e 0xdbc0cd81950112)))))) (q (q (q (q (q (w 0x33f60ee8c8a99f7 0xe2e1c8838b04c5 0x145a349c69307c1 0x33fe54f8a47086a) (w 0x18c42f282a31359 0x31ce2c7844f18e6 0x26b467a85b10bc1 0x18bc318841306da)) (q (w 0x322a680c6110b1e 0x5400c4d0383ae 0x145400cc011002e 0x193c68087830a1a) (w 0x66c166836e9a03 0x3416228808b0182 0x64a513ca270f51 0x26b4319419382c6))) (q (q (w 0x342620a83ee9a0f 0x2e5a685c5ef0a65 0x32de30888bb196e 0xc42686c04d0485) (w 0xc462d382970706 0xb562d482d50bb9 0x1cba667c015199d 0x168c2e5472f802a)) (q (w 0x330414a82009a1f 0x82c6614d1197f6 0x64e09681929987 0x19ba689c61504c5) (w 0x98a68ac0df01d6 0x233268bc38b0cce 0x15bc0f7820d0a86 0x4fc09c888a919b)))) (q (q (q (w 0x1f7c07387be9a33 0x347627c87fc9a37 0x347e3ea80e70f65 0x1e82690c7711505) (w 0x340a691c7c301ce 0x340e1c8838b13fe 0x51a692c4f114fd 0xc7c68182a11a1a)) (q (w 0x340e16f89ff040a 0x442686c1d712fd 0x349e065800d026a 0x1d5e18189ad0ead) (w 0x34a629c83eb0499 0x24ca695cc570361 0x32c1924d2d8c9a 0x91412482a1124e))) (q (q (w 0x774616822118fe 0x232467e89ad040a 0x340c67e4d2f91ce 0x281c2464d0383ba) (w 0x11441f083ee940f 0x9e416e859d07e6 0x8341268237135a 0x31fc03b8039040a)) (q (w 0x340c2df8d270222 0x12340658a0902ae 0x281c61681dd19fa 0x9e41428d28846f) (w 0xd244d689ff06f6 0x29f450381dd19fa 0x118c69782371442 0x180c2ff85f908ee))))) (q (q (q (q (w 0x281e0ec8a22846f 0x214c63fc64d1571 0x17e42ff823710a2 0xcc41948850846f) (w 0x222a11bc5f9046e 0x1542096c12d0262 0x279c55741318b5a 0x16dc59f4aaf84c6)) (q (w 0x2f3259fc2091816 0x81c1254d038ce6 0x1a7c4874d27859e 0x34c6286876e9a53) (w 0x1d9a699c2c90f35 0x1654131476786ea 0x299c51182629a6b 0x93414f89ad1866))) (q (q (w 0x77403f8d378492 0x339a69dc8c91a73 0xe41d48263124e 0xc0429a8a2305c6) (w 0x884619830914ce 0x2bdc3244a2383ba 0xacc122837d09e2 0x2cb43288c6f1462)) (q (w 0xd5c1ba87df1a36 0x7742ff88e71446 0x1efc09286031192 0x34ec25485f910d2) (w 0x17fc473847708c6 0x288e11b85f90c06 0x19ba619c5b70909 0x339e47583f11136)))) (q (q (q (w 0x34ee08089ff0611 0x1d7269ec5ff1409 0x20645bd4d3f8dfe 0x34de0ee8d3696f7) (w 0xfc26a0c4a71445 0x12c1414d439a2a 0x351e1be83129a8b 0x243a6a4c5ff10d5)) (q (w 0x1c424d4d4b943a 0xf1e1e383ee8937 0x98a6a6c64d1309 0xc0c18482e103ae) (w 0x22fa6a8c9ff1a9f 0x7f43394d538bfe 0x19ea339c995079a 0x355627b843f0796))) (q (q (w 0x22ca6abc3c91799 0x353469e4d598c06 0xfac4cc4d3d9446 0x7745d18a691ab7) (w 0x356c66a4d5d930a 0x7ec2a14cd58a4a 0x160465341fb8b46 0xdf45948998994f)) (q (w 0x14fc38b831700e2 0x30f407d81090b3e 0x14a4265851b0fc2 0x1e726adc98509e2) (w 0x10f422283ef00fa 0x356c51585210762 0x239466a87a311aa 0x1d6439e8bb5130a)))))))) (q (q (q (q (q (q (q (w 0x13dc27983c91206 0x28cc34a869b0d3e 0x4940a885ff18da 0xe8c4de8d531a92) (w 0x8dc6ae80d90946 0x28ae69e8a231a82 0x34f65d188250751 0x288e5118d4d1455)) (q (w 0x288c515c5ff10a5 0x354e68a8aa69a83 0x17e442889831a81 0x1a7c6214a239446) (w 0x287650e81529887 0xe143fe861114ad 0x138c4aa4a5786fa 0x346c6a0c37509c7))) (q (q (w 0x357615d839e9ab7 0x24223bec77d08f9 0x239c3df81251ab6 0x22f452b85f9117a) (w 0x192a52bc5f911ce 0x1dbc28a8d5b8b76 0x12a26afc5f1141a 0x21a42ff8a570a32)) (q (w 0x8dc23b8463066e 0x8842fc8a23129e 0x35865a88a2a94af 0x24226abc9011aad) (w 0x128c4224d63824a 0x17e452b88511acb 0x339c0258c609acf 0x240c4808317179a)))) (q (q (q (w 0xa2c06f80eb0dea 0xd5c1b78b2d073a 0x1f2430686110c66 0x132c26384c110a6) (w 0x359c1d184bf0992 0x253c3d3812510a2 0x20ec11085f91446 0x642306ca57046e)) (q (w 0x1f40dc80b70356 0xa1c4278ba10f12 0x2d342bc859104fa 0xe5c06c80f106de) (w 0x2d441cb89b91212 0x13c42ff88530c9a 0x18345f18b9b0fce 0x253c3d381251ace))) (q (q (w 0x8dc41d82211446 0x2de52b85f910a2 0x1bfc6aa825f0741 0x16dc394884f1092) (w 0xd5c1b7847d181e 0x2d44523863309e2 0x214c3e4864d0c22 0x132426584c70982)) (q (w 0x13c46b041ab897e 0xe0c3f381ab1736 0x2dc1be837f070a 0x20ec3d381251ace) (w 0x288c4a78a5710a2 0x8842fc82370746 0x1d403783ae816f 0x77440b8d371842))))) (q (q (q (q (w 0x97e2da8a88846f 0xb3e2d882cf14d5 0x18362c583b90a71 0x298a4a7c5251841) (w 0x288e30882cf135a 0x33d252bc5151a61 0x181c05b4a6b871e 0x6cc62b864a965b)) (q (w 0x77c1df85389843 0xc542138d4498c3 0xeaa673c47f08fa 0xdfc6584a5994b2) (w 0x33d614f821e9963 0x1c5a698c1ef0629 0x317a6a2c139027e 0x358627c8c5f870a))) (q (q (w 0x199a6b3c4450a41 0x19946594667871e 0xe461c883269ad3 0x32326b5c4f91911) (w 0x31166228d6d8d72 0x8344a283e70495 0x35c6251885c9adf 0x31d61e683cb18e9)) (q (w 0xe7a6b9c4450b95 0x11144a68d758592 0x7f41e68a2e9aef 0x2e7e1648b9e9af3) (w 0x3312682c4eb1a09 0xe5c5234cc586fe 0x16544a84d7b8b6e 0x35fe14586d29afb)))) (q (q (q (w 0x165426e897f19fd 0x98a6c0c9510c66 0xc9c2f782e50262 0x47c0a84d838716) (w 0x1e8c5568c749b0b 0x14543974d8788f6 0xdbc3194d898a1a 0x35e60958d789b17)) (q (w 0x153c0f783c9145d 0x10d454f4a2f8aa2 0x1cd26c6c6110c8a 0x11341f74d8f8966) (w 0x26b46be89b89b23 0x2be26c9ca9f072e 0x16ac2aa4d95887e 0x3402783c69b2f))) (q (q (w 0x366603e8800878f 0x14d26cdc4b30edd 0x14d2014c5310052 0x154a6cec3bf03ca) (w 0x29bc5ce4d9f80ae 0x2e762db855094df 0x3686427856b103d 0x23424a7c1dd129d)) (q (w 0x30d2417c82f0ad6 0xc5261ac3bf03be 0x12d42304c7b98f6 0x1b6636c82f29b47) (w 0x3696463855f1181 0xb526cbc3d31b2d 0x96c5ce42d58b22 0xee44e2425b84c6)))))) (q (q (q (q (q (w 0x2e7626e8632938b 0x98a6d3c59104c5 0x35ec2c88da9871e 0x178a6d5cb4d101a) (w 0xf945874dad87ca 0x21421f2c9bf0636 0x16ac5fa49bf8c0e 0x201e403826297eb)) (q (w 0xdbc1bb85b11895 0x36c619e89829b5f 0x25fc2d78d9b0c8d 0x18cc2c8858f1896) (w 0x366e327861112a2 0x14cc1f482770bc9 0x14945db83fd87fa 0xff61fe85309b67))) (q (q (w 0x18444a88b8306dd 0x340f34db58b12 0x1834614827f0436 0x12cc48984ed0226) (w 0x36bc5c18af309e2 0x35ac3f38a6308c6 0x36bc4f74db7908a 0x179c2f78a631b6e)) (q (w 0xcf43d384a307fa 0x36cc5dc860712ba 0x285c2c4865912c2 0xe3c66b4961937e) (w 0x335e253874e93df 0x2e239fc73f0a89 0x16dc1b74db3889a 0xc6c2aa4db79896)))) (q (q (q (w 0x36ee2db8c4a9b73 0x291a6dbc3771b6d 0xe2c2014dbd8b7a 0x37063358ce09b7f) (w 0x32ee27884f91975 0x2bcc286851516cd 0x34d630a8d349b87 0x18d42ca838b100d)) (q (w 0x33b62538cec900f 0x36c26c0c6111b01 0x13ac3174db1894e 0x129c65c4dc58b26) (w 0x14346674cb99b62 0x13e457987e69b8f 0x1c8c45c4dc989e2 0x544149851d0a3e))) (q (q (w 0x1be437e86991292 0x20646c786328527 0xdf41ab8b511b1a 0x22e6308839f0742) (w 0xcf445c8dc90525 0x212c4c1895d0f4e 0x258442782c5107a 0x181c6b28607103e)) (q (w 0x372603181529b1f 0x10fc5538af90e46 0x1e8c28e851f0982 0x1be437e86991292) (w 0x25743d388b901d6 0xb1441e884b0c3a 0x53c19e495d909e 0x1f9c5798cb91306))))) (q (q (q (q (w 0x25844ae84f109f2 0x35946c78607103e 0x1cea4aec64d0c0e 0x34d431b473b8a1a) (w 0x36f24b0c36f0c66 0x4644d34cb99b1a 0x34d61a48378934f 0x1a521c8c2130721)) (q (w 0x1b1c0134d65989e 0x296e2db8a5a9b1f 0x1dbc172816906a9 0x16542c9826312fe) (w 0x184452d836f0c6a 0xe1c6068cb282d3 0x254a6dec385181b 0x22c20e45a18b42))) (q (q (w 0x164c1dc84eb08a2 0x372e4ae89be92a7 0x8d41af80411819 0x1b1c1d0839f13aa) (w 0x159c0e782c50dfe 0x25364a683a093ab 0x18d43cd8357088a 0x295c597859312a6)) (q (w 0x303630884f10a2a 0x1b1448089491b0d 0x118235fc4f90d7e 0x27441aa80d50976) (w 0x14245ef40d585ca 0x12ee16f887288c3 0x2c5a439c2df191d 0x15ac6504b178ca2)))) (q (q (q (w 0x2206289888097bf 0xb62647c5631951 0x187448e42d98f56 0xa0e1d382828f57) (w 0x2aba1dac3a70769 0xcd469c491d93fe 0x8de19a8236955f 0x1c1a650c64f1b5d)) (q (w 0xe9c64f4707874a 0x32a616f8cda993f 0x336266dc3291a5d 0x15b46534cd98652) (w 0x15c62b68570994f 0x36aa63ac3a718e9 0x193c6da4d2f8c9a 0x15be2b785a09a73))) (q (q (w 0x3412003c0071a21 0x17ac6af45a180fa 0xe961d2840a9a0b 0x25a2205c80b19cd) (w 0x349c2cd480b86ea 0xb84131841707d6 0x2f6c006828103d2 0x18d42f884750a5e)) (q (w 0xc2427483030bd6 0xea297c375021a 0x10c1da403b9396 0x3de07b8192876b) (w 0x34120c9c11f17c5 0xdbc40349cb872e 0xe9655b83a4900f 0x8ea5edcc6912b9))))))) (q (q (q (q (q (q (w 0xf4c1298d97078e 0x2ff469785170896 0x12cc40c864d0c22 0x19343088bfd0c66) (w 0xa846d68b0e8477 0x203411d89ad054a 0x118c508864d0b52 0x8ee4c184a308ee)) (q (w 0x180c60885b50cd1 0xf1e5b18c6d09e2 0x16d43d085151345 0xf1c3d48cd717ca) (w 0x206425f8d590c9a 0x18441ba8ae112de 0x243a1e3c3390c9a 0xb141cf8b63147a))) (q (q (w 0x12cc54f837d1382 0x118c40c863309da 0x26b2508c64d0c22 0x47c09287e91af6) (w 0x1e82587c3571462 0x132c5f289ad1af6 0x2c3e58787a90f3e 0x26b427885b71821)) (q (w 0x21743ea87b318de 0xce41e38a11161e 0x193430782c50c9a 0x2a7c65f8c528673) (w 0x8ec2518338878f 0xce61d58b708477 0x371400a80170022 0x98a508c52515c2)))) (q (q (q (w 0x12d454f8bd106a2 0x206431984ed0966 0x12142db864d0c22 0x324423189ad0a4a) (w 0x128c29284850b6e 0x193424285b51422 0x8ee11d85250c22 0x1a5454f89031a8d)) (q (w 0x494487835189e2 0x129c32687a518da 0x25745ed823b1042 0x25fc2ca8b4c8477) (w 0x29ec5de8b3b150e 0x257416f832d0c9a 0x26dc34a423b8476 0x29ee09281511423))) (q (q (w 0x2c9c6398d8919a1 0x2062587c64d0c22 0x13c46c482931532 0x219c1628b631b26) (w 0xe8c6b587e9161e 0xccc6b888630c9a 0xd440a8429385da 0xcce092864d18da)) (q (w 0x1a5454f890314a1 0x494636815109e2 0x21be6c9886e86a3 0x1e7a199c3330525) (w 0x294625f84cb12de 0xee440c82f90a71 0x14343a74b0f8b26 0x1e8465fc51517b7))))) (q (q (q (q (w 0x35843d04cd79ac2 0x1ed45878cd71b26 0xccc495864d0c06 0x20b2149c9830526) (w 0x1f946c983338c06 0x335e6368d6b09e2 0x1e9466b84a31055 0x8ec32682931042)) (q (w 0xe3c59e423b92ba 0x8ee253823a8527 0x1f924aec5071b25 0x335e5f284f11b26) (w 0x298a673c4210505 0x3332611c5891846 0x1d0a682c6fb0af2 0xcc450c47438af2))) (q (q (w 0xd4250cc23b1306 0x14941e4855303de 0x193450c8a171466 0x344630387a6942f) (w 0x285e11d833b142e 0x21241a8853d016d 0x193451986071096 0x8ec19d8a171a22)) (q (w 0x369a1a8c9831432 0xdbc31986370c2a 0x18de1f585388c2b 0x8ee11d8d4d06a1) (w 0x213a1a8c3d507dd 0x16ec3b74a179772 0x59c31a88070b26 0xe540d981b50316)))) (q (q (q (w 0xc9a50cc6110846 0x8ec4df4d278bd6 0x94c53586489a5f 0x179c31a4a6b8b5e) (w 0x30344a98d329a8f 0x14f423f4c0d94ae 0x9cc2e34d33862a 0xe2c5388d169abf)) (q (w 0x366c6728c4a94e3 0x3342672cb270c9e 0x193c6398b2714ae 0x35844344d178c22) (w 0x35c611d8d2f19ca 0x21a468b8c5f0ff9 0x317e11d8d2f19ca 0x259439084bf1945))) (q (q (w 0x290c46486e117da 0x2ff446981f50aba 0x345c3fe8c5f09e2 0x3394434864f0c22) (w 0x334a62fc23b1a5e 0x298c63989ad14ae 0x2b3c651c64f0c22 0x35c46c3c7fd1a2f)) (q (w 0x35c611d8d2f11c6 0x1e0a6c4c1251259 0x328c3fe4d978a0e 0x1b9c30187771192) (w 0x35c46c4847d0e52 0x34bc4718ce510d2 0x4a46c34ca38476 0x8ec6978ce510d2)))))) (q (q (q (q (q (w 0x167c4f786489ae3 0x2c9c27c8c7b0ffa 0x234c6978ce510d2 0x184432784f117fa) (w 0x243c4964d878476 0x1ff452186e50d3a 0x7d46b88d871a2e 0x328c2788bfd11a6)) (q (w 0x21a4327861118be 0x8ec69788e319ca 0x35ec149880c98bf 0x238a6b8c64f0c22) (w 0x345e11d8d2f1a2e 0x13e445e8a23159d 0x193c6518d170ffa 0x317c41b8d2f11c6))) (q (q (w 0x2b4c4a84a238476 0x4cc27e84a895a7 0x21a4697846308ee 0x368c36b4c5f8476) (w 0xa0410b86350a4e 0x3e4180888b03c2 0xc843ab89ad18aa 0x25f464c8c811506)) (q (w 0x1ff408f87bf0656 0x11dc43482df18be 0x1844697823b08c6 0x16d454247578226) (w 0xe5c5f84c558a2a 0x16543b7891d013a 0x199c07b841b02ce 0x30340cd81950c6a)))) (q (q (q (w 0x1f7c0808375036e 0x3de30884bf0996 0xb84333c16d06a9 0x26b4131838f871e) (w 0x271452b876f1816 0x234c2928bf71922 0x8ca5f8c6110ac2 0xe7c232830d076a)) (q (w 0x1ccc37f86c70e42 0x10144a1851d0e7a 0x3dc09382c514ae 0x180c4648bf10226) (w 0x4a43fe81250f7e 0xc3611d8d2f1446 0x26b4131838f0edd 0x302c5fb8c91138a))) (q (q (w 0x121c7c6110a4a 0x8bc1bf83630042 0xe7c1d08b8b0466 0x1cf437f86e70d8e) (w 0x1ba2002c1f50a3a 0x2e2c117837f04da 0x1b9c363839f0742 0x7d428e873d0dfe)) (q (w 0xc341c788d3000a 0x180c46480f717e2 0xbb444488db0c3a 0x44c41b82c51a5e) (w 0x1efc09487fd024e 0x8ec3ab8d89024a 0x8c1d240059446 0x1b1c390875508ca))))) (q (q (q (q (w 0x1d1c3a089870dce 0xe3c46981f50a8a 0x180c46480f717e2 0x13c423c84f709e6) (w 0x1ff43df8d89000a 0x1d5c09481250256 0xb1469788890226 0x16511823b106e)) (q (w 0x1bac1c4824f06d1 0x132c2608aa70de2 0x8e1a2851d0a3e 0x23242c38bf10b8d) (w 0x1d241c4824f0c06 0xfc4347859f0de2 0x13c427b84f30846 0xe7c3d183450046))) (q (q (w 0x28c43ac86fd0e7a 0x54434d869d0d3e 0x4cc27e87bf117a 0x222446d861d033a) (w 0xb143088d2f05da 0x8e11d88691446 0x5a62928bf702d1 0xc3611d8d6b0f7d)) (q (w 0x25f43ef84cb17c5 0x1ff44348d2f061a 0x8ec41b80050046 0x8ec64487be861b) (w 0xc040f08a8286d3 0xcac4398a870ee2 0x8ec30188c906d2 0xda63288d2f05be)))) (q (q (q (w 0x26b44a88595159d 0x13c4323839312fe 0xc3445e865106d2 0x34bc43480230ffa) (w 0x1411d88370c22 0x164c4e5891c8047 0x79431a8c7d060e 0x4b41ba81b70202)) (q (w 0x12fc26580f70fbe 0xe3c46940f78c22 0x2e6a186c1f5025b 0x34bc30188c901ee) (w 0x8ec63687bf1446 0xda45ee87fc86d3 0x8ec23e87290dfe 0x8ba1b4ca23058a))) (q (q (w 0x234c0fa83a58ac2 0x9b43ef891d1816 0x1e8c4b1826506c6 0xdfc1c183530e7a) (w 0x352c518869b0d3e 0xb1444488db02a2 0x843d18706876b 0x25242328233045e)) (q (w 0x1b8c372872106a6 0x234c0fa83150dc2 0x23245f880f7071e 0x1ff41da87bf0c06) (w 0x13c427c84f709e6 0x184469788db06d2 0x288c11d8837058a 0x24b21b4c023000a)))))))))) (q (q (q (q (q (w 0x11f4394869f02a2 0x23221dac369000a 0x240c3018315061a 0x20dc49681510d2a) (w 0x34bc1b48023000a 0xc361da84f10476 0xed63df89071b09 0xc343fe8929070a)) (q (w 0x8ec002802306d2 0x26b40eb89f8800b 0xc7c1c9897f0047 0x336c2ac88d3041a) (w 0xc3630e82df0652 0x1efc1b4caaf159d 0xc34434812508cb 0x8ec69788db165a))) (q (q (w 0x21a4636846489fb 0x34bc46d8b2d061a 0x119651180050476 0x544519853d1421) (w 0x2abc1c787bf11a6 0x13e43fe86031192 0xc34434846509e2 0x8ec69788db165a)) (q (w 0x1b86511800509fa 0xc54464853d0259 0x28cc34a86031206 0xc34434892d02a2) (w 0x1427e88db165a 0x8ec69786e11446 0xed2096c46509e2 0x4b43fe838506d2)))) (q (q (q (w 0x2cb4186886909fa 0x34bc11d88db000a 0x240420540059446 0x4940a986951206) (w 0x2a9c20083f0825b 0x18c096423b927e 0x9ba096cd150ce6 0x1acc39e8a030d8e)) (q (w 0x1304398884c84df 0xc3623e8b9b1202 0xc3427b84f30475 0x3ac2b3812d0477) (w 0x4b6162812501be 0xc343948b371a29 0x2872186c12508fa 0x17c1f7436980ce))) (q (q (w 0x12345b143b582a6 0x26e43f644018c9a 0x16c40088017002a 0x102e32689a30b5e) (w 0x1e846398cbf19a1 0x193430881250252 0x303c48e4465964e 0x13e420544fd964e)) (q (w 0x33fc1be877d09e2 0x11dc5708b4b09fa 0x2c72205cb270c9a 0x33444d6850d09da) (w 0x2c9c326861118e6 0x358469144fd981e 0x118c232840b09fa 0x6e456644018802))))) (q (w 0x363421e878b0732 0xb142b38a031742 0x2cec42f88670e5e 0x95c12c827d050e) (w 0x20645bd84bf0af2 0xdd4570896f12a2 0x289a1ccc64d0c22 0x1ccc3991676))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1139476682261569556),(3,93702598165064096694992915),(4,193528073035870),(5,207993875794555023565875363844),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,981897982155915292),(17,76471347316702669704634537),(19,10920940892388331790341),(20,76473007717332334281031812),(21,130868728892618215167950853),(22,515044718053547161499015979150),(26,66497856797758229383905413),(29,1153060607123431581),(35,1612345848115683335),(40,127008760733831),(46,59847953106111429574983815),(60,7464798320405253631385951831597073),(72,9961593115210722435078),(74,4422080338314117699579800034803847),(80,113260906021007),(91,6235476935654773530676),(100,1878015339741216787),(106,619038331847659695132846284983),(107,968373436358566035),(120,810733705034899477),(121,215421516141055859897210675204),(122,18858582120),(123,344406966036979039007895529345401167257685),(144,14647012062339038109700),(150,153825244167971892254474194973240657649685),(152,1085494518957334694),(153,100617461948569),(157,9150553421901131186296),(164,963870386419859607),(166,954848893111279751),(172,140750239948895),(180,626472621802645733434830594168),(184,116010960257179),(201,436899747228540953),(203,66498484090639526938230929),(208,10551960978765486694414),(211,67405731857672160349945996),(213,186341278079268960775461408476533454167110825592340502),(214,1540281106178498585),(225,8781650096413811916950),(226,1031445275242807444),(228,1387137825308483604),(229,10920940921525658525704),(232,89464348029139843910148101),(233,10773348923201055662084),(234,10773348927599370608644),(241,1062975419295572101),(246,8523422683936004055175),(251,89464348038143194538647559),(253,13208377720715449131055),(255,10846928735012546469894),(256,10847144907794660253702),(257,10847144912193109417990),(280,1441203012210237461),(283,9335137994713458876569),(285,555359600310604974353136555118547404455958),(286,594282856124500891624589729940),(287,6936791021115222950025),(297,140753663287472),(298,1806001728584532012),(301,1040455771220181161),(303,1139537714419056847),(304,2535563670948496279326199804018734),(305,12483674284),(311,36906852577957751180318061013188311302952737619972),(321,3763487110841554223108),(326,13209309965838314881071),(329,633901773896662835424132448415),(331,1648378493358686247),(332,85837127677307999794470924),(351,175925887344657),(357,18610368442077862137924355328336510980),(359,1153054010858922153),(362,9445872508951669874857),(364,885524789128048197636),(375,1441181021038223381),(390,153825244086834826199631800995802257760277),(391,279253416688271382),(392,13504412838869617721399),(409,125355600551976),(412,69823804830813652513767556),(423,1121527164602957921),(424,936862535100989575),(425,3481897),(436,2287612460463764455441),(439,139100905914525),(453,105015642783903),(455,626472621802645734534208020600),(456,8523220018653901873302),(460,2821383228733041793236061364548459796596334613),(465,1491011),(466,89464680079540369936924708),(468,108311694327940),(469,109411205955716),(470,116008275722372),(471,124804368744580),(473,1459221260487196741),(474,10331113538864646660118),(483,77380587633864479751258332),(487,1468229558850871302),(496,1035945575865442438),(498,633898146676437097771573895341),(504,15053020595190753755202),(506,112709740839044),(508,1540282755446349903),(509,113809252466820),(510,77380144848955216493969576),(511,120406322233476),(512,344407132433983813375970243666734370955285),(513,8523251547150365327510),(529,1126030763625996447),(530,1612345848116158543),(532,13209454081026391023695),(560,120410953269398),(569,1031448573777313941),(577,423386198426705951),(578,136905171460322),(582,140754199961781),(584,13577871053491706593328),(589,1040432680335081607),(598,127008760971399),(605,959367338091946117),(625,139103321948317),(637,1585320400517718047),(639,163281168023574),(645,9150589481488032718968),(648,14942159953224739758086),(657,436900847075950640),(659,15436906723),(663,1139527816062607517),(677,163279154626568),(678,131404995559591),(695,279808000370424893023302664236),(696,279807395833728110513388732462),(697,959367336615452819),(698,391847256468676633),(699,1002816059063685925770140729350),(702,13577312604388730732585),(703,1010265462141191375150966882370),(707,13429788191944442740780),(717,1080994217999302828),(718,1135039063399170220),(720,76472122016891824709468305),(722,136905372786914),(723,1648378493358686254),(734,1080995317645164718),(774,132506520756388),(778,9445872508950931685533),(795,129757741351049),(810,247718872306884616),(815,1751936540138848260),(816,67103463518287554891923598),(817,1769950938648330244),(818,1787965337157812228),(819,75565944255605904046964895),(820,1026940575633997924),(821,1823994134176776196),(822,13614165527149926465544),(823,1842008532686258180),(824,959366236768223379),(826,423386197419933718),(827,1769972931565568044),(828,11843318661460032880688),(829,3579091736498750930966),(832,1193512179262144556),(833,3350793),(836,3318031),(837,3481873),(838,3547409),(839,14352044320389790793794),(840,127006881996966),(841,9445858992104333172870),(844,3449113),(846,3514649),(847,3547417),(848,3318043),(849,3350811),(850,3416349),(851,3514653),(852,3547421),(853,3383583),(854,2547999),(855,3547423),(856,3252517),(858,3350821),(859,3186983),(860,3252519),(862,3350823),(863,404274229397705819486024895144542190321668),(864,2892073),(865,1585320401323089951),(867,3547433),(868,12876304794493026664514),(869,14942340130748496445506),(870,1783483730447679532),(871,3252551),(872,1126024165952250003),(873,1842030525603495980),(874,277330608654923736974124138512),(875,139103389237426),(876,1265544484197007380),(878,3547445),(879,6715326459403781218327),(883,3547447),(884,307041168527758110209454997532),(887,14757679017633627095070),(888,3350847),(889,1080994217999302797),(895,3547457),(896,3318087),(897,9335178527112722612397),(898,3219781),(900,14942367147398458343440),(901,756685010740740136),(902,1022438075987951764),(903,1026900988382969956),(904,130856783405215),(905,14610298737421724516418),(906,954843394345042004),(907,1134987379439861884),(908,1080944183911415920),(911,963850593599782998),(913,15089828501747556081668),(915,123159530414176),(917,20605184100368234344513846969725632540),(918,436899746759016496),(919,981897982156128310),(922,981897982156111924),(924,175925887311889),(925,8486506689886686535782),(927,1337626270846468134),(929,71633024271780577488011302),(930,3481959),(933,307042076661112988414421516332),(935,981897982155882520),(940,3481969),(941,1008926177124515936),(943,810728206269186100),(946,66527433310268),(947,9334881263145278742681),(951,1117012568181407864),(954,3121473),(955,170430141227039),(958,423386197889835030),(960,725163654659670032),(961,9335137990867785523359),(962,131957302001805),(977,1585329197751640141),(981,76471790025011701868167220),(982,9445872513899875238061),(989,188029843783767),(994,9445872508950931800237),(999,77380587633869427754893516),(1009,153825244086824920865227695141825403731972),(1024,62870599741582824055120008),(1025,1121500773102297223),(1026,7896165820435117408342),(1027,626473226191728011716364329117),(1028,1130504673687732372),(1029,1139511872942481555),(1030,139104396042430),(1031,13208413752811003355174),(1032,13208413748962577801223),(1033,1139543212245295261),(1034,269899643983874462136911577092),(1035,1031423831812808851),(1036,139104932700348),(1037,13208364209366676987945),(1038,1116968032187777040),(1042,8449437547607555735699),(1047,8855473075661977755750),(1049,855784546662424726),(1055,828762948696899734),(1062,1010265461698437987236542365762),(1066,77380144857966262764421296),(1067,15302557817),(1074,11437373169105750794247),(1079,77380587539283937156579509),(1081,1031424932129742981),(1083,8855464075059792781364),(1085,8855464076159304409142),(1087,8855464092651978825812),(1088,1139543211305771167),(1089,77380144857966262831538351),(1091,1080990362527146085),(1093,1116972980930379896),(1095,16913301625),(1101,1540287703248461831),(1109,1585335794821341201),(1116,96723511441683680269336624),(1122,3300654586388159899674493626128887334977028100),(1126,13208693008427788361832),(1127,119989097627488584571437060),(1132,1612345848116011055),(1134,111225344837124888237309997),(1136,807226369962101599172454383657),(1140,170978085101599),(1141,1540287703919812687),(1142,8855473083358559150134),(1143,7859137221553789517971),(1144,626473226892776360600414953525),(1145,2892057),(1146,855785096552554646),(1147,127008760193063),(1148,1265563178176659478),(1149,3468379737509561810952),(1150,3579060201952221798408),(1151,12618009843414641926169),(1152,3383639),(1153,3383607),(1154,1265545583842869270),(1155,154485544902678),(1156,279253415144636436),(1157,139103322226878),(1158,3416445),(1159,1261055728110739476),(1160,391851652166107156),(1161,423386195406536724),(1162,1396163717401862175),(1163,140754468831452),(1164,981885336094474395),(1165,139104932954332),(1166,815247201609703581),(1167,98964100251700),(1168,8053751832),(1169,136899398893592),(1170,83570937462808),(1171,9150242661430939549736),(1172,10268639328),(1173,136899398991896),(1174,8053850136),(1175,2892061),(1176,2629929),(1177,140754468700348),(1178,2892087),(1179,833265447134494760),(1180,111225640025578959729721392),(1181,828762948696793238),(1182,1139543212245663940),(1184,1589822351347335190),(1185,436900847076171846),(1186,1040455772025577641),(1187,127008761372838),(1188,3514721),(1189,2892097),(1190,436900846270644272),(1191,9335137995816191828137),(1192,140754468831420),(1193,1139536613564719249),(1194,139103322210492),(1195,32989040074774),(1196,30239791300639),(1197,689132662241525788),(1198,9445872502354197520543),(1199,61151627840759840220177423281523654704),(1200,9445872502353861918877),(1201,262470492037476332793191841836),(1202,1139543212245631172),(1203,132507191689388),(1204,846777897163399315),(1205,959370087072440467),(1206,118210855846020),(1207,9445872513898734067869),(1208,21476401200),(1209,3416373),(1210,9445872508949925167261),(1211,10268639318),(1212,8855464059666629992472),(1213,1071983718196240553),(1214,1139511323186667673),(1215,12819292332),(1216,69219120699700039325655188),(1217,16980582584),(1218,140754199945385),(1219,3383655),(1220,18135842811236782081998860),(1221,1153060609606516829),(1222,176478126571600),(1223,1819512527466643500),(1224,15302295673),(1225,9445872513899069612189),(1226,1012738319093439244299231444996),(1227,53198639728292136364343429),(1228,636377351706831180215142916232),(1229,125909249728676),(1230,1017933926403367090),(1231,436899746759032880),(1232,227055460081734),(1233,140754468847838),(1234,5829855722268025618455),(1235,144296839149656700434263349706304727998468),(1236,9298240002969432588484),(1237,76171182140342292813521032),(1238,139100905971886),(1239,3449129),(1240,3023145),(1241,959382182504931349),(1242,4503234731298564917676309767921806),(1243,227052842434582),(1244,1153043562075881631),(1245,828762948898160788),(1246,138548666343448),(1247,136351522422869),(1248,125354526810136),(1249,1139531116677685405),(1250,139103590695117),(1251,1139536614974398628),(1252,1139534964633067667),(1253,614084757932705243579309858936),(1254,6789226077373397647508),(1255,8523224525002509770911),(1256,1126024165750956215),(1257,3514711),(1258,8782563164870349599983249622638623),(1259,10957874945921974403120),(1260,1139534965237235890),(1261,436900847075967036),(1262,188572754493532),(1263,9335174030111373131952),(1264,136904230830164),(1265,117661971955765),(1266,66499000599473590939918484),(1267,16845750444),(1268,136901412159542),(1269,725166955677581328),(1270,1585329197751713809),(1271,12819202207),(1272,193528073035868),(1273,1261030437330010129),(1274,1017933926738911410),(1275,153941761531924),(1276,846777897297813668),(1277,8449437548707872874653),(1278,137454927200319),(1279,103915996954781),(1280,34156213156237184021954608),(1281,34156139369260889183748144),(1282,138553766936661),(1283,1139536614974136489),(1284,141303955292272),(1285,75566055071195379098968221),(1286,990912328638914717),(1287,981897982156251301),(1289,1121499673590669445),(1290,828761849185280148),(1291,9335173998771398639668),(1292,344406966037080558856936103043005265592440),(1293,1121499673590669476),(1295,154487894016080),(1296,1121500773102297238),(1298,113260906135695),(1299,6715317487940734992405),(1300,2287643984011888607240),(1301,138550545391668),(1302,138550545711189),(1303,8781690634850322014230),(1304,270242367599198228),(1306,1126030763424727199),(1307,130856582103199),(1308,1261038134985170951),(1309,116560447381558),(1310,2629913),(1311,175930249445405),(1312,279249566853939220),(1313,1396163716931960863),(1314,1031448573777313925),(1315,140754468847806),(1316,62870636662092569238446216),(1317,176473294159880),(1318,270242367599198216),(1319,963857191877664901),(1320,5192923331759248162819077478981656),(1321,125358553669716),(1322,8523413684433733386406),(1323,1117015316825890936),(1324,7342632904285098229892),(1325,127008962437295),(1326,75564874335441879278280861),(1327,138552693194873),(1328,16913170553),(1329,9445872513900143747260),(1330,140753462124734),(1331,1022420481855627428),(1332,1022418282630906004),(1333,9445818455309170319519),(1334,1067447680156934276),(1335,1080989266169765993),(1336,549700692145356836058130727057),(1337,7674638256169192398983),(1338,1135011021691650204),(1339,8449437547608159715461),(1340,1076461478293684399),(1341,391843406701338644),(1342,828762948898250902),(1343,137453853196399),(1344,131951059410985),(1345,828762948898226326),(1346,8781650092015765151889),(1347,9445872480361213518005),(1348,139104194666718),(1349,132506520928461),(1350,9150620954452514644009),(1351,132506655170758),(1352,66527433310256),(1353,1153054010657718444),(1354,279807093712985176152765308945),(1355,193528878342238),(1356,21476384816),(1357,846777897163571333),(1358,138553767673942),(1359,140754468716734),(1360,13577880128860883583024),(1361,10330397380201695879190),(1362,13208364209916567019561),(1363,123314603042287727034376258),(1364,64079746868077093224218708),(1365,1261023840260128773),(1366,1585320401255964703),(1367,1139536611954204825),(1368,1072087508416986776079123554312),(1369,175929444237353),(1370,16644866260),(1371,1657386792460812336),(1372,140754199961769),(1373,1396149973036507155),(1374,1117018059497611305),(1375,9445818463005818855569),(1376,119996218156275477900419097),(1377,1080994217999442092),(1378,9150589481488167305336),(1379,846776247694557221),(1380,10921089541962830520356),(1381,1153060607593251003),(1383,136354743648341),(1384,15301812310),(1385,1153060609606656188),(1386,238051851206697),(1387,66527433293872),(1388,136353871233108),(1389,16644866134),(1390,1153054011596349489),(1391,7674638256169058181253),(1392,1153060607526084765),(1393,1153054011731837125),(1394,138553767657556),(1395,614081130122138649675026276472),(1396,136354743689336),(1397,138555109965944),(1398,74960337607122626161082516),(1399,72539681652918763341316112),(1400,139104396099806),(1401,1153060607727427743),(1402,139104395968702),(1403,1139542110049312935),(1404,168797668150216573936684183442075429158916),(1405,1540278906014343187),(1406,108312969494662),(1407,175930249535519),(1408,981902380337037398),(1409,9445872508950931742893),(1410,76171551124778208997392574),(1411,1126032413497737406),(1412,76170185763930494244798588),(1413,10367538570177045381128),(1414,31433842382078812268691464),(1415,9335174023512088584373),(1416,103911969849392),(1417,175925082054687),(1418,1396146123605008409),(1419,139104395993295),(1420,1153060609002537133),(1421,9297717489193711812632),(1422,139104395952316),(1423,981902929958592644),(1424,1819512527466668073),(1425,626472621138346745410595561624),(1426,1085494518957400239),(1427,139104395632813),(1428,130857119236286),(1429,1139543211775549621),(1431,9335169515514481582200),(1432,9335115471767049961629),(1433,15827729787694709129230),(1434,176475777458198),(1436,1117025213370474616),(1437,9335174022960856342696),(1438,77380587633869974691815598),(1439,1040453571458703519),(1440,1121528813870366817),(1441,2941239),(1442,207262103035942),(1443,1004420928631373854),(1444,1139543212379529375),(1446,139104932954300),(1447,31433842382079911780335624),(1448,139104932839614),(1449,1126021966526472382),(1450,1585335794821480533),(1451,89464347790445215033270289),(1452,1585335794821480477),(1453,154487894032464),(1454,3579091732646768836616),(1455,408554369103544751602471739409),(1456,959366236432547868),(1458,125358554136630),(1459,1080983771162443888),(1460,1010265461698437987236408148034),(1461,959376134184804486),(1462,138552693194853),(1463,1026900988382969981),(1464,8523413684433464918150),(1465,1867862),(1466,3800308532600855928854),(1467,9445858997602965242062),(1468,1540282755445891091),(1469,9335174029560946065580),(1470,247724370334834710),(1471,9445818464105330368657),(1472,1153060609002741965),(1473,1153058959734988959),(1474,7859141737249454276765),(1475,7895918079571503816727),(1476,170427993546777),(1477,170431214968879),(1478,1396172513024851975),(1479,421967749342159459622661945971799740268548),(1480,6789226075725204127913),(1481,3088737),(1482,1035950524204638342),(1483,9445872513900143747292),(1484,9445818459157528420528),(1485,436900847076171798),(1486,9445872513898667016349),(1487,13577312604388730871825),(1488,4169450606599229636625),(1489,8449491592453157101716),(1490,107761266991175),(1491,990912328840544404),(1492,98967321780264),(1493,140754267127903),(1494,1085493419445756077),(1495,1585320400987488287),(1496,129757876101284),(1497,227055460081686),(1498,16712081592),(1499,129757876101316),(1500,139104932995256),(1501,9445818464107209556049),(1502,69520245219352135872135336),(1503,1121527164602982497),(1504,10810269458237556883522),(1505,10478448742390829391892),(1506,1035925232349929606),(1507,8449437547608159789189),(1508,563003285842878486),(1509,207262103035926),(1510,1540278906014588953),(1511,990909030104359060),(1512,1126026915805282482),(1513,62871706577752443885592712),(1514,3579051193653321211926),(1515,8117526774614909689990),(1516,1261037034668236822),(1517,8228175710558555930648),(1518,175925551824927),(1519,1657391190910001193),(1520,1153054010657718447),(1522,436899747228737567),(1523,175926021627933),(1524,8523224525001905701000),(1525,139104060448981),(1526,139104396026076),(1527,1540284404713676831),(1529,139104194642110),(1530,132506655146191),(1531,15503999183),(1532,15504023759),(1533,1396163716931960851),(1534,1153058959735447774),(1535,9297861653862831333392),(1536,1153054009651085471),(1537,9335178530960543547549),(1538,14647165178680061501444),(1539,127008962683044),(1540,129757741752484),(1541,1126026915335233695),(1542,5132063717202589302828059721605217),(1543,139104395583647),(1544,139104932970718),(1545,13577312605488242360361),(1546,34088887443478),(1547,175926021529617),(1548,226503422304287),(1549,423368603623178265),(1550,127008962322567),(1551,8191322758108935348359),(1552,619042563678369192688057835670),(1553,633901773896662856317873365173),(1554,824258248752488598),(1555,9335137994715606458537),(1556,824256599485046934),(1557,846777347407683732),(1558,1031424932129874068),(1559,981901280825409620),(1560,544992733207773206),(1561,136904701657263),(1562,127008962322565),(1563,140751515803838),(1564,1135039063399170237),(1565,8892371076208741654664),(1566,500916249433740747871160036878566971506754),(1567,1540282755446136851),(1568,71335072983966311997833381),(1569,1950106469487812616),(1570,32702281216349055335019047576339806516242026922007),(1571,1040457421293019305),(1572,193520556818509),(1573,1153060608801169580),(1574,1396163717401862169),(1575,1860034479021023257),(1576,9482747966750479745108),(1577,9445872513898734149806),(1578,1040445326664917137),(1579,131957436235919),(1580,1468229559052197894),(1581,1116994424628510761),(1582,170980367065110),(1584,129757741392005),(1585,76169005104756330701701150),(1586,8523251547150365376681),(1587,19948751844240868136501252),(1588,139104932520117),(1589,1261030437329993745),(1590,423386197419827220),(1591,3468379745757912342553),(1592,188031454339094),(1593,9445872513900143550645),(1594,262474421489161483201370275844),(1595,14906410421716219519017),(1596,954848886466486293),(1597,4058752127205888016406),(1599,139104932520105),(1600,824258249356419222),(1601,7047484994707095077028),(1602,544992731194376212),(1603,950360688592978068),(1604,423386195809214484),(1605,846777347407683748),(1606,119687567288493311217205314),(1607,89464975227449398050234376),(1608,1139536614974202029),(1609,1126030763625996460),(1610,8117526774614708363397),(1611,1022421581635739802),(1612,824258248752439446),(1613,130857387704455),(1614,49187358565167906820731697376048496644),(1615,32040297760945562395926534),(1616,1139543209560957085),(1618,1040455772025577607),(1619,309519165997544756919495245870),(1620,9445872498502954016926),(1621,1860034478551121945),(1622,89464347790445215167488017),(1623,1139543212245418148),(1624,262470492037476332793527459884),(1625,1783483730783207455),(1626,8117378108542367334452),(1627,9335083948771768139872),(1628,9445872508401847091374),(1629,633901773527466701735206838359),(1630,132506655170726),(1631,1004414877761208344),(1632,1396163717401862163),(1633,7010591510957722427527),(1634,1819512527802261548),(1635,76472970796814341418229908),(1636,1135026966690889852),(1637,1085493417432424617),(1638,15680241429891399876656),(1639,981897982156013608),(1640,9445858998152183775391),(1641,1153054010657595551),(1642,77682782190776390266560681),(1643,348491185207527668859893535709119006564392),(1644,9445872477062477193364),(1646,6715425574331791884309),(1647,6641539518845151330325),(1648,1819512527668027438),(1649,8264952076524132671509),(1650,9335169526508054552696),(1651,3763500621640436334596),(1652,9445872513899338105005),(1653,1153052361390153887),(1654,9187559511581489012757),(1655,8412526029114077519893),(1656,42041906563379013144303608042341171345),(1657,53199193144132843315757192),(1658,1035927981732978822),(1659,8892168405978568753288),(1660,10330568523584068886553),(1661,626464157218668824716580651153),(1662,1031427681043259561),(1663,77380587516763741875585182),(1664,626470505776416837390893809692),(1665,31435871731111196889497625),(1666,11843877110563008741424),(1667,9445872513898734067886),(1668,1067465824917815432),(1669,129757741473956),(1670,860288146289795237),(1671,111225344837137533896097839),(1672,98966247743512),(1673,139105066664108),(1674,15089819494548301324294),(1676,9150409306713055330424),(1677,9150287705672744869909),(1678,9150296695278270144599),(1679,8264843990133075779605),(1680,614073876825574466370520776824),(1681,5829873772402676318229),(1682,137451705065567),(1683,1130507972356915350),(1684,1950106471098425364),(1685,594283460661206683532781674650),(1686,139104932823228),(1688,170435509936150),(1689,103374595031311085921034262),(1690,860291444757594268),(1691,9335083926778918805640),(1692,1139543212245115037),(1693,6789217066326187810969),(1694,69217792390001096586739844),(1695,3023169),(1696,139103321890973),(1697,2150158272886700134584116373004294),(1698,9297983259302731743356),(1699,1139540463332327612),(1700,138550679609398),(1702,139104932503721),(1703,6936804533563708219540),(1704,6789217066326523355284),(1705,18777495616067495370447636007959568390),(1706,4169428084752130891798),(1707,1860096053349900313),(1708,125359358738517),(1709,1126021966526398639),(1710,175929444253743),(1711,111225344864159680141066285),(1712,53332152868895),(1713,391847256132886548),(1714,1265559328208117785),(1715,1585329197751697425),(1716,262463237929012188374643032068),(1717,436896994691325972),(1718,89162190343223924555874370),(1719,8523413676736950698153),(1720,1139543212379512991),(1721,111225344864159682556985361),(1722,175929444253713),(1723,508960090515554321),(1724,56630687752199),(1725,1153060608331341983),(1726,1153060608197230765),(1727,1842068461975978028),(1728,5192923325413974309105824049643677),(1729,72846303851796762539057302),(1730,1261055726500126740),(1733,9445872513898734010525),(1734,140754468593854),(1735,15975348768584748933125),(1736,932353987671367816),(1737,9445872502353996193951),(1738,11327897825714056946699801665292157669775748677636),(1739,9335137992517052965023),(1740,7674633757517434577041),(1742,125909249466501),(1743,1040455772025315463),(1744,8855247895680609230900),(1746,8855473108647326589028),(1748,105015038804127),(1752,1139547607137681576),(1753,7637672702180257267848),(1755,9445872503451293245597),(1756,8781690619464139612343),(1757,9445872503450890526892),(1758,32040297639329678275895302),(1759,8523224525002106986646),(1760,262463237855265752722788368388),(1761,77380587588813637251489904),(1762,9445872513899338244253),(1763,8228175710559159967784),(1764,1261030437330010119),(1765,9334863241596990316629)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751470,get4 s2751470 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751470 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce2205c1251381 0xce65fb8011002a 0xa0c05d881b0f29 0x54c4f98bcd00be) (w 0x119607580df1472 0x11943db881b0f69 0x274c2cf8c57085a 0x268c5bb87450d3a)) (q (w 0x13c427b86e30dca 0x32e41be877d0626 0xc2c32686110672 0xc1c2f782e30816) (w 0x95c140827d050e 0x2b844a8881916f6 0xe6432680d906ea 0x12ac55343398802))) (q (q (w 0x18cc2bc84ed1406 0x193430889511032 0x261c2cf881a8817 0x35ec37a86450f6e) (w 0xd5c4d68c77072e 0x159c335866f0816 0x1ef43d080ef058a 0x1ee452887b50f3e)) (q (w 0x31409281290256 0xe8c326861108c6 0x4b43ee412b8616 0xe8c07387db0fae) (w 0xdf4187412d8616 0x19bc5a881f30817 0x159c5cd823b09e2 0x1ef407780e1058a)))) (q (q (q (w 0x1ee452887b50f3e 0xc2c1d1864d0c22 0xe6419c812b025a 0x16c4571412b8802) (w 0xdb417c8b3d0a72 0x18442c48a63176a 0x13c46c9412d8c9a 0x2524361851d0fd2)) (q (w 0x36341be839f0dfa 0x2b84433872f058a 0x18444b784bf1b8a 0x145138c690c9a) (w 0x364c3fd423b9b96 0xdf43be84f109f2 0x37145708b671b1a 0xce6092864d0c22))) (q (q (w 0xc5c0a982270b8d 0x1bec48186990eb2 0x167c1cf86f50df2 0x13c45a889a306fa) (w 0x49432682c51736 0x25bc25f812d0672 0xdd44a885790c22 0x14546c943398c9a)) (q (w 0xce43a78be50f42 0x2b844b78dc5097e 0x348a19cc64d0c22 0x193427884f91b26) (w 0x1f6c18687dc8733 0x2c3c65f440181ce 0x2f9469189831b26 0xce41cc840114a2))))) (q (q (q (q (w 0x4b463483a30476 0x372c30880050256 0x1934437412b8c9a 0x4ae253812a8477) (w 0x12fc1998cd71735 0x39c09287c712de 0x1463487a51042 0x4ac3268dcb0c22)) (q (w 0xcce567812b894e 0x35419cca5b04c5 0x28621ccc97f0a4a 0x247468c864b055e) (w 0x238c1ba8611181a 0x2be2157c97f1026 0x355426084c703ee 0x3ac08f81930d7e))) (q (q (w 0x1ff2200c56101be 0xe644698401055e 0x14231861d08ee 0xdd444488db0c22) (w 0x272a157c81311c6 0xfc42dd8405165e 0x98c1cb8d150c96 0x222c17087fd007a)) (q (w 0x13c427c84f709e6 0xd0418689690606 0x79447182af10d2 0x71c199881303c2) (w 0x1efc68d837515da 0x372c308800501b2 0x4ac41b888911b6 0x247452b8cea855f)))) (q (q (q (w 0x11144c68d74861b 0x14541cb8d5a8733 0x102e205864a8803 0xd8c37f8cc5073d) (w 0x323428e85230e7a 0x1922232c6650cd6 0x177427682a10966 0x204c5cb858918e6)) (q (w 0x184453189ad0b62 0x13f623184ed8c9e 0xb7c4398a151a41 0x30341c746738656) (w 0x372c09584fd11c6 0x363c39e46bf8666 0x1b865cd851d01e6 0x3cc23c873f004d))) (q (q (w 0xa8c16d40f383ea 0x1ec05c80bf0112 0x280421e84450f36 0x234c2b0859f18ae) (w 0x3cc20588e3106e 0x5d444482ed0dc2 0xb146b087fd036e 0x20dc469856103ea)) (q (w 0x2646d9407b91c6 0x303403d40f38112 0x21a46b087fd0c22 0x1406c8dcb0ce6) (w 0x1ff435f80f711c6 0xabc33988691ac2 0x13f4471800501b2 0x1ee0958dcb0666)))))) (q (q (q (q (q (w 0x14941c789c514ad 0x9ba07bcd610ffa 0x119433587a30882 0x132c07080ef058a) (w 0x234c0fa85611af2 0x21a403d87df01ee 0x14a427e88e30ce6 0x222441b82af0666)) (q (w 0x372c176812b11b6 0x356403dc00501b2 0x14942da848481c3 0x8bc1708ac681df) (w 0x1b8c27883530476 0x7d42b083170cea 0x36341be80ef116a 0xdd45708dc50eb6))) (q (q (w 0x3643d98d1f024a 0xb1442e864d0c22 0x31a4494812d1176 0x20ac0028dcb01c2) (w 0x128c03dc07b117a 0x3b46a0885081c3 0x1ec00287bf1a36 0x146449640e181c2)) (q (w 0x1ee070814f00f6 0x1bd2070c2a10c91 0x4ae1cf80f7989e 0x1a64096c86502a5) (w 0x6de37a86f91206 0x49442581ab1735 0x11546cc41ab81da 0x143018cee8477)))) (q (q (q (w 0x258426e801684df 0x30740778d7b0ebe 0xabe3088dc5186a 0x2f343d184f318e9) (w 0x1bf4480894908fa 0x1482199c1250dea 0x18cc25f8313126a 0x6aa1c7c39d06ae)) (q (w 0xdf41bf8b5109e2 0x22e415d85c3071e 0x33b415788490666 0x337409286111a72) (w 0x37c07580f11572 0x212c03d80b7107a 0x3444326800501da 0x3b60028ce304de))) (q (q (w 0x193455c8d6119b9 0x1ec0768cdf19c6 0x353425384a3000a 0x1c41d440ed80f6) (w 0x2e8c4128d37077e 0x6ae07689be81e3 0x118c23b89370951 0x6ac076807b0442)) (q (w 0x9bc0788ace84df 0x3b403d800501b2 0xaec369407b8356 0x26b46a740f18582) (w 0x6ac6a0807a84df 0x1f7c073892c8357 0x1403d85190356 0x158c41a400581da))))) (q (q (q (q (w 0x15ac45d407b8abe 0x25fc40640e79056 0x16c42ed40ed964e 0x13b45318453135a) (w 0x6ae2c486110c9e 0xc82002c5f90009 0x31045d842af8bde 0xb544bf43338a4a)) (q (w 0x12f216ac64f101a 0x156c424438f82da 0x30ec137440b908e 0x2b2c131426f80fe) (w 0x441d74453935a 0x3692232c015002e 0xb9412d4485910e 0x25fc18f85ef09db))) (q (q (w 0x157c42444fd841a 0xf3a339c5fb109e 0x320c18f46bf8e02 0x18a43168453040a) (w 0xca416f81dd0a72 0x1f42370ccfd06e6 0x181446446e3893e 0x2102383c8510dd7)) (q (w 0x3632390c8950c0a 0x30bc2da83d31b72 0x184440c863309ba 0x14390473f8c1e) (w 0x1c8424f87068e43 0x1c8608c89128e0f 0x224a3a0c8f902a1 0x16241fe47498946)))) (q (q (q (w 0x1f421fec5250cb2 0x19341ab83610e7e 0x1fbc2868af28e7f 0x30bc39f8a31023e) (w 0x271400280ef0c9a 0x216444e82c50a4a 0x1c1c00283fd093e 0x274422b876e87fb)) (q (w 0x184452d8bf704c6 0xeec4cd85310502 0x1444f8525138a 0x126445e473f90d2) (w 0x1c1c1fe873e8eaf 0x13642728cce87fb 0x20dc24f88268e0f 0x247c00283fd0e7f))) (q (q (w 0xff60028925000a 0xf6c09f806d00b9 0x23cc0a84771842e 0x13e408f851f0efb) (w 0x204e22a85e28fdb 0x266c01480370069 0xd629284e90776 0x20962fd8b49109d)) (q (w 0x21be6c288f30d85 0x12fc43788250fcd 0x17dc65a48258bf6 0x3d607a815490df) (w 0x18742fd882510dd 0x21be2ca8990904b 0x100c19085eb0c62 0xe7c0a8837d0226))))))) (q (q (q (q (q (q (w 0x1db41ab86ff0d3e 0x15ac162860b15ae 0x17ec41d4825904a 0x245a412c825110f) (w 0x2ea23d6c6110f5a 0xff43048343104a 0x1eac1dd8840904b 0x1eae2fb85fb1322)) (q (w 0x210247cc66f154d 0x24a600289258bf6 0x13c41908919035d 0x25240a8851d0226) (w 0x6be3b6876b0d3e 0x1eae305856b0f55 0x44507802903d5 0x2bc05880990512))) (q (q (w 0x6bc15781c1136a 0x1a7c0a881130a32 0x252428e84f10eda 0x13641ca84030ed6) (w 0x189c49484e509d2 0x44c1a184bf0c56 0x1eac3b6869f02a2 0xa630480050a76)) (q (w 0x2642057c3591641 0x21bc31a827f1762 0x36fc1ca83210bd6 0x54408988250052) (w 0x14ec3d5876d0d3e 0xff43048343000a 0xa42fd87e68053 0xff45d483fd1ad6)))) (q (q (q (w 0x1e9a014c3fd110e 0xff401480b18bf6 0x6be2fd83fc8053 0x6bc42084991089) (w 0x2ea2014c029000a 0x42c0cd41af8f56 0x138461741eb810a 0x10ac05f427f89ae)) (q (w 0x164c1e0853687fb 0x1463f889e8bd7 0x95612a86ee8c57 0x1bbe26c84e50edd) (w 0x1ff41c584ed064d 0x24441068113023e 0x14946238a070792 0x18ac302849f1192))) (q (q (w 0xa8413144ed8052 0xa0413e82468c57 0x209624f88bc8f57 0x13b600284ed123d) (w 0x13b4434800513d1 0x21be24c889e89db 0x6626c84e50031 0x1cd2488c5f7108d)) (q (w 0x244248cc5150a1a 0x77c52249298b26 0x1d7c4238525125b 0x24d609f81390bee) (w 0xb9412d8a071321 0x1f9c49a8c290bde 0x17ec42088451ad6 0xa4276820d000a))))) (q (q (q (q (w 0x96e24c88408053 0xa427680050bf6 0xd6c1b1898e8053 0x194428383c6926b) (w 0xa444343c78c22 0x2484058802989da 0x23da014c0050052 0x264418a847f0a4a)) (q (w 0x243c34a89031202 0x166a276c029024a 0x98c5988165032e 0xa20cbc2d3059a) (w 0x4945d94507921e 0x24de6388b50910f 0xd7c17982670741 0x24fe202859a84cf))) (q (q (w 0x1ae4100804b1799 0x14ec46d82670d9a 0x240434b89730442 0xe0c1bf869d0dfa) (w 0x1a544818315189a 0xa427681250a0e 0x2404626837d126e 0x49428386951206)) (q (w 0xe142ba45078052 0x13b4283891e926f 0x144374507800a 0xc4455385c890df) (w 0xc2c1d184f709e6 0x316424043118ea6 0x23c42bc83110a3e 0x184447182c50742)))) (q (q (q (w 0x7cc40686d30e02 0xdf41bf8383198a 0x1cf40e48c4d062a 0x240c48087590dfa) (w 0x1a6c34e869f12e6 0x22f40a886970d2a 0x236c44f883710de 0x726092853b000a)) (q (w 0x7220f9c00513c1 0x141c014830b1b62 0x1bf445c41c989da 0xb140a8869d0c9a) (w 0x494185833d142e 0x72440f84ed10a2 0x258a014c0290a0e 0x17ec3df41c9880a))) (q (q (w 0x13b601483118f4e 0x1b3433586b9000d 0x1d4e2748d8a8a0f 0xa427680051245) (w 0x13b65e789448053 0x1f7a437c5fb1179 0x126443748b98bf6 0x22e607288b890df)) (q (w 0xea2177c2ef0469 0xf141e08015002e 0xf162fd889e8783 0xea2437c00510de) (w 0xe9c23d4923877a 0x25a6021828292c3 0x66c04281630e29 0x1a3439e496f832a)))))) (q (q (q (q (q (w 0x1412d498d815a 0x26d60918dc884b7 0x282a4dfc4570e69 0x184e274861308ae) (w 0x7bc22c84ad0ebd 0x19d429281c5186a 0x1bf417744ad9322 0x54c34d869d06a6)) (q (w 0x19d65ce8c2e85df 0x27063088d7b0ea5 0x1d4a248c29b0921 0x184427487ad1b76) (w 0x17bc2f884ec93a3 0x25d2276c20d1852 0x10fc14149759942 0x25c1cb82b093c3))) (q (q (w 0x33ec2db8209059a 0x17bc5fb49e98372 0x11fc27b8968940f 0x248c23a496988fa) (w 0xc8419285f1042e 0x248e1ca84e911de 0xdbc60187ab0b35 0x7141f183b70d22)) (q (w 0x1eae274861108ea 0x1eaa4f0c04313c1 0x1eae274847507d6 0x24045d789e111fd) (w 0x27863b589490ec2 0x58c60186f30331 0x7b410483a906de 0x7143d583bd076e)))) (q (q (q (w 0x1bce274861108ea 0xe8c410886518cd 0x283e1db84749417 0x293a36fc1250dbd) (w 0xdbc0cd81990346 0x18ec2db808d064e 0x15441ed83ab0ede 0x116422b894517ee)) (q (w 0x8343d585f10bda 0x1e6a046c9d109d2 0x8f40e781b9152a 0x300c4648abd0af2) (w 0x17c44e7836f100e 0x248c68c83bd08ea 0x20dc47184e90c22 0x278462141a3811a))) (q (q (w 0x18c33541cf8eda 0xe840a9838719c2 0x273e37f869f073e 0x18c17781691579) (w 0x23fc5d7843f0506 0x47c4e787290e7a 0x20dc16281a30ffa 0x14ec23b808d0686)) (q (w 0x13a406e80e901b2 0x17ec471888911b6 0x23643780291172 0x300c52e859904c5) (w 0x18ec2db876f06de 0x17b422b8a2f17ee 0x270430886f30be2 0x28e41c18dc082d3))))) (q (q (q (q (w 0x1bfc34f839f0742 0x25a629d89688347 0xa040f384570021 0xeec4e2853117ee) (w 0x2af42928c07038a 0x68c394896905de 0x3640b48837058a 0x236c27480dd01d2)) (q (w 0x5a609288e31112 0x54c633804311fd 0x1b9434a82c513a6 0x2e246bb8c4f0256) (w 0x5a43fe84f9070a 0x23419f8869024a 0x22e42fd888911c6 0x21bc01480dd01d2))) (q (q (w 0xf4c226843a811b 0x10c6ca41698132 0x1b0c0a9851f1892 0x47c27c88ff035a) (w 0x1404683c48347 0x313c1ab8c18811b 0xdf431988690ffa 0x203427489d11382)) (q (w 0x17ec3ef86110c9e 0xf14046802901ca 0xbbe24f808d800a 0x16d41e2c5151821) (w 0xfcc1fb851690df 0xdbc40c86748a2f 0x19343088d7b10de 0x27542c8889c8ceb)))) (q (q (q (w 0x1b0c67f873d12fe 0x360425f84dd112a 0x14646db8b4d0c66 0xc2c55c88270e92) (w 0x184444c853b08ee 0x1f4433a87ef0c9a 0x14046802901ca 0xd5c49b486f85de)) (q (w 0x25240d144e389c6 0x1fba45cc69d13a6 0x339a49bc0050eee 0x54c47f851f0086) (w 0x1b9434e89d31292 0x138c44984f9126e 0x1fbc08f886f10b2 0x1417787d10cea))) (q (q (w 0x37407480e50a76 0xf1a046c08d0052 0x30d448842ef89be 0x13b409c813f0ebe) (w 0x171c2cf842289c7 0x18d428e857909e2 0x25243ac835702f6 0xb143b5876915ae)) (q (w 0x138c40f81af1b42 0xa430880d90a76 0xbbc4228b49109e 0x23442880051082) (w 0x16d428a842289db 0x13b426c84e50e6a 0x23430880051082 0x2fdc292899089db)))))))) (q (q (q (q (q (q (q (w 0xef40b5875e8ceb 0x71423a84bd03da 0x246433a873508ae 0x1c34298899082d7) (w 0x18440b583b71252 0x33120f6c0051082 0xd8c1cf8a390a22 0x1db456b86ff0d3e)) (q (w 0x207c0d78da1058a 0x36429d833f03da 0x14014883d1096 0x213c42884ed1076) (w 0x5a43c441ed811a 0x1454325837d0732 0x136427287350b6a 0x184442781ed097e))) (q (q (w 0x1442082ef108a 0x139439a4169811a 0x2e0c629850d0a2a 0x1844327880d17fa) (w 0x1e240dc81ea83db 0x4fc1ab89f30ebe 0x2b5c34f81130272 0xd0c162876d1246)) (q (w 0x138c40f81af1b42 0x213c01480d90a76 0x5a43e4885109d2 0x234002884103da) (w 0x17b44e2891085df 0x7b430886f302d6 0xd4678416b89d2 0xd5c4f987890372)))) (q (q (q (w 0xb143b68ad70d3e 0x5ac40f81af1b42 0xbbc41d833f024a 0x213c0b487c909d2) (w 0xa406c853b03da 0x214430880051082 0x23412d4035811a 0x18ec0a3832682d3)) (q (w 0x11644a2855107b6 0x8343d585f10bda 0x9c45c416b93a2 0xb143b6876b0d8e) (w 0x187440f81af1b42 0x213c41e884b000a 0x7b608f84ac835f 0x7144e28bf7137d))) (q (q (w 0x73c30588770a4a 0x5ac3e480db01c6 0x11dc0d781ed1076 0x210401480d90a76) (w 0x211427c8851000a 0x213c01a87e702d2 0x12fc0c94029811a 0x5a4422802902d7)) (q (w 0xa604680350fce 0x312c1ab85751075 0x193c30887ad0c66 0xa4406837d0b52) (w 0x5a4422816b011a 0x127c04680350fce 0xa604680051082 0xc4201ac1b919f5))))) (q (q (q (q (w 0x182449041698052 0xa4002816902d7 0x6be27489e882d3 0x1e1a0e7c4cf12c5) (w 0x32220f6c2c50592 0x394489425b81ca 0x162419942ef824a 0xcce2f8831e8623)) (q (w 0x149c1bc834b0dad 0x136422b8bed0f5a 0x138e09289f2895b 0x17ca276c9030eed) (w 0x12b467f467588ae 0x9e42f044ad901a 0x1d4c25645e18b22 0x291c26c85b10c66))) (q (q (w 0x1782256c61119fe 0x31c60d442b8856 0xf162d783c4818f 0x1d3a2f0c6d902a9) (w 0x2d0c40d46d989b2 0x30441be859f062e 0x268a379c1f516a2 0x10ae2d78c4b0856)) (q (w 0x22ca3afc50117f9 0x145466947ab8bee 0x21de2fd884490df 0x22e626c84e50eb5) (w 0x137c58182cf08a5 0x24460fa8d02859f 0x16e410a83dd0aad 0xf762fb88c6842b)))) (q (q (q (w 0x36122abc329150d 0x97a2dcc3851aca 0x355c2aa425f8a0a 0x28a40a981ef0d2a) (w 0x2c0c2294505824a 0x30044378da89227 0x248e28686689233 0x1e0a39dc5150e75)) (q (w 0x24d463b49298a1a 0x25a62678520926f 0x24dc1c182b5073d 0x30044378292926f) (w 0x1c1c49442938c22 0x1f945c08293199e 0x19d467f481f903e 0x24d2437c61105be))) (q (q (w 0x1e0a494cad711b2 0x3062491c2931246 0x248c3fa89bf89da 0xd5c2d88c4b10be) (w 0x248e5938b1d1226 0x312c3fa8be510bd 0x136433485af0526 0x211c5938923097e)) (q (w 0x27062fb8b810bf6 0x15de28887210aed 0x1eaa1dec3bd1929 0x13b439849c19382) (w 0x1c1c21586c31042 0x215240fc4bf103e 0x2b5c3b282b306fa 0xc442d788490ac6)))))) (q (q (q (q (q (w 0xc461ab85890e6a 0x4400b83af0a61 0x21562c483c1002a 0x30da2d9c5b31359) (w 0x17742ed89ad0542 0x162418888550b66 0x17ec40f84e509b2 0x27042c4895117da)) (q (w 0xa4c4df87f28623 0x21dc215885d06ae 0x16fc65b89511172 0xc4618889c10b12) (w 0x2be2168c2d104c5 0x16ec32445b381c6 0x1fce2fd884e8bbb 0x6a4614481f858a))) (q (q (w 0x2bcc04b8af7017a 0x20843f282df1896 0x258c20d8cc50702 0x245c26287cf0d96) (w 0xb040f6843f0c22 0x20c441a87c7135a 0xec14782b31046 0xf7205ec43d06e6)) (q (w 0x312405e81a9858a 0x1dac4a4851d0a3e 0x1db437f83a1073a 0xd5c4c88a6f0c16) (w 0x101465840bd8622 0x184457987cf1042 0x20c441a87e50582 0x13cc27c81a91046)))) (q (q (q (w 0xe7405e84f109ee 0x182c3b686ff0742 0x2f61ab831114de 0x2bcc4b1837f1041) (w 0x20d43f282c10882 0x6a614788231062 0x207c5b385dd1359 0x13dc27981a9058a)) (q (w 0x1474290837d09e2 0x1db437f83a1073a 0x1dac4a486c306ae 0x36320f6ca6f0c16) (w 0x13940f6428f86fa 0xc4405e84bf09b2 0x7b62fb882c817b 0x252428e84bf1265))) (q (q (w 0x171a20dc60b0ed6 0x1d2c4b185dd8536 0x25445508648903f 0xe7c1be841b09e2) (w 0x1db437f83dd058a 0x29bc30587690eb2 0x2f618880bd03da 0x68e6b580e30345)) (q (w 0x13944ed828f16cd 0xe82147c4bf09b2 0x1bfc34f89b71546 0x106e092876d0ec2) (w 0x20bc29285b7145d 0x49420d860b00f6 0x115c29584748837 0x370c67f82fb10de))))) (q (q (q (q (w 0x106c433897f150e 0x245c2c987f3135a 0x1ef441a84770f5a 0xc4405e83570942) (w 0xa3e1888357051e 0x167c03d81f518f5 0xe5c6bd864911a2 0x219c09287f3135a)) (q (w 0x13c427c8cbb0ff6 0x20d425087bd051e 0x12c288428f8622 0x24044db890f0902) (w 0x33143b687610d3e 0x2b5c3b2860b0582 0xa942a8441b824a 0x20bc29285b70c8a))) (q (q (w 0x17ac667452b80f6 0x1f9428684bf0e1a 0x363454f82fb05f2 0x2524543851d0346) (w 0x1dac410869f1202 0x106c1be876d0ec2 0x1f1c29587650c16 0xeec5d4803b135a)) (q (w 0x20c441183570c3a 0x25a20d1c7a50c22 0xdfc3b589631292 0x1d9430582c10352) (w 0x1f1c145852b15ae 0x20845d4803b135a 0x13cc27c87e515e6 0x12840d184f109ee)))) (q (q (q (w 0xc4441188310c22 0x68e1478357017a 0x6a6162856b15ad 0x68e14783570346) (w 0x13c42fd8d93109d 0x2524361851d0ff6 0x18cc25f860b0ed6 0x2fe4417428f8c22)) (q (w 0x13645b3828f00f6 0x18444a886330b26 0xa3e0d180bd0622 0x38616d82a301c1) (w 0x54c07180db1415 0x6ec3d28125121e 0x10f441080e1005a 0x145404c852115e6))) (q (q (w 0x1e1c36187c70fca 0x164c25f84e90e0e 0x254431980790b2a 0x1db434f86e70c22) (w 0x1da43ac876b1292 0x56428e402d8c16 0x18cc2bc84bf0b8e 0xe7c1be861112a2)) (q (w 0x1dac4a4876d0dfe 0x182c3b48759058a 0x68c05e8311005a 0x2fdc383402d851e) (w 0x184441786330a4a 0xc44016856b00f6 0xb614781a3017a 0x39c41582c51621))))))) (q (q (q (q (q (q (w 0x2f6188802d1176 0x8bc358802103a9 0x168c0fa8c8f0d9a 0x167c4b8864481c3) (w 0x1da437f87590b8e 0x182c16286110eda 0xc4445d80e71056 0xb405e89510af2)) (q (w 0xe741608cc4805b 0x124431a40bd8742 0x2b5c1cf8357126a 0x55400e817e82b3) (w 0x68e354869f01c6 0xd5c365844112bd 0x20a0ddcad702b2 0x6161a381850346))) (q (q (w 0x1c2a147c44112d1 0xc460dc8adf14e6 0xb6c036821100b9 0x300c0f5827d0e16) (w 0xc441598ad706ae 0x4940dc882111de 0x11f43f283c90226 0x10fc39581ad08f6)) (q (w 0x312428e851f087a 0x20c441180050c3a 0x184441a87c709d2 0x13a40868cc680bb) (w 0xc4636484d483d7 0x300a20dc2130d21 0x1c8a248c4e9047a 0x19455544d580ca)))) (q (q (q (w 0x17ae5ef88d68a57 0xe82348c72308fd 0xb2364c363057a 0x1c2e28c87078c9e) (w 0x1bfc25f84c50375 0x1d643b589490eda 0x207a0ddc60b0ed2 0x10fc0dd851d09e6)) (q (w 0xd5c1b1835b12be 0x230c30e81a9073e 0x231c162861110f2 0x1db437f81ed0bee) (w 0x1da43ac876b1292 0x20b63858a6f0c16 0x40e08181bd0921 0x1bb4423835f0ced))) (q (q (w 0x4940dc838903d6 0xc440d6847d0fea 0x230c002861d0a3a 0x6f61a287d710f2) (w 0x33840dc81eb108d 0x13cc27c86cb0fea 0xa6c08187b5037a 0x300c21f85790b8e)) (q (w 0x6a41cf835712be 0x1bfc16288791186 0x1e543b089010eda 0x231c3b4875900f2) (w 0x1844305876b1292 0x29bc0f6882d0fae 0x1482081c5f70e16 0x40c220857d081a))))) (q (q (q (q (w 0x1dac3b489490eb2 0x1c2c53788c70c16 0xa0a081c1ed0bee 0x54c06d8063132a) (w 0x2404391847f02a2 0x1db434f852b0ec2 0xfba0f6c3f1037b 0xeec60381c71592)) (q (w 0x2fc1518a848507 0x36402f83c9006a 0x1a7c0a8815308fe 0x2643b089010eda) (w 0x131428e482d889a 0x1d2c2ee486f89e6 0xd8c1ad86d30bbb 0x6a4553843f073e))) (q (q (w 0x1d643b686ff058a 0x2524624851f0ed2 0x24d23a5c60b0ed6 0x27ca2eec3630bba) (w 0x235c1f88aef0e46 0x1ef429583f911df 0x21bc3b6869f106a 0x24044b08c490a3e)) (q (w 0x182c3b589490ec2 0x128428c802d0c9e 0xf2423c83b4922f 0x235c44281ec876b) (w 0xeec1da41ed8c16 0x3092499c7bd0206 0x17ec2a3884f03de 0x219c08984230b3e)))) (q (q (q (w 0x24044998bcd08fe 0x1fec2788761130e 0x1db434f861109f2 0x7b42678521087a) (w 0x128432788350f7a 0x245c27b8519005a 0x182c3b5894910de 0x270616f86d69267)) (q (w 0x98c3138457071d 0x2fdc0f0853116ce 0x149460381691816 0x7b4202893311a2) (w 0x20d43de87fb0c22 0x13dc27c83bb0c9e 0x1464016891709e2 0x252443784a10206))) (q (q (w 0x2be20f6c60b0ed6 0x5440a984810086 0x1d941a381a30e46 0xaec160893512c6) (w 0x1e9455386cb02b2 0x1a7c37f861d1062 0x21bc3b487590eda 0x1d844808961051e)) (q (w 0x147c21f851d097e 0x566305876b1292 0x25840ac85eb0e95 0x1d643b089010c3a) (w 0x1dac4a4886f0ed2 0x20820acc5bf0c16 0xaec2118935017a 0x148461e81bb0b3e)))))) (q (q (q (q (q (w 0x1d643b686ff0c3a 0x20c436586110ed2 0x1dac4a4828f1046 0x6143b241a38c16) (w 0xaec160893512c6 0x1a14365876d0d52 0x1dac4a4828f0d1e 0x17741cf41858c16)) (q (w 0x68c28d818515ae 0x20c43d287e50d96 0x1db437f861d1046 0x25243088079051e) (w 0x182c3b487590ed6 0xa0c43e41a389e2 0x167c61485410a9a 0x11fc21182df0226))) (q (q (w 0xe9c1d1883d0fd6 0xd6c4af843d103e 0x17ec1cf835706c6 0x68c2f582c50352) (w 0x56427884f709f2 0x7b42df828f0c22 0x40c294861d10de 0x24043b686c70dfe)) (q (w 0x1dac4a48761130e 0x128430587690eb2 0xb4327883482b3 0xbcc3d341a38a32) (w 0x3641ab82ff02aa 0x179c386805f0c6a 0x32bc29883ef038e 0x162423d83c90776)))) (q (q (q (w 0x24043b686dd0d3e 0x10f428e84bf0ec2 0x182c3b589490a3e 0xd5c54083a083db) (w 0x164c20e8c030116 0x201c2008b670782 0x11f43fd812510ce 0xfe439584ab035a)) (q (w 0x1f7446b87bd0c22 0x1430e81a303da 0x12843b686ff0206 0x24044b08c4902b2) (w 0x10f428e84bf0ec2 0x182c3b589490a3e 0x1e9402e87868117 0x56425087611202))) (q (q (w 0x147c04584450b7e 0x176305876b1292 0x84136868100d1 0x1edc29f8233045e) (w 0xaa034c3c90506 0x9c41368065004e 0x1c1433b86630766 0x46409283890dda)) (q (w 0x171c14d8069035a 0x11f423d85790092 0x1cac1ab83450c6a 0xb145ef81a9073e) (w 0x111421f861100ba 0x258425f843d0116 0x187428e851f1892 0x1bfc0818529000a))))) (q (q (q (q (w 0x1d84480876d0d8e 0x1da43ac876b1292 0xae0ac84a10c16 0x4940d983951041) (w 0x333c04c882d0226 0x184c274860b12a6 0x1e43c381b909e2 0x1f94308864f106a)) (q (w 0x146401687a50f8e 0x1d643b589490206 0x564250860b0ed2 0x31aa024c02b09f2) (w 0x112447782c3004e 0x1a3c188871b0a42 0x20b202ec8d7110a 0x1a7c4f987990372))) (q (q (w 0x100440340698eda 0x2d9c034812510ce 0x13a4309805d080a 0x1f743de87fb0c22) (w 0x1a7c002861d0c9e 0x1dac4a4876d0d8e 0x13cc27b84f10c16 0x7d414b405d89f2)) (q (w 0x1d441c4822f0b8e 0x93c13682730de2 0xd1440f8aa70d96 0x165453840698882) (w 0x27ac23f8c030226 0xe8c3e687eb0f1a 0x257c03c8069074e 0x6a41cf83570c22)))) (q (q (q (w 0x12402e82c517be 0x13c427b84f309f2 0x187425081590056 0x40c2948519005a) (w 0x24043b686c70dfe 0x1d643b589490ec2 0x712015c60b0ed2 0xeb2024c5f305ee)) (q (w 0x116422b805d802a 0x2fdc6ce86270092 0x301c0b489c50a62 0x20bc1dd86110a4a) (w 0xb4250870b00f6 0xae01581030a32 0x147c28e84c5154d 0x24d41c18d5c80d3))) (q (q (w 0x266365808b817a 0x1992081c127119d 0x24d405e41278082 0x148456e8ad682b3) (w 0x193c53184bf06ae 0x68e2c4861117da 0x68c0f6cb930c15 0x1b2c67080bc8347)) (q (w 0x9c61478098849f 0x12f40b687ad04c5 0x29ac39784d908ae 0x193c5c08af319a6) (w 0x4945ec42838c22 0x17142068310852f 0x3a406e866e8713 0x10842628af8871f))))))))) (q (q (q (q (q (q (q (q (w 0x147c28e8c490902 0x323422189688767 0x198c33f806b0766 0xece00f80db0cca) (w 0x2e043c1829317b5 0x21bc13843c18c9e 0x103618583a307f3 0xdd40dc8981198d)) (q (w 0x10343cf841d821a 0x1ef4222843f0efe 0x147c28e84bf0782 0x25243b686ff0056) (w 0x13b43d087b90ed6 0x12843d3860b0ec2 0xa4c36c43c18bf6 0x10863278b810f06))) (q (q (w 0x1dfc3cf84e90839 0x10843de8079081a 0x1e9c1e084f109ee 0x184401587b90f42) (w 0x1d84276876d0dfe 0x1da43ac876b1292 0xf062fd84a10c16 0x319c0bd80a715ad)) (q (w 0x30fc28f851d0016 0x1d84480830b0746 0x7c305876b1292 0x68c2fb88c28843) (w 0x88430e83b311ae 0x25243b089010056 0x1db434f81530ed6 0x193c01d43b38c16)))) (q (q (q (w 0x110e3f387fb0f86 0x3402224c7530f91 0x3004224803b0032 0x66308864f19a6) (w 0x13a41ba898107b9 0x110c00c884f0fba 0xecc0058abb06fa 0x7c06c84ed0746)) (q (w 0x1b9c432842109e2 0x1a7c0a881530ec2 0xf04092860b0eda 0xac110830b0bf6) (w 0x36c6334019800a 0xb044af43b3803e 0x19fc3418677154e 0x1fe43e1837500d6))) (q (q (w 0x1cd2221c2210fce 0x184c0dc882d0b42 0x11263e4878909d2 0x1dac4a483890a41) (w 0x1f8c1c4c7690eb2 0x24e22a6c7db14fe 0x19dc553853f0582 0x6e435b8797000e)) (q (w 0x124433f867d0d06 0x13a41ba898100d6 0xdfc22184490a9a 0x2aec23f829506fa) (w 0x1e41d9800b17f6 0x13dc27980190b7e 0x219400f842109e2 0x4940a8815301b2))))) (q (q (q (q (w 0x884002861d0782 0x1b9c30883a30056 0x13b4480876d0d3e 0x1d643b589490ec2) (w 0x17ec185860b0ed2 0xf3c38086ba8033 0xeec1f743b38402 0xf3e2fb87b48783)) (q (w 0x2e444d644218942 0x110e16f832906e6 0xac2218cfd0841 0x1e9c00c84a10f52) (w 0x2c2210c4a10bf6 0x4402e40b18942 0xd2c28685f300bb 0x36342d88263095a))) (q (q (w 0x1b441be8a9f0c8a 0x1eb41ab85270eca 0x193c5c08b1d17da 0x12840b4851908ee) (w 0x1eec1e0434b8c22 0x1af40ff880e8893 0x6ec03485c10576 0x10fc28e8761130e)) (q (w 0x182c3b589490a3e 0x1cd40cb8bd2895b 0x3084400851506de 0x1f2439581b90956) (w 0x31244b08847095a 0x10fc28e84bf087a 0x1e43c4807d0a3e 0x213c3b487590c22)))) (q (q (q (w 0x1f9c1ca81230226 0x2524425847d023e 0x182c3b089010ed6 0x20ec30e80050442) (w 0x1e43c4807d0892 0x17ec41d834b109e 0x5a400c802b0c22 0x24043b487590942)) (q (w 0x12fc28f843d0ec2 0x182c3b589490a3a 0x17ec424434b8842 0x12840b4834b0a9b) (w 0x15043088a7e8697 0xe9c1d187eb072a 0xa3c2fb8c3c8b43 0x252427984f70712))) (q (q (w 0x182c3b487590ed6 0x614494839e8713 0x1d844c3876d0dfe 0x65a2eec6cb0c16) (w 0x200405f836f100e 0x17743e484e90372 0x10f428d844100fa 0x213c03c87890712)) (q (w 0x192c327859f18ae 0x1f9c1ca8af30c22 0x16842fd883b1096 0x1da44c389490eb2) (w 0x187430587610ed6 0x108400c802b000a 0x13dc27884a102d2 0x15341a584f909e6)))))) (q (q (q (q (q (w 0x248a0cbc4a102d2 0x2e040d1864f0bee 0x20ca0d1c1970c9e 0x68c3fd8867072a) (w 0x240423e8113023e 0x252428e84bf0ec2 0x640cb860b0ed6 0x151a0d1c4210056)) (q (w 0xaec1e081ff0792 0x6ec35e885f0b82 0x261c1108069095a 0x10fc21e851d0ec2) (w 0x1e43c5807d0a3e 0x1dac4a487690eb2 0x10743e541bb8c16 0x1e436f878b0376))) (q (q (w 0x68c30887690eb2 0x11f4091851d097e 0x1dac4a487611202 0xac0cb80190c16) (w 0x8c54141a38842 0x44c0d1832914fa 0x182c3b0890108fa 0x27e2011c02b032e)) (q (w 0xca416f831f1a1a 0x8c43188cd0886 0xac3058761130e 0xa0a011c1970032) (w 0x13e43f4802b09e2 0x29fc1c441a38032 0x1f2c1cb81850a36 0xd5c1ba89ad15ae)))) (q (q (q (w 0x13dc27880050c3a 0x1e43f4886309e6 0x1dac4a487690eb2 0x219c21084f90c16) (w 0x6430880230346 0xa3c6224185832e 0x4340a887cb08f2 0x266c2f7830701b2)) (q (w 0x17dc42f81dd030a 0x88443181a310ce 0x1d844c3876d0d3e 0x8c305876b1292) (w 0x10840158019032e 0x75c4fb883e8047 0x110c61589f901b2 0x8c0c2c32905be))) (q (q (w 0x65c305876d0d3e 0x1682011c4210056 0x261c4b08bef09e2 0x8c30587611202) (w 0x68e0ee8c068047 0xac43085f710be 0x6601181970032 0x182c3b6869f0309)) (q (w 0xac0cb80190842 0x1cd469a8d8c8033 0xeec27484d91996 0x17ec2058cb514c6) (w 0x1874308864f1702 0x2c40a780290056 0x1fcc00c855b0b7e 0x53c014854d0abe))))) (q (q (q (q (w 0x1ed2011c0190162 0x156c0158c270942 0xe1409540298032 0x94c3fa80b18566) (w 0x248c26c86690526 0x309c42f864f1702 0xa400c855b0056 0x41c13740298046)) (q (w 0x6162fb88c0820f 0xe7428e83571315 0x41a0cbc6f50e62 0x8dc0c24107866a) (w 0x41c1e741bb8f6e 0xac0dd894f0056 0x612083c0290046 0x65a0c2c02b184e))) (q (q (w 0x2ff41be84f1189e 0x614308864f101a 0x17dc4a7885e830b 0xa4083818510c2) (w 0x1fd2014c0230056 0x10341c287d7035e 0x111421f812b0f2a 0x54428f80d90b86)) (q (w 0x221c37a86950e62 0x159446181250056 0x12c1d941078032 0xc4c18a847f0706) (w 0x8840c2c9011206 0x19a20cbc1250056 0x75c2cc8307140e 0x364309891d1806)))) (q (q (q (w 0x1cc413881510fae 0x26b40cb86f50d2a 0x13cc27c87f5167e 0x230c08384f109ee) (w 0x49430883dd0aca 0x121429d84a112f2 0x1ef2083c0190056 0x12020cbc7b70abe)) (q (w 0x6be48089b70a7a 0x1cc40a889b30a39 0x4940d781bb8d2a 0x240c4808d3283ff) (w 0x18a418342378d2a 0x9be0a880d91b26 0x13c427c87fb046e 0xeec29c855f03fe))) (q (q (w 0x65c09285ed0bde 0xac0ee899b155e 0x221c0dd41ff8032 0x61434a41bb824a) (w 0x13dc27c87f704de 0x4940ff81bb09e2 0x17bc2f68aaf032e 0x8841dd899b0a72)) (q (w 0xac08381dd0032 0xac08381dd180e 0x23b40d1887a820f 0xac0118029020e) (w 0x18ca011c3a30032 0x110c36b8cd908da 0x264416f86110c9e 0xa6011802b0a4e))))))) (q (q (q (q (q (q (w 0x10ac00b8015075d 0x2fb44a88b8109b2 0x318429885890c9e 0xa42c480230776) (w 0x12840b440298056 0x8c16a8028820f 0x1b8433940298056 0x6401584850776)) (q (w 0x26b200cc0290046 0xca464582450542 0xa40eb84fc8053 0x5a419482df063e) (w 0x8c00c820d0942 0x7740b440198056 0x1eaa011cc070942 0x126438340298032))) (q (q (w 0x6424c882a8057 0x6425087b2830b 0x68e22b8a0c832f 0x6ee27881f70aed) (w 0x21743588c9303aa 0x168c07089350d9a 0x15e42ca85c70b3e 0xd5c1ad83630c6a)) (q (w 0x22dc43a852b0742 0x1db4363869f0dfe 0x14a430587690eb2 0xd42070c611058a) (w 0x15f43ad805f087a 0x116422b83ad046a 0x71c0f285790b26 0x4345918635038a)))) (q (q (q (w 0x211407087d506ea 0x182416286110bf6 0x1b1c0a780191176 0x182c3b487590eda) (w 0x1d32070c3bb00f6 0x171c2048587037a 0xd8c3b487591826 0x1db437f82c50742)) (q (w 0x7540dd864a837b 0x168c49a86cd0d62 0xd8c1be81bd0b3e 0x14ac1d0839f06b6) (w 0x1f5420f82c50bf6 0x38427488b90c4a 0x1a7c36380290a52 0x65c305876d0dfe))) (q (q (w 0x21d445b802d1176 0xac03d80190c3a 0x4fc193402b830a 0xae24c802a80f7) (w 0xac070c4991169 0x40c5c6402b8032 0xdfc66286cd0cd6 0x61624e80288207)) (q (w 0xf3a0ddc65b059d 0x6ec4c84185830a 0x112c22780108377 0xac0dd8028837b) (w 0x48c1e684808377 0x544288815883ef 0x217c092889b03ff 0x114c2ab87d70516))))) (q (q (q (q (w 0xa142fd88470076 0x137c5f5865112aa 0x22cc43c88c3118e 0x1bfc01580190bee) (w 0x1d84480876d0d3e 0x6140dd84850c16 0x65e24c8196830b 0x1c320ddc44319f9)) (q (w 0x7fc3ea84e9021a 0x226c1dd899b03f6 0x22ec0dd885d024a 0x1bfc45b8875184e) (w 0x261c480876d0d3e 0x21140ee860b0ec2 0x21da0ddc0190bf6 0x22ec1dd8caf03ba))) (q (q (w 0x126400c81bb0abe 0xae0cb802b030a 0x382096c12d03fd 0x2d5a015c0190056) (w 0x41c01540e1858e 0x6161628a98820f 0xa203dc21700f5 0xf6c6c840298932)) (q (w 0x115c1d680510eb6 0x3843c9804908b2 0x188c305876d0d8e 0x39c45d87b30c4e) (w 0x71c00c802d1056 0x14c42c489c50046 0x41c0f285250776 0x1284014802b180e)))) (q (q (q (w 0xf3447d40198932 0x262011c12300c6 0x180446f40298dfa 0xb62ff88988057) (w 0x29da024c4951151 0x122c44c40e7821e 0x22a402488db0bf2 0x20e20880828093)) (q (w 0x41e45f84991141 0x171a0cbc2df0645 0x22920ddc57b0ace 0x34fc2e442378c06) (w 0xa0e02d832684df 0xa4e42080051085 0xa8600c80050e29 0xb3e5808005185d))) (q (q (w 0x68a16ac5f91249 0x7c0a841a389b6 0xf34681434b82a6 0xd2c337438983fa) (w 0x1be448186991576 0x1ab452143b38dea 0xfe01f80410342 0xd2c0a98b550016)) (q (w 0x16e434a8731018e 0x68609284f909da 0x1cc40a980a70a3d 0x29e0928c4f0d2a) (w 0xc5c1a5812702a5 0x1cf4373869f1576 0x29c27b83f11156 0xd7415c86cd0da6)))))) (q (q (q (q (q (w 0x2f241ce839f06ca 0x239a053c0f7024a 0x140c48540f78c02 0xae63088634824f) (w 0x16e547805b1979 0x6360c6834d06f5 0x15121a6c4c307e1 0x20440a980410086)) (q (w 0x216c00288588083 0x1b4c3a685868087 0xf760658146879f 0x26aa205c33117d1) (w 0x6444940338066 0x64149440d800a 0x193465c44119086 0x107e2818a88883b))) (q (q (w 0x1086308864f14c5 0x2c7431a85930479 0x10e40e1423d89d6 0x19720e1c1b30866) (w 0x1c3a215c64917e6 0x122c38f44438c06 0x11e624f871488db 0x30a2242c2c51619)) (q (w 0xb241d0449d8286 0x130e2fc888a895b 0x1c5229ec5f51115 0x130a2a3c7170bfe) (w 0x122c38a44c3892a 0x2ab45b444c38986 0x155e08c8c668a9b 0x12fc2688b6108e9)))) (q (q (q (w 0x15de16f85f28acb 0xebc2df89a916dd 0x15ee30e83f50752 0xb3c2d0c49f0edd) (w 0x2c042bd87170542 0xfd41fd83ff0986 0x15ee1be8baa8543 0x177600285ff11cd)) (q (w 0x227a2f5c6170ce9 0x11441f746238bba 0x189e2fa87c08c4b 0x1be03780750e3d) (w 0x1882146c8d90519 0x1dd4559465b921a 0x19a61b386638c42 0x1e0038d6d187d))) (q (q (w 0xfe2339c55d0851 0x1a7434f86fd0e7a 0x8d21fccd5502a2 0x1334290454b8a96) (w 0xe9616283a48ceb 0xfba33bcd9f16e1 0x19fe22a83db00da 0x111a340c427193d)) (q (w 0x171c2e58581191a 0x1b3c3a8871d0b4e 0x89421388e10e02 0x2fec14a847f03ea) (w 0x4940058c4d16f2 0x214a213c06500c6 0x42208c4110bea 0x1202223cb1f07a2))))) (q (q (q (q (w 0x4944808cab11ee 0x210c0028a2a8b03 0x172e3738a428b4f 0x1a0e62787310d85) (w 0x214c24f84950525 0x1a1615682628527 0x1a12269c4d30cd1 0xd242f285e3050a)) (q (w 0x14d420b80328bc7 0x2d6a019c1df0a66 0xd3a342c9f3088a 0x1b4c2a6434f94ca) (w 0x1a3e1638cac8a9b 0x2eda356c44f1731 0x1df429046b78b16 0x7b60f685208d7b))) (q (q (w 0x2eda367cd2b0c95 0x9dc27e46d78b1a 0x359c4a584ac89fb 0x11e0238b8c8db3) (w 0x2bc216ac2d510a1 0x11d236ec5af0a1e 0x3f61dd845901fa 0x182a370c4c90325)) (q (w 0xe1c13046ed9796 0x98657f839f0742 0x268a378c64f1701 0x18443238c53055a) (w 0x324a382c64f0e03 0x13438a470792ce 0x18aa017c0cb005e 0x35a2315c34904f2)))) (q (q (q (w 0x329208ac1150236 0x2fd4664411b87b6 0x11d420c859d096e 0x3fc368853103c2) (w 0x1c5c1dd8c0708b2 0x11d6292811b1b3a 0x286c385c5f911cd 0x14940f08533050a)) (q (w 0x2672387c4751142 0x3324131871b88be 0x1c762ce8bf5164a 0x100a397c97f01a9) (w 0x34c39782f90692 0x279c16f85f308ba 0xee429a8a5b04c6 0x1c5c23a82df0e3a))) (q (q (w 0x1c3c292811b1b3a 0xc9c1a4872e88eb 0x17a412c82df0a4a 0x1c76069845d08b2) (w 0xb7c1a4831b0605 0x16745fa80168637 0xbe429a8533082e 0x149406a88f506da)) (q (w 0x117422c85e904b2 0x1c72069c45f01a6 0x34e06780d30636 0xb7c06989e70be5) (w 0x34e12c825d0a4a 0x238a06ac3670fa1 0x227c3ef883709a6 0x3ec07f870f0bea)))))))) (q (q (q (q (q (q (w 0xa142c683071436 0x78464885330af2 0x1494106821304c6 0x17ca18dc0d305be) (w 0x32c06783270c7e 0x149418d855105be 0x14cc14283068197 0x17fc44f40cf83c2)) (q (w 0x32c06783388637 0x32e16f852501a6 0x1c7a069c5250235 0x32c0698715000a) (w 0xd262fa88b08673 0xce62928d9d0671 0x14d401c811b0751 0xb7c29281e1019e))) (q (q (w 0x34c2a344178196 0x14946ce83390196 0x14d452283a881a7 0x85c1d581e50673) (w 0x32c29285510a9e 0xa8438c445f81a6 0xce619c81e509a7 0x784067846f0a69)) (q (w 0xc9c31f897f0be6 0xce410b855300b2 0x34c06582df0a4a 0x123429e40cf88be) (w 0x14c42c485cf08ea 0x33c08d8d9d0776 0x32c29280d308be 0x34e1ef8ca4819f)))) (q (q (q (w 0x441b685ab0b39 0x2bf41e183070a66 0x46e29283a90072 0x46c29a81e50985) (w 0x84c20b826313ea 0x32c16f85530a9e 0xf5c29280cf01a6 0x116c4ec40cb819e)) (q (w 0x34e5258ab2819f 0x46e0f08373060d 0x1ffa10bc61914a9 0x17ac00a43c38bea) (w 0x285441f43df8b6a 0x17e4413441785be 0x3ec08484d288bf 0x1ebc00287b088df))) (q (q (w 0x14f630088b088eb 0x151e44f8005115d 0xf6c1dc8d09176d 0xd0a028c52500a2) (w 0x1546193832505be 0x1b5a2d5c2c3147d 0x26d433245eb8776 0xb8c15046198a56)) (q (w 0x18fe18481e50606 0x177236bc1650361 0x137c13f45dd8bf2 0x20e13a808284ff) (w 0x70a13ac64f1631 0x15b41e741c38a2a 0x15b631585e2879f 0x29c210bc5e7042d))))) (q (q (q (q (w 0x184411e45e38372 0xda61618368847b 0x1caa387c1b912dd 0x156c0204719880e) (w 0x23542ad88ca8083 0x20e42b588e48ab7 0x23942af88d48e3b 0x1cae2fa886a8e3f)) (q (w 0x1ca235bc3b90d6d 0x185c3af45cb8b96 0x25fc549472f8cae 0x232c2b488388e6b) (w 0x1d4600884d28e97 0x22523a9c25714e9 0x2e6a3adc8a5000a 0x16f4649475f824a))) (q (q (w 0x14d212cc25904ba 0xd141894775877e 0x1dfe29289468efb 0x4945e6868108f9) (w 0x1e1e2fe885e8d03 0x1e260028019112d 0x209a3c5c36f1805 0x33223c6c8390032)) (q (w 0x2d3a3c9c6170d6e 0x173c32e479580ce 0xdf427886470c96 0x1b9c480831308fa) (w 0x179c305876d0ec2 0x20e40ee8c091336 0x223c4298c3103ea 0x17e445086090bf6)))) (q (q (q (w 0x77467b88e48f2f 0x14fc46588390b8e 0x1da43ac85f703ea 0x4943b0890108fe) (w 0x1db43738bfb03de 0x85c58247998c16 0x13c41e4879911aa 0x30fc12e847f03de)) (q (w 0x1f84005891d17f6 0xd7c1b1827310a6 0x17e4304888d04ca 0x24043b686e7024a) (w 0x1ba210bc60b0ec2 0x263c335851101ba 0x223446f839b042e 0x1ffc1bf838306fa))) (q (q (w 0x1e5c1004217870a 0x19ac35c8bfb044a 0xdfc1c1898f0d9a 0x1b9c43282170742) (w 0x1a7c1a5815300be 0x223409286ed190a 0x1db437f851911be 0x6e411d42018c16)) (q (w 0x3743f08853123a 0x1e744728c6701b6 0xaf415f82c11072 0x85c1d0820104ca) (w 0x54c1a5805f10ca 0x1bfc373869f0ffe 0x1bb4642876d070a 0x49428c888d0c16)))))) (w 0x403 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16979255381),(3,465557787682868470582723969438175038078995),(4,193528073035870),(5,207993875794555023565875363844),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,139102516093015),(17,3800452665380647936007),(19,10920940892388331790341),(20,8681151116851648422435048407883805),(21,16912310325),(22,14228103275),(23,954846144130785364),(25,76171182104325590422462597),(26,76472675441731484377055377),(29,1153060607123431581),(31,28412966742127634680979463),(32,108209191577182775023968263),(33,1139528367697477686),(35,13209264929842041118727),(36,876630),(40,127008962617479),(45,132506655170695),(46,981900731069595794),(52,1010265461698437987236542169117),(55,7895967656007152246870),(60,7464798320405253631385951831597073),(61,8523251546600273862791),(65,1207024624592855044),(69,14906410425567597223965),(70,76473081297118850762317849),(72,9961593115210722435078),(74,4422080338314117699579800034803847),(76,6490650879657268016648745268994077),(80,113260906021007),(83,2535563673064448460006931931799569),(87,14905446626656480796713),(88,797184966491627545),(91,6235476935654773530676),(94,14906410425567597264951),(99,3468235600881009205267),(100,1878015339741216787),(101,127008962437301),(103,1139534965237276850),(105,4169234399177667166216),(106,954848891298807869),(107,968373436358566035),(112,89464680084040120937947153),(115,8449568153646822473861),(118,1139543212379529397),(119,136904701681871),(120,1842034377115516977),(121,62568294459169925386870920),(122,544992731194359816),(123,138555109081141),(126,1031445275242373267),(129,421967749342211455522458759611280638754820),(131,138546787385428),(138,262463237929012188375112933380),(141,9335083925129450070164),(144,14647012062339038109700),(147,139103322169534),(149,391847256133074969),(150,3568541228425153693567262598823283845790638102),(152,1085494518957334694),(153,100617461948569),(157,9150553421901131186296),(164,963870386419859607),(166,954848893111279751),(172,122113314206249756458860573),(180,1139537711398584407),(181,16710795288),(184,116010960257179),(194,175934544945193),(198,1135028614817218715),(201,436899747228540953),(203,828762948898177174),(208,2535541387120651961329219939827737),(209,120410818732189),(211,67405731857672160349945996),(212,66528037273641),(213,1139543212245549237),(214,1540281106178498585),(215,124825465155388385798840342),(219,11843201538727361036295),(221,111225787599531549271654441),(222,132505782591621),(225,7933032301282316247190),(226,1031445275242807444),(228,507587455961990950708201242668),(229,10920940921525658525704),(231,17614238568165740544017971682778382365),(232,89464348029139843910148101),(233,10773348923201055662084),(234,10773348927599370608644),(241,1062975419295572101),(245,9335079439122209964189),(246,544992736026787920),(249,1139547609955565655),(251,12618036868861837647879),(253,13208377720715449131055),(255,435607954930828453738943761955108021256198),(256,623959260964820205584685391897),(257,10847144912193109417990),(266,1040455772629491847),(280,1441203012210237461),(283,125358687567957),(286,9334975842585475784852),(287,6936791021115222950025),(295,53171412006152339592386521243599675438),(297,140753663287472),(298,32038858770779428822024222),(300,75566719199019677915766967),(301,3468379728164115685401),(303,139103724904655),(304,6490680590218210865775342847918111),(305,12483674284),(307,1441321209106374676),(311,11843318662559812943920),(312,58492522465415955934092620724577951773),(314,139104395690157),(319,1139534415615606868),(321,7342659925882862485639),(326,1612464595439247407),(327,1585329197751574557),(329,136901278269492),(331,10330568524685056909337),(332,85837127677307999794470924),(336,80273342496881),(343,1022421581367271574),(348,139104060407996),(357,18610368442077862137924355328336510980),(359,9335034403677772824780),(360,1085469776657350801),(362,136353670398004),(364,885524789128048197636),(375,3468379729265103708185),(390,5192910948732926531045456912556152),(391,279253416688271382),(392,2515281262251981731506388558430236),(397,136353669947512),(409,950363987329343654),(412,72543998803594135379001478),(420,138552827387990),(421,153933305790469),(422,1010196854899879905402200621122),(423,9445854492903893090401),(424,936862535100989575),(425,3481897),(436,279245718563242001),(439,139100905914525),(452,3837386685925652897799),(453,105015642783903),(455,15089733919008555704326),(456,8523220018653901873302),(460,508960090381336593),(465,1491011),(466,10920981455021548027940),(468,108311694327940),(469,109411205955716),(470,116008275722372),(471,124804368744580),(473,1012731970867714610003559235590),(474,84632482101316465008893977),(478,990909030104211589),(480,1031441426616467592),(481,138549069291550),(482,1139547611097325727),(483,1139537714419040415),(487,37480722248663321169739820),(494,7895918115861831000198),(495,72241841135666774467297415),(496,1035945575865442438),(498,633898146676437097771573895341),(504,15053020595190753755202),(506,112709740839044),(508,153825244208536711461076509992443571257364),(509,113809252466820),(510,67405252188283597323616392),(511,120406322233476),(512,137452846440607),(513,8523251547150365327510),(517,9187518980837935972488),(518,1139533859148005463),(520,117659824758836),(523,828762948898046100),(525,127006882062511),(526,9335174029561080299694),(527,139104194666711),(528,139104396026044),(529,1126030763625996447),(530,1612345848116158543),(531,10160523287737198720590383326507576750954602970352196558182517727981338633),(532,13209454081026391023695),(533,9150666055327424430270),(545,1026900988382969941),(547,119861197504711),(548,103371607145217632378798167),(553,9445872497403442348204),(559,116559507824680),(560,120410953269398),(562,124809201172684),(566,959346993972412502),(567,1080963426908545158),(569,1031448573777313941),(570,1139528367697231896),(572,1121476580557750356),(577,423386198426705951),(578,34155991511547983381561352),(582,140754199961781),(584,5132068672287477158941551637012628),(589,1040432680335081607),(590,968374537145335967),(598,175929444237329),(605,959367338091946117),(609,118207298977924),(617,131951194325124),(618,123615875086324775648419849),(625,10330568524684251570193),(630,227054990057503),(637,1585320400517718047),(638,8523224525002442612901),(639,163281168023574),(642,71939609054679745840750600),(643,36997716954740925359774937684648262051865944965124),(645,9150589481488032718968),(648,14942159953224739758086),(651,1008928926440464542),(657,436900847075950640),(659,15436906723),(661,1261030437598470149),(663,1139527816062607517),(670,138552827101237),(675,1139547059529613432),(677,31433842382078812268707848),(678,479136350120297424656264737148861141057567),(680,74960411403106120388247702),(683,1764733055693061634021262897496068),(685,9298194966416557285481),(690,527425932573040667241065750621),(694,1153054009718202557),(695,279808000370424893023302664236),(696,279807395833728110513388732462),(697,959367336615452819),(698,391847256468676633),(699,1126024165750923445),(701,140754266349631),(702,13577312604388730732585),(703,1010265462141191375150966882370),(704,124830114288837714772418585),(707,13429788191944442740780),(717,1080994217999302828),(718,1135039063399170220),(720,981901830581223544),(722,136905372786914),(723,117659824463924),(725,1441220602986995729),(729,168797668150216573936684183444274720972806),(732,391843406231576596),(734,1080995317645164718),(741,1544782504635187231),(750,16643711061),(752,2213847999418284015624),(753,67102135271649454511538321),(757,1085494519158972589),(774,132506520756388),(777,9335052420825128099997),(778,9445872508950931685533),(780,983009019209995691254937231378),(785,136353669906519),(786,923346788416626824),(787,138548666638360),(789,12819341489),(795,129757741351049),(799,69217939977471082215030897),(810,247718872306884616),(813,1878069771338743868),(815,1751936540138848260),(816,67103463518287554891923598),(817,4612194984565083177001),(818,1787965337157812228),(819,75565944255605904046964895),(820,4612194984565083021341),(821,1823994134176776196),(822,13614165527149926465544),(823,1842008532686258180),(824,959366236768223379),(825,108211847827263496127111209),(826,1585335794821365837),(827,8523413684433464918167),(828,11843318661460032880688),(829,3579091736498750930966),(831,1085494516943822983),(832,6936846558568128991569502942732294),(833,29319845718411576177057817),(834,34155733495824480477560849),(836,3318031),(837,3481873),(838,3547409),(839,89464680084040121072164881),(840,123625283020393905364606980),(841,9445858992104333172870),(844,3449113),(846,3514649),(847,3547417),(848,3318043),(849,3350811),(850,3416349),(851,3514653),(852,3547421),(853,3383583),(854,1153054011127603376),(855,3547423),(856,3252517),(858,3350821),(859,132506655170765),(862,3579082725447514112020),(863,1824013929413140486),(864,2892073),(865,1585320401323089951),(867,3547433),(868,175924880678941),(869,14942340130748496445506),(870,1783483730447679532),(871,619042563678369192688057835674),(872,1126024165952250003),(873,1842030525603495980),(874,277330608654923736974124138512),(875,67102393593621030745907342),(876,508960090381320209),(878,139104395911375),(879,819741999438700567),(880,4612122915425703157785),(881,136899667329052),(883,3547447),(884,307041168527758110209454997532),(885,136354743648309),(887,9335169515514951745656),(888,139104395894989),(889,626472923701491724782770921494),(895,3547457),(896,140754468716764),(897,9335178527112722612397),(898,139104395968732),(899,9224457526423246528684),(900,14942367147398458343440),(901,138555109113941),(902,1022438075987951764),(903,4462655056205404788154478449705044),(904,130856783405215),(905,14610298737421724516418),(906,954843394345042004),(907,1134987379439861884),(908,2515281262251981731508037960089628),(909,1017933924859789459),(910,9298239969427482157161),(911,9298240003512342618217),(912,423386195406520339),(913,15089828501747556081668),(915,123159530414176),(917,138550679904310),(918,436899746759016496),(919,132506655138011),(922,1153054010657661100),(924,175925887311889),(925,1035950523533221990),(927,92367030485032),(928,3468379737509561810964),(929,71633024271780577488011302),(930,3481959),(932,136903425523796),(933,9298185926231953711209),(935,981897982155882520),(936,8855419053362740609158),(937,138551150108828),(939,136353737015392),(940,3481969),(941,1139536064413335652),(943,3579091739247999639577),(946,66527433310268),(947,9334881263145278742681),(951,1117012568181407864),(952,1040432129908023431),(954,125909249327237),(955,170430141227039),(958,1396149423549374486),(959,127008962699430),(960,725163654659670032),(961,9335137990867785523359),(962,131957302001805),(963,125356540403766),(964,1139537157682937943),(965,9335178530960543432861),(966,6198664521646495924264),(969,76171587986741159360315516),(970,31433842382079911780335633),(977,1585329197751640141),(994,9445872508950931800237),(999,77380587633869427754893516),(1014,3579060207449779937300),(1025,1121500773102297223),(1026,7896165820435117408342),(1027,626473226191728011716364329117),(1028,1130504673687732372),(1029,1139511872942481555),(1030,139104396042430),(1033,1153054011731345553),(1034,269899643983874462136911577092),(1035,1031423831812808851),(1036,139104932700348),(1037,13208364209366676987945),(1038,1116968032187777040),(1042,123159597482080),(1049,855784546662424726),(1055,828762948696899734),(1062,1010265461698437987236542365762),(1066,76473450452712999035191500),(1067,15302557817),(1074,11437373169105750794247),(1079,1585320401255981085),(1081,1031424932129742981),(1087,8855464092651978825812),(1088,1139543211305771167),(1089,77380144857966262831538351),(1093,1116972980930379896),(1095,16913301625),(1101,1540287703248461831),(1122,3300654586388159899674493626128887334977028100),(1134,111225344837124888237309997),(1140,170978085101599),(1141,1540287703919812687),(1144,626473226892776360600414953525),(1145,2892057),(1148,2292174757820739162940198124306436),(1150,3579060201952221798408),(1151,12618009843414641926169),(1152,3383639),(1153,3383607),(1154,1265545583842869270),(1155,154485544902678),(1156,279253415144636436),(1158,3416445),(1159,1261055728110739476),(1160,31435871731111196889522201),(1161,9445872508950931742894),(1162,1396163717401862175),(1164,1153054009650938015),(1165,139104932954332),(1166,815247201609703581),(1167,98964100251700),(1168,8053751832),(1171,9150242661430939549736),(1173,136899398991896),(1174,1031448573777354885),(1175,2892061),(1176,2629929),(1178,1819512527667970077),(1179,14906410421715883859997),(1181,828762948696793238),(1182,1139543212245663940),(1183,1080994217999040589),(1184,1589822351347335190),(1185,436900847076171846),(1186,1040455772025577641),(1188,3514721),(1190,436900846270644272),(1192,140754468831420),(1193,1139536613564719249),(1194,139103322210492),(1195,32989040074774),(1196,30239791300639),(1197,689132662241525788),(1198,9445872502354197520543),(1199,61151627840759840220177423281523654704),(1201,262470492037476332793191841836),(1202,1139543212245631172),(1205,959370087072440467),(1206,118210855846020),(1208,21476401200),(1209,3416373),(1210,9445872508949925126301),(1211,10268639318),(1213,1071983718196240553),(1214,1139511323186667673),(1215,12819292332),(1217,16980582584),(1218,140754199945385),(1219,3383655),(1220,18135842811236782081998860),(1222,13023761630398553096200),(1225,9445872513899069612189),(1226,1012738319093439244299231444996),(1227,53198639728292136364343429),(1228,636377351706831180215142916232),(1229,125909249728676),(1231,436899746759032880),(1232,227055460081734),(1233,140754468847838),(1234,5829855722268025618455),(1235,144296839149656700434263349706304727998468),(1236,9298240002969432588484),(1237,76171182140342292813521032),(1238,139100905971886),(1239,3449129),(1240,3023145),(1242,1261055727171215367),(1243,227052842434582),(1244,1153043562075881631),(1245,828762948898160788),(1246,138548666343448),(1247,47832782790687),(1248,1139534964633034933),(1249,1139531116677685405),(1250,139103590695117),(1251,1139536614974398628),(1252,1139534964633067667),(1253,614084757932705243579309858936),(1254,6789226077373397647508),(1257,3514711),(1259,10957874945921974403120),(1261,436900847075967036),(1262,188572754493532),(1263,9335174030111373131952),(1265,117661971955765),(1266,66499000599473590939918484),(1270,1585329197751713809),(1271,12819202207),(1272,193528073035868),(1273,1261030437330010129),(1276,846777897297813668),(1277,8449437548707872874653),(1278,137454927200319),(1279,103915996954781),(1280,34156213156237184021954608),(1281,34156139369260889183748144),(1282,138553766936661),(1284,141303955292272),(1287,990909030104408212),(1289,1121499673590669445),(1295,154487894016080),(1296,1121500773102297238),(1298,113260906135695),(1300,2287643984011888607240),(1302,138550545711189),(1304,270242367599198228),(1306,1126030763424727199),(1307,130856582103199),(1308,1261038134985170951),(1309,116560447381558),(1310,2629913),(1311,175930249445405),(1312,279249566853939220),(1313,1396163716931960863),(1315,140754468847806),(1316,62870636662092569238446216),(1318,270242367599198216),(1319,963857191877664901),(1321,125358553669716),(1323,1117015316825890936),(1324,7342632904285098229892),(1326,75564874335441879278280861),(1327,138552693194873),(1328,16913170553),(1330,140753462124734),(1331,1022420481855627428),(1332,1022418282630906004),(1334,1067447680156934276),(1339,8449437547608159715461),(1340,1076461478293684399),(1341,391843406701338644),(1342,828762948898250902),(1344,131951059410985),(1345,828762948898226326),(1346,8781650092015765151889),(1347,9445872480361213518005),(1349,132506520928461),(1350,9150620954452514644009),(1351,132506655170758),(1352,66527433310256),(1353,1153054010657718444),(1354,279807093712985176152765308945),(1355,193528878342238),(1357,846777897163571333),(1358,138553767673942),(1359,140754468716734),(1362,13208364209916567019561),(1363,123314603042287727034376258),(1364,64079746868077093224218708),(1366,1585320401255964703),(1368,1072087508416986776079123554312),(1369,175929444237353),(1370,16644866260),(1371,1657386792460812336),(1372,140754199961769),(1374,1117018059497611305),(1375,9445818463005818855569),(1376,119996218156275477900419097),(1377,1080994217999442092),(1378,9150589481488167305336),(1384,15301812310),(1385,1153060609606656188),(1386,238051851206697),(1387,66527433293872),(1388,136353871233108),(1389,16644866134),(1394,138553767657556),(1395,614081130122138649675026276472),(1396,136354743689336),(1397,138555109965944),(1398,74960337607122626161082516),(1400,139104396099806),(1401,1153060607727427743),(1402,139104395968702),(1404,168797668150216573936684183442075429158916),(1405,1540278906014343187),(1408,981902380337037398),(1411,1126032413497737406),(1412,76170185763930494244798588),(1413,10367538570177045381128),(1417,175925082054687),(1418,1396146123605008409),(1419,139104395993295),(1421,9297717489193711812632),(1422,139104395952316),(1427,139104395632813),(1428,130857119236286),(1429,1139543211775549621),(1433,15827729787694709129230),(1434,176475777458198),(1436,1117025213370474616),(1437,9335174022960856342696),(1438,77380587633869974691815598),(1440,1121528813870366817),(1442,207262103035942),(1443,1004420928631373854),(1446,139104932954300),(1447,31433842382079911780335624),(1448,139104932839614),(1449,1126021966526472382),(1452,1585335794821480477),(1454,3579091732646768836616),(1455,408554369103544751602471739409),(1456,959366236432547868),(1458,125358554136630),(1461,959376134184804486),(1462,138552693194853),(1464,8523413684433464918150),(1465,1867862),(1466,3800308532600855928854),(1467,9445858997602965242062),(1468,1540282755445891091),(1470,247724370334834710),(1471,9445818464105330368657),(1473,1153058959734988959),(1474,7859141737249454276765),(1475,7895918079571503816727),(1476,170427993546777),(1477,170431214968879),(1479,421967749342159459622661945971799740268548),(1482,1035950524204638342),(1485,436900847076171798),(1487,13577312604388730871825),(1488,4169450606599229636625),(1489,8449491592453157101716),(1490,107761266991175),(1491,990912328840544404),(1494,1085493419445756077),(1495,1585320400987488287),(1498,16712081592),(1499,129757876101316),(1500,139104932995256),(1501,9445818464107209556049),(1502,69520245219352135872135336),(1503,1121527164602982497),(1504,10810269458237556883522),(1505,10478448742390829391892),(1506,1035925232349929606),(1507,8449437547608159789189),(1508,563003285842878486),(1510,1540278906014588953),(1512,1126026915805282482),(1514,3579051193653321211926),(1515,8117526774614909689990),(1518,175925551824927),(1519,1657391190910001193),(1520,1153054010657718447),(1522,436899747228737567),(1523,175926021627933),(1526,139104396026076),(1531,15503999183),(1533,1396163716931960851),(1535,9297861653862831333392),(1536,1153054009651085471),(1537,9335178530960543547549),(1538,14647165178680061501444),(1539,127008962683044),(1540,129757741752484),(1541,1126026915335233695),(1543,139104395583647),(1544,139104932970718),(1545,13577312605488242360361),(1546,34088887443478),(1547,175926021529617),(1551,8191322758108935348359),(1552,619042563678369192688057835670),(1553,633901773896662856317873365173),(1556,824256599485046934),(1558,1031424932129874068),(1559,981901280825409620),(1561,136904701657263),(1564,1135039063399170237),(1572,193520556818509),(1573,1153060608801169580),(1574,1396163717401862169),(1575,1860034479021023257),(1576,9482747966750479745108),(1578,1040445326664917137),(1579,131957436235919),(1581,1116994424628510761),(1582,170980367065110),(1584,129757741392005),(1585,76169005104756330701701150),(1586,8523251547150365376681),(1587,19948751844240868136501252),(1588,139104932520117),(1589,1261030437329993745),(1590,423386197419827220),(1591,3468379745757912342553),(1594,262474421489161483201370275844),(1596,954848886466486293),(1600,824258249356419222),(1602,544992731194376212),(1603,950360688592978068),(1606,119687567288493311217205314),(1607,89464975227449398050234376),(1608,1139536614974202029),(1609,1126030763625996460),(1610,8117526774614708363397),(1611,1022421581635739802),(1612,824258248752439446),(1613,130857387704455),(1614,49187358565167906820731697376048496644),(1615,32040297760945562395926534),(1616,1139543209560957085),(1619,309519165997544756919495245870),(1620,9445872498502954016926),(1621,1860034478551121945),(1623,1139543212245418148),(1625,1783483730783207455),(1628,9445872508401847091374),(1630,132506655170726),(1632,1396163717401862163),(1633,7010591510957722427527),(1634,1819512527802261548),(1636,1135026966690889852),(1637,1085493417432424617),(1638,15680241429891399876656),(1640,9445858998152183775391),(1641,1153054010657595551),(1642,77682782190776390266560681),(1648,1819512527668027438),(1650,9335169526508054552696),(1652,9445872513899338105005),(1657,53199193144132843315757192),(1658,1035927981732978822),(1660,10330568523584068886553),(1662,1031427681043259561),(1665,31435871731111196889497625),(1666,11843877110563008741424),(1667,9445872513898734067886),(1668,1067465824917815432),(1669,129757741473956),(1671,111225344837137533896097839),(1673,139105066664108),(1676,9150409306713055330424),(1677,9150287705672744869909),(1678,9150296695278270144599),(1682,137451705065567),(1683,1130507972356915350),(1684,1950106471098425364),(1686,139104932823228),(1688,170435509936150),(1691,9335083926778918805640),(1693,6789217066326187810969),(1694,69217792390001096586739844),(1695,3023169),(1697,2150158272886700134584116373004294),(1698,9297983259302731743356),(1699,1139540463332327612),(1700,138550679609398),(1702,139104932503721),(1704,6789217066326523355284),(1705,18777495616067495370447636007959568390),(1706,4169428084752130891798),(1709,1126021966526398639),(1710,175929444253743),(1711,111225344864159680141066285),(1712,53332152868895),(1713,391847256132886548),(1715,1585329197751697425),(1719,8523413676736950698153),(1720,1139543212379512991),(1721,111225344864159682556985361),(1722,175929444253713),(1723,508960090515554321),(1725,1153060608331341983),(1726,1153060608197230765),(1727,1842068461975978028),(1729,72846303851796762539057302),(1730,1261055726500126740),(1734,140754468593854),(1739,9335137992517052965023),(1742,125909249466501),(1758,32040297639329678275895302),(1762,9445872513899338244253),(1763,8228175710559159967784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751470 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2a10bc5fb10a5 0x129c3e042258946 0xaf62ee8bcd0477 0x350a15fc1250475) (w 0x13dc0a889b50f46 0x1cc415f823b09e6 0xaf439489010d3e 0x223446f8b710792)) (q (w 0x2efc2d488e50a4a 0x20e411288bf0bba 0xdf433042bf90d6 0x4945ea830f0fc2) (w 0x7bc02a84a70f82 0x332433b85530762 0xafc02883db1352 0x14940778839058a))) (q (q (w 0x17745df85a911ca 0xafe4358225117e 0x59c1cdcc6f0fc1 0x15425381b50f82) (w 0xf6c66486770aa6 0x14942ee80ef00a2 0x13046a9405190d6 0x1d7c63689b50cf6)) (q (w 0x1ca434f823b024a 0x1445b883c9057a 0x2394292888d11be 0x22fc2ee8bbf0b52) (w 0x21ac41c82bf044a 0xdf4095823a80a3 0x20e4162886b00a2 0x17745df85a911ca)))) (q (q (q (w 0x28b2028c225117e 0x14602880558196 0x123448e839b10d5 0x129c3e084f1145a) (w 0xee45db85970c72 0x16dc028850d1992 0x3bc11288bf177e 0x15443540518bba)) (q (w 0x1ffc11288bf1ac2 0xf944bf405180a2 0x89c0a940558b52 0x1a5439486e7062e) (w 0x21ac0928c4f08fa 0xd3c3e0837d00aa 0x2d042d484a709e2 0x159c4728a09176a))) (q (q (w 0x89445f80511196 0x1ffa02ac8390bba 0x11f422a84f916fe 0x1b9403389d30f3a) (w 0x89445f83171452 0x123443581f5024a 0x2a2c66442bd8bba 0x1ffc2f384b91802)) (q (w 0xdf41c286490c8a 0x21ac25387c1057a 0x247215ec5dd091a 0x1f8430686ad04ee) (w 0x13c42868c6f1992 0x191c2f38bac84ef 0x123443582771372 0xafe2ee84a70f82))))) (q (q (q (q (w 0x49427c8c5d1629 0xfa455f879c862f 0x784514853900ce 0xafc4dc837d0b1a) (w 0x16c418b87ff04ee 0x4940fa82bd0b5e 0x89445f848d10d6 0x9de2ee84a70f82)) (q (w 0x239450488cb145a 0x15446a85610aba 0x40a02ac8390bba 0x28242ee41039716) (w 0x19bc42642bd8b7e 0x3ac06f873100c6 0x1ca448084c11562 0x11f43af812b18da))) (q (q (w 0x281206fc125058a 0x34a2028c8d500a2 0x28043ae84c715f2 0x340c1e583891826) (w 0x237c44680df09e6 0x4941628b4f00ca 0x22fc02a805103ea 0x189215fc839044a)) (q (w 0x59c367439b8772 0x22413141678c2e 0x10e42dd80b90dae 0x6e40b38cc9150a) (w 0xfbc1d88bd50fc2 0x26a42cf8b288763 0xec421e83e9057e 0x17c033879d0736)))) (q (q (q (w 0x2d3c27887ff06fa 0xb1406f8317061e 0x14ec44688df11ca 0x22fc68183c9024a) (w 0x20e402a81f5044a 0xaf413b40df80a2 0x14441c8a2d01be 0x1462ee823b140a)) (q (w 0x144435848d0525 0x37e2ee86530bba 0x8ee32985a9069d 0x9de30b850d0c8d) (w 0x265a06fc60701bd 0x19c1bd879d0372 0x7bc5a78a1300be 0x95c12e829f054e))) (q (q (w 0x2ef418f81131a8a 0x1ffc58d83951276 0xa4c16f832d1072 0x32c50242a790d6) (w 0x1774028886b0526 0x1c4c34f8ac0857b 0x355426084c70e52 0x13e408f819308fa)) (q (w 0x1f0415e88d5054e 0x15444688df094e 0x89445f85dd00a2 0x20e406f88e5058a) (w 0xcc38b40518c0e 0x24ec66182af05ce 0x44c08f87ff072a 0x11bc0eb849a8067)))))) (q (q (q (q (q (w 0x232a02acd51123a 0xcdc307860319aa 0x1442ee86070526 0x9641f989aa81bf) (w 0x2e6c6a284f118c2 0x64c01982af0ffe 0x1f840a684cb043e 0x18ac13c837b0f82)) (q (w 0x29a453384a713fe 0x89445f89990bce 0x934124829f08c6 0x156446581dd066e) (w 0xa4c47280df11aa 0x14430380b70bba 0x2614149403391be 0x96602886070bba))) (q (q (w 0xc0426583570db1 0x11bc3ce82e30fc2 0x1c403e82a11a7a 0x77412c803300ee) (w 0x37c46a85591196 0x22fc46f80b711ca 0x181c1498337044a 0xcdc5da85dd00a2)) (q (w 0x177402886070526 0x14625f8be48067 0x1c743a583e7151d 0x2de41c856311aa) (w 0x1c5c25b82e317a1 0x14946ce8b6b174e 0x2c1a06fc4570776 0x89627c87ff13de)))) (q (q (q (w 0x360c201831917a1 0x47c43587ff0716 0x8943a08113024a 0x12dc25987e101ca) (w 0x79c01b81c509b6 0x332422b80df10a6 0x122c1e483d31162 0x19fc05b810707de)) (q (w 0x301c1dd85eb0d6e 0x158c46a874b08c6 0x297c41c871d08aa 0x128445040378f82) (w 0x2de24b88b10066 0x108c1754037806e 0x1ffc007850d0e22 0x115c47e81e717a2))) (q (q (w 0x1e4c66483c901be 0x2fdc02d8a8f0b52 0x1adc2f58c070a4a 0x1f0401b879d00ce) (w 0x235401988a10942 0x1c743a588390ac6 0x41e24c88be806f 0xde01988a1006e)) (q (w 0xdc458848b14bd 0x332406f8216806f 0x22c401988a10d6e 0x2a3c1eb83d307b6) (w 0xee4684853081bf 0x8966468068842f 0x96600586650cde 0xca06fc5f501bd))))) (q (q (q (q (w 0x13540aa42938bfe 0x2a9c33a42a182a2 0x15fc27b84f307e2 0x168c0f88542854f) (w 0x12542d3891e855f 0xafe1ae8c14857b 0x7e44a483b3054d 0xaec1cf830f0dfa)) (q (w 0x4940db41f9824a 0xb9e1088262836f 0xb42175ca791779 0x1b0407042d185ae) (w 0xd9c268872c85af 0x13e44a086c2862f 0xd3e27989428633 0xaf21d8c58d157d))) (q (q (w 0x2b0438942bd8c12 0xb5615e82d487af 0x21421f2cd270c95 0x26a215ec2bd0822) (w 0x122c16a44038832 0x7bc1f242bd857a 0xb562a085450b3e 0x47c5bc834b18e9)) (q (w 0x7121f2c4f911fe 0x1f41e0441188b2 0x7bc3bf443988aa 0xa1e1438a6c8937) (w 0x2eb225cc0ff1611 0x185c32344d58a4a 0x299c23983088a87 0x642fc889488e7)))) (q (q (q (w 0x15fc2fa88ca8aff 0x169e30088ca8b2f 0xaf22f5c50f1589 0xcc45046259012) (w 0xa9410f46619162 0x19d603380f4843f 0x239400c80051139 0x51409e84d28cef)) (q (w 0x19fe59e82bc8cf7 0x1f4205bc0b70f81 0x224a356c4c909a2 0x312418846b98bf2) (w 0x1b5e3c488a68d9f 0x2292206c40d1145 0x28ec43546ed8afe 0x1c7630382bc8e17))) (q (q (w 0x1cb624f84950085 0xe823a5c8591a92 0x127c3a5426f84de 0x1c6e38d80168f13) (w 0x19823c9c4a70f5d 0x17fc44e47978c02 0x127c24a87968f33 0x1e9606582bd0f43)) (q (w 0x1e940b4849513c5 0x129c3c480cb057a 0x128c45f4169893e 0x186c25a8bd08f13) (w 0xf9c27e840a896b 0x186e19889451ade 0x17bc632863b1571 0x92a30dc3310c36))))))) (q (q (q (q (q (q (w 0x25ec1f3840b09fa 0x102e10683310c36 0x120227ec5ff1121 0x5a43c3448193ba) (w 0x102c396840b10d6 0x186e164826e8817 0x18ee16389d701c1 0x2d923c3cb790c31)) (q (w 0xcf23d2c49f02d2 0x1414947a785da 0x1eae1b3865a8f53 0x1f4a3d6c3650da5) (w 0x22723d9c7d1000a 0x127c33047b7893e 0xa9a3ddc08d0f73 0x5a45b947bd8542))) (q (q (w 0x12c6de47c388ee 0x225400285a68097 0x5a4302849f114a 0x127c52945a78f86) (w 0x2cec3dc8b3b0526 0x169c15e8b3b153a 0x1e9420581690f86 0x7ce0f988be82d3)) (q (w 0x2992149c5ff14a5 0x21aa205c5a50b52 0x13ac61745a58e5a 0x42455444eb89ba) (w 0xb140dd45a78fa2 0xb8c07f83068377 0x33846628d5c8e5b 0x1f0e279847c8f4b)))) (q (q (q (w 0x11dc0a782ed0f75 0x1b4c15347bb8c02 0xdfc24f889d1132 0xc2c1d1839d0706) (w 0x1a7c39e869d0dfa 0x5a409281510f52 0xa9c6bf80548f93 0x227444c87ef01aa)) (q (w 0x1b4c1c181f880ab 0x7e618583a3054e 0x354418185ef1865 0x7e23e5c337021a) (w 0x1543e587dd0fb6 0x1f241ab836706ba 0xcdc5da830b0746 0x1a7c39e869509da))) (q (q (w 0x5a409281510f52 0x28c416087b680ab 0x4943d4805506ca 0x15619b8bb502d2) (w 0x1bf4310826b0741 0xd9434b869d121a 0x2ed424f879884d7 0x1f2615e8799866e)) (q (w 0xa9c26680070cdd 0x240448689490c42 0x1bf40db801f1206 0xe8452686f50dee) (w 0xd943e482c10b06 0xc2c1d1853b04a2 0x1e0b481250442 0x319a00fc37f057d))))) (q (q (q (q (w 0xc2c1d180a71982 0x1a7c0a988650696 0x7c0fc873d0dce 0x141c6624251824a) (w 0xd2c43282510706 0x1cf4373869f02a6 0x7c18583a303f2 0x127c0164251824a)) (q (w 0x5a4110800704a2 0xaf402a87990a76 0x1eec15e8d4d0f72 0xb244a6400788ee) (w 0x1560ee8472805b 0x1ba128c5ff02d5 0x1411b8d37102e 0x944330833b0e3a))) (q (q (w 0x26f2037c16b08c6 0x5ac231806f08ea 0x17fc3c4406f892a 0x8de4518893000a) (w 0xb3a15fc4a71255 0x4400a80170986 0x3152167c4e109be 0x12d43a7433b87a6)) (q (w 0x341c131881905c2 0x16dc19e8c91135a 0x3bc308864d1306 0x1ed43e08525177e) (w 0x1bc0b4830b094e 0x11d2037c251057e 0x193438042bf892a 0x1bc1288b6c867b)))) (q (q (q (w 0x129c15f406f893e 0x1be24f806f057f 0x6c604b83970361 0x6c40c880891239) (w 0x1334480868089bf 0x160c55986630dea 0x2f2400f81f906ca 0x2fea283c063024a)) (q (w 0x5440058427044e 0x1b1c4808759147e 0x1cdc37f86e70d3e 0x19c283873d0e62) (w 0xc2c1d1806500c6 0x7e2113c2c5024a 0x34c34f83650e7a 0x34e00f822702a6))) (q (q (w 0x190a0fcc125170d 0x9ec04742278a2a 0x1d42047c0bf0172 0x198205fc017002a) (w 0x4740a9427b8bfe 0x12542518236884f 0x102e1be840a8a0f 0x160e2da850f1345)) (q (w 0x141a1d9c1b70765 0x13145cd4507893e 0x8c40a8468189e6 0x2ed238ec6f50d2a) (w 0x204a3a7c2bd066e 0x29c095878f0566 0x16a411d865306fa 0x5a4283830b0746)))))) (q (q (q (q (q (w 0x1254448889900de 0x277c159812a8477 0x115403781690b52 0x314420583690f1e) (w 0x2244092823b1142 0x1bc0b48827092a 0x8ee24f87b70e9e 0x344a1b4c4951159)) (q (w 0x2efc26a8c230b5a 0x2ee432c8b730a4a 0x141c15e800506d2 0x125433043698476) (w 0x118c1b485ff0817 0x2264069423b8476 0x8ec29d85ff104e 0x5a403781250a0e))) (q (q (w 0x141c0378007093e 0xda624a882881a7 0x16b624f84951121 0x102a069c0d30bfe) (w 0x1d3e06984630c9a 0x98c05f82e10969 0x271407785b708a6 0x2dcc2928bbf1922)) (q (w 0x118c20580050e9e 0x8ec2df8507057a 0x14344dc445381a6 0x35ec0778595185e) (w 0xdf41d9809881df 0x14342a187b3154e 0xcec61784eb0956 0x280c3c78441087e)))) (q (q (q (w 0x3bc44a85671742 0x341c40c8b4d0af2 0x1fbc1628d7b135a 0xe8c24f88271132) (w 0x49423b82bd0616 0x141c003823b17ca 0x5a403784530b5a 0x127c45040078c22)) (q (w 0x3bc326800681df 0x102a003c0d308a6 0x11dc28b40ef893e 0x16dc5df8b730f9e) (w 0x18443808d071af6 0x1c25f80ef0c9a 0x146411d85bf01a6 0x2fa003c2bd0a0e))) (q (q (w 0x193440c86330966 0x181c2d640d38c22 0x53c176808d01df 0x2fa037c00700de) (w 0x1c6a0b4c4d909ca 0x1bc3d0423b85d2 0x23cc6b34007800e 0xcdc15e406f98d6)) (q (w 0x1734203856e85d3 0x7d41d243378b8e 0x78e13e81e2874b 0x371a1d9c5650579) (w 0x2a6c15e440b8a2a 0x20a42fa878c88a7 0x17d42ff873e896b 0x118c24584b48a0f))))) (q (q (q (q (w 0x43608682bc896b 0x150e2d888830c89 0xaf2080c1010579 0x6240d945659442) (w 0xb8c15e471b836a 0x141e283883885c7 0x9da39fca130579 0x6444c474f872a)) (q (w 0x74335475191be 0xdc61b882bc8f1b 0xaf20ebc1d70579 0xc1415e43018602) (w 0xc0e18182bc860b 0xaf2196c32d0579 0xc2415e4307860e 0x42608482bc8613))) (q (q (w 0xaf207dc0fb0579 0x3fc15e40f981f2 0x41608282bc81ff 0xaf217dc2fb0579) (w 0xbf415e410f821e 0xcd619a82bc85fb 0xaf20edc1db0579 0xca415e423f847e)) (q (w 0xcae19582bc8653 0xde216fc2df0579 0xbd415e437985da 0xbde17b82bc85eb) (w 0xaf2170c2e10579 0xdb415e436b86d6 0x7760ee82bc86db 0xaf20f0c1e10579)))) (q (q (q (w 0xbb41a141e583ca 0xcfe176833e8687 0xaf20f3c2ed03cd 0xbfc15e42f985f2) (w 0xdd61ba82bc85ff 0xaf21b9c3730579 0x273415e479993f2 0x1ece4ff82bc8f43)) (q (w 0xaf2246c48d0579 0x26b415e41338266 0x1eee54382bc8f6b 0xaf23e4ca830579) (w 0x29dc15e47cb94fa 0x1f3e53382bc8f9b 0xaf23eaca690579 0x2cac15e40d781ae))) (q (q (w 0x1f6e59382bc8faf 0xaf23eec8810579 0x2e1415e47e395da 0x1fa65b082bc8fcf) (w 0xaf23f5c9930579 0x27ec15e47f39006 0x1fe65e382bc8feb 0xaf2338c6710579)) (q (w 0x26ec15e47fb985a 0x200e5eb82bc9003 0xaf201dc03b0579 0x12ec15e480996d6) (w 0x203e64a82bc8977 0xaf2408cc810579 0x20cc15e481390e6 0x20664be82bc902f)))))))) (q (q (q (q (q (q (q (w 0xaf240fcc630579 0x32a415e48219932 0x1e0e3c182bc9047 0xaf2415cba30579) (w 0x33f415e482d923a 0x20c669d82bc905f 0xaf23b3c7670579 0x353415e48339a6e)) (q (w 0x20ee67282bc906b 0xaf2297c52f0579 0x365c15e483d92ba 0x210e64882bc9083) (w 0xaf2405c80b0579 0x35c415e430d861a 0x211e6ce82bc908b 0x232076c0ed0579))) (q (q (w 0x6ac15e408d85da 0x7ae0f582bc8357 0xaf2176c9130579 0x15dc15e484998d2) (w 0x212e4b582bc8aef 0xaf2426c9c10579 0xce415e4417882e 0x213e5d682bc8673)) (q (w 0xaf208dc11b0579 0x18fc15e446f88de 0x39e07382bc8c7f 0xaf2065c0cb0579) (w 0x321c15e4197832e 0x11ce23982bc90a3 0xaf2396c72d0579 0x12e415e43bd877a)))) (q (q (q (w 0x169e2d382bc8973 0xaf202ac0550579 0x137c15e44d589aa 0x227c0038896857b) (w 0x1dd6292877489bf 0x2dd2302c6050eb5 0x14453475b858a 0x167c137485389be)) (q (w 0x178e68c85e284df 0xdae170836b060d 0x98a42fc7d50a69 0xd743d6486185c2) (w 0xaf40d887b286bb 0x12cc209876e8363 0x330c3158244857b 0xca40ee820b105e))) (q (q (w 0x240434c87868967 0x1c823c3c6f50df2 0x2034469472181b6 0xe7436a837d0ce6) (w 0x2c7446483570e72 0x222446d88e317da 0x158406588d28ce7 0x15e414d85c7157a)) (q (w 0xd6c43486350da6 0x2641cf835706c2 0xb145598069087e 0x312425f84c50ce6) (w 0x1844364851d0a3e 0x1d6439e8b5911ce 0x1a5434d869f130e 0x222446d87870c32))))) (q (q (q (q (w 0xa6436646738e42 0x14ac15a86870106 0x276c33986c90b56 0x236c40b88370a46) (w 0x1cf4354869f0dfe 0xd9c399890d0c42 0x1cc4480847d0226 0x1d7c434839516b2)) (q (w 0x246437740838c02 0x21a414b87830fb6 0x295c39e8af30d3e 0x151c378864f0a3a) (w 0x64c3fe808311ce 0x17f4473429988ee 0x16ae1708666856b 0x190e30b85090c85))) (q (q (w 0x2dca019c0050065 0x7d45a246678196 0x1a1e1b08c148ce7 0x256236ac1dd0a71) (w 0xc0a390c2c503ea 0x22423c3c3750202 0x25dc25087ad8bf2 0x218e15b8d0e902f)) (q (w 0x13ba0e7c4c5039d 0x17d401b485590aa 0x22fa433c1ed10cb 0x7e442d48738bea) (w 0x219407a46df8dbe 0x1efc50f8c6a90eb 0x21de45e879b106e 0x5c66483ad0765)))) (q (q (q (w 0x112c22781bd002a 0x1f1c0338874837b 0x19d441c479f8f3e 0x1e7c26880b7006e) (w 0x2e9c06c810d17fe 0x219c25f85fb037a 0x115421e84a10776 0x71406c80f4837b)) (q (w 0x158c2f6806709b2 0x1ec44148b010f22 0x162400c86d70a62 0x122c25083bb037a) (w 0x6f6225844f08aa 0x6f45db858901bd 0x136442a40df8776 0x17ec36a41bd89d2))) (q (q (w 0x1b5233ac3bb0b12 0x98c2fd8be10baa 0x185c4f784bd02da 0x22c466484f90ffe) (w 0x147c25f84f10cea 0x112c227843d0a42 0x17d41dd80df1996 0x49469844bd8916)) (q (w 0x21ac45887c1048e 0x1b541948caf0bb2 0x1cf437385fb03ba 0xfb425083bb097a) (w 0x17662fa848b01be 0x12e20d7c1af0d29 0x1ffc487886b0966 0x17ec41580d90fda)))))) (q (q (q (q (q (w 0x1f0425e873d0d3e 0x37c21e83bb1162 0x1764250848b0bea 0x17206fc0df0cea) (w 0x21ca02ec45908ae 0x37c206c48b081a 0x1264227844b00ba 0x103624c840c81bf)) (q (w 0xfec1a8c07106a1 0x9dc2e78a348967 0x13c0268326897b 0x27413145d987de) (w 0x16bc28a843b0e22 0x16602c82828ceb 0xa0e2c681e10a71 0x192a2c6c10d0e19))) (q (q (w 0x102c4f78cd10b9e 0xdc100440b8fca 0x103425086270bea 0x10d40de42018032) (w 0x25943278bed0bb6 0x12641dd85890de2 0x122c06f8349037b 0x2ca2100c201086b)) (q (w 0x63438645cf8a2a 0x17ec07f872d0ce2 0x5241f7807707f6 0x12845948515172a) (w 0x64665830b0916 0x8041a88525086a 0x5262d783bb01be 0xfbc12085fb00a9)))) (q (q (q (w 0x18f45ca82530ada 0x80406f83510916 0xaac04f40558776 0xeec1a884390876) (w 0x16bc06f83e700aa 0xeec1008ccb13de 0x91c2eb869280ab 0x52410f805507de)) (q (w 0xc2c06f848b06a2 0x14e429285e70402 0x7e44d240558776 0x36425f870c813f) (w 0x189c0a4c1510d06 0x27bc04f89070786 0x189a0fcc01906fa 0x87e21a80190942))) (q (q (w 0x6be0a881af1909 0x6bc06c80510e19 0x6410f85f511aa 0x7e425e809f0a4a) (w 0x14e42f382011996 0x183402a84650776 0x10d427c84a10916 0x119425e83c3081a)) (q (w 0x64306853900aa 0x332c21a81f90bce 0x1284245840d0402 0x17ec0ee40518776) (w 0x146100805100ab 0x14410080551335 0x216c00c872a80a3 0x1c5a02ac0510916))))) (q (q (q (q (w 0x33242b9867500b2 0x12dc27785f50ffe 0x119c24c8577108e 0xeec141897f05be) (w 0x162c06f81bd0bf6 0x13c40c781b0813f 0x1e7425e851d09de 0x63431087390ffe)) (q (w 0x14b420587e306ae 0x1264361809f0bce 0x1d8c486876d0dfe 0x127c1a4876b1292) (w 0x11c43fd828312fe 0x12fc2fd80df037a 0xeec250848b081a 0x119204fc58b0af2))) (q (q (w 0x20b427384db0802 0xed416a418f8bce 0x1ffc28e8d4509e2 0x1f0401b88d50d86) (w 0x27c29c81e50bea 0x1a7c4c389490692 0x12fc3b687610ed6 0x32c1dd828312fe)) (q (w 0x128423887fb0916 0x37c0de840d0bf6 0xdc432860a806f 0x6f42fd84710ff6) (w 0x6f4395403781be 0xde028803701be 0x1465ca85af1651 0xf8204fc0590bb1)))) (q (q (q (w 0x25fc04f405180a2 0x211c22c83ad035f 0xdc06f870d038a 0x17ec16f83bb0506) (w 0xe2c04f41b180aa 0x37c0d784b883f3 0x17ec16f83bb0506 0x351a02ac1b100aa)) (q (w 0x1624657853105fe 0x6c42fd80370776 0xdc2fa8054806f 0xeec14181ae806f) (w 0x52202ac99b0bde 0x27bc3fe84ed0d2a 0x22f406fc37d024a 0x21a41dd82830932))) (q (q (w 0x2484245849f115e 0x196a0a4c463006e 0x5443ef869709a2 0x11cc06c810d06ae) (w 0x6c629c857910be 0xc640d0c4d10341 0xfbc25e83c90ffa 0xd042598071002a)) (q (w 0x21a409281490362 0x1284009800d00aa 0x22f444484631242 0x127c01b88af0932) (w 0xeec29c860d0916 0x1dba02ac99b0bce 0x1ff402884bd0cea 0x179c45780df0326))))))) (q (q (q (q (q (q (w 0x222a06fc5ed0766 0x6c63fd84bb01fe 0x252468c86c30ff9 0x18840c687790ce2) (w 0x1cb407f83570e1a 0x17b41d9861d1116 0x2b9c25e84ee831b 0xdf4159879b0ffa)) (q (w 0xe741d087390d86 0x1dec3bc86ff1292 0xef418383570c42 0x20dc0c6800f021e) (w 0x248406f88690362 0xa0c24588af08c6 0x179c3068c070c3a 0xecc29c85790bde))) (q (q (w 0x127c01b88bd00aa 0x266c2f683bb0932 0x179c0a4864480ab 0x15429c85d50ba2) (w 0x191206fc3bb1336 0x17442ea80df12fe 0x266c29c85e700aa 0x163202ac3bb0506)) (q (w 0x174c39a40df89b6 0x13c414c41499926 0x37c3ef84d10292 0x22f423189210bce) (w 0x22bc1dd82830932 0x127c01b8b390916 0x1f7c268887681bf 0x52645e80d9021a)))) (q (q (q (w 0x1f7c29087ab0e65 0x5240e284bf09b6 0x17406f85310af2 0x1154227844b1672) (w 0x126445e84a1087a 0x7741dd849f006e 0x12dc2bb40df80aa 0x15cc0c987fc8293)) (q (w 0x22bc4bf809f1116 0x524277818d85be 0x118c49084bf08ce 0x122c24f8499117a) (w 0x104444541498c3a 0x34643e4809f05fa 0x22bc36187fd0716 0x7941dd82830916))) (q (q (w 0x127c01b88bd05be 0x6343ef41938932 0x1ccc486862106ce 0x52423189210326) (w 0x37c54585310af2 0xa0c02a81e50916 0x127c01b88bd0776 0x6bc445418d8932)) (q (w 0x1f7c08681c508b2 0x126445e818d09a2 0x37c545814905be 0xa0c02a81e5093e) (w 0x177a0a4c3bb006e 0x636175831f178a 0x3443ef80b30321 0x154414c8081016a))))) (q (q (q (q (w 0x1445e284f107de 0x12841dd85df1926 0x22bc24c88bd1242 0x222c23185e70916) (w 0x325a028c037093e 0x98c040c55101a2 0x202059c2a3178a 0x18e42d887070436)) (q (w 0xbe402880b30bca 0xecc44580ff031a 0xdc45e84a1013e 0xeec1418499093e) (w 0x179c16f80cb03ca 0x37c0a4852d0bda 0xa0c4bf805503ba 0x6845f240518776))) (q (q (w 0x24844f787fd0103 0x295c32540b39112 0x7142d88a8b0bd2 0x1f7c086882d0e1a) (w 0xa0c05984bf09a2 0x21a404087fd0776 0x22f424588af00a2 0x118c49088890932)) (q (w 0x87205ac037093e 0x175c158843b07aa 0x1dbc1868bf7013a 0x2cc2988a8b14ae) (w 0x1ff441685b10346 0x222402a81dd0102 0x14443483bb0506 0x118c490848b115e)))) (q (q (q (w 0xdc24f8499117a 0x2740c7870c813b 0x1ff41dd8283021a 0x22bc02888690102) (w 0x222424c88bd0916 0xdc24f84631242 0x18842048520813b 0xe0c486873d12c6)) (q (w 0x28a434b869f04d6 0x1bfc51f40d182a6 0x24442a4822b0e8e 0x34402f83ef0792) (w 0x2ca4469859f03ea 0x7c46d88890a4a 0x3461b381251792 0xd2c1da8afb0cd5))) (q (q (w 0x1a7c48089371472 0x18843bd87730dfe 0x13dc06885310af2 0x1f7c041836709e2) (w 0x2043fe80b5013a 0x248409288db1112 0x1540ee88370166 0xeec141805110d2)) (q (w 0x126445e848b115e 0x206231849f006e 0x27cc34f873d13e1 0x20dc04084550f36) (w 0x21a4092805503ba 0x22f424588af00a2 0xdc4908499093e 0x4343ef405188c6)))))) (q (q (q (q (q (w 0x14425f84d1038a 0x204227844b00ba 0x126424f8037117a 0x71417f863480a3) (w 0x1bbc22581bc80ab 0x179c2f680550103 0x239c2c48caf0a62 0x127c01b83bb00a2)) (q (w 0x127c01b808080a3 0x14424f803701ee 0x146300805080ab 0xdc0288bed11cd) (w 0x2d3a01bc055093e 0xc8c434812503ea 0x249c54083430ac2 0x1b40268071009e))) (q (q (w 0x1efc02f88e30026 0x15627480f680a3 0x1c3408580511115 0x122c457805501fa) (w 0x17bc01b84a10776 0x26a2028c52511a6 0x249c07e84e709d2 0xc414081e70442)) (q (w 0xeec028899b0a62 0x30e411f4051806e 0x15601b83bb0daa 0x2062968c390fc5) (w 0x47c33881630ff9 0x14e40e3854b0226 0x20dc16285610102 0x26a429288d300aa)))) (q (q (q (w 0x3f417184e709d2 0x1efc01b88e30776 0x122c457805f0942 0x1ff2041c051021a) (w 0x49408f886903f2 0x784018854b1116 0xb142b08539038e 0x15446988370102)) (q (w 0x13a44d485ef0a4a 0xdc47183bb09ce 0x22bc02f84a10f7e 0xfb4028810d0916) (w 0x158454a40558106 0x249c2a9879b11a6 0x1b402781c70af2 0xce44cd8531108e))) (q (q (w 0x22f404180550e1a 0x238c1dd849907ce 0x14408684a10f7e 0x12b440e4051806e) (w 0x1a7437e83611566 0x1f7c02f80e502aa 0x238c25087bf00a2 0x4945264055806e)) (q (w 0x249c396886906ae 0x1dc0ee81b10592 0x238c41b881d00e2 0x17c25087bf006e) (w 0x2b40bc8d668103 0x1a64345894918d6 0xb1437c86fb0dfa 0x26346b34083888a))))) (q (q (q (q (w 0x276222817b02ee 0x1a6c0be868b0159 0x12b404e815500de 0x20e16284450106) (w 0x252404ec28f04b1 0x152c07186c50246 0x234c2b08485046a 0x1cb41a081c70196)) (q (w 0x236c44484631096 0x30c16282210f7e 0x5544da809c815b 0x1bf434c89490a56) (w 0x2b41ab8ab30df2 0x1cc036888b0186 0x118c04080830f36 0x1f7c02f88db1112))) (q (q (w 0x238c25087bf00a2 0x22ba028c055006e 0x1d5c02880558916 0x20606d825880a3) (w 0x1ca41ab8ad5106d 0x21445e6830303ba 0x9c2041c5f108d6 0x13cc04ec6fd0e7a)) (q (w 0x1d043ef869d0d3e 0x71406c810d02a2 0x22240928d550106 0x22bc01b88e311b6) (w 0x1efc24c88bd0916 0xb7c52c40838942 0xf6c469808310d2 0x20e1e48013001a)))) (q (q (q (w 0x200c38684590671 0xdc1dd80831012 0x1ed410a8a8c8107 0x26a405f85790afa) (w 0xfbc10b8531087a 0x1bec3ac80510776 0xd5c01b88e31566 0xc0c0ee888b106e)) (q (w 0x115c235885101ce 0x20c2f885ed08b2 0x2d614782248167 0x44c09287cb10d1) (w 0x3641ab87b51462 0x8bc1ad89a681a3 0x1b1c3648ab302a2 0x1943ae86ff0d3e))) (q (q (w 0x71c2bc84850b9a 0x239c06884730572 0x22241628561062e 0x36445e88e311b6) (w 0x26aa068c10d0fbe 0xeec36a8833082a 0xf7c2a740df806e 0x1494603821705ee)) (q (w 0x37c41b80d111a6 0x3fc44583ef087a 0xeec059880f038a 0x14425087bf006e) (w 0x20c24588af0932 0x1ff468c893a8107 0xc0c1ab852309f2 0x31d2059c2df01ce))))))))) (q (q (q (q (q (q (q (q (w 0x25245fd85210882 0x1bd437e84f31206 0x7d41628ab30a46 0x71c27f83a481a3) (w 0x19406883570612 0x158448881f5169e 0x100a068c125058a 0x14945fb853102d2)) (q (w 0x2cc43480d111a6 0x20c25f88db0776 0x22f401b88e3058a 0x11c425087bf0932) (w 0x26aa059c0550106 0x20dc36a88330832 0xdc1dd80830166 0x11c4183408380a2))) (q (q (w 0x34620c8c390167 0x344059c62d0165 0x77436a899b0bde 0x1f7a068c0370776) (w 0x30e4183810d0cd2 0xdc47180b311ce 0x15e40688837097e 0x1aec10140b38832)) (q (w 0x138c11685c9053a 0x1d6405585610a22 0x1bc34f86c70d1a 0x1cdc03382c70c76) (w 0x1134290879b0e7a 0xf41ea83ef087a 0x19c05640ab9112 0x34441b844d0f36)))) (q (q (q (w 0x126445e84a10f7e 0x23e206fc03711c6 0x2b4501806300ca 0x2a543cd80bb0566) (w 0x10cc1a788d30ac2 0x37c1f783c907a6 0xa1c05583390186 0x1bbc27488af0fbe)) (q (w 0xbe4296859d0916 0x2cc0e381e503c2 0x222401b88e30776 0x14446d84a10f7e) (w 0x126445e84bf0106 0x10642bc80d1106e 0x17bc17a899a8157 0x24446498868815b))) (q (q (w 0x15841e4842f0862 0xb5c3cd40b391c6 0xfbc21e844d0a42 0x158425f86ef0166) (w 0x2dda059c8e3117a 0x1e6c22682bd0cba 0x148439e86c701c2 0x234c2b084bf087a)) (q (w 0xf82061c8e3117a 0xf5434940df835e 0x2444434865d01be 0x2cc06183ef0792) (w 0x234c2458561115e 0x179c29281c703c2 0x2b405585310a72 0x1efc01b88e30776))))) (q (q (q (q (w 0x126404180510942 0x272055c0d1106e 0xfe204ec69d0d3e 0x236c4448869024a) (w 0x6b412a40ad8f7e 0x15e42e385a30ade 0xa3c473835b0572 0x28fc1cf86c91566)) (q (w 0x24043ac86fd0e7a 0x1a5434d869d0d3e 0xb142b088db1112 0xd6c46240b391c6) (w 0x1b143648ab303aa 0x30e16285610dfa 0x1acc06189490169 0xa8408c86190cd6))) (q (q (w 0x20dc059852b02a2 0x234c056830b0652 0x1f7c4458c07007a 0x43c07f82fd05f6) (w 0x222429480d9021a 0x12843df808311b6 0x238c055848b115e 0x186411240ad806e)) (q (w 0xa3c29581190e46 0x2d40408150816b 0x20629589b5051e 0x222c05ac43d013d) (w 0xc1c2bc81e50afa 0x239c1be83570572 0x1d6451f839f1566 0xeec39e87370dfe)))) (q (q (q (w 0x2b40e284590be2 0xdc47182c50156 0x2cc37e81848187 0xc2c06180810d3a) (w 0x1efc44484630682 0x22bc04188db0942 0x234c2b080ab0916 0x2ce41b803711c6)) (q (w 0x3464061cd1d08f9 0x8bc0f785510226 0xd5c18381c703ca 0xb141cf8ab306fa) (w 0x20dc46985610682 0x1a6c1a986951202 0x1ff2068c69d0dfa 0x37e27884f90bc6))) (q (q (w 0xe7c28f837d0169 0x1ca448086ff0e62 0x27cc3cd80df08fa 0x34416283410776) (w 0x122c45780b30fbe 0x20dc25087bf0106 0x222c0f0803711c6 0x11642f8830703ca)) (q (w 0x2d605580ad038a 0xe2c1938a5d05cd 0x2d4089811f0ffa 0xc1c0f281e11116) (w 0x1f7c1a084590bd2 0x2b40e280b30be2 0x1efc055848b115e 0x96205ac4a10106)))))) (q (q (q (q (q (w 0x1ef428d802716f2 0x25242be8663080a 0x30e448089af0eb2 0x1be437d86fd0af2) (w 0x2acc29b88e70dea 0x2d41ab82f906ea 0x1f7c06889b5058a 0x118c46985610166)) (q (w 0x1efc04188db1112 0x238c24588af0942 0x17c41dd870d006e 0x20dc05580ad038a) (w 0x85c216805c8107 0xce41ed8c9b07de 0x2ce22c80370776 0x2cc04181dd1335))) (q (q (w 0xeec05681c50e1a 0x20e3ab80ab00a2 0x26d41c740ab81ee 0x6b41f240ad8542) (w 0x13dc1e589a08167 0x17bc4e289ca816b 0x82c3088c29100e 0x49408f88690ffa)) (q (w 0x13a425087bf0226 0x241e040d18156 0x1d0434f83c90e7a 0x3a402880d10696) (w 0x1d5c25087bf0106 0x2ac27480fd1116 0x73424240098036 0x2441b856100ca)))) (q (q (q (w 0x234c01b88e301d2 0x1efc0558083011a 0x1b4c03440098942 0x147c21e844881a3) (w 0x1a5434f89010e7a 0xe7206fc75700a2 0x12bc3518161068e 0x1bdc0bf818700d2)) (q (w 0x1b6c4b986a71292 0x8400e836105e6 0x222406f8cf902aa 0x1f7c074800311b6) (w 0x20c3ab87bf0012 0xe250803711c6 0x1474004c92f0305 0x27604e890e81bf))) (q (q (w 0x25cc0bf802505e5 0x744c440258d4a 0x9434b81550042 0xe5462b81b502b6) (w 0x2744348d190846 0x6c46d888906c2 0x23401b88e301d2 0x13c425087bf0106)) (q (w 0x13e43fe84f309ee 0x2ac3ab80030c22 0x1134054879a803b 0x92c259840f0566) (w 0x20dc04880bf0a42 0x7d434484050882 0xc54662824f03de 0xcfc09289090706))))) (q (q (q (q (w 0x236c44483bb10d2 0x234c000801b00a2 0x3f427984f7011a 0x1ff4278861309d2) (w 0x1a2c34a890309f2 0x99c34f873d0d36 0x1a7437e869712e6 0x2ac001801d0fbe)) (q (w 0x3a401b88e30eae 0x604184a10f7e 0x9661485f10389 0x201c62b82110e36) (w 0xdc68c8423072a 0x13a407e888b0c22 0x448740918156 0x743ef809110d2))) (q (q (w 0xc27884f90ffa 0x6c0558757011a 0x20c25087bf01d2 0x274434400180aa) (w 0x13e43fe86110846 0x22241e484310902 0xf02001c0e511b6 0x1f7c340800300a2)) (q (w 0x355425f86ef09d2 0x122c457808d11a6 0x1efc04187570156 0xe01b88e30942) (w 0x394001843d0d79 0x1d5c25f84e90fbe 0x12843df80ab0106 0x324350815e8007)))) (q (q (q (w 0x1ddc1bf8103198a 0x240c6aa8909013a 0x99c34a89010f86 0x1a5c4b9869d0dfa) (w 0x24b41a1401d82a2 0xaa40e2870d0666 0x201c1ca84230216 0x20c25083bb1a32)) (q (w 0x2ac30881130006 0x1fb438c86c280ab 0x118c3ef80550ffa 0x1a7c39e8d550c3a) (w 0x54434a89010f86 0x234c089801d10d2 0x122c45780ab011a 0x236c04187570002))) (q (q (w 0x238c44484a10f7e 0x2acc602409d806e 0xa3c1b0871305e6 0x22242948267013a) (w 0x238c6aa800111b6 0x1a5c4b988d3006e 0x1a7c39e869d0dfa 0x54434a89010f86)) (q (w 0x20c04681130eae 0x22bc25087bf0156 0x24b4259409d8916 0xd7c2c340a98776) (w 0x2acc162874d0b8e 0x2a441b8561015a 0x1e6c21e8953017e 0x14a462489ed0a3e))))))) (q (q (q (q (q (q (w 0x238c3ab861d1112 0x22bc04688d3006e 0x1efc05580830916 0x1cc434a86f50942) (w 0xd7c3d240a98eaa 0x52c01e866b017a 0x13e43fe805510d2 0x37400086f50152)) (q (w 0x115c22c83bb0e1a 0x44c00180d9038a 0x236c3ab848b115e 0x1f7c01b88e31112) (w 0x12843df809d01ca 0x338430d40ad8106 0xd45c585790f36 0x15420088690f16))) (q (q (w 0x19ac20287fd017e 0xf3463a84f9154e 0x1f0c23f847d132a 0x405689031202) (w 0x71422b85e901ba 0x234c089800301b2 0x1d5c24588af011a 0xdc471888911b6)) (q (w 0x1efc04e80e50fbe 0x2b605580830942 0x21a427c80550ff9 0x240c4808c4d08fa) (w 0x167c325837d0fbe 0x1efc04180e5015a 0x1d5c24588af0942 0x27406c81c50bd2)))) (q (q (q (w 0x1ff202ac1130006 0x17042ca8baf13de 0x1cc41ce839f11e2 0x192c1be80550dea) (w 0x7142f480ad0b3e 0x44c001809d01b2 0x20c01b88e30eae 0x15624588af0156)) (q (w 0x164c573844d017d 0x35d447882b30f36 0xdc471839d073e 0x2ac27480fd0106) (w 0x359c40a85c8813b 0x1e6c22282c900c2 0x30842cf81b90152 0x36406e870d0c96))) (q (q (w 0xeec6aa815102a6 0x238c3ab80011112 0x22bc04688d3006e 0x1cc434a80550916) (w 0x12843df80830eaa 0x2741be84e901fa 0x1bd405586130c22 0x3384256879a80c3)) (q (w 0x201c610828b0372 0x464092866b10d2 0x2741be80610246 0x446d88890c22) (w 0x22bc046803711c6 0x20c37a80550916 0x184c27484a10f7e 0x27f40cf40618156))))) (q (q (q (q (w 0x1ca405486af0b3e 0x1c3425584af0c22 0x312406c87190166 0x36143618baf1aaa) (w 0x1843fe811f09f2 0x118c0ba84e901fa 0x187446d88890776 0x234c01b88e30eae)) (q (w 0x122c45780ab011a 0x1efc04187310d2a 0x48c2ab40618942 0x5440aa8ab3095a) (w 0x1843ef80e506c2 0x1efc00080831112 0x238c24588af0942 0x18634a86f5006e))) (q (q (w 0xbcc1478bc103a5 0xb1416089730e7a 0x54451886970d3e 0x9204ec0e506c2) (w 0x244403810b0552 0x184400180550846 0x24043e1809d0fbe 0x2344698d5500c2)) (q (w 0x424588af0156 0x1efc46d80830eae 0xdc47188890942 0x9bc32540038a52) (w 0x2a9c160835f0b0a 0x7f43378b8f07e2 0x2e2c1bf80dd06fa 0x355400e8313062a)))) (q (q (q (w 0x21a400180c2803b 0x22243e18611003a 0x238c3ab800111b6 0x2ac04688d3006e) (w 0x2404481848b115e 0x12843df808300c2 0x133c004828e8007 0x131405a83f08013)) (q (w 0xd840048c8d01be 0x222406c81890fbe 0x266a004c15b11b6 0x30a419083430472) (w 0xeec0e2870d0be2 0xf0200ec3950942 0x74377842d0862 0x315c61081b50012))) (q (q (w 0x238c3088423072a 0x234c3ab8051006e 0x1540558083011a 0x21a4332872300c2) (w 0x46408f87fd024a 0xc09188890002 0x12843df848b115e 0x101447583f08007)) (q (w 0x19bc08f87fd14ae 0x234c0fb800116f2 0x22240558083011a 0x22bc25087bf11b6) (w 0xc27887570916 0x22bc00184f108fa 0x2b5403540098916 0x147c0168b5d0e7a)))))) (q (q (q (q (q (w 0x9421e83c0804b 0x164c00e88f101b2 0xf244348a5709ca 0x11ec08981250ffa) (w 0x184400487c3035a 0x19f401b88e300a2 0x22240008b790cbe 0x234469890103ee)) (q (w 0xc27880ab0106 0x1efc3ab848b115e 0x12ac05f40098942 0x118c0ba89530622) (w 0x1a200ec61d006e 0x1f7c07281510e46 0x22241e0842f003a 0x20c000805111b6))) (q (q (w 0x312428e86950156 0x10fc21e89ed0f36 0x1efc00487310a3e 0x13c424588af0942) (w 0x1d5c01b88e30006 0xe0f083068003 0x2625a849f106d 0x4240cd401d88be)) (q (w 0x4f42444025810a 0x141b4405188ba 0x209c00e88370a0e 0x135c16740058012) (w 0x97c13f89548013 0x16ec2da8cb8803b 0x18ca02acc4b12fe 0x1eba030c6311586)))) (q (q (q (w 0x17ec065406b8bf2 0x2364178004810b 0x24607480650bc1 0x2dcc04ec0370355) (w 0x181c42440a981de 0x1e9c30740ab8b5a 0x2ac326860912ee 0xee417c8538815b)) (q (w 0x9dc05f80d30b26 0x19343078d8d16a2 0x27bc3da8d7c817b 0x2f632680bd072e) (w 0x2f43f886df16f9 0x216c0fa8b73015a 0x229c00282c50156 0x18244bb87b1000e))) (q (q (w 0xde2054c0a9115a 0x97406980bf1b8a 0x36345a8827704ae 0x19343088007083a) (w 0x127c4f188348157 0x4e41ee40a98152 0x2b63f9856509a6 0x28d432585151601)) (q (w 0x30e3d688ae817b 0x22bc28c840d0152 0x93400240c98152 0x3862f7830281bf) (w 0xc12077c1dd0009 0x204207bc0f905c6 0x13e43f74103826e 0x574389410b9126))))) (q (q (q (q (w 0x52e12480048293 0x1f220adc109060d 0x1b920aec1370656 0x13e448a81291666) (w 0x57e2fa80b68253 0x3ee0b180fb0329 0x357a0b0c61115a5 0x13d432589630b3e)) (q (w 0x25243ac851d09e2 0x1dac3b4843f0882 0x10a0b1c60b03da 0x2fa0bbc85b0032) (w 0x13aa0bcc5090a1e 0x110c38a417d89d2 0x60e23b8b7282ff 0xfec1ff80190b41))) (q (q (w 0x61e236871707ea 0x169a0c4c0330ea1 0x127c15f418d8fd2 0x64636b8852831f) (w 0xaba0c9c6e10065 0x158443141958ac2 0x686328883c8337 0x59a0d5c0070855)) (q (w 0x111401641678a1a 0x6be1698004805b 0x120d8c1d70009 0xb3400241bd8662) (w 0x1f603e8004838b 0x1203fc07f0009 0x1c4002407580ea 0x74e0ed800480e3)))) (q (q (q (w 0x120ebc32f0009 0x81400241db8652 0x79e103800483bb 0x120f6c2090009) (w 0x83400241f9841e 0x7660ec80048403 0x120efc1df0009 0x82c002407780ee)) (q (w 0x81619a80048407 0x12103c2e90009 0x90c0024209848a 0x1612380048417) (w 0x86a106c2210431 0x8840f4420f8442 0x84611082da83d3 0x5fa10ac2210f4d))) (q (q (w 0xea41d7893d030e 0x14d20bfc71709a6 0x17fc0bf418781de 0x836152820c842f) (w 0x134c2d483ab0a9d 0x85c23c4219875e 0x5fe0bf85f51116 0x16dc0d542178406)) (q (w 0xf8c244421b872e 0x14e41dc850b043b 0x87e29c83bf0276 0x83a110c64f12e9) (w 0x4bc0bf40938126 0x83c18f4135826a 0x7e42aa422b8ea6 0x74c184422d87b6)))))))) (q (q (q (q (q (q (w 0x33d40a54235820a 0x774131423981be 0x20fc4bf82e5064a 0x9060778800847f) (w 0x82618f862b0411 0x18bc3da84130a85 0x90e308858f02c2 0x156a122c5a90459)) (q (w 0x7b40984247806e 0x1d844c38aa48263 0x5400b84c28493 0x92e27084d70022) (w 0x1cd2126c5830e02 0x440bf424f8f8a 0x24a008c017002a 0x6bc1444015812e))) (q (q (w 0x14ca00bc1d90112 0x37a049c59503b2 0x1e620ecc27d0502 0x3e420b42538362) (w 0x41410b40f9825e 0x81407c84171042 0x144c1ca8c2081f3 0x80c0a28196820b)) (q (w 0xdcc129412f83b6 0x234030414583b6 0x76c30887bb028a 0x3c607883f080c3) (w 0x3e20cbc26911b9 0x3e60eb824102ae 0xc1a0abc2430021 0x2c5c12541d78be2)))) (q (q (q (w 0x9dc00842178e02 0x140c32b82168497 0x94e21f84fa842f 0x93a12bc2c91ae5) (w 0x3284008850909ba 0x88632786dd0442 0x34200bc595002d 0x22643f7810b0702)) (q (w 0x2ca068c89310da 0x1a7c5d786c3080e 0x25243b089010eda 0x7743da424f8ed6) (w 0x25fc33d831f08a6 0xb7c0ed8145107e 0x20b4200801084d3 0xdd44a980171386))) (q (q (w 0x208c06740178c22 0x90c29380110a12 0x1f7436e864f013a 0x11bc1ec8c1e819f) (w 0x9ae18083090be2 0x191c5bb80f313dd 0x50426140f38372 0x17a40c38847043a)) (q (w 0x144c06b80f30bce 0x7743d940f380fa 0xb7c077808d0412 0x18443f5418783b6) (w 0x52c0f3823884df 0x9f603f82051062 0x184403c80170f1d 0x1da43ac876b1292))))) (q (q (q (q (w 0x187c25640178c16 0x3cc3c78b9f1ace 0x1fbc00b88a10cba 0x1b9c4a487591712) (w 0x1db43b587690dfe 0x3bc13e87af0c16 0x22742af85fb0c12 0x17e442c8893112e)) (q (w 0x9a4530401790ae 0x122200bc5fb002e 0xf640a0814d03ae 0x3d43c6818081e7) (w 0x5640ff8511022e 0x14742588b8b008e 0xa3c2148099098a 0x1a7c35489871292))) (q (q (w 0x1d843b586ff0dce 0x125c3d7860b0eda 0x22742af886d1132 0x225c2fd826910b2) (w 0x17e444980170fa2 0x298200bc48f14c2 0x5e2fd8017019e 0x215c07780f904f9)) (q (w 0x61c42c40478bf6 0x182402384a8819f 0x342c1834047802e 0xe842e383570af2) (w 0x7bc29f80050566 0x2c02f8bfb15f6 0x243c1a5815301b2 0x1db434f86e70dfe)))) (q (q (q (w 0x49407787690eb2 0x182c3b089011136 0x227443680cf0abe 0x215c25287af02ea) (w 0x5c44885fb008e 0x2182023c5f9112e 0x1f3c18088a11086 0x79c56b835706ce)) (q (w 0x37c0a582390566 0x22742af80ef01f2 0x17ec102807f112e 0x215c2fc80470fa2) (w 0x186328806080ff 0x33e18e862b0415 0x1f3433280411129 0xd2c26980d901b6))) (q (q (w 0x44c02b8139190a 0x76c1ca893b063e 0x1fbc04c885905be 0x93c05a886f0e26) (w 0x1f444368899051e 0x261c3b6869f0dfe 0x182c3b589490ec2 0xc4a020c89d0abe)) (q (w 0x49444d81ff0706 0x1860308a6080af 0x104449805710b2 0x1bfc373869f1202) (w 0x1ebc305876d0ec2 0x157c02387d100fe 0x21b444c85fb113a 0x17e400b8891112e)))))) (q (w 0x215c04e8a60802f 0x2ca00bc5fb002e 0x22643f7810b1892 0x77c3ba40419126) (w 0x98c22d89c90432 0x14944e280930022 0x11e3bf81ed03f2 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354811519096),(1,8449455560357066211380),(2,792724804889280552),(3,2040039),(4,139103322218702),(5,207993875794555023565875363844),(8,14631420108),(10,8486254462465070981161),(11,126458065264680),(12,139102516093015),(14,1139537714418778196),(15,68723436609558),(17,3800452665380647936007),(18,66497856775238581174181940),(19,10920940892388331790341),(20,8681151116851648422435048407883805),(21,16912310325),(22,508960090515537937),(23,954846144130785364),(25,8322211925),(26,76472675441731484377055377),(27,16175112405),(29,1153060607123234868),(31,28412966742127634680979463),(32,58492969091934876946894986414230503449),(33,1139528367697477686),(35,9335092958719467175976),(36,876630),(37,32040297675368920990933023),(40,999917328065290387),(42,9445872508400303530156),(43,3813863041891659549596842699998469736712347673),(44,896320791733747847),(45,132506655170695),(46,117112150016204),(48,72543851166574654217682984),(52,1010265461698437987236542169117),(53,116558434082840),(55,34155733486817281222803473),(56,9195020328),(58,84121834528808),(59,9195003944),(60,7464798320405253631385951831597073),(61,8523251546600273862791),(62,9731907624),(64,3925312289969836740055954034668310404190674969),(65,1117018615964434484),(66,127008962437241),(69,14906410425567597223965),(70,1031427681042202664),(71,515044717463179285298995593348),(72,2213848002167801323525),(73,1139536614974136360),(74,4422080338314117699579800034803847),(76,6490650879657268016648745268994077),(78,139104396025908),(79,7674728344656025108615),(80,113260906021007),(83,2535563673064448460006931931799569),(84,139104932773974),(85,76473745650163820059156533),(86,5050914267212664854467792319053876),(87,14905446626656480796713),(88,797184966491627545),(91,16912449560),(94,75566645339975892361011286),(95,131956026753228),(97,136353804877910),(99,3468235600881009205267),(100,139103322161238),(101,127008962437172),(103,472950223541218124266982146088),(104,479154795308825393382805579824408937463837),(105,9335174029560610668732),(106,954848891298807869),(107,968361341596360756),(111,828759099466383400),(112,1022420481855356980),(115,8449568153646620778548),(118,1139543212379529268),(119,125905154768936),(120,279806488733480985624857493553),(121,36890438126039602803993132999839375412),(122,544992731194359816),(123,828752501658509364),(125,66497856775239681491230772),(126,1031445275242373267),(127,117107988783156),(128,86321931657268),(129,968374536943902772),(130,619042563678337663642375544982),(131,138552760303712),(132,86321663090740),(133,8265096195010676318292),(134,117108525670452),(135,117107988668468),(138,262463237929012188375112933380),(141,9335083923479846879284),(144,14647012062339038109700),(147,139103322169534),(148,3579060197555785949198),(149,391847256133074969),(150,3568541228425153693567262598823283845790638102),(151,968374534258720808),(152,1085494518957334568),(153,100615985504308),(154,100615582834820),(157,9150553421901131186296),(162,1139511322648936488),(164,980480550526275350749570637851),(165,828753601908244520),(166,954848893111279751),(171,9445872508950797729844),(173,6936777502618954014772),(174,968374536742576180),(175,16912424984),(176,140754468577468),(177,187089566259647787757556846530559573354015870329143327),(179,72544035665544439613612189),(180,1139542661952872654),(181,16710795288),(184,116010960257179),(187,1139528365683712054),(188,131956362371276),(190,1139532215585316948),(191,9798992004),(193,1867991),(194,175934544945193),(196,68177841971287),(198,671110017394835484),(199,16980582424),(200,1139537163924963430),(201,436896998315253785),(202,1612350795918204969),(203,13577312602188096708653),(205,13577312601638340780073),(208,1139536614906912820),(209,120410818732189),(211,67405731857672160349945996),(212,66528037273641),(213,8855509139100526166206),(214,1540281106178498585),(215,97318390079528),(216,95118829191208),(219,1445703312832929799),(221,13577366650333441073193),(222,136901614297128),(225,7933032301282316247190),(226,97318524297256),(228,507587455961990950708201242668),(229,10920940921525658525704),(231,2150175606465101724096830399414301),(232,89464348029139843910148101),(233,90718635196456),(234,10773348927599370608644),(236,1067454278367510568),(237,101717106917416),(238,100617059360808),(239,125905155432488),(240,125905692565556),(241,1031432078687051909),(242,125905155432500),(243,96218475716648),(244,1026915284114505769),(245,9335079439120800653364),(246,127005338427432),(249,1121519460839850071),(251,12618036868861837647879),(253,13208377720715449131055),(255,435607954930828453738943761955108021256198),(256,127005875298344),(257,100616522227752),(258,101715093651496),(259,136901613223976),(260,57128534202866953104949288),(262,860287595594170409),(263,1035923583015108649),(264,1080961229026328617),(266,833265996822650921),(267,139104395993303),(268,127003392000132),(269,8855477610054709272735),(270,999917328870711446),(271,614089594558483054609860649080),(272,1139543211305787549),(274,67798660490777699302040510613112242205),(275,1153058959533924511),(277,41875347291908033343314801680727457833),(278,130857386958888),(280,1441203012210237461),(282,6936804518167793008680),(283,1121519466880598112),(284,69520023849405603923410984),(285,1017926779175133331),(286,9334975842585475784852),(287,828762948294066216),(288,8449437548705657290792),(289,1153060609002676276),(290,132506654400552),(291,76171219002310186616430697),(292,13909340484717529980969),(293,1153034767996272799),(294,9445872503453709484247),(295,113945169672346519912833049),(296,16711131160),(297,1585329197751590943),(298,32038858770779428822024222),(299,13577312605488242499601),(300,32154296157679423409392996117591471140535823024132),(301,3468379728164115685401),(303,139103724904655),(304,6490680590218210865775342847918111),(305,12483674284),(307,1441321209106374676),(309,4868328015240543219399930512908340),(311,1153060607928541236),(312,58492522465415955934092620724577951773),(314,139104395690157),(315,140752186753183),(317,138552828133461),(319,1139534415615606868),(321,1085493417432424500),(326,1612464595439247407),(327,1585329197751574557),(329,15302557821),(331,10330568524685056909337),(339,1010265462141191375150966825026),(346,138555109081189),(348,139104060407996),(357,18610368442077862137924355328336510980),(360,132503634845841),(364,885524789128048197636),(367,12282388532),(368,12550823988),(369,12013690932),(374,9445872508950931685428),(375,3468379729265103708185),(379,98417364869172),(384,846777896962129972),(385,846777896961998900),(386,828760198978109492),(387,846774597487591476),(388,846777896022474804),(391,279253416688271382),(397,136353669947512),(405,101717107744820),(406,136901614297140),(411,500914421643819640010615308132436888911916),(413,127007485845649),(414,139104932839644),(421,153933305790469),(422,1010196854899879905402200621122),(430,1842040974185308206),(437,842263300809064500),(438,139100906020916),(439,139100905914525),(440,103915459944500),(441,139100905906228),(442,139100905775156),(452,3837386685925652897799),(453,105015642783903),(456,8523220018653901873302),(460,508960090381336593),(461,1031437027898433672),(465,1491011),(466,10920981455022487576612),(470,116008275722372),(472,9445818459157528158353),(478,990909030103818292),(482,1139547611097325727),(483,1139537714419040415),(487,37480722248663321169739820),(491,46525130010744942251767831227258888217),(496,1035945575865442438),(510,67405252188283597323616392),(512,137452846440607),(523,828762946817654836),(525,127006882062511),(527,139104194666711),(528,139104396026044),(529,1126030763625996447),(530,1612345848116158543),(531,1261038134314082312),(547,119861197504711),(560,120410953269398),(567,1080950232232017972),(570,1139528367697231896),(577,423386198426705951),(582,140754199961652),(584,5132068672287477158941551637012628),(589,127008962699303),(590,968374537145335967),(617,131951194325124),(618,1085494519158644788),(623,116556286443604),(630,227054990057503),(638,117661972275286),(642,71939609054679745840750600),(645,9150589481488032718968),(648,14942159953224739758086),(651,1008928926440464542),(657,436900847075950640),(659,15436906723),(661,1261030437598470149),(663,1139527816062410804),(670,138552827101237),(675,1139547059529613432),(677,31433842382078812268707848),(678,479136350120297424656264737148861141057567),(690,1121500773102043188),(696,279807395833728110513388732462),(698,391847256468676633),(701,140754266349631),(703,1139536058171293783),(704,124830114288837714772418585),(715,125352446558295),(717,1080994217999302828),(718,1135039063399170220),(722,136901412487222),(725,75565944255605904046809140),(726,16710811732),(729,168797668150216573936684183444274720972806),(732,391843406231576596),(734,1080995317645164718),(741,1544782504635187231),(743,1071981519777022111),(750,16643711061),(757,1117015317564457080),(770,1139536064413335605),(778,9445872508950931685533),(780,983009019209995691254937231378),(785,136353669906519),(786,1130504672009945140),(795,129757741351049),(799,69217939977452939333476404),(801,140753462059223),(810,247718872306884616),(816,138552828133500),(817,4612194984565083177001),(818,1787965337157812228),(819,127005874634804),(821,1823994134176776196),(822,13614165527149926465544),(825,1697913688528707625),(827,1080932088410931287),(828,11843318661460032880688),(829,1080982120351064196),(831,77380587633869974691758132),(832,436899197472710678),(833,29319845718411576177057817),(834,34155733495824480477560849),(835,279253417023741974),(839,89464680084040121072164881),(840,123625283020393905364606980),(844,3449113),(846,3514649),(847,3547417),(850,3416349),(853,3383583),(854,954848891298914397),(856,3252517),(858,3350821),(859,132506655170765),(860,123159530381408),(862,3579082725447514112020),(863,1824013929413140486),(864,2892073),(865,1585320401323089951),(867,3547433),(868,175924880678941),(869,14942340130748496445506),(870,1783483730447679532),(871,479138177808791629520348145696749822427164),(872,1126024165952250003),(873,1842030525603495980),(875,1139537163924217958),(876,508960090381320209),(878,139104395911375),(881,136899667329052),(883,3547447),(884,307041168527758110209454997532),(885,136354743648309),(886,1139536064412590180),(887,9335169515514951745656),(888,139104395894989),(889,626472923701491724782770921494),(895,3547457),(897,9335178527112722612397),(898,139104395968732),(900,14942367147398458343440),(901,138552693669942),(902,1022438075987951764),(903,4462655056205404788154478449705044),(909,67102393467518591308046478),(910,15200535985588822810646),(911,9298240003512342618217),(912,508963386433019935),(913,15089828501747556081668),(915,123159530414176),(919,132506655138011),(924,175925887311889),(925,1035950523533221990),(927,1121499673590276148),(928,3468379737509561810964),(929,71633024271780577488011302),(930,3481959),(932,136903425523796),(933,136903426228278),(935,140752186695839),(939,136353737015392),(940,3481969),(941,4169428065508529610774),(943,3579091739247999639577),(946,66527433310268),(947,9334881253798960111668),(952,1040432129908023431),(954,127008962281605),(958,1396149423549374486),(960,725163654659670032),(961,9335137990867785343028),(962,131957302001805),(963,9334881261495541506100),(964,138555176222816),(969,136903425425432),(970,31433842382079911780335633),(971,138552828133429),(972,846777897297674292),(976,6789226065278165745716),(977,1585329197751640141),(980,712789),(985,103915527053364),(986,139100905914420),(987,136905304703060),(988,138555176960124),(990,479164098140114835557433659434000065962004),(993,1540284404982276118),(997,828762948495392820),(999,1022420481855488052),(1002,1022418281489924148),(1003,1139543211775549492),(1005,139104395567156),(1011,7859141735599918260276),(1014,3579060207449779937300),(1018,8449437548707335872564),(1020,8449437545957482864692),(1026,7896165820435117408342),(1027,626473226191728011716364329117),(1029,1139511871331786804),(1030,139104396042430),(1033,1031424930250530868),(1035,14362550358),(1036,1139511321576022068),(1037,13208364209366676987945),(1038,1116968032187777040),(1039,76168451630362227028426782),(1042,123159597482080),(1046,783720903834050612),(1053,9335169526508054052916),(1056,9335137992517052784692),(1057,1139536614974136372),(1058,1139543212379332660),(1059,125909249073204),(1060,139104932519988),(1062,1139534964633034804),(1063,1085493419445690420),(1067,15302557817),(1071,8449491592452016078900),(1079,1585320401255981085),(1087,8855464092651978825812),(1095,16913301625),(1101,1540287703248461831),(1140,170978085101599),(1150,3579060201952221798408),(1152,3383639),(1154,1265545583842869270),(1156,279253415144636436),(1159,1261055728110739476),(1164,1153054009650938015),(1165,139104932954332),(1168,8053751832),(1176,2629929),(1178,1819512527667970077),(1179,14906410421715883859997),(1181,828762948696793238),(1183,1080994217999040589),(1188,3514721),(1192,140754468831420),(1193,1139536613564719249),(1194,139103322210492),(1195,32989040074774),(1197,689132662241525788),(1199,61151627840759840220177423281523654704),(1201,262470492037476332793191841836),(1206,118210855846020),(1208,21476401200),(1209,3416373),(1211,10268639318),(1215,12819292332),(1217,16980582584),(1219,3383655),(1229,125909249728676),(1231,436899746759032880),(1233,140754468847838),(1239,3449129),(1240,3023145),(1242,1261055727171215367),(1243,227052842434582),(1244,1153043562075881631),(1247,47832782790687),(1249,1139531116677685405),(1250,139103590695117),(1251,1139536614974398628),(1266,66499000599473590939918484),(1270,1585329197751713809),(1271,12819202207),(1273,1261030437330010129),(1281,34156139369260889183748144),(1287,990909030104408212),(1298,113260906135695),(1304,270242367599198228),(1307,130856582103199),(1308,1261038134985170951),(1309,116560447381558),(1310,2629913),(1312,279249566853939220),(1313,1396163716931960863),(1315,140754468847806),(1316,62870636662092569238446216),(1319,963857191877664901),(1328,16913170553),(1341,391843406701338644),(1349,132506520928461),(1352,66527433310256),(1353,1153054010657718444),(1355,193528878342238),(1359,140754468716734),(1363,123314603042287727034376258),(1366,1585320401255964703),(1369,175929444237353),(1370,16644866260),(1371,1657386792460812336),(1374,1117018059497611305),(1384,15301812310),(1387,66527433293872),(1388,136353871233108),(1389,16644866134),(1394,138553767657556),(1396,136354743689336),(1397,138555109965944),(1400,139104396099806),(1401,1153060607727427743),(1402,139104395968702),(1404,168797668150216573936684183442075429158916),(1405,1540278906014343187),(1413,10367538570177045381128),(1417,175925082054687),(1418,1396146123605008409),(1419,139104395993295),(1422,139104395952316),(1434,176475777458198),(1443,1004420928631373854),(1446,139104932954300),(1447,31433842382079911780335624),(1448,139104932839614),(1449,1126021966526472382),(1455,408554369103544751602471739409),(1465,1867862),(1471,9445818464105330368657),(1473,1153058959734988959),(1476,170427993546777),(1482,1035950524204638342),(1485,436900847076171798),(1487,13577312604388730871825),(1488,4169450606599229636625),(1490,107761266991175),(1491,990912328840544404),(1495,1585320400987488287),(1498,16712081592),(1501,9445818464107209556049),(1505,10478448742390829391892),(1508,563003285842878486),(1518,175925551824927),(1519,1657391190910001193),(1522,436899747228737567),(1523,175926021627933),(1531,15503999183),(1533,1396163716931960851),(1537,9335178530960543547549),(1539,127008962683044),(1540,129757741752484),(1541,1126026915335233695),(1543,139104395583647),(1544,139104932970718),(1545,13577312605488242360361),(1547,175926021529617),(1551,8191322758108935348359),(1552,619042563678369192688057835670),(1556,824256599485046934),(1572,193520556818509),(1573,1153060608801169580),(1574,1396163717401862169),(1575,1860034479021023257),(1579,131957436235919),(1581,1116994424628510761),(1589,1261030437329993745),(1596,954848886466486293),(1602,544992731194376212),(1607,89464975227449398050234376),(1613,130857387704455),(1614,49187358565167906820731697376048496644),(1615,32040297760945562395926534),(1616,1139543209560957085),(1619,309519165997544756919495245870),(1621,1860034478551121945),(1625,1783483730783207455),(1630,132506655170726),(1638,15680241429891399876656),(1640,9445858998152183775391),(1641,1153054010657595551),(1652,9445872513899338105005),(1657,53199193144132843315757192),(1665,31435871731111196889497625),(1666,11843877110563008741424),(1677,9150287705672744869909),(1682,137451705065567),(1683,1130507972356915350),(1686,139104932823228),(1695,3023169),(1698,9297983259302731743356),(1706,4169428084752130891798),(1709,1126021966526398639),(1713,391847256132886548),(1715,1585329197751697425),(1722,175929444253713),(1723,508960090515554321),(1730,1261055726500126740),(1734,140754468593854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751470 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86413185b71935 0x8d407082e10362 0x4043c3880b0ece 0x11a03fc20506ea) (w 0x42023c52517ee 0x1b7432782430c86 0x2240d780c08167 0x25fc18f40898372)) (q (w 0xb7c0ed8201028a 0x98c11d8218816b 0x1adc3ba813117ee 0x91429284d501de) (w 0x140c328824c8183 0x195c58b815681c3 0x10fc27b851e81f3 0x406437828f0132))) (q (q (w 0x298400b804710ad 0x2ebc2e1860a822f 0x1bd4398876117ba 0x17ec05a885909da) (w 0x8b2098c5f9002e 0x36410c80350b6e 0x494642802501f6 0x1fc19d87af02fa)) (q (w 0x1f443c783750372 0x25243ac810100f2 0x1db43b587690dfe 0x184443688990c16) (w 0x2d442c81310fde 0x9600b85f90bf6 0x302c31485ab04c5 0x2fc4f7850d04ee)))) (q (q (q (w 0x27145fb85331086 0x9443f852501de 0x1fbc00b85fb0c22 0x224c08b88910262) (w 0x9653085f9113a 0xe5c04b81c50561 0x18203fc5b703da 0x7fa030c0250bf6)) (q (w 0x298205ac6cd0242 0x3ee00b802501c2 0xf1c1ab89bf0fdd 0x5c12f8009003a) (w 0x22440308859004a 0x7653085f901f6 0x2982012c0b314c1 0x18627687ef108a))) (q (q (w 0x17ec00e80c110ad 0x2bc3b24017802e 0x13c4610401d9522 0x349c00a80a0815f) (w 0x50c08281c30366 0xaa41074015872a 0x16602c864b064e 0xc82050c9530021)) (q (w 0xb7c195813712e2 0x3ee14686e88183 0x192c2cf85c704e6 0x2acc1cf837d068a) (w 0xf5a082c2c50ad6 0x45e3d18253155a 0x486269896d183d 0xdf41a2838702c5))))) (q (q (q (q (w 0x182c3b686ff073e 0xe1b880028263 0x9ba09bc46f0c7d 0x17c409041458ca2) (w 0x2fe4f280be82af 0x5d44a981790209 0x5ec64241058c22 0x1bfc1cf81150262)) (q (w 0x3ca08ac60b0eda 0xa54107822f038e 0x2d1c12a849d0516 0x14ac36481150fde) (w 0x1e3c44b81050fa2 0xd5c1a28b730cce 0x6a41cf87af00f2 0x1d642fd82df0182))) (q (q (w 0x1a7c36389871292 0x1d843b587690dfe 0x21b444c860b0eda 0x224c42c84770ad6) (w 0x184400b889d058a 0x3062fa85f91142 0x298409382c512e1 0x15ac305876d0dfe)) (q (w 0x17e400b889d0182 0xf3c2948b728183 0x171c60982730882 0xdfc1c1864b0b3e) (w 0x2f741cf8b4706fa 0x1db43b486ff0eb2 0x22843088ad70c16 0x224c06084770ad6)))) (q (q (q (w 0x5c2fc889d058a 0x1d0c4a841058bea 0xab444b87b503ea 0x49c07082c50b3e) (w 0x15ac4508651083e 0x5c06085f9113a 0x3062fa85fb020a 0x1f441b1838701a1)) (q (w 0x20640d4839f0fde 0x1bfc16288910266 0x182c3b589490eda 0x22742b580c10bf6) (w 0xb62068c0170bf2 0xe946478bfb0042 0x1b9c16281f51136 0x1d84480876d0d8e))) (q (q (w 0x2fa010c56b0c16 0x8444b833b02fa 0x1f444ad8375047a 0x2f7408087ef0f02) (w 0x1e43c780d110b2 0x21b444c88a10c22 0xb140a788931122 0x1dac4a4876d0dfe)) (q (w 0x17ec30587690eb2 0x17e444e856b0182 0x3ea010c5f5002e 0x28444a40bf868a) (w 0x99441685f70802 0x1040dc8167017e 0x1d844c389010a76 0x1e3c37f839f06fa)))))) (q (q (q (q (q (w 0x21b404087d100f2 0x1db434f88911132 0x228430885fb15ae 0x1da43ac876b1292) (w 0x1ebc2b580c10c16 0x227400b82c50042 0x2be2020c5f91126 0x2866c286c3035a)) (q (w 0xcec0c6817d0e1d 0x74405087ef0ee2 0x10444b80cb112a 0x1f444af843f0882) (w 0x2044da83570f1e 0x22641628ad700f2 0x1a7c449889110da 0x1d84480876d0d8e))) (q (q (w 0x1da43ac876b1292 0x30401087af0c16 0x17ec00b889d0ad6 0x1e62fc88a10c22) (w 0x10421f8441193d 0xd5c005895f15f6 0x4040a88a390696 0x21b444c82c515ae)) (q (w 0x25243b6869f0dfe 0x17ec3b487590ed6 0x4943e188a10c22 0x1d84480807910b2) (w 0x15ac01087af0c16 0x22444498017113a 0x3272020c5f90182 0x9c14d82950376)))) (q (q (q (w 0x1ef41b286b506ba 0xb141cf8ad7054e 0x1db4363869f0dfe 0x1da43ac876b1292) (w 0x1a42013c56b0c16 0x10fc2208aa7193e 0x1ebc013804080f3 0x226444985fb0042)) (q (w 0x224400b889d10da 0x22010c5f90182 0xd5c1be89551b1a 0x1db437f8ab3073e) (w 0xb14328856b0c16 0x17e444e80211142 0xc52004c5f5002e 0x16c1064021818a))) (q (q (w 0x16c43da4041997a 0x2f9a02dc4210166 0x1f5c57a87d106fa 0x1ce43c740818442) (w 0x240408a608143 0x1db437f85f910b2 0x17ec12140818c16 0x17e400488a10c9e)) (q (w 0x143c28480110bea 0x167c12440818102 0x182c0048a6115e2 0xe1433940b3802e) (w 0x17e430580b3168e 0x17e444b8081002e 0x7421287088103 0xdf45d78c171892))))) (q (q (q (q (w 0x1f5c54f87ef0216 0x242df864f15e6 0x224444b88931132 0x261c3b686ff0bf2) (w 0x182c3b589490ec2 0x216453080170102 0xb445dd401d8bf2 0x16443f7878f175e)) (q (w 0x19044bf8395182e 0x2ce327837d071a 0x17ec2d88a9705d9 0x228432780b3148e) (w 0x1db437f85f90012 0x5c305876b1292 0x216400e85f509e2 0x2042fc88911126))) (q (q (w 0x5840b68010803b 0x27bc48c82e106aa 0x17ec3ed867f0f6a 0x24308864f19a6) (w 0x1d8400e84ed0fde 0x17e404088910c16 0xb4405040bf94c2 0x5842f2835706da)) (q (w 0x5c327858f0bf6 0x113c3b686ff0bf2 0x14540088a610012 0x13b43f780bf0a1a) (w 0x22443058761003a 0x1f4200ec5f90102 0x2cc4488be70442 0x3b440689a306fa)))) (q (q (q (w 0x252453085a90c9e 0x182c3b6876b0dfe 0x2400e8893002e 0x2242040c5f910b2) (w 0x742d485f9004a 0x17ec03085fb0012 0x17e4004860b0ec2 0x1f5a00ec081003a)) (q (w 0x17ec53080f90a02 0x17e442c801d0012 0x210448c827e804b 0x85c4488a430fde) (w 0x5c0fa85fb0fb6 0x1db437380090cae 0x3e2030c5f91142 0x18444b872f0bf6))) (q (q (w 0x2400e85f91142 0x762fa80250c16 0x225c2b480851129 0x17e400b801d0ac6) (w 0x1044068a60804b 0x242b48895004a 0x5c00e8563112e 0x136400840178bf2)) (q (w 0x1dc0ef80de803b 0x1062458016804b 0x1866ba8d3f04ad 0x17aa040c90502a1) (w 0x1baa042c7050de2 0x6303889f0002 0x16b2050c60715b1 0x286050860708ee))))))) (q (q (q (q (q (q (w 0x52059c11d12ad 0x71467940158a26 0x3064a48116817f 0x2422062c43707f9) (w 0x136c00840d1823a 0x1bbc04240e189ce 0x78c2ce40858dba 0x19b2012c0250a72)) (q (w 0x3b60cd82b703e2 0x26e207cc45d0759 0x13dc10d896304ca 0xe8207dc51909e2) (w 0x28f44f941058cf2 0x13a401a41178e72 0x284054853c806b 0x73404841318002))) (q (q (w 0x2d4401582708123 0x1a7c1be86fd0e7a 0xd8414b85750d3a 0xbbc27b84f309e2) (w 0x1edc1d180010b4a 0x2482015c0010066 0xae098802b0066 0x46439186650449)) (q (w 0x2282099c28f0246 0x6f424f81599306 0xe9c2a2887c82c3 0x88c1148ab70266) (w 0x1d644a482f302aa 0x1bf44c389730d32 0x1bd437b86f90df6 0x3941628ab31462)))) (q (q (q (w 0x1eda048c3610122 0x1c04880e58066 0x2484000803302c2 0x1804098802b0066) (w 0x43d486e28057 0xae01580a10fa6 0x405081f31145 0x1ec2015c02b0c02)) (q (w 0x128c000409192ee 0x22c2015c02b02ab 0x113400840a98152 0x59e24f800082c7) (w 0x1f40dc8785017d 0x1fbc1be878f0156 0x13c40598575005a 0xcf448d835706de))) (q (q (w 0xbc448440ab9a5a 0x5f46c6837d0aea 0x2284015864d0156 0x28400080a90066) (w 0x2fe367851c8157 0x2ac0b0c1610085 0x405480331142 0x4940b040ab8142)) (q (w 0x59c44988a10156 0x28400080a90066 0xc2c10a89828157 0x33320b0c14f0002) (w 0x2acc62586fb0b3e 0x246c1ab83770af2 0x5b632682c51a5a 0xddc5a685950c09))))) (q (q (q (q (w 0x10c0b6817d00aa 0x1584015864d02c2 0x228400381910156 0x4054803302ce) (w 0x129c23a402b8142 0xcc0b388a10056 0xae05080010152 0xac05080e50151)) (q (w 0xae00084a30002 0x15603b807102fd 0x13f2015c6010055 0x183a055c0a908c6) (w 0x1cec3fb40e5837a 0x5861be838515ea 0x1f641ab84e91639 0x1bc40b086870aea))) (q (q (w 0x1c05088d50322 0x4c4092802b0002 0x185c0e4801082c3 0x191c2d7826511be) (w 0x13dc3248a9316a2 0xdfc1c184f109e6 0xac6b1874106fa 0x4c409280010746)) (q (w 0x13c4624896282db 0x1cf457a87c304ce 0xe0c4b989010dfa 0x1a7c1e5837d06fe) (w 0x358c34b86950d3a 0xe8c015815102da 0x18520b6c131024a 0x5ee1e28c0f02fa)))) (q (q (q (w 0xa4416580a502a5 0xd7c1ac8483008a 0x2cc094812b0d2a 0x1fbc085838509da) (w 0x3a406e8c7902f6 0x228444c889302da 0xac2df816102ce 0x18040008131024a)) (q (w 0x1142d28000808b 0x407281550c02 0x2963d48130808b 0x2843dc4045808a) (w 0x401580450cb2 0x8545da40458c02 0x53c02280010056 0x10e021870a808b))) (q (q (w 0x179425f82b30a45 0x113c2c783611236 0xf1400884f10fa2 0x1143a78af302f6) (w 0x40b3802b0ca6 0x5f42d78c4a8167 0x1f446508b1d04ea 0x2cc3f7810b04b6)) (q (w 0x194c28c8131008a 0x1e5c0b380010056 0x1d22015c0a102ce 0x294000802b02ce) (w 0x98a000c0a51242 0x17ec000402b812e 0x11636b88d48003 0x2863f080190fa5)))))) (q (q (q (q (q (w 0x216a052c1dd063d 0x10445140b38082 0x3960bb886a81bb 0x229200ec4e50039) (w 0x16d42e740e98082 0x11440b1412997ee 0x4c60c488a88257 0xd409581c51491)) (q (w 0xd603e81a30372 0x420aac2470e3d 0xd320b0c1290346 0xdd46014163899a) (w 0xd6c0e741678002 0x5b60828a0306c6 0x35120bbc48b1161 0x416f893b01ce))) (q (q (w 0x2fc2f3857a81cf 0x15c3e1899b189a 0x1b9c34f89011292 0x1db43b0876b0dfe) (w 0x118c2af8d550c16 0x197447288df111a 0x49428c8609006e 0x3bc25087c102ee)) (q (w 0x301c02240578002 0x5dc23b80ef00ae 0x1e40cb40578002 0x71c1c186e9074a) (w 0xd2c51c87c30202 0x1d64184839f0efa 0x1a7c36389011292 0x1da406c86ff0dce)))) (q (q (q (w 0x32143b687610ed6 0xb1462d83570c16 0x49402b81a90ad6 0x237c44686090616) (w 0x23940bb84a10f82 0x207a02bc001006e 0x7941178d4503de 0x40600087ff038e)) (q (w 0x3d405080650265 0xc1c06c810d190a 0x6a416283570202 0x25243ff80e703b6) (w 0x1db43b5824f0d8e 0xb7c02281550c16 0x239402b80e50196 0x1f040bb8477006e))) (q (q (w 0x425088df111a 0x122c3d84057820e 0x28625080570032 0x167c2a08ba50b89) (w 0x1e444f7807d017a 0x1b9c5c48b9f0fe2 0x1d643b089870eda 0x22b42af860b0ed2)) (q (w 0x179c24c88a30032 0x266c2bc85950b26 0xdc1dd8c09100a 0x122c05080ef0a52) (w 0x28600080570032 0x76c16f80ef0411 0x1ed40ee8001011a 0x122c05080e5011a))))) (q (q (q (q (w 0x2d2050c00100ae 0xd141b183830a56 0x6a451c839f0fa6 0x182462d82c50a5e) (w 0x1db434f86ff10e2 0x643d8856b0c16 0x4c405ac0010616 0x12840508037115a)) (q (w 0x2f624580570032 0xc1c0f2809f02fd 0xb7c274810d01fa 0x952073c0010776) (w 0x1b242958115032a 0x257c21e80e70fa6 0xe7c1ab834506fa 0x1bfc43882c50352))) (q (q (w 0x1d844c3876d0d3e 0x1da43ac876b1292 0x64308856b0c16 0x2f407280cb008a) (w 0x1ec40508037115a 0x4c425080570032 0x228a01bc0010916 0x6424580370192)) (q (w 0xa201bc08300ae 0x243c35e869d099e 0x401b4029824a 0x205c3d84037893e) (w 0x15e3e78532808b 0xc1201bc5f5006d 0x2c52050c2e301fe 0xdc04140bd91d2)))) (q (q (q (w 0x405040378002 0x14741b283368107 0x1bd439887551566 0x329c16281f51956) (w 0x4946aa875b0706 0x58c1ae81048143 0xd7455340c98a36 0x28406486631406)) (q (w 0x26dc37a40a1994e 0xde24f80368193 0x112035c06b0f7d 0x1ae01b806b092e) (w 0x5a073c0370635 0x17bc00140f5806e 0x15a001c001109e 0x3bc06f827903b2))) (q (q (w 0x3d431140578002 0x22ba035c06b006e 0x39c01988e700b6 0x44718037113e) (w 0x26c38d830281cf 0xdc07a831a81fb 0x16e000805a8203 0x482073c0f501cd)) (q (w 0x35c2f785ed02b6 0x207400240d78002 0x20415982c903de 0x41e08e83851482) (w 0x27bc4168d5b0021 0x45600086111386 0x252401e825315f1 0x2e2442386e502fe)))))))) (q (q (q (q (q (q (q (w 0x3ac18385ef05c6 0x4543fe810701b2 0x18d4381859302f2 0x239c457861106ea) (w 0x132426084c70066 0x236c01b889f097e 0xf600080ef0b7e 0x35c4e380930229)) (q (w 0x239c45783750a26 0x3bc01b889f0066 0x1ff42ff80d78002 0x16fc01b889f020e) (w 0x12075c00101de 0x5fc13181c503ce 0x211c04980550f36 0xe142f782e30732))) (q (q (w 0x35c1ba87fd060e 0x3bc1b585bf11ce 0x3ac06c85ff0002 0x39c01b889f007a) (w 0x3d41d1806b10d2 0x17c410e8534807b 0x15600080ef0bde 0x442380f90be5)) (q (w 0xa8c1f380048127 0x27bc51b85bd0552 0x16542c983d1088e 0x24c2f6821f0912) (w 0x11c30880ef00aa 0xcc457851311ce 0x160008037113e 0xefc21e848707dd)))) (q (q (q (w 0x44c09d86bd00ee 0x27bc04d81b4808f 0xdcc3da836d02e2 0x4c00680f30242) (w 0x22bc2898047000a 0x346c077803311ce 0x227c3ef84cb029e 0x1ff42ff8001006e)) (q (w 0x3bc01e8d1b020e 0xdc44f806b029e 0x39c2df80f510d2 0x142c09040058002) (w 0x429a88470772 0xc3c24d88d2807b 0x22bc08e83850e42 0x3f44164047858a))) (q (q (w 0x4840f085f113de 0x1ff4289814104d6 0x202c09b800d008e 0x239c457837518b6) (w 0x21a401b889f0066 0x53c00280e70b7e 0x15600080f500d6 0x302023cbe5008d)) (q (w 0x17fc02a40778d3a 0x15607a8037113e 0xc042f882e30079 0xcc45785bf0f9e) (w 0xf60008037113e 0x18fc181801302ad 0x6d2009c0010b7e 0x44406683550056))))) (q (q (q (q (w 0x27bc09d801305ee 0x184401e81e103ca 0xcc457851311ce 0x4e0008037113e) (w 0x44c0da86a51785 0x28c44f780970dee 0xd5c1b987b51566 0x316c16285130026)) (q (w 0x11c3fe806f0f36 0x15468d87df0996 0x21a40738005029e 0xcc45788e700d6) (w 0x407a8037113e 0x3d401b889f0bfe 0x140c780b6800b 0x27bc48c824a8027))) (q (q (w 0xae0008a8b109e 0x4e00982510009 0x401b809d1141 0xcc24a80a8807b) (w 0xf6002803d008f 0x15600082071769 0x195406380650015 0x42c3f78a7b0046)) (q (w 0x89a011c00103ea 0xee4008406f8b5e 0x1bc040837d04ee 0x20b4141800301b2) (w 0x8c01585e71706 0x7d428c803702ea 0x1d7a001c001024a 0x179c1d88cd109e2)))) (q (q (q (w 0x1fbc3c7802b08aa 0x1ab406a80bd022e 0x194c2d681250006 0xdc26f805503ea) (w 0xdc51d85ff0c12 0xf400280130746 0xdc023889c8007 0x1401b889d0bfe)) (q (w 0x11bc42f40038006 0x4077807107d6 0x52c14f882c8047 0x3bc01180df00ae) (w 0x7641bd402b8002 0x217c170853307d6 0x3bc18283090faa 0x1b04347403d8002))) (q (q (w 0x2c406f40559ace 0xdc01580230fde 0x8e2011c00101de 0x1b640a6878f00fa) (w 0x8c35680d5007a 0xdc44889831142 0x12540a785bf000e 0x81c07780030026)) (q (w 0x9ea011c001000a 0xdc10380231306 0x8e0008005092a 0x193413b8d8d0021) (w 0x22845e480a08057 0x1fbc3c7839b0056 0xe141bf805f00ce 0x2d3c1e4837d0706)))))) (q (q (q (q (q (w 0x4946aa8d030eb6 0x125401b88991122 0xae2b081f5058a 0x5fa01ec0330151) (w 0xf2036c06d00e6 0x8c015806f8bfe 0x140018013092a 0x1bc44b40038746)) (q (w 0x1c01b84950006 0x1401b874b000a 0x1600083008007 0xc1a009c0010609) (w 0x408640238002 0x1c600080fe8057 0xb7a039c001021d 0x40ea40818002))) (q (q (w 0x25e00081e08127 0xdd204dc00103c9 0x41b9409d8002 0x2a600087988143) (w 0x1e82058c0010ac9 0x43d940bd8002 0x336000873e8183 0x1ed206ac0010919)) (q (w 0x43e540d78002 0x3ae000862481cf 0x1ba2079c0010fb5 0x400540f58002) (w 0x3e600087e68017 0x1fe207ec0010fe9 0x401d40ff8002 0x41e00088128077)))) (q (q (q (w 0x20b2086c0010f05 0x441d410f8002 0x47600081a0822b 0x2122090c00103d5) (w 0x442641318002 0x4ee0008416826f 0x32a08dc0010235 0x412c40cb8002)) (q (w 0x52e00083bc8283 0xcaa0aac0010a5d 0x419641578002 0x426000810882b7) (w 0x3ba0b1c001040d 0x405640ef8002 0x5c600081d2815b 0x76a0aec00102b9))) (q (q (w 0x40d841758002 0x40e000810282ef 0x23207bc00101ed 0x4120408d8002) (w 0x5ee000823482f3 0x9a097c001025d 0x40a240278002 0xdc00186b88003)) (q (w 0x51424a88bc828b 0xc393417d8006 0x22f40be803d006e 0xc01b8893028a) (w 0x124c3df4145891e 0x6063c488e682fb 0x61e330803d0a8d 0xdc06141898bfe))))) (q (q (q (q (w 0x63600b889e8187 0x63206ec0dd1179 0x3720c7c0370bf2 0x63c457800302fa) (w 0x4080818082fb 0x6001818f01ba 0x4741be80d10ff9 0x602068c651153e)) (q (w 0x346c00180d10bfe 0x40a78037031a 0x63c457850302fa 0x6342ee800301ba) (w 0x2445e4001806e 0x34600b81888013 0x8da06ec4950001 0x3740008003006e))) (q (q (w 0x10a000c0010946 0x60008037028a 0xe06b81dd0411 0x3bc04080371142) (w 0x10e000808d02ea 0x3bc040800311cd 0x1254000808d02ea 0x61a001c0430bf2)) (q (w 0xdc02180030bf2 0x41c07b817e8087 0x376000817501de 0x22742fa8bb5113d) (w 0x10c0008175006e 0x35a07bc0430bfe 0x3214450811301ce 0x364046855f0bea)))) (q (q (q (w 0x32c44b817502f2 0x409780dd0f5e 0x227a06ec0f7006e 0x11dc01b80dd0b5a) (w 0x3742ff800281bb 0xc7c01780ce8007 0x20401b81dd01ce 0x5d40bc808d01de)) (q (w 0x23406b80dd8002 0x17d444f41018002 0x15c1428636820f 0x4046817501de) (w 0xfcc1f0839a80af 0x37c01c82dd004a 0x8fc4bf802f015a 0x41c253814d00ae))) (q (q (w 0x5e407780dd0182 0x3dc2df808d02ea 0x228400080cb0006 0x10a001c0370202) (w 0x632001c0030bfe 0x2a2012c495006e 0x92017c0d7012e 0x2c2c63540398bf2)) (q (w 0x16c473404380ce 0x57202bc03911c6 0x40ab8103005e 0x1b2439e854c805f) (w 0x5443ef869f0996 0x26c01180d90212 0x16fc04081130cf6 0xb141cf83451626))))))) (q (q (q (q (q (q (w 0x1dc37e8ab306ae 0x9423b80491112 0xbc3df80570002 0x16e001803911ce) (w 0x9b404986b11965 0x7bc119822f00ca 0x2acc1be805b064e 0x1dc37e86c5073e)) (q (w 0x11dc02480810a52 0x158444482c5004a 0xc00080cb11a6 0x239c01787bf00ae) (w 0x62c40340498072 0x84404a405b8002 0x16c08881c10236 0x3402783f3085a))) (q (q (w 0x1440da820f0b7a 0x16462b82a908c2 0x127428980150846 0x1243fe8143072a) (w 0x32c04080370012 0x15c2df80010006 0xe4473802f0c22 0x25fc06b8ce88013)) (q (w 0x2432881270726 0x401c88e70c22 0x532004c0250bfe 0x39c1c5820f01fa) (w 0x2624a8008801b 0x11403587a90f25 0x63200ac009006e 0x96004803701a2)))) (q (q (q (w 0x56c01b8bb51139 0x2ed4456402f8002 0x22ea01cc00102b6 0x56c0c98bb50946) (w 0x2401c80150002 0x982017c025005e 0x11f426687290dfe 0x355408f8bc91736)) (q (w 0xb140ce88930216 0x225c43688990006 0x54448811f0196 0x409880090cc2) (w 0x128c01b802f004a 0x24012806f004a 0xbe00480c2802b 0x2c4191800d0179))) (q (q (w 0xc0658081006e 0xba006c00102b6 0x2401b88910156 0x4c41ca822a8013) (w 0x4e40bf80cd01fe 0x129c3f7800d027e 0xc0658081006e 0x4012815b002a)) (q (w 0x227a000c0090f52 0x17d457440038bee 0x45b940098002 0x1c4039817e801b) (w 0x1cc0b88012802b 0x1c409e813a804b 0x5d4097802502fe 0x456d402f8102))))) (q (q (q (q (w 0x23242bf815e806f 0x12843df40398002 0xcc0018019008b 0xe0068039016e) (w 0x21a201cc019111d 0x19dc471404981ca 0x232437688ca809f 0x24c436440518002)) (q (w 0x180c26f40578396 0x1462fb805080b3 0x16e000809d0921 0x4464859701d1) (w 0x24404288e280d7 0x1c62fb806a80df 0x432039c6030319 0x246400e80110a1a))) (q (q (w 0x76378864f01e6 0x13b42dc86f50461 0x1d5c03bc3850d06 0x7401d87fd0fbe) (w 0xee23b85470c9e 0x1a54063834b0015 0x13e403b84ed0b72 0x99449f4077824a)) (q (w 0x1f0c0fd80f515f2 0x261c3be81510696 0x1d54373869f1202 0x2e845cf81050eba) (w 0x1e6c2bc82c9088a 0x1f7c015803502ce 0x11dc2a3861111b6 0x1dc3fe81251aaa)))) (q (q (q (w 0xec02785590712 0xdc01988e700d6 0x1c41d1800310d2 0x110401440358002) (w 0x21604580990a22 0x22e14780db0281 0x1a644a481510696 0x1a0404286f90dfa)) (q (w 0xe8c6aa8389006a 0x1564092803311b6 0x21a4473803b009e 0x1ac01b800300e2) (w 0xdc23b85470eae 0x482001c07111ce 0xa019c0010372 0x7da001c06b0bfa))) (q (q (w 0x1dc27c81fd0b96 0x5fc07586d0806b 0xc0178050806f 0x2041c980a48077) (w 0x5401b404f82ea 0x215c2fa803a806f 0x33c054403b8002 0xc7c026897f02ee)) (q (w 0x3e401b82030646 0x13c0ba8081004a 0x149c0018073004b 0x401d88c90a76) (w 0xde0008ad08007 0x4ac03f8089021d 0xe401b403b80fa 0xe60008017006f)))))) (q (q (q (q (q (w 0xc464848b00b1 0x13e0008039115e 0x232402c80390089 0x11600080390006) (w 0x13e403b803f0a09 0x7415a4051870a 0x16a4028801d8ffa 0xc46988c90746)) (q (w 0x13c022803910d2 0x109a028c00108c6 0x1dc2768695007e 0x1604398403f89f2) (w 0xedc07d870d13da 0x4a40b080e1080a 0x2f24053837d0706 0x236c473865d003e))) (q (q (w 0x1ff447181250a32 0x7e0158463007e 0x86c131859902c1 0x6640d38165034a) (w 0x16c0b384e90f0a 0x1e6c00f8611013a 0x14640d1802b0076 0x118c01f87fd00a2)) (q (w 0xe8c434804f008a 0x4001803911a6 0xee0008aea803f 0x16e0928c4f0e39) (w 0x1bfc373869f0259 0x16ca035c1250e7a 0xd8c5188071836e 0x10fc36980f10132)))) (q (q (q (w 0xdfc035851f00d2 0x494340805b0706 0x1c4014405b899e 0x16c28d84f70132) (w 0xa60928681099e 0x1cc40358383189d 0xaec035405b8a3a 0x262034c521133e)) (q (w 0x1a040348441166a 0x1a602d84f7024a 0x28c448080e300f1 0x3c449a86f5036e) (w 0xa3c29086cb0132 0x1a41c1837f00d6 0x1874014805b09ee 0x7c3ef86810076))) (q (q (w 0x238c092800311b6 0x21a4027804500a2 0x232402c80390746 0x1d5c00080390006) (w 0x232400180590072 0x5a00fc0010072 0x960008527004a 0x4c067804d0029)) (q (w 0x5c4bf8177000a 0x941008323063e 0x4e00f81750102 0x4d403a80cf02f5) (w 0xbc02c402582ea 0x33a017c0011192 0x20c002817f009a 0x293c02c81750102))))) (q (q (q (q (w 0xe540bb8025005e 0x804191831f12fe 0x5d400988c911a6 0x4001801f0102) (w 0x16149803c8007 0x564009c49f0005 0xa4a00fc00302c6 0x4e000801f0026)) (q (w 0x4a001c003008e 0x1ba001c0030bfe 0x1ec2009c4770082 0x64490401f8942) (w 0x5ac05b8013003e 0x663c9818c8027 0x5ac00c80090025 0xc16187948013))) (q (q (w 0x7e00080368027 0x23241d1803f0039 0x4004800d093e 0x24da00ec49f10d2) (w 0x9600181f50192 0x7c00e849f11c5 0x239a00ec01f104a 0x2392017c49f022a)) (q (w 0xbe01788e30262 0x4017849f15d1 0x7624c801d003e 0x84005866b0049) (w 0x1d1c0a8834b0dce 0x167c4db881b0d2a 0x115401a87ef16fe 0x4940fa80130f1e)))) (q (q (q (w 0x16b442c83891126 0x194c2ae80d50946 0x226444a886d113a 0x740c6801709be) (w 0x2600180010012 0x14544f780a101a5 0x19343088c110c8a 0x7600f89208017)) (q (w 0x53c02080b5111d 0x182c3b4875917be 0x8600180010ad6 0x217407280270165) (w 0x1da43ac8bdf0042 0xe8c020856b0c16 0x34fc04c40218006 0x15c42cf828f0b8e))) (q (q (w 0xe0c1bf864b00d6 0x2324162806906fa 0x13dc27881250d02 0x45b988db00b6) (w 0x5543ef80290006 0x236c62d88e70c22 0xc5b9814f0746 0x2ba2012c49f0002)) (q (w 0x127c00080090042 0x740048021004a 0x158400388c08043 0x40018abd0ace) (w 0x6600e8018800f 0x7600f849f11cd 0x35c1cf8d051699 0x1c6c6840106fa))))))))) (q (q (q (q (q (w 0x167c3268611058a 0x2e00185bf0016 0x1c010849f0091 0x2094004800d08ee) (w 0x31240a44021803e 0x252430c819f04a6 0x1bf406d86ab0d32 0xe7c52086f50df2)) (q (w 0xc08f84f9058a 0x2d3c02588fc804b 0x9e001811f00ae 0x1d0449a843f0d7d) (w 0xa606c8a310fda 0x1c0308d251aed 0xb408980ae805f 0xb612a8345022e))) (q (q (w 0xdf4193809f028d 0x1d142a2839f03de 0x1ca439283c90dfe 0x1b423e812b07de) (w 0x4dc368845708d2 0xb14003853b0a4e 0x2043088477029e 0x2fa01ac0010006)) (q (w 0x67c3618253095e 0x1bd437e86ab1292 0x24162839f004a 0x96001811f09f2) (w 0x97451282110175 0xfdc2288173064e 0x3c527803107e6 0xa040cc81e90b36)))) (q (q (q (w 0x13a40b380230f0a 0xc040802b013a 0x14c193400f8002 0x23c20d8a250146) (w 0x2e9c0a583e307d2 0x46040801100ba 0x8c15c828104c5 0x16dc0b780d706aa)) (q (w 0x145c50781ab08b2 0x2040b4801107ee 0x46308800f037e 0x21c19382130421) (w 0x31404780b9149e 0x16d422681ab086e 0xc0df808107e6 0xc401480108063))) (q (q (w 0x1f7c013805f00c6 0x941be8387001e 0x1a143cd803511a6 0x1c0ce84f9023e) (w 0x184423b814f058a 0x222446488db117a 0x3400e80210262 0x2400c801f0b7e)) (q (w 0x2902007c0010006 0x26d43ef81330116 0x1a644a4803303a2 0x1be437e879b135e) (w 0xb14003839f005e 0x232446d86110012 0x4600080031112 0x8c3cd857916bd))))) (q (q (q (q (w 0xac04e803302ce 0x960018611000e 0x111402b80ed0059 0x16fc3cd81c100ce) (w 0x236c45e814f000e 0x14ec3ef87fd1192 0xf82013c0010006 0x27c1f78b9516a6)) (q (w 0x11a4013806d0256 0x149c09b86d108ae 0xc2c30884770a76 0x22f43fe8025072a) (w 0x9e00080810262 0x1b1407189490281 0x1541198043099e 0x4640918c2903de))) (q (q (w 0x2416280070226 0xa600180670102 0xa541a2857102d9 0x4c08b84f309ee) (w 0x1c22280290d0a 0x4e0018009058a 0x1b1400d89490265 0x71c140822f03d2)) (q (w 0x7bc06b80230572 0x1c0898c290722 0x40018081058a 0x1bf40c280228037) (w 0x54c2a5869d038e 0xa600182c5000e 0xa5411789b10b8d 0x9540e385790536)))) (q (q (q (w 0xd141b180230572 0xc162800706ae 0x25241478140800f 0x2acc51886fd01b6) (w 0xa40318065000e 0x1e6c19d81690036 0x234c03d80150026 0x4401287df004e)) (q (w 0x222400787fd072a 0x4c445e88db1192 0x74010830b0102 0x16fc006801f058a) (w 0x400180190012 0x1c00f8ae8800f 0x1e24c849f0002 0x32ac1ab86f51565))) (q (q (w 0x1fbc379800b01a6 0x216401f812503ea 0x137c0c685bf0262 0x244368895002e) (w 0x64003889316e6 0x1c57280010006 0x1c0c684a30002 0x2ad4003c4630007)) (q (w 0x40c140098002 0x1c0018009000a 0x2 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h32 h36 h44 h58 h64 h81 h100 h108 h116 h123 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751470 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3981,(R u1 Z3 1),(R u1 Z3 1)⟩,Z959,(R u101 Z1901 101),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z188,Z4091,Z188,Z188⟩,(R u85 Z1109 85),(R (R Z2195 u44 44) u59 59),Z3353⟩,⟨Z497,(R Z1336 u122 122),(R u127 Z2411 127),Z3620⟩,⟨(R Z693 u16 16),(R u32 Z1556 32),Z2767,Z3896⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4018,(R u1 Z38 1),(R u1 Z38 1)⟩,Z989,(R u37 Z1959 37),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z349 u69 69),Z4122,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1157 85),(R u108 (R u100 Z2264 100) 108),Z3447⟩,⟨Z520,(R Z1390 u123 123),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3708⟩,⟨(R Z749 u16 16),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2812,Z3919⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4039,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1032,Z2025,(R u127 Z3257 127)⟩,⟨⟨Z405,Z4141,Z405,Z405⟩,(R u32 Z1197 32),Z2330,Z3510⟩,⟨Z556,(R Z1445 u96 96),(R (R Z2615 u49 49) u59 59),Z3786⟩,⟨(R Z829 u96 96),Z1755,Z2869,Z3938⟩⟩,⟨⟨⟨Z146,Z4058,Z146,Z146⟩,(R u85 Z1073 85),Z2112,Z3318⟩,⟨⟨Z466,Z4159,Z466,Z466⟩,(R u121 Z1268 121),Z2369,Z3574⟩,⟨(R Z644 u5 5),(R u32 Z1512 32),Z2654,Z3858⟩,⟨Z927,Z1817,Z2909,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3990,(R u1 Z10 1),(R u1 Z10 1)⟩,Z969,(R u37 Z1908 37),Z3052⟩,⟨⟨Z287,Z4097,Z287,Z287⟩,Z1128,(R Z2222 u123 123),Z3388⟩,⟨Z502,(R Z1340 u122 122),(R u127 Z2420 127),Z3645⟩,⟨Z698,(R Z1579 u63 63),Z2790,Z3901⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4024,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1005,(R u37 Z1972 37),Z3199⟩,⟨⟨(R Z377 u16 16),Z4127,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u85 Z1168 85),(R u108 Z2272 108),Z3458⟩,⟨Z531,Z1422,Z2541,Z3724⟩,⟨Z757,(R u101 (R u65 Z1692 65) 101),(R u127 Z2837 127),Z3924⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4043,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1039 u116 116),(R Z2034 u36 36),(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4145,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u32 Z1202 32),Z2341,Z3517⟩,⟨Z561,(R u85 Z1475 85),(R (R Z2620 u49 49) u59 59),Z3810⟩,⟨Z894,Z1765,(R Z2883 u64 64),Z3944⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4062,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1078 21),(R u108 Z2145 108),Z3323⟩,⟨Z473,(R u121 Z1280 121),Z2374,Z3602⟩,⟨Z654,Z1525,Z2662,Z3862⟩,⟨(R Z932 u81 81),(R u108 (R u100 Z1855 100) 108),(R u121 Z2940 121),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4001,(R u65 Z23 65),(R u65 Z23 65)⟩,Z979,(R u37 Z1915 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R Z326 u5 5),Z4114,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1132 21),(R u108 Z2255 108),Z3412⟩,⟨Z507,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2426,Z3663⟩,⟨Z718,Z1596,Z2794,Z3908⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4028,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1013 u28 28),(R u101 Z1996 101),(R Z3206 u122 122)⟩,⟨⟨Z387,Z4131,Z387,Z387⟩,Z1180,(R u37 Z2291 37),Z3491⟩,⟨Z543,Z1429,(R (R Z2588 u116 116) u122 122),Z3758⟩,⟨Z774,Z1712,(R u127 Z2841 127),Z3930⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4047,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1048 21),(R u100 Z2050 100),(R u127 Z3293 127)⟩,⟨⟨(R u65 Z443 65),Z4150,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1218,Z2345,Z3524⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u85 Z1484 85),(R (R Z2642 u116 116) u123 123),Z3824⟩,⟨Z899,(R u100 Z1796 100),Z2888,Z3950⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4083,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1084 21),(R u108 Z2156 108),Z3328⟩,⟨Z478,(R u58 Z1307 58),Z2382,Z3612⟩,⟨(R Z669 u69 69),Z1543,(R u101 (R u85 Z2736 85) 101),Z3868⟩,⟨Z943,(R u37 (R Z1888 u5 5) 37),(R u121 Z2944 121),Z3971⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4009,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z983 u81 81),(R u101 Z1939 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z335,Z4118,Z335,Z335⟩,(R u21 Z1143 21),(R u108 (R u100 Z2260 100) 108),Z3434⟩,⟨Z516,Z1369,Z2435,Z3670⟩,⟨Z722,(R Z1600 u96 96),Z2799,Z3914⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4032,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1017,(R u101 Z2000 101),(R u127 Z3245 127)⟩,⟨⟨Z401,Z4136,Z401,Z401⟩,(R u32 Z1190 32),(R u101 Z2316 101),Z3501⟩,⟨Z550,Z1436,(R (R Z2593 u116 116) u122 122),Z3762⟩,⟨Z805,(R u100 Z1750 100),Z2851,Z3934⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4054,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1062 85),(R u121 Z2100 121),Z3301⟩,⟨⟨Z459,Z4155,Z459,Z459⟩,(R Z1229 u96 96),Z2361,Z3564⟩,⟨Z612,(R u32 Z1501 32),Z2648,Z3829⟩,⟨Z922,(R u100 Z1800 100),Z2901,Z3954⟩⟩,⟨⟨⟨Z184,Z4087,Z184,Z184⟩,(R u85 Z1104 85),Z2188,Z3339⟩,⟨Z488,Z1325,Z2389,Z3616⟩,⟨Z689,(R Z1547 u96 96),Z2753,Z3878⟩,⟨Z953,(R u101 Z1892 101),(R u58 (R u57 Z2949 57) 58),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3983,(R u1 Z5 1),(R u1 Z5 1)⟩,Z962,(R u101 (R Z1904 u69 69) 101),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R Z270 u5 5),Z4092,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1110 85),(R (R Z2196 u41 41) u59 59),Z3359⟩,⟨Z498,(R Z1337 u122 122),(R u127 Z2414 127),Z3632⟩,⟨(R Z694 u16 16),(R u32 Z1558 32),Z2768,Z3897⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4020,(R u1 Z39 1),(R u1 Z39 1)⟩,Z992,(R u37 Z1960 37),Z3186⟩,⟨⟨(R Z352 u69 69),Z4124,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1159 85),(R u108 (R u100 Z2266 100) 108),Z3449⟩,⟨Z521,(R Z1391 u123 123),(R u108 Z2462 108),Z3716⟩,⟨Z751,Z1659,Z2813,Z3920⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4040,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1036,Z2026,(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨Z406,Z4142,Z406,Z406⟩,(R u32 Z1199 32),Z2332,Z3512⟩,⟨Z557,(R Z1446 u96 96),(R (R Z2616 u49 49) u59 59),Z3787⟩,⟨(R u21 (R u1 Z836 1) 21),Z1757,Z2878,Z3940⟩⟩,⟨⟨⟨Z149,Z4059,Z149,Z149⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2117,Z3319⟩,⟨⟨Z470,Z4162,Z470,Z470⟩,(R u121 Z1271 121),Z2371,Z3577⟩,⟨Z645,(R u32 Z1514 32),Z2656,Z3859⟩,⟨Z928,(R u108 (R u100 Z1846 100) 108),(R Z2910 u116 116),Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3995,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z970,(R u37 Z1911 37),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z288,Z4098,Z288,Z288⟩,Z1129,(R u108 (R u100 Z2251 100) 108),Z3395⟩,⟨Z503,Z1341,Z2421,Z3649⟩,⟨Z701,Z1591,Z2791,Z3902⟩⟩,⟨⟨⟨Z61,Z4025,Z61,Z61⟩,Z1008,(R u101 Z1986 101),Z3200⟩,⟨⟨(R Z378 u16 16),Z4128,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u85 Z1169 85),Z2276,Z3460⟩,⟨Z532,Z1423,Z2573,Z3746⟩,⟨Z764,(R u101 (R u65 Z1698 65) 101),Z2838,Z3926⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4044,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1040 u116 116),(R u100 Z2043 100),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨(R u65 Z434 65),Z4146,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1205,Z2342,Z3519⟩,⟨Z562,(R u85 Z1478 85),Z2636,Z3816⟩,⟨Z896,Z1782,(R Z2884 u64 64),Z3945⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4063,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1080 21),(R u108 Z2147 108),Z3325⟩,⟨Z474,(R Z1282 u81 81),Z2375,Z3604⟩,⟨Z657,Z1532,Z2665,Z3863⟩,⟨(R Z933 u81 81),(R u108 (R u100 Z1859 100) 108),(R u121 Z2941 121),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4003,(R u65 Z25 65),(R u65 Z25 65)⟩,Z980,(R u101 Z1933 101),(R u121 Z3137 121)⟩,⟨⟨Z331,Z4115,Z331,Z331⟩,(R u21 Z1133 21),(R u108 Z2256 108),Z3417⟩,⟨Z512,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u127 Z2427 127),Z3665⟩,⟨Z719,(R u127 Z1597 127),Z2796,Z3909⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4029,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1014 u28 28),(R u101 Z1997 101),(R Z3207 u122 122)⟩,⟨⟨Z391,Z4133,Z391,Z391⟩,Z1182,(R u101 Z2304 101),Z3495⟩,⟨Z544,Z1430,(R (R Z2589 u116 116) u122 122),Z3759⟩,⟨Z775,(R Z1733 u36 36),Z2842,Z3931⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4048,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1049 21),(R u100 Z2054 100),(R u127 Z3295 127)⟩,⟨⟨(R u65 Z447 65),Z4151,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1220,Z2348,Z3525⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u85 Z1488 85),(R (R Z2644 u116 116) u123 123),Z3825⟩,⟨Z906,(R u100 Z1797 100),Z2893,Z3951⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4084,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1085 21),(R u108 Z2158 108),Z3335⟩,⟨Z480,(R (R Z1309 u25 25) u28 28),Z2383,Z3613⟩,⟨(R Z670 u69 69),Z1544,(R u101 (R u85 Z2742 85) 101),Z3873⟩,⟨Z944,(R u101 Z1889 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3972⟩⟩⟩,⟨⟨⟨⟨Z35,Z4011,Z35,Z35⟩,(R Z985 u81 81),(R u101 Z1941 101),(R u121 Z3150 121)⟩,⟨⟨Z343,Z4119,Z343,Z343⟩,(R u21 Z1144 21),(R u108 Z2261 108),Z3436⟩,⟨Z517,Z1372,Z2437,Z3689⟩,⟨Z723,(R u32 Z1608 32),Z2802,Z3915⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4034,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1020,Z2009,(R u127 Z3246 127)⟩,⟨⟨Z402,Z4137,Z402,Z402⟩,(R u32 Z1191 32),(R u101 Z2320 101),Z3505⟩,⟨Z551,Z1440,Z2594,Z3763⟩,⟨Z808,(R u100 Z1752 100),(R u127 Z2852 127),Z3935⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4055,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1064 85),(R u121 Z2102 121),Z3304⟩,⟨⟨Z460,Z4156,Z460,Z460⟩,(R Z1230 u96 96),Z2362,Z3569⟩,⟨Z618,(R u32 Z1503 32),Z2649,Z3830⟩,⟨Z923,(R u100 Z1801 100),(R Z2906 u116 116),Z3955⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4088,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1105 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3341⟩,⟨Z491,Z1326,Z2391,Z3617⟩,⟨Z690,(R Z1550 u96 96),Z2764,Z3879⟩,⟨Z954,(R u101 Z1894 101),(R u58 (R u57 Z2950 57) 58),Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3985,(R u1 Z6 1),(R u1 Z6 1)⟩,Z967,Z1905,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z284,Z4095,Z284,Z284⟩,(R u85 Z1111 85),(R u108 Z2201 108),Z3372⟩,⟨Z499,(R Z1338 u122 122),(R u127 Z2416 127),Z3633⟩,⟨(R Z695 u16 16),(R u32 Z1559 32),Z2769,Z3898⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4021,(R u1 Z41 1),(R u1 Z41 1)⟩,Z995,(R u37 Z1961 37),Z3187⟩,⟨⟨Z359,Z4125,Z359,Z359⟩,(R u85 Z1166 85),(R u108 (R u100 Z2267 100) 108),Z3452⟩,⟨Z522,(R Z1392 u123 123),(R u121 Z2516 121),Z3721⟩,⟨Z753,(R u37 (R u1 Z1666 1) 37),(R Z2830 u63 63),Z3922⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4041,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1037 u116 116),Z2031,(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨(R u1 Z408 1),Z4143,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1200 32),Z2333,Z3514⟩,⟨Z558,(R u21 Z1449 21),(R (R Z2618 u49 49) u59 59),Z3789⟩,⟨(R u21 (R u1 Z842 1) 21),Z1758,(R Z2880 u64 64),Z3941⟩⟩,⟨⟨⟨Z155,Z4060,Z155,Z155⟩,Z1076,(R (R Z2139 u41 41) u44 44),Z3321⟩,⟨⟨Z471,Z4163,Z471,Z471⟩,(R u121 Z1274 121),Z2372,Z3578⟩,⟨Z647,(R u32 Z1515 32),Z2658,Z3860⟩,⟨Z929,(R u108 (R u100 Z1849 100) 108),(R Z2911 u116 116),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3997,(R u65 Z19 65),(R u65 Z19 65)⟩,Z971,(R u37 Z1913 37),(R u108 Z3097 108)⟩,⟨⟨Z291,Z4099,Z291,Z291⟩,(R u21 Z1130 21),(R u108 Z2252 108),Z3399⟩,⟨Z504,Z1358,(R u127 Z2424 127),Z3651⟩,⟨Z707,(R u127 Z1592 127),Z2792,Z3904⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4026,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1010 u28 28),(R u101 Z1987 101),Z3204⟩,⟨⟨(R Z379 u16 16),Z4129,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u85 Z1170 85),(R u37 Z2278 37),Z3465⟩,⟨Z539,Z1424,Z2574,Z3752⟩,⟨Z772,(R u101 (R u65 Z1703 65) 101),Z2839,Z3927⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4045,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1041 u116 116),(R u100 Z2044 100),(R u127 Z3291 127)⟩,⟨⟨(R u65 Z437 65),Z4148,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1214,Z2343,Z3521⟩,⟨Z563,(R u85 Z1481 85),Z2639,Z3817⟩,⟨Z897,Z1785,(R Z2885 u64 64),Z3947⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4081,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1081 21),Z2150,Z3326⟩,⟨Z475,Z1288,Z2377,Z3608⟩,⟨Z660,Z1533,(R u37 (R u21 Z2710 21) 37),Z3864⟩,⟨(R Z934 u81 81),(R u108 (R u100 Z1862 100) 108),(R u121 Z2942 121),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4005,(R u65 Z27 65),(R u65 Z27 65)⟩,Z981,(R u101 Z1934 101),(R u121 Z3138 121)⟩,⟨⟨Z333,Z4116,Z333,Z333⟩,(R u21 Z1140 21),(R u108 (R u100 Z2257 100) 108),Z3432⟩,⟨Z513,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u127 Z2428 127),Z3666⟩,⟨Z720,(R u127 Z1598 127),Z2797,Z3910⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4030,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1015 u28 28),(R u101 Z1998 101),(R Z3209 u122 122)⟩,⟨⟨Z396,Z4134,Z396,Z396⟩,(R u32 Z1187 32),(R u101 Z2307 101),Z3496⟩,⟨Z546,Z1434,(R (R Z2591 u116 116) u122 122),Z3760⟩,⟨Z776,(R Z1735 u36 36),(R u127 Z2849 127),Z3932⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4051,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u100 Z2056 100),(R u127 Z3296 127)⟩,⟨⟨(R u65 Z450 65),Z4152,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1221,Z2354,Z3545⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1496,(R (R Z2645 u116 116) u123 123),Z3826⟩,⟨Z908,(R u100 Z1798 100),Z2899,Z3952⟩⟩,⟨⟨⟨Z181,Z4085,Z181,Z181⟩,(R u21 Z1086 21),(R Z2168 u122 122),Z3337⟩,⟨Z484,Z1316,Z2386,Z3614⟩,⟨Z671,Z1545,(R u101 (R u85 Z2745 85) 101),Z3874⟩,⟨Z945,(R u101 Z1890 101),(R u58 (R u57 Z2947 57) 58),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4013,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z986 u81 81),Z1957,Z3158⟩,⟨⟨Z346,Z4120,Z346,Z346⟩,(R u21 Z1145 21),(R u108 Z2262 108),Z3437⟩,⟨Z518,Z1384,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3691⟩,⟨Z724,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2803,Z3916⟩⟩,⟨⟨⟨Z88,Z4036,Z88,Z88⟩,Z1026,Z2011,(R u127 Z3247 127)⟩,⟨⟨Z403,Z4138,Z403,Z403⟩,(R u32 Z1193 32),Z2325,Z3506⟩,⟨Z554,(R Z1441 u96 96),Z2604,Z3764⟩,⟨Z814,(R u100 Z1753 100),Z2855,Z3936⟩⟩,⟨⟨⟨Z139,Z4056,Z139,Z139⟩,(R u85 Z1066 85),(R u121 Z2106 121),(R Z3316 u96 96)⟩,⟨⟨Z462,Z4157,Z462,Z462⟩,(R Z1232 u96 96),Z2365,Z3570⟩,⟨Z622,(R u32 Z1504 32),Z2651,Z3832⟩,⟨Z924,Z1810,(R Z2907 u116 116),Z3957⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4089,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1106 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3351⟩,⟨Z492,Z1328,Z2395,Z3618⟩,⟨Z691,Z1553,Z2765,Z3881⟩,⟨Z956,(R u101 Z1896 101),(R u58 (R u57 Z2951 57) 58),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3989,(R u1 Z9 1),(R u1 Z9 1)⟩,Z968,(R u37 Z1907 37),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z285,Z4096,Z285,Z285⟩,(R u85 Z1112 85),(R u108 Z2205 108),Z3375⟩,⟨Z501,(R Z1339 u122 122),(R u127 Z2418 127),Z3635⟩,⟨(R Z697 u16 16),(R u32 Z1561 32),Z2778,Z3900⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4023,(R u1 Z43 1),(R u1 Z43 1)⟩,Z999,(R u37 Z1969 37),Z3198⟩,⟨⟨Z372,Z4126,Z372,Z372⟩,(R u85 Z1167 85),(R u108 (R u100 Z2269 100) 108),Z3456⟩,⟨Z528,(R Z1393 u123 123),(R Z2537 u81 81),Z3722⟩,⟨Z754,(R u37 (R u1 Z1672 1) 37),(R Z2832 u63 63),Z3923⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4042,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1038 u116 116),(R Z2033 u36 36),(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨(R u1 Z411 1),Z4144,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1201,Z2340,Z3515⟩,⟨Z560,(R u21 Z1461 21),(R Z2619 u59 59),Z3792⟩,⟨Z883,Z1763,(R Z2881 u64 64),Z3943⟩⟩,⟨⟨⟨Z158,Z4061,Z158,Z158⟩,(R u21 Z1077 21),(R u108 Z2144 108),Z3322⟩,⟨⟨Z472,Z4165,Z472,Z472⟩,(R u121 Z1277 121),Z2373,Z3579⟩,⟨Z648,(R u32 Z1516 32),Z2660,Z3861⟩,⟨(R Z930 u81 81),(R u108 (R u100 Z1853 100) 108),(R u121 Z2939 121),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3999,(R u65 Z21 65),(R u65 Z21 65)⟩,Z972,(R u37 Z1914 37),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R Z298 u69 69),Z4100,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1131 21),(R u108 (R u100 Z2254 100) 108),Z3403⟩,⟨Z505,(R (R Z1362 u25 25) u28 28),(R u127 Z2425 127),Z3661⟩,⟨Z713,(R u127 Z1595 127),Z2793,Z3907⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4027,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1011 u28 28),(R u101 Z1995 101),(R Z3205 u122 122)⟩,⟨⟨Z381,Z4130,Z381,Z381⟩,(R u85 Z1171 85),(R u37 Z2285 37),Z3467⟩,⟨Z541,Z1428,Z2586,Z3756⟩,⟨Z773,(R u101 (R u65 Z1704 65) 101),(R u127 Z2840 127),Z3929⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4046,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1044 21),(R u100 Z2049 100),(R u127 Z3292 127)⟩,⟨⟨(R u65 Z441 65),Z4149,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1215,Z2344,Z3522⟩,⟨Z565,(R u85 Z1482 85),(R (R Z2641 u116 116) u123 123),Z3823⟩,⟨Z898,(R Z1788 u36 36),Z2887,Z3948⟩⟩,⟨⟨⟨Z175,Z4082,Z175,Z175⟩,(R u21 Z1083 21),Z2152,Z3327⟩,⟨Z477,Z1305,Z2379,Z3610⟩,⟨(R Z666 u69 69),Z1536,(R u37 (R u21 Z2716 21) 37),Z3866⟩,⟨Z936,(R (R u100 Z1867 100) u116 116),(R u121 Z2943 121),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4006,(R u65 Z32 65),(R u65 Z32 65)⟩,Z982,(R u101 Z1937 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z334,Z4117,Z334,Z334⟩,(R u21 Z1142 21),(R u108 (R u100 Z2258 100) 108),Z3433⟩,⟨Z515,(R (R Z1366 u28 28) u59 59),Z2430,Z3668⟩,⟨Z721,(R u127 Z1599 127),Z2798,Z3912⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4031,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1016,(R u101 Z1999 101),(R Z3210 u122 122)⟩,⟨⟨Z400,Z4135,Z400,Z400⟩,Z1189,(R u101 Z2310 101),Z3498⟩,⟨Z548,Z1435,(R Z2592 u122 122),Z3761⟩,⟨Z804,(R u100 Z1749 100),(R u127 Z2850 127),Z3933⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4052,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1060 85),(R u121 Z2096 121),(R u127 Z3298 127)⟩,⟨⟨Z455,Z4154,Z455,Z455⟩,Z1224,Z2358,Z3547⟩,⟨(R u108 Z595 108),Z1500,(R Z2646 u123 123),Z3828⟩,⟨Z920,(R u100 Z1799 100),Z2900,Z3953⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4086,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1103 85),Z2170,Z3338⟩,⟨Z486,Z1322,Z2387,Z3615⟩,⟨Z688,Z1546,(R u101 (R u85 Z2746 85) 101),Z3875⟩,⟨Z946,(R u101 Z1891 101),(R u58 (R u57 Z2948 57) 58),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4017,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z988 u81 81),Z1958,Z3178⟩,⟨⟨(R Z347 u69 69),Z4121,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1156 85),(R u108 (R u100 Z2263 100) 108),Z3439⟩,⟨Z519,(R Z1389 u123 123),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3694⟩,⟨(R Z747 u16 16),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2806,Z3918⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4037,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1029,Z2019,(R u127 Z3252 127)⟩,⟨⟨Z404,Z4139,Z404,Z404⟩,(R u32 Z1196 32),Z2329,Z3508⟩,⟨Z555,(R Z1443 u96 96),Z2613,Z3784⟩,⟨(R Z826 u96 96),(R u100 Z1754 100),Z2859,Z3937⟩⟩,⟨⟨⟨Z141,Z4057,Z141,Z141⟩,(R u85 Z1068 85),(R u121 Z2109 121),Z3317⟩,⟨⟨Z463,Z4158,Z463,Z463⟩,(R u121 Z1265 121),Z2367,Z3572⟩,⟨(R Z642 u5 5),(R u32 Z1511 32),Z2652,Z3854⟩,⟨Z925,Z1811,(R Z2908 u116 116),Z3958⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4090,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1107 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3352⟩,⟨Z495,Z1331,(R Z2408 u63 63),Z3619⟩,⟨(R Z692 u16 16),(R u32 Z1554 32),Z2766,Z3895⟩,⟨Z957,(R u101 Z1898 101),(R u58 (R u57 Z2952 57) 58),Z3979⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
