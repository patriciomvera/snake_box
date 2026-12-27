import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2751536 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125358687682646) (lf 57349) (lf 57349)) (lf 1368103) (lf 14564253833) (lf 17248919761)) (node (lf 11342585993) (lf 7449485359) (lf 14295916691) (lf 8523833403)) (node (lf 99516339626131) (lf 104465551376534) (lf 68725718556749) (lf 3326223)) (node (lf 51129237020685) (lf 8523358271) (lf 9076843046387410583718) (lf 3309933))) (node (node (node (lf 9463472261) (lf 139653412798566) (lf 9463472261) (lf 9463472261)) (lf 26940786663461) (lf 1794253) (lf 2023669)) (node (lf 113261375774854) (lf 26941189333009) (lf 9003002018649834406036) (lf 563017030879117372)) (node (lf 1237015) (lf 12819341499) (lf 1826911) (lf 3309863)) (node (lf 4228079639) (lf 35738289143856) (lf 136904835915945) (lf 105563317338136))) (node (node (lf 4765048839) (lf 8560081976655523119240) (lf 13758931085) (lf 16980582645)) (node (lf 3422724115) (lf 12953460905) (lf 9076798002144061571222) (lf 69826371108926)) (node (lf 1253401) (lf 68723839311917) (lf 194620404039779) (lf 3326269)) (node (lf 88521223381137) (lf 1613893) (lf 1639370194458083372) (lf 138548935098396))) (node (node (lf 9739988966106397196292) (lf 7315234853) (lf 16040845519) (lf 2089207)) (node (lf 46732801122323) (lf 33538661834773) (lf 8255152219) (lf 3162371)) (node (lf 972865490711117960) (lf 106115557138589) (lf 9003056068993060733092) (lf 3293515)) (node (lf 10773348923201055662084) (lf 56630687883271) (lf 17114718439) (lf 139650057355316)))) (node (node (node (node (lf 1106053) (lf 139652339056726) (lf 1106053) (lf 1106053)) (lf 1324083581899038726) (lf 14564335753) (lf 1153052362330144944)) (node (lf 95117487743109) (lf 7449600047) (lf 1744981) (lf 16980599003)) (node (lf 99516339658901) (lf 135252682260630) (lf 12839352759550854397980) (lf 3293461)) (node (lf 88521223348365) (lf 12953575611) (lf 66527500755045) (lf 3285391))) (node (node (lf 11074117765) (lf 57727649128485) (lf 5436448837) (lf 2007219)) (node (lf 26940249612297) (lf 35737416605713) (lf 1761367) (lf 139104664527037)) (node (lf 5838675991) (lf 16845889723) (lf 69825364418639) (lf 3244331)) (node (lf 1318945) (lf 35738154827808) (lf 15638241449) (lf 125354526933016))) (node (node (lf 10134610055) (lf 385069) (lf 1695823) (lf 16980549861)) (node (lf 10134659219) (lf 3959857203) (lf 14564384981) (lf 9445881521099733975230)) (node (lf 13745371906056) (lf 68723570810909) (lf 59930162520133) (lf 3227973)) (node (lf 88521156264080) (lf 1459221259950268420) (lf 15906676909) (lf 117659019165736))) (node (node (lf 9731907719) (lf 12685025453) (lf 14027448465) (lf 2039929)) (node (lf 29138736029701) (lf 32988906012692) (lf 4501428942933745877018) (lf 3252619)) (node (lf 6107389979) (lf 139101174472861) (lf 61029942616135) (lf 3195229)) (node (lf 125905692598437) (lf 15503843527) (lf 17114718383) (lf 125357211287616)))) (node (node (node (node (lf 1089541) (lf 2064508) (lf 1089541) (lf 1089541)) (lf 127005338443943) (lf 1044953874094915720) (lf 1153051262549885104)) (node (lf 918828891648401540) (lf 16040468655) (lf 46734747664404) (lf 2072701)) (node (lf 117110136316053) (lf 4094124083) (lf 139103053766813) (lf 3326241)) (node (lf 8117414157133615939732) (lf 140200686117039) (lf 15638257893) (lf 3219847))) (node (node (lf 7231862348606289805445) (lf 468400752277356552) (lf 5167947789) (lf 2023603)) (node (lf 2951695242168969035784) (lf 106114751783081) (lf 47834259308566) (lf 9445872513900345000124)) (node (lf 10268893331) (lf 35738222026781) (lf 140202699612375) (lf 3211569)) (node (lf 2214797329) (lf 106115557105825) (lf 2040041) (lf 139648178307096))) (node (node (lf 13355901063) (lf 1532077) (lf 5302181903) (lf 16443547829)) (node (lf 10403111059) (lf 1482931) (lf 14564384921) (lf 17249067261)) (node (lf 119307280507029) (lf 95509714816837451367415836) (lf 486445941139456068) (lf 3211591)) (node (lf 29140078370853) (lf 14295801989) (lf 139104127590605) (lf 138549740404776))) (node (node (lf 84122371432581) (lf 15906218149) (lf 1712273) (lf 1121531563521933528)) (node (lf 46732801187861) (lf 1098981675319574692) (lf 14967070931) (lf 3350935)) (node (lf 102265051635858) (lf 139100905906333) (lf 495453140528414790) (lf 3318163)) (node (lf 99517413499013) (lf 15503777927) (lf 1144045712428351662) (lf 139650862661696)))) (node (node (node (node (lf 4630618117) (lf 138553766936676) (lf 4630618117) (lf 4630618117)) (lf 15503581351) (lf 745549) (lf 811091)) (node (lf 9961593105863934074886) (lf 16040583343) (lf 121510330671253) (lf 68726792364093)) (node (lf 117110136283269) (lf 8254906427) (lf 139103053652125) (lf 3309861)) (node (lf 4228128791) (lf 1581121) (lf 16712016103) (lf 139647641436176))) (node (node (lf 4764803079) (lf 97318121808009) (lf 14832771277) (lf 1859795)) (node (lf 7674638256168252850312) (lf 106114751766697) (lf 135804653068487) (lf 2089087)) (node (lf 14429659287) (lf 35738221977645) (lf 139652943790286) (lf 3178813)) (node (lf 35736342732825) (lf 1153027620231151776) (lf 1941613) (lf 117658213859356))) (node (node (lf 22541666164743) (lf 3288703013) (lf 16040730831) (lf 16712130775)) (node (lf 15944596496403) (lf 1466515) (lf 136903762026649) (lf 17249050873)) (node (lf 7969714099905612644488) (lf 103916399665309) (lf 130307497435301) (lf 3162443)) (node (lf 55528088969221) (lf 125908377182341) (lf 69826438291535) (lf 117659824472116))) (node (node (lf 10268778629) (lf 1433647) (lf 6107619411) (lf 8523849851)) (node (lf 83418980840616371454885892) (lf 1098981675319459988) (lf 1810525) (lf 3326217)) (node (lf 51129237069845) (lf 4362592315) (lf 128108608413863) (lf 3342691)) (node (lf 810742502202318980) (lf 14564253893) (lf 17248936145) (lf 136353669906516))))) (node (node (node (node (node (lf 155653) (lf 126458199326806) (lf 155653) (lf 155653)) (lf 25841275035655) (lf 14564335813) (lf 15906513073)) (node (lf 11342651529) (lf 4228243495) (lf 14698602707) (lf 8255135803)) (node (lf 117108525670547) (lf 135252682358950) (lf 51132995575837) (lf 3178773)) (node (lf 51131384569877) (lf 8523341883) (lf 9076870068535266164902) (lf 3342701))) (node (node (node (lf 10000343173) (lf 138555109113976) (lf 10000343173) (lf 10000343173)) (lf 22542605918217) (lf 1794255) (lf 2056437)) (node (lf 9346855575561) (lf 35737416622097) (lf 9002984002601856041108) (lf 68726725247036)) (node (lf 1677910035) (lf 12685107379) (lf 69825364451415) (lf 3326247)) (node (lf 4228046863) (lf 35738289143840) (lf 15638257833) (lf 116558433779736))) (node (node (lf 10134560903) (lf 1044928033423917192) (lf 15906611405) (lf 16712114405)) (node (lf 3422740499) (lf 11879653521) (lf 9076770979996205891734) (lf 572024230268092478)) (node (lf 13745439023113) (lf 68723839311901) (lf 15504023779) (lf 3244351)) (node (lf 106113677893785) (lf 55531042086981) (lf 1639378441399271468) (lf 139648446742556))) (node (node (lf 9740061023700435124228) (lf 7315365933) (lf 16040714383) (lf 16577781975)) (node (lf 15944596496389) (lf 29140480991253) (lf 6241869851) (lf 3187075)) (node (lf 1946378259) (lf 139101174472885) (lf 9003074083391570215076) (lf 3342667)) (node (lf 10773348927599370608644) (lf 1468220762757849094) (lf 16040911055) (lf 116561118134336)))) (node (node (node (node (lf 1204357) (lf 1867876) (lf 1204357) (lf 1204357)) (lf 1324114368627269638) (lf 1044953874766020804) (lf 1071986469257216176)) (node (lf 95118293082253) (lf 4058562945784431820814) (lf 51132995510293) (lf 16980598971)) (node (lf 117108525703317) (lf 1107989973884518550) (lf 12839492372788972978204) (lf 3244315)) (node (lf 121506840682645) (lf 140200686117051) (lf 57731273498665) (lf 3342703))) (node (node (lf 11074183301) (lf 468400752277372964) (lf 6241787981) (lf 2056439)) (node (lf 2951623176328392572936) (lf 35737416572945) (lf 52232641372183) (lf 139104127525053)) (node (lf 47830433718279) (lf 9224227824150620029082) (lf 6376054863) (lf 3260715)) (node (lf 2214830105) (lf 106115691421857) (lf 16712016101) (lf 126454038577176))) (node (node (lf 11208351879) (lf 483375) (lf 5436465223) (lf 16980549845)) (node (lf 10403094675) (lf 3557187603) (lf 136903762043093) (lf 9445881521099197104318)) (node (lf 17593863946248) (lf 68723570745373) (lf 59930162520101) (lf 3260741)) (node (lf 105563922071704) (lf 14295867589) (lf 16980484301) (lf 1376296))) (node (node (lf 92919001325703) (lf 15906250925) (lf 1712333) (lf 9445854497302812360920)) (node (lf 46730922074117) (lf 29140413874196) (lf 14967087323) (lf 3260675)) (node (lf 10404369013426366930962) (lf 103915996946589) (lf 61029808365639) (lf 3277149)) (node (lf 99517145063557) (lf 13893165191) (lf 16040714415) (lf 126456722931776)))) (node (node (node (node (lf 1409359877) (lf 2080894) (lf 1409359877) (lf 1409359877)) (lf 11342766215) (lf 1044953874766020744) (lf 1007715)) (node (lf 918828892453707908) (lf 12819226791) (lf 50583239688212) (lf 68727732019293)) (node (lf 99516339626117) (lf 4094124059) (lf 139103053717709) (lf 3178789)) (node (lf 8117414157133615890572) (lf 17114325179) (lf 136904835916005) (lf 3309947))) (node (node (lf 1105927) (lf 97318121824421) (lf 7315628109) (lf 2056419)) (node (lf 6493974569610265067656) (lf 97318524493969) (lf 51682885550102) (lf 9445872513899808129212)) (node (lf 118207768879251) (lf 68723839311931) (lf 140202699579599) (lf 3244337)) (node (lf 4362346521) (lf 141300197728417) (lf 16712016041) (lf 98966515908636))) (node (node (lf 13356032135) (lf 1532079) (lf 7449862223) (lf 16443416757)) (node (lf 14161207443) (lf 12550840499) (lf 136903762043033) (lf 141304359002305)) (node (lf 119307817394327) (lf 106115557187765) (lf 486445941139456036) (lf 3227975)) (node (lf 55528357437477) (lf 15369543813) (lf 139104127590573) (lf 139649252048936))) (node (node (lf 92918464454789) (lf 15906349229) (lf 1728595) (lf 1153058410315186392)) (node (lf 46732801122309) (lf 1098981675319574676) (lf 16846151899) (lf 3178761)) (node (lf 119859250946194) (lf 7084401006900703232156) (lf 495453140528414758) (lf 3162467)) (node (lf 125906229502117) (lf 127008023109831) (lf 17248936173) (lf 1736788)))) (node (node (node (node (lf 2483200005) (lf 139653278580836) (lf 2483200005) (lf 2483200005)) (lf 15503515783) (lf 745551) (lf 811059)) (node (lf 113809185431687) (lf 8781505959783715618958) (lf 134704470204565) (lf 68727664902236)) (node (lf 6641530511650192507012) (lf 3959840795) (lf 1135028616763703500) (lf 3326245)) (node (lf 6375612439) (lf 35738356260913) (lf 1908967) (lf 85772107743256))) (node (node (lf 4764852231) (lf 128104447385737) (lf 15906513101) (lf 1859763)) (node (lf 7674638256168252833928) (lf 97318390276241) (lf 122609976533143) (lf 69827176546398)) (node (lf 14429642899) (lf 35738221977629) (lf 139652943757518) (lf 3195197)) (node (lf 35736342732817) (lf 9445602264933595480224) (lf 68726792429645) (lf 1277980))) (node (node (lf 13745036271621) (lf 4094042157) (lf 14027448463) (lf 2040055)) (node (lf 29138736029715) (lf 12550824083) (lf 16711884953) (lf 141304224751809)) (node (lf 972865490711134356) (lf 139100906021045) (lf 9003074085041039229124) (lf 3195211)) (node (lf 55528894341157) (lf 1026937276964839556) (lf 69826438291503) (lf 1474612))) (node (node (lf 11342520453) (lf 3288719399) (lf 5839151123) (lf 8389615707)) (node (lf 86321931657363) (lf 12819161239) (lf 68725718605909) (lf 3244301)) (node (lf 33537319477269) (lf 69823350956091) (lf 131407143297191) (lf 3178861)) (node (lf 1026915284316102788) (lf 13356277897) (lf 17248936113) (lf 138552693194836))))) (node (node (node (node (node (lf 155655) (lf 136353804124246) (lf 155655) (lf 155655)) (lf 56628003282983) (lf 15638143173) (lf 17248690353)) (node (lf 9887797121271134789636) (lf 3154436111) (lf 14430134419) (lf 13946306041455445753914)) (node (lf 117110136283283) (lf 135252682358934) (lf 68725718556701) (lf 3227925)) (node (lf 2213753419977885646860) (lf 8523341871) (lf 9076870067985174806694) (lf 3211631))) (node (node (node (lf 11074084997) (lf 139654620758136) (lf 11074084997) (lf 11074084997)) (lf 26940786663433) (lf 14631420108) (lf 2007267)) (node (lf 26939175854089) (lf 35737416605737) (lf 9003002017000365523092) (lf 139105067180221)) (node (lf 47830433718291) (lf 16845873339) (lf 6376087639) (lf 3162411)) (node (lf 279240770828025870) (lf 292768064666468384) (lf 16712016101) (lf 117657945423896))) (node (node (lf 11208302727) (lf 1044931881915957384) (lf 15906480269) (lf 16712114389)) (node (lf 5570224147) (lf 12953460881) (lf 9076798002144061472918) (lf 9445881521099734106334)) (node (lf 18143619751945) (lf 33538661785629) (lf 15436906723) (lf 3350935)) (node (lf 106113677893777) (lf 55531042021381) (lf 16980484325) (lf 105564391079976))) (node (node (lf 84122371432583) (lf 3984766962290204639244) (lf 184723389923404) (lf 2023655)) (node (lf 29139004497941) (lf 33538661720085) (lf 6376087635) (lf 3195139)) (node (lf 3959660571) (lf 106115557073053) (lf 9003074085041038983332) (lf 3342673)) (node (lf 99517413531813) (lf 1468229558850871302) (lf 16040911023) (lf 117660629778496)))) (node (node (node (node (lf 1204359) (lf 1884262) (lf 1204359) (lf 1204359)) (lf 11745435815) (lf 972891882010476680) (lf 1153052362329948336)) (node (lf 112710479126669) (lf 11879702695) (lf 50583239802948) (lf 17114816731)) (node (lf 99516071190661) (lf 1531963) (lf 139103053766869) (lf 3326235)) (node (lf 121506840682637) (lf 12953575599) (lf 66527500754985) (lf 3252619))) (node (node (lf 13221666949) (lf 468396903785332744) (lf 6241755205) (lf 2023651)) (node (lf 2951695233922430500872) (lf 11215841098488869093392) (lf 51682885648454) (lf 9445872513900345131228)) (node (lf 5838659603) (lf 1548349) (lf 8523604055) (lf 3309867)) (node (lf 2214830097) (lf 106115691323553) (lf 136904835899561) (lf 136349643374616))) (node (node (lf 13355835527) (lf 163831125229612) (lf 6375989319) (lf 16980549813)) (node (lf 12013707411) (lf 3959840787) (lf 119311441764505) (lf 9445881518900173848766)) (node (lf 17593863929864) (lf 95507501207548606221221916) (lf 55531981545509) (lf 3293509)) (node (lf 105563922071696) (lf 15369609413) (lf 16980484269) (lf 125355600674856))) (node (node (lf 10268778631) (lf 12684992677) (lf 14027432081) (lf 1153058410315284712)) (node (lf 46732801155093) (lf 32988905898004) (lf 16846135515) (lf 3293443)) (node (lf 102814874558611) (lf 139100905971885) (lf 56631493189671) (lf 3293533)) (node (lf 125906229469349) (lf 15503909063) (lf 140203773452495) (lf 136352327729216)))) (node (node (node (node (lf 2483101701) (lf 126459138850916) (lf 2483101701) (lf 2483101701)) (lf 15503532199) (lf 1044953874766004360) (lf 1007699)) (node (lf 3154255887) (lf 11745419407) (lf 119311307530389) (lf 68727732019261)) (node (lf 117108525670533) (lf 8254890043) (lf 121510330736797) (lf 3227941)) (node (lf 2214813719) (lf 17114325167) (lf 15638257893) (lf 3342715))) (node (node (lf 1543577607) (lf 92919941079177) (lf 6241755149) (lf 2056403)) (node (lf 7674638247921714299016) (lf 11879702697) (lf 122610110881943) (lf 9335178535360133824700)) (node (lf 10268893319) (lf 68723570860085) (lf 122610177982670) (lf 3227955)) (node (lf 4362346513) (lf 869299194305052832) (lf 1908905) (lf 105563585773596))) (node (node (lf 1122313) (lf 12483674284) (lf 14027448519) (lf 17114800375)) (node (lf 7748434236364146507923) (lf 12148170899) (lf 16711885013) (lf 17249067257)) (node (lf 88520954912905) (lf 106115557187741) (lf 468429893160960036) (lf 3293511)) (node (lf 29139809902597) (lf 125908377247941) (lf 1135037413527748780) (lf 105565196386356))) (node (node (lf 9731907717) (lf 15906218125) (lf 5839167571) (lf 1153058410180968664)) (node (lf 83417800140907063963435012) (lf 1098977826827436180) (lf 14967070875) (lf 3211529)) (node (lf 1286173) (lf 9298023808194401632412) (lf 468430992672604198) (lf 3228003)) (node (lf 125905692565637) (lf 127008023044231) (lf 16040960209) (lf 125358553464916)))) (node (node (node (node (lf 4630683653) (lf 136354877866086) (lf 4630683653) (lf 4630683653)) (lf 1035923583082487942) (lf 181425459019852) (lf 679987)) (node (lf 113811198713999) (lf 1450033) (lf 9003002018649834406084) (lf 68727664902204)) (node (lf 7822122132367603810436) (lf 8254873627) (lf 995415378645057692) (lf 3211559)) (node (lf 6375858209) (lf 35738221944865) (lf 15638257833) (lf 92369177608216))) (node (node (lf 2617434119) (lf 792726454291169416) (lf 14832738501) (lf 1728691)) (node (lf 1204243) (lf 11879686313) (lf 9076798002144061571270) (lf 69827176546366)) (node (lf 14429642887) (lf 68723839311925) (lf 1859683) (lf 3244349)) (node (lf 35736342700049) (lf 1153027620231053472) (lf 68726792429613) (lf 126454307012636))) (node (node (lf 22541666164741) (lf 7315267629) (lf 14966972615) (lf 17114783975)) (node (lf 46730922074131) (lf 1482805) (lf 1117012018962530456) (lf 17249050817)) (node (lf 972861642219094152) (lf 139100906021021) (lf 9003074085041039229092) (lf 3244363)) (node (lf 55528894275589) (lf 1630279) (lf 1648378493358686254) (lf 126455917625396))) (node (node (lf 92919001391241) (lf 4228259887) (lf 14430150867) (lf 8389615675)) (node (lf 99516071190675) (lf 16577454231) (lf 51133398294557) (lf 3244303)) (node (lf 51129505521685) (lf 4362592303) (lf 9076870068535266394310) (lf 3195245)) (node (lf 1026919682362613892) (lf 14564335815) (lf 16040730801) (lf 139652204838996))))) (node (node (node (node (node (lf 141838207991812) (lf 138552827412566) (lf 141838207991812) (lf 141838207991812)) (lf 56627600613383) (lf 14564237449) (lf 1153052362330144976)) (node (lf 86321394720901) (lf 7449468967) (lf 14698569875) (lf 17114833147)) (node (lf 86321931657349) (lf 135251876954262) (lf 68725718491165) (lf 3277077)) (node (lf 121506840682651) (lf 11732696719620923932718) (lf 1908841) (lf 3244399))) (node (node (node (lf 10000375941) (lf 139654889193596) (lf 10000375941) (lf 10000375941)) (lf 26940786647049) (lf 1679437) (lf 2007251)) (node (lf 18143082815497) (lf 26941055115281) (lf 9003002018649834291348) (lf 141304224522429)) (node (lf 1677910023) (lf 12819325083) (lf 8523604059) (lf 3195179)) (node (lf 423372451980984334) (lf 35738289045536) (lf 1908965) (lf 1245208))) (node (node (lf 13355786375) (lf 1044931881915941000) (lf 8707854109071898083468) (lf 16712114357)) (node (lf 3025491222364862709779) (lf 1466419) (lf 9076798001593970114710) (lf 9445881521099734106302)) (node (lf 17593863946260) (lf 68723570810925) (lf 1876069) (lf 3178821)) (node (lf 106113677861009) (lf 1459212463857246212) (lf 15906676941) (lf 116559507521576))) (node (node (lf 92918464454791) (lf 11879686309) (lf 1712335) (lf 2023639)) (node (lf 46731190542357) (lf 32988906012708) (lf 8255168603) (lf 3227907)) (node (lf 6107144219) (lf 139101174472877) (lf 1892455) (lf 3178845)) (node (lf 95119098552453) (lf 14430101703) (lf 17114718415) (lf 1572928)))) (node (node (node (node (lf 9798992004) (lf 2031736) (lf 9798992004) (lf 9798992004)) (lf 96218610196615) (lf 1044949476048404616) (lf 1153052362061512880)) (node (lf 918820095555379332) (lf 12819243183) (lf 50583239802900) (lf 17114816699)) (node (lf 117108257235077) (lf 4228358203) (lf 121510733455517) (lf 3244321)) (node (lf 6936696433977169445004) (lf 17114341567) (lf 66527500738601) (lf 3187075))) (node (node (lf 13221798021) (lf 468400752277372936) (lf 7315497029) (lf 2023635)) (node (lf 2951695242168969052172) (lf 11215908654132681342992) (lf 51682885648406) (lf 9445872513900345131196)) (node (lf 5838659591) (lf 35738222026805) (lf 8523604047) (lf 3326251)) (node (lf 4362346525) (lf 141300197744801) (lf 15638241449) (lf 138548666662936))) (node (node (lf 11208417415) (lf 1433773) (lf 7449731143) (lf 16443547861)) (node (lf 14161191059) (lf 1378133375302656018) (lf 16711885015) (lf 9408965512754617893054)) (node (lf 88520954929301) (lf 95509714830349899919622172) (lf 59930162274341) (lf 3342661)) (node (lf 1351717) (lf 15369674949) (lf 15906480301) (lf 126455112319016))) (node (node (lf 11342520455) (lf 11611185293) (lf 14027432081) (lf 1153058410315284696)) (node (lf 46731190509573) (lf 846776247694688404) (lf 14832853147) (lf 3326211)) (node (lf 120407060603027) (lf 139100905971869) (lf 61029808136231) (lf 3342685)) (node (lf 125905424130181) (lf 14430036103) (lf 140203773452463) (lf 138551351017536)))) (node (node (node (node (lf 4630585349) (lf 136354743648356) (lf 4630585349) (lf 4630585349)) (lf 11745419399) (lf 647245) (lf 1007667)) (node (lf 3154239495) (lf 16040452263) (lf 121510599237781) (lf 68727731888189)) (node (lf 117110136348821) (lf 4228341811) (lf 139103053717661) (lf 3260709)) (node (lf 2214780943) (lf 1144019871287689390) (lf 128108608659625) (lf 1179664))) (node (node (lf 2617319431) (lf 128104447402149) (lf 14027432133) (lf 2056371)) (node (lf 7674638256168252850316) (lf 12953460911) (lf 119311441649815) (lf 9445872510601273245884)) (node (lf 118207768879239) (lf 68723570860061) (lf 139652943790294) (lf 3309875)) (node (lf 18143888220177) (lf 1153027620231151792) (lf 16712016041) (lf 116558702215196))) (node (node (lf 13745036271623) (lf 1417261) (lf 14966989007) (lf 16712130791)) (node (lf 1220629) (lf 1532083) (lf 14564368537) (lf 17249067201)) (node (lf 720660063086346376) (lf 139101174472891) (lf 486445941139210276) (lf 3342663)) (node (lf 55528894308389) (lf 117111747289221) (lf 1957999) (lf 116560312827956))) (node (node (lf 92919001325701) (lf 8707709976289488437388) (lf 5704933395) (lf 2056315)) (node (lf 83418980840614172431630340) (lf 9002857884217955877012) (lf 9224371956933029675162) (lf 3227913)) (node (lf 33537051025429) (lf 1564735) (lf 495453140528185382) (lf 3309923)) (node (lf 125906229436549) (lf 1035945575865442438) (lf 16040960177) (lf 126458065109076)))) (node (node (node (node (lf 4630814725) (lf 138553901154406) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 1695949) (lf 67076786634802)) (node (lf 113259362508934) (lf 35737416622121) (lf 8117540287063797563540) (lf 68727664771132)) (node (lf 7822230220957683957892) (lf 4501284810151336230938) (lf 1135028616763637916) (lf 3227943)) (node (lf 1812127759) (lf 292768064666468384) (lf 16712016103) (lf 98966247473176))) (node (node (lf 4764917767) (lf 1044931881915957412) (lf 15906480325) (lf 9224480056518695862450)) (node (lf 1543675923) (lf 12953460909) (lf 8191327264458147414166) (lf 69827176415294)) (node (lf 963853893275631750) (lf 35738221912093) (lf 6913040483) (lf 3277117)) (node (lf 10625612834976674545680) (lf 1153027620096835744) (lf 1639378441399468108) (lf 136349911810076))) (node (node (lf 22541666230281) (lf 4094009381) (lf 16040714439) (lf 17114783959)) (node (lf 46731190509587) (lf 33538661834789) (lf 6376104027) (lf 17249018049)) (node (lf 972865490711134344) (lf 106115557138605) (lf 8707908163813707907236) (lf 3260747)) (node (lf 10773132750418941878276) (lf 56630687948871) (lf 1648386740299874350) (lf 138550545711156))) (node (node (lf 10268844169) (lf 3288719375) (lf 14698586323) (lf 8523833435)) (node (lf 117108257235091) (lf 16577257623) (lf 68725718605853) (lf 3293455)) (node (lf 51131384602653) (lf 69823350956079) (lf 9076870068535266394278) (lf 3244397)) (node (lf 1026919682631049348) (lf 14027382921) (lf 15906709681) (lf 1753174))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc0618086310611 0xbbe177862905f1 0xbe608981f106d6 0x1afa184c2d10609) (w 0x11d425748298cf2 0x9b4137818e9057 0x1a6c30a848c905b 0xe2c1c88254905f)) (q (w 0x20c630a86be8717 0x1ace35b86230d65 0x12f235bc0ed05d1 0xc2a419c65f0a66) (w 0x9541ca86c7052e 0x20d6359835d06e2 0x157e2af86250ac9 0x1596318863b0afd))) (q (q (w 0x1094049809b0169 0x32e06581708127 0x127a0b8c61d095d 0x128224fc4a70c4e) (w 0x129e32586ad0c6a 0x20de32586870d59 0x1a7a41cc475091d 0x18bc262483b8cf2)) (q (w 0xf4425144bf897e 0xba241ec119098b 0x17143fa483f81ca 0x14fc2b847fb8ff6) (w 0x136c26b87f89083 0x1eb426a87a29087 0x136c40748439086 0x1b4c35848458f4e)))) (q (q (q (w 0x44425048478d0e 0x19d431086729093 0xd8c32688468ce7 0x212e26b87f28ceb) (w 0x19ca426c4d10ffd 0x17142ad45b78b6e 0x16bc2ad484f879e 0x214e1f684c290a3)) (q (w 0x127242ac6150d75 0x1a1c35748578796 0x2126329884890b3 0x19ca42dc5891015) (w 0x79412a485d8b62 0x1ecc08887b690bf 0x218631882f28f6f 0x127a431c2b904a9))) (q (q (w 0xb041df48658796 0x21a632d867090cf 0x1d82435c5c50d65 0x93420e872d0ee2) (w 0x21be2f4825490db 0x414438c2d505e5 0x21d616083b690e7 0xbba43bc3ef001d)) (q (w 0x17a4304487983ca 0x19341b186b090f7 0x934378872e90fb 0x19c431384c28e5f) (w 0xc1243fc65907de 0x220e1c788818cc2 0x1552442c2130601 0x193435848878c36))))) (q (q (q (q (w 0x1a2c12a488986de 0x22361bb83a69117 0x1edc084810b0fad 0x145c32584a08f6f) (w 0x224616882f2911f 0x10de20884370825 0x1aca449c26704a9 0x127a44ac5190b96)) (q (w 0x225e1e585150206 0x160a44cc2d9001d 0x227610a889b8cca 0xc0244fc36f05e5) (w 0xe4c12a48a1841a 0x229616082469147 0x1aca453c1c30fcd 0x11d424848a98b72))) (q (q (w 0x18bc31e83069157 0x22be3308306915b 0x932458c61d0921 0x2264183472d8e5a) (w 0x226610a866507e2 0x20d4459c6290d59 0x121c0b784f6906b 0xae40f2824682df)) (q (w 0x22de41884ae916b 0x182245cc667060d 0x22ee2da824704e2 0x227e168864d113d) (w 0x4d445ec131001d 0x16d41608244917f 0x70c1b483be9183 0x2316276863e9187)))) (q (q (q (w 0x562432c51510c9 0x13e434f48c780fe 0x232e08381609193 0x1052466c3cf0ac1) (w 0x19c2467c3cb08d6 0xba2468c64509aa 0x1b5433548d38c3a 0x235e1c083a691ab)) (q (w 0x1b9a46cc6870d89 0x1c39488db8f1a 0xd6c1b6825491bb 0x1c46d875c86b7) (w 0x1e343ae48db883a 0x2386309855291bf 0x156a471c2d105e9 0xdc412a45d18ba2))) (q (q (w 0x75c2aa435d86ba 0x1bbe37886ee91cb 0x1bc624686190aa1 0x21c2473c2d70c7d) (w 0x75c11548718202 0x23ae16b825491d3 0x18fa476c113113d 0x3c424748ef8d12)) (q (w 0x23ce323866c91e3 0xee247ac33d0d3d 0x173c21248f78712 0x23e6307860908aa) (w 0x954307826b0c0d 0x188c363839307fa 0x195c10c866d0ce6 0x19aa1fec57b0af2)))))) (q (q (q (q (q (w 0x9522bcc6450996 0xcf41d4457b8d1e 0x23f62dc869c91f7 0x1a6a3d9c0e70f65) (w 0x185424748ff8b72 0x1ba437380069203 0x1ba630e848e8dcf 0xeda481c6430ab5)) (q (w 0xbaa482c293051a 0x10ec2ea46e98dd2 0x51a483c6090c1e 0x10bc34d49098242) (w 0x86447583049217 0x243e16882f0921b 0x932488c21104a9 0x7cc48748dd91ba))) (q (q (w 0x3b430b82e89227 0x93247ac8f5067a 0x1d7420e47298e52 0x24561a982548ebb) (w 0xd661b5835904a9 0x123430ac6150d3d 0x24662e2855c922f 0xbca48dc8b105d5)) (q (w 0x9b4179491d8056 0x248607682ea923f 0x9da3d9c0ed0f65 0x174c2ae49238116) (w 0x249636c866c8ba7 0x1a493c6170d7d 0x51a370c6e30dc2 0xe3c36346e38252)))) (q (q (q (w 0x24ae09084b29253 0x51a496c2d70655 0x1a1c363492f81ae 0x24ce0d486e29263) (w 0x53249ac3d90ac1 0xcf447e493781d2 0x24e604580b691fb 0xba449dc6170d3d)) (q (w 0x24fe2658670927b 0xbb24a0c3d9093d 0xa74305494383ae 0x120416c863e928b) (w 0x25260b68396928f 0x252e26c86450ce1 0x12824a6c4d30ce1 0x3c4174494f8a2e))) (q (q (w 0x254e23e84c092a3 0x2452059c2950165 0x9b41ba491586be 0xff61fe881292ab) (w 0x128a4abc3c1093d 0x6e41d4495988fa 0x1b54409495b8686 0xe0435f43fd87fa)) (q (w 0x141434f495d8a5a 0x258630d855292bf 0x141441c496385d6 0x18224b3c0f112cb) (w 0x24fa4b4c60f0876 0xa54050493f8c8a 0x25ae2d886708143 0x19b24b6c0e712c9))))) (q (q (q (q (w 0xadc1de496f8b4a 0x25ce282848e92e3 0x59e0b2816710d9 0x25d61278251072d) (w 0x2e0058009027d 0x9524bbc6290605 0xc841ba49798bde 0x247648e890e92f7)) (q (w 0x4ec007497d85a2 0xd541b2825492ff 0x260615f825486ab 0x19c24c1c2bf077d) (w 0x19e44af49858b56 0xb4c0fd82f092bf 0x14c183498784a2 0x176c436498980a2))) (q (q (w 0x1664339498b8bb2 0x167e2cf8670931b 0xc144c482930439 0x263e09c84c3060e) (w 0x4340b0802505e9 0xefc1c683549323 0xd5447b4993877a 0x264c15f82b704aa)) (q (w 0x265615b891491ef 0x8724c1c35f1305 0xc0c182828d026a 0x175c1ee8584932f) (w 0x57c011815a9333 0x267627c849e9337 0x25524cfc6430ce1 0x255617a82f30642)))) (q (q (q (w 0x1ac44d0c63705e5 0x123424884f901ae 0xe241c689809347 0xc0a4c0c3b9077e) (w 0xe3c18149a58432 0xf042aa49a78cc2 0x8c01282ee9353 0x26b62eb857c9357)) (q (w 0x20a24d7c5c50d5d 0xa3c44949b18a5a 0x26ce08884a29127 0x25c24dac52d1055) (w 0x18ec17849b78716 0x178436249b98c4a 0x1bbe37780069377 0x24a631186211251))) (q (q (w 0x24524dec21b060d 0x26fe1df83bd071a 0x8724e0c321072d 0x1b1c18185e90bc2) (w 0xe5445149c38cc2 0x19440fb82f49147 0x271e2eb86c6938b 0x1b1c4e4c2970605)) (q (w 0x272e3308687072a 0xb441848293060d 0x18ac3458255139b 0x274629f8572939f) (w 0xc224d2c6651349 0x27344e049d38cca 0x247c17a49d58612 0x8041bb8300923f))))))) (q (q (q (q (q (q (w 0x27661a1895e93af 0xc224edc3770605 0x14fc2ba49dd9146 0x278633c895c93bf) (w 0x275616889d505e5 0xc224eec66113b9 0xd6a4f1c38f0cc2 0x1b1a4e5c2d11396)) (q (w 0xf3c0fd49e58af6 0x27a617a84a313cf 0x25c24f5c04f0605 0xd9c1ab8255071a) (w 0xd9c1ab825492e3 0x26b61ee89ac93db 0x1b1a4f7c0f112e5 0x19e435e49f18c6e))) (q (q (w 0x1b242f4857a93e7 0x237c3a449f58d9a 0x260246fc3c9083a 0x158a4cac9bf132a) (w 0x1b324dfc6ad0c66 0x7ea365c6cb0c56 0x282366c02904de 0x196c18440a18096)) (q (w 0x15e632c857893ef 0x23ca471c64711c5 0x196449f49f98cb6 0x233632788cc927f) (w 0x24d22e9c6490ba5 0x194c4d949358c9e 0x21fe267887e9367 0x26fa4bbc62112ed)))) (q (q (q (w 0xaf445d49bf8c92 0x2436332890c9177 0x268a41ac6871069 0x1bb400349a38c9a) (w 0x1b9637280068ddb 0x932003c6eb000d 0x1c9c12646eb8e4a 0x936395824c8e4b)) (q (w 0xb3a393c735059d 0x1d6420e42cf8e6e 0x1cd63ad841c8e57 0x107239bc75f0839) (w 0x1d8c20e47598ec2 0x1d6e3ba8540883b 0x15023afc7790a81 0x1dcc2a047618eee))) (q (q (w 0x1d8e3ca86848a83 0x1baa342c7930d09 0x1e3c39546eb8f1e 0x15063c785408e57) (w 0x1da239dc7910e75 0x1e443be47698f22 0x1b963c886e48ee7 0x1cd2392c7910e49)) (q (w 0x1e3437b47358f22 0x1c163c687048def 0x1c7a38ac78d0e29 0x1e343a4471f8f1a) (w 0x1d4e3c687528e93 0x1d6a393c78d0e4d 0x1e2438b475b8f1a 0x1d2e3c4874a8e2f))))) (q (q (q (q (w 0x932003c789000d 0x1e2439b424d8f12 0x1bfe3b886fe8e6f 0x1d32384c7710e11) (w 0x1dc43aa474d8ee2 0x1db63b8876c8eab 0x1d62376c7710dd9 0x1d1438047598ee2)) (q (w 0x1c6e3a2871a8e03 0x1c8a386c7450e19 0x1d1437c47238e8a 0x1d063a287408df3) (w 0x25f2388c7450e21 0x243418047458c8e 0x1dd6333898e8ee3 0x24a3bbc6611069))) (q (q (w 0x75c4b140938012 0x1df60eb85568ef3 0x1e260eb888705cd 0x1e3616582c911b9) (w 0x1e3e2d383cf0829 0xbd448f802503f5 0x1e4e33285808f23 0x9cc3584795842a)) (q (w 0x247c1ba82f2906b 0x22021bac6370d1e 0xe041d148879146 0x258e19d83a8921b) (w 0x1d624bec33b1219 0x3a4c7c52b0a4a 0x7ac17a49fb826a 0x27fe32682d113fb)))) (q (q (q (w 0x3a1bac62306e9 0x280e4568a018426 0x21264248481001d 0x90c18183931125) (w 0x17842ce8565048a 0x15fa502c2150cc2 0xef2503c5e1042a 0xe341de4a098722)) (q (w 0x28361e084a49417 0x261c169802b05e1 0x283e3a383c6930f 0x284617786cd0325) (w 0x284e2a986130d35 0x222a50ac8b105d1 0x222e35986b104d6 0x285e102820711b9))) (q (q (w 0x7ea50cc6870d91 0xbc4179802b04e2 0x286e35986b10c6e 0x261e169898705e5) (w 0x286250ec3770769 0x13e44544a1f8cbe 0x37409181469443 0xd44126873e9447)) (q (w 0x1e0038706849b 0x215a39fc3e71065 0x36437648578a26 0x28963698a1881b3) (w 0x1afa513c4f9091d 0x49c0a54a298706 0x35c2504a2b80b2 0x28be33e869e945b)))))) (q (q (q (q (q (w 0x194c41e4337866e 0x28c609e897e907b 0x28ce13e82810d79 0x28d613e82810d81) (w 0x53251bc6d310b1 0xb4417b4a3981ae 0x1cac3bd85c29477 0x198c1f684bc947b)) (q (w 0x290612e85c2947f 0x741e386ef0e9d 0x11f426484c09487 0x291e36888d8948b) (w 0x27d2524c6d1143d 0x1b5c1c783b706be 0x293612d86a29497 0x1bc62dd83c30de1))) (q (q (w 0x187a527c333145d 0x1c07c454b8a96 0x3e601f8574800f 0x2946140827b13a1) (w 0x294e02e80eb0299 0x15c252ac53f0aa5 0xd843e04a5788a6 0xd8c4484a5986c6)) (q (w 0xf407c4a5b8c9a 0x297629f855081f3 0x243a52fc16b034d 0x155a530c64d06c6) (w 0x1e0a2abc42d0866 0x29965208a638e5e 0x299e1bd86810d7d 0x29a636886dd0fe1)))) (q (q (q (w 0x29a43f786d7104d 0x29b6219855094d7 0x15f2537c5e10d95 0x17842cd8a7187da) (w 0x29d629f80f894e7 0x61253bc471081d 0xdec1d14a798662 0x152e349854a94f7)) (q (w 0x187a53ec02f001d 0xde41d14a7f8a7e 0x9fc52f4a818666 0x2a0e2e681fa94bf) (w 0x296c36e802b0d66 0x8b2542c36314c2 0x9745264a878036 0x2a262f086ce949b))) (q (q (w 0x2a2e23e84c910a5 0x1ac2546c37d074d 0x2a3e32686870da2 0x160a548c6670611) (w 0x1afa549c65f0bc2 0x1c7c1054a9586ee 0x2a6634086bc952f 0x2a6e251843d0a3d)) (q (w 0xdb454ec5cd10b1 0x1e2c2ee4a9f8c9a 0x1b3c17d84c69543 0x2a9633d869e9547) (w 0x2a9e2cd85e10afd 0x1cb253dc33314f5 0x15fa554c29f054a 0x2a7a555c5e50432))))) (q (q (q (q (w 0x45c4484aad8da2 0x27d2557c65306c2 0x19841c78a4b057e 0xe341db4a4b8dae) (w 0x2ace31986ce9563 0xb54082891f13d1 0x130a4f4c83d0ca6 0x2ad633383ef027a)) (q (w 0x1b4454f88a30d91 0xcc41d14ab78d0e 0x1b5c1c589f49573 0xadc1c589e49577) (w 0x28fa4f2c6d7057e 0x1aea51fc4c908fa 0x175c3614abd8bae 0x119c23584248d87))) (q (q (w 0x2b0634586ae957f 0x191c487874503f5 0x2b162f285829587 0x19642cc8671096e) (w 0x2b1e24284c6896f 0x28ac5118a530dcd 0x11f426584a09457 0xafc15b82549593)) (q (w 0x2a7e54f838a9597 0x3a566c3e70849 0x11f441e4acf820a 0x10dc1ed841095a3) (w 0x2b4e08284a2886f 0x2b561f7813d097d 0x1b1a56bc6790d75 0x144c41b4ad98bd2)))) (q (q (q (w 0xd641794adb8b96 0x195446a4add822e 0x2b7e24c82f691ab 0x2b8636f85b113f1) (w 0x1abc48e8a8305e1 0x2a32541c62b0c62 0xd041d44ae38546 0x2b9e52883a695cb)) (q (w 0x17041e4874d0f01 0x16ec1e1882e95d3 0x2b9e1be8ae6905f 0x16d41f682151525) (w 0x2bae10683029527 0x77a576c5310979 0x7ac12341df84c2 0x29ce32f8a7295df))) (q (q (w 0x15fa503c59d140d 0x195435c857d07fa 0x2bc619e869c87fb 0x16c4579c6df0ce5) (w 0x2bde26a885c95eb 0x58257cc45d07ed 0x24c257dc079021a 0x14842564afd8cc2)) (q (w 0x19242e286ac95ff 0x25c64b889809603 0x20ea4c0c6651379 0x17844f249bd89f2) (w 0x16e42af4b038cba 0x19be36c866e960b 0x28da583c1390981 0x17a44f683b70bee)))))))) (q (q (q (q (q (q (q (w 0x85c1804b099262 0x2c3636989309617 0x19ca4b8c6dd12e1 0x19043374b0f8daa) (w 0x4e445684c28cdf 0x2c4e036800e9623 0xee2337c6590cdd 0x279a1dcc9830716)) (q (w 0x1d1c1e449e787a2 0x247c0fd4b158dc2 0xbca58cc2f5162f 0x7cc2ae4b1b8ca6) (w 0x150c2ae4b1d8b92 0x2c8636a896e963f 0x2c8e083807102ad 0x2c962c985431205))) (q (q (w 0x130a4e4c2991391 0x27ac4fb4b2788fa 0x269a4f5c2d10cb6 0x8642f789f793e2) (w 0x2cae027821c9653 0x195632a86431641 0x25ba135c26b076d 0x16c4336496f8c86)) (q (w 0x2cb623e849c9643 0x16ae2d584cf0ce1 0x8722cfc4cf0b3d 0xdac4894b2f851a) (w 0x2cce08989c49663 0x29361a08a4d0751 0x139626f84e5091d 0x268e36e83631345)))) (q (q (q (w 0x191424e802d0941 0xbcc16a8a7c966b 0x3940a34b3785de 0x2cde59b84a49673) (w 0x127a59dc5e90d95 0x2a2259ec11507a2 0xfa42be4a898cba 0x26ee32e89ba967f)) (q (w 0x26ba5a0c66314e1 0x9c40fc49af8c92 0x214e33188529687 0x128a5a2c3690d61) (w 0x145c35a4b47879e 0x840ac4b498c96 0x130a010c1070326 0x23525a5c4c108ba))) (q (q (w 0x10f42514b4d8b62 0x2a6c2504b4f8942 0x2d4615583a69537 0x19aa5a9c5d70ae1) (w 0x52a5aac6570b32 0x1442604b578366 0x17841fe4b59897a 0xba25adc62507fb)) (q (w 0x1a9c1794b5d81ae 0x4444d9849f0c7a 0x193c5a346a789ae 0x215e3258856968f) (w 0x253a5afc47d0992 0x10524a7c64b0216 0xb043084b6188ce 0x4441e7849e96c7))))) (q (q (q (q (w 0xb5424280d496cb 0x12825b3c13301fa 0x17145604b698902 0x2dae147860c9583) (w 0x160a5b6c481168d 0x214a5b7c66307da 0x20c3c84b71890a 0x19140858ac88f23)) (q (w 0x11bc04680ba96e7 0x1a1c1b789ae811b 0x2dd6233860e8177 0x18445bbc4590c11) (w 0x169c1e7840a96f3 0x157a5bdc3e708ce 0x135c5b24b7d839e 0x2cb61e78b2c96cb))) (q (q (w 0x156a5bfc4830981 0xb641834b818c72 0x15845a1855a9707 0x2db25a1c6270c72) (w 0x1b40af4b6d81fe 0x196c4cf4b85826a 0x2e262e4855e970f 0x1a1c2e286d10d59)) (q (w 0x19044924b8b8c92 0x2d6e5ad866c924b 0xc1a5c6c38f0601 0x194c17a4b8f842a) (w 0x189c4294b918222 0x1140238b109727 0x108429c4b958cce 0x254e3338952972f)))) (q (q (q (w 0x296a4bec1af12f9 0x9ac42c4b998222 0x24962cc892484d7 0xbd25cdc4f90d69) (w 0x5725cec2d10ca2 0x9bc0fc47918f22 0x2e7e2e4855c84df 0x3a5cec1ed1739)) (q (w 0x267a5d0c0fd021a 0x267e33385a509a6 0x2e8e0f682d305e1 0xc0a431c2b110c5) (w 0x12641ed4ba58cca 0x19742be4ba7805a 0x10cc26f841c9753 0x2a2e3318a8a9757))) (q (q (w 0x160a473c66511cd 0x7e22c1c5e10cba 0xa341214bad805e 0xa1c1044baf848e) (w 0x1aca5d8c5710aea 0x1bba5d9c3690dba 0x2bf25dac0e101e6 0xc8412a4afd9146)) (q (w 0x2ede35886ad04e6 0xba259cc1ab1671 0x193c596478d8f1a 0x197c2418aec965b) (w 0x2ee61a3869e95db 0x12ba5ddc10d123d 0x2efe23a8bbd8252 0x9025e0c07f02ad)))))) (q (q (q (q (q (w 0x1ce03981e70576 0x189431983690d5d 0xb9c13086a28577 0xe0445b4bc3868e) (w 0x4344e24bc58a5a 0x2f261bb83a2978f 0x2d25e5c38d15d5 0xe8a0c4c0b90312)) (q (w 0x26f42524bcd8686 0x194c08c89fc937b 0x2f3e48f89dc93fb 0x1b1a568c4c915a1) (w 0xcb44864bd18dae 0x2f5608689fe97a7 0x2f5e0f580230485 0x2f125ecc38d1141))) (q (q (w 0x34409f4bdb8252 0xcae181832b0426 0x12ba5eec4d71079 0x24325efc6cf0a42) (w 0x13e447f4be18366 0x2e6c24648ff8ab6 0x215642a84ae9737 0x57a5f1c54314e5)) (q (w 0x172c42c4be5972a 0x2fa60f985d297cf 0x2fae23e84c9168d 0x2fb62f0865d1261) (w 0x8fa538c54314e1 0x170434e4bef83ca 0x8461088ac497e3 0x2e8a4f4c48113d1)))) (q (q (q (w 0x532562c65106a6 0x26dc48a41b7836e 0x55a1dcc3b91306 0x12924c1c13500d6) (w 0x2dd24dbc64f079e 0x13545a64b758bce 0x195c2cc894a97e7 0x2fde16b830297eb)) (q (w 0x55a454c32d1151 0x196c5904bf98106 0x196c3364bfb8c82 0x255e06b895697fb) (w 0x2d6a5ffc5e913d9 0xff25adc6d50b32 0x16cc43443fd8b32 0x19ce267867290d3))) (q (q (w 0x2882600c13902b5 0x4cc5b84a21865a 0x184422c85f096e3 0x134442944598c12) (w 0x300e2f4893090a7 0x2b2221ec43d174d 0x1b445f64ac98c8a 0x2cb62648b2c974f)) (q (w 0x2d6a5b6c4d716d9 0x13445b84b5b8cba 0x277e2c489de96e3 0x29d25f6c58913a1) (w 0x19745034c058b12 0x167e32b859e940f 0x2b02598c6511661 0x1b4405d4ac18c92))))) (q (q (q (q (w 0x2dee2648b7a8177 0x21825d1c6511745 0x167410848618c42 0xdd634383748423) (w 0x20ba603c58914a9 0x199c588482f8a02 0x2b8e0da8ae29623 0x2b7255bc661156d)) (q (w 0x18845414add8ca6 0x286e3268a1a9507 0x2a7a1dcc6d70771 0x194c59b4a9f8dae) (w 0x2ca63328b28966f 0x2d42353c6530d4d 0x199c55141bd837a 0x2c263698b089547))) (q (q (w 0x14de29b84230a75 0x2ca229dc5010de1 0xb421b46f1872a 0x163c40a44378822) (w 0x79453048158b1a 0x239629f88e49653 0x222206cc0e301b1 0x145c08b836f1342)) (q (w 0x77417540e38c96 0x81c02c822c83bb 0x30262a2863e9113 0x302e23d81250961) (w 0x18fa606c5b317f9 0x12ba607c6870cc2 0x68c18f4c11824a 0x90a0b4c68302d2)))) (q (q (q (w 0x1f4a341c06b0426 0x2408f4c138b1e 0xf7c46d411f801a 0x305641584ad024a) (w 0x128260bc119159d 0x306660b84a507f2 0x306e280890b0919 0x3076370870301e9)) (q (w 0x2e4260fc25903c5 0x2c5e0888653162e 0x2032610c2d113f9 0x83c11e4c238a7e) (w 0x8340a98300984b 0x8e40b04c27871a 0x20c1224c298762 0x44426b8c291857))) (q (q (w 0x95414b89069853 0x218c6128254985b 0xd4c16a800f00d6 0x194c17782f506be) (w 0x30b2612cc210222 0x7b41b183530766 0x58411b823303ca 0x135c0888c25046a)) (q (w 0x8ce08886531122 0xb54007806b1181 0x3084088865305e6 0x8ec46042358466) (w 0x309411982351852 0x8d607687788467 0x8de33f85230d75 0x8ee094852d10a9))))))) (q (q (q (q (q (q (w 0x30860948525095d 0x1ada612c75707c9 0x18e425246b78592 0x4a45ab4c298c4a) (w 0x30b6275853496af 0x30be03582130489 0x3a618c6d91819 0x14e2619c0fb020e)) (q (w 0x16545384c3589d6 0x30de04c81a694e3 0x150c10a85970afd 0x20040eb87c89873) (w 0x30f6322859e9877 0x23942a9842f0b85 0x182a61fc1d70a7e 0x1bca620c27104ce))) (q (q (w 0x31160318c438dc2 0x1b9c396870b14bd 0x190c6064a5f8dda 0x1ca438f8208981b) (w 0x30c63208c308413 0x2e1a623c5290d81 0x11ac3034c498b5a 0x14442124c4b8b96)) (q (w 0x109228cc519189b 0x2aec58684eb08c2 0x193451b86750886 0x19845568a9f06c6) (w 0xeee0e283ba953f 0x1214333813b0981 0x1acc344851c989f 0x75c1754c518d5e)))) (q (q (q (w 0x2c365ff8b0c98a7 0x2ffe1228025047d 0xc12459c6371165 0x315631e862f0272) (w 0x14224a9c13912a5 0x157a284c72b0ece 0x6cc3714c5783ea 0x316e09386e698b3)) (q (w 0x3072463c4d1118d 0x8344754c5d817e 0x24f262fc301110e 0x1b3a630c50501e2) (w 0xcec4a84c639146 0x2e3e3328b8e92a3 0xf4408784d7093d 0x194c08c84a498cb))) (q (q (w 0x2ef62968bbc98cf 0x15fa61cc6651871 0x1d4c1f24c698b22 0x18c448e4c6b8eba) (w 0x4e41834c6d8c42 0x2f9609b8be498df 0x5860af80c902c1 0x52a638c1b10299)) (q (w 0x3b40a44c738362 0x31de100830298eb 0x16ae32c86430b55 0xc1263cc13902bd) (w 0x2c5a595c3031656 0x19743634c7b97ba 0x30963778c2498fb 0x2a8263fc6790d35))))) (q (q (q (q (w 0xf744954aa18e5e 0x24ae33285850616 0x2eb62ae8bad0ab5 0x572640c47b0c3d) (w 0x3a099c13301fe 0x30cc0ac4c8381f6 0x6cc46b4c858382 0x2c5e1688b16990f)) (q (w 0x1bba4d4c9a90949 0xb441814c89825a 0x97c13185529917 0x323e0768c58991b) (w 0x285a648c07f0825 0x1ca2649c2c90596 0x13446484c958bb6 0x310e62180609923))) (q (q (w 0x2efa64bc25f0751 0x285c1154c998a42 0x32760da83a89937 0x1a7264fc0ed091d) (w 0x19644a64ca18cf2 0x328e0e78246929b 0xb9a652c1cf05d9 0x77c2a84ca783ae)) (q (w 0xb2417341df8aaa 0x32ae19e8be09953 0x2aa2656c56f0459 0xa941184caf8dda) (w 0x3b41764cb183a6 0x7641e285549967 0x81c1f089de996b 0x32e600d8554996f)))) (q (q (q (w 0x1a6a65dc37b1531 0x1bba33dc67b09be 0x1a7265ec1250256 0x1cb265fc67d066a) (w 0x26c2660c37f06f6 0x113c20e4cc386ee 0x250608a8940998b 0x15ca663c1b50745)) (q (w 0xa242b94cc98c26 0x43c0ae4ccb8506 0x12ee25d8584999b 0x902667c6511121) (w 0x3cc373424183fe 0x164095814899a3 0x3356020822e99a7 0x330266bc3e50072))) (q (q (w 0x317266cc3a9067e 0x20ac2568cdb807e 0x5ec1d04cdd88ea 0x325c0f14cdf874e) (w 0x516117822b028a 0x32f437783e10961 0xc5c18883a0992f 0x29b42464ce1859e)) (q (w 0x113c2ef4a6d8786 0x8844e88ce393be 0x1e0c3c58a41180e 0x177c2b949d194a2) (w 0x30541ef8a569483 0x30562278ad694af 0x11d43738a570eb9 0x1cdc3b5850a94af)))))) (q (q (q (q (q (w 0x339e20d850a99cb 0x1bbc258805919a9 0x13ec5524cd5997a 0xf7c610841c954b) (w 0x325c53681290962 0x2d5a64bc4750a7e 0x12c42268c250072 0x11d464b81291056)) (q (w 0x325e62c80dd01d6 0x3092674c3c30919 0x3740758ceb889a 0x1f0c4f187b499db) (w 0xc5e18b82ce99df 0x8b4118827b0415 0x33ce525881299e3 0x4943f38521136a))) (q (q (w 0x2efc64b84e514ae 0x14fc5368cb5196e 0x308452b4cf588ea 0x32d45368cf501ba) (w 0x295e23a853f196e 0x32f437780590291 0x12c400283e499eb 0x1cd465e8cf50ea2)) (q (w 0x10b4272852b083a 0xf1423a848f0922 0x8b239ac4750922 0x1642588cbd8082) (w 0x50c6784cf78256 0x33b437284b10e3a 0x374075847519ee 0x325e64b87e68287)))) (q (q (q (w 0x73c17783610f75 0x1cd4073814301ae 0x1f2c5df8a57192e 0x1cd63b3850a8287) (w 0x1dec52bc67d17e1 0x325e27d872b10da 0x33c2676c67d0d39 0x113c20e8cf98e46)) (q (w 0x49458a4cfb8ade 0x1cac64b873499fb 0x113402e88de99ff 0x10b409484b10292) (w 0x11d4247849109ca 0x295a680cbbf0286 0x307c67b4a578666 0x1c6e38d8cd50dde))) (q (q (w 0xde41d183130349 0x335614f8aa90132 0xc3c2b686850c3d 0xea41d3814519c2) (w 0x1bb4612871919aa 0x28ac02c805f0dfa 0x14043f381b316ae 0x37438d84b1083a)) (q (w 0x14b423a82dd01d6 0x2efc258844d09be 0x11d40a18d010252 0x187c52687628d0b) (w 0x3384187856d142e 0x33541d483a7028a 0x28ac37e805f1842 0x1bb438c871b0366))))) (q (q (q (q (w 0x11d42588059184a 0x2d5c16e80dd01d6 0x50c342852d0fce 0x4a4258844d1a02) (w 0x8ba0a2cbbf08ea 0x1f0a342c22d183e 0xd84448471b9496 0x202c328871b183f)) (q (w 0x39c06b85210a5a 0x50c5df8d01028a 0x51600b8b148287 0x524226801711bd) (w 0x20ac272871b8962 0x11d42478491085a 0x50e0a187ca99ab 0x75c67bc69905d9))) (q (q (w 0x19844104d01846a 0xe9a681c3070cca 0x33665338aa919b2 0x75c682c33b05d9) (w 0x34262b786c09a0f 0x342e17682630b85 0x343656b844f10d9 0x1c6a687c3df10d9)) (q (w 0x10b42728cd319fa 0x1c6e23a848f0922 0x323467a87830b85 0x152449082ed0596) (w 0x10b43ed823503ae 0x1c6c23a848f0922 0x8d468087da846b 0x50c23a848f0e36)))) (q (q (q (w 0x1bb41674235977e 0x33d607687da8e37 0x33c20a1c143046a 0x1c94229871d0ae2) (w 0x8b4118827b10da 0x294c0cd8148846b 0x2efc0a180eb00ba 0xce40ed82ec8287)) (q (w 0x1b042708cc499fb 0x33163768cc10d7e 0x2b5c41482891a19 0x34360a187ca9a03) (w 0x1f9a688c249069d 0x34562708d1392ba 0x1841d08cb11981 0x2aa466c81bb02fe))) (q (q (w 0x299c20e87590df2 0xc241bb8c4682ff 0xf7c3f5844f0cca 0x1bbc20e8475095a) (w 0x12b401f8121025a 0x1cd20ddc3c508ea 0x311a0bfc72b02fe 0x5fe0bf844f0702)) (q (w 0xfc2168d0d0376 0xf144158475095a 0x30c53f83e48377 0x10743ae86ef0ea6) (w 0xfc56b8679089e 0x6ec0bf87d48e6b 0x10b46868d150e6a 0x20ac256803f091e))))))))) (q (q (q (q (q (q (q (q (w 0x5fe23a8491078a 0x1bb437789d119c1 0x6ee29f861f0186 0x92414183510741) (w 0xaac115820b0496 0x1be42a68cf100c2 0x1d5c30f873b0e46 0x30941f280c30ea2)) (q (w 0x10b4256803f0376 0x138427e84fb0fce 0x20ac68684750836 0x322420e40c3878a) (w 0xd4668687a68377 0x247c10d80fd001d 0xb444ee8d031776 0x6ea2a6c80d1026))) (q (q (w 0x284237cc03f07be 0x18942a6472386d6 0x19742cd85e10afa 0x1f6c40986f9101a) (w 0x4840bf80c306a2 0x12b41ee848f085a 0x11d424883c51056 0x151c54288108187)) (q (w 0x278c3d8417f8fb6 0xd8450846f98f3e 0x1eec453873b8212 0x1be43ed87518732) (w 0x5fc4b284fb0e6a 0x20ac0908d0d0186 0x123c21684f9095a 0x11d424883c50a8e)))) (q (q (q (w 0xf942b5861e8187 0x5fe20d84e1046e 0x2c5211bc6871601 0x32b463546f9825a) (w 0x227e084889e8e6b 0x10b437c49d18f6a 0x12b441586f9807e 0x34243f54a8588ea)) (q (w 0xc0418383770cca 0x4843ea820105a2 0x343a623c475095a 0x1ca4393820b02fe) (w 0x2aa43aa87250e3a 0x9ec6238a67054a 0x5c00f8231045a 0xfc2168a850006))) (q (q (w 0x5fe4158475095a 0x187c16388af1025 0xde40d3472789c2 0x142c04c81af02ce) (w 0x107443687670e02 0x33e43af47018e56 0x69a3afc22d0ada 0x142c0d7837902ca)) (q (w 0x33c438e87690e4a 0x1c9c380845107be 0xfc09084750ebe 0xaac116820104f6) (w 0x160a0b2c231054a 0x202c409880d0b2a 0x7c0b287e68b07 0x10b441586f9002e))))) (q (q (q (q (w 0x5960bf8475095a 0x194408482d1179d 0x1f543f487f119de 0x21b41998cfe8e03) (w 0xccc676472789f6 0x1dcc52b87248ecf 0x1c9c1ef8cf10e3a 0x8c4116827b054a)) (q (w 0x1be42168017003e 0x259401f81210e02 0x123c248817f02ca 0x1e9c4158475095a) (w 0x21aa0b2cd0d0186 0x202c40883630dba 0x204a0bfc4f90fb6 0x2e343f046f993c6))) (q (q (w 0x32b41f246f98df2 0x1d7446f8753003e 0x12b401f8ad7089e 0x333a3b4c82b08ea) (w 0x33bc405810906c2 0x1da43b9c7db0732 0x13ec415842d0242 0x2b5c3b9476982fe)) (q (w 0x1da400b88df089e 0x5940bf896509f6 0x10b40908d0d0f4e 0x11d4256848f0922) (w 0x3312061c0c31056 0x27443f741658dde 0xf7c102886c82ff 0x1dce54b87288ed3)))) (q (q (q (w 0x1ec24e8c89f0f85 0x1e7e3cf87af153e 0x1e8239dc1c30e75 0x86c2c0417f82fe) (w 0x19dc54a830494af 0xe3412a4a858c56 0x2a7e1828a978712 0x3bc27e850311b5)) (q (w 0x2a1e0098a8691b7 0x2f3e009801b0461 0x236c33283df0fd5 0x1a4406b817f13aa) (w 0x30c05f81210c9a 0x20ac23a84ad007e 0x1cd20bfcd0d0d72 0x337422780130036))) (q (q (w 0x141428084fb15ae 0x30c686817f0fde 0x20ac23a84ad007e 0x33c41c08d0882ff) (w 0xa7c15287290e3e 0x4c00d8bcf045a 0x60c4864735807e 0x299c39a8c5d02fa)) (q (w 0xfc0618d0d02fe 0x5fe4158475095a 0x27440c1c2d1115d 0x60c41349d18f4e) (w 0x15b465a8726988f 0x8041688d0307be 0x8044e88c470a02 0x2f3c116829f054a)))))) (q (q (q (q (q (w 0x48466e80130036 0x274623a84ad1056 0x2aa411780af00c1 0x69c1be83790416) (w 0x236c225845107be 0x1b9437686f50e3a 0x3bc0be818102f2 0x12b401f80bf13a2)) (q (w 0x1f9c0bcc82b08ea 0x5f60618d0d02fe 0x140427d8cfb15ad 0x8b401f87af02ff) (w 0x1f04667873a8303 0x13e406b817f14b2 0x6c0c0822d007e 0xb740618cdd0026))) (q (q (w 0x34344158475095a 0x5f406180d714b6 0x122c4d1417f85ba 0x5fc282881108ea) (w 0x5f616e80c302fa 0x1f9c0bfc1af19b1 0x2fc256803f0dda 0x5f4246801d18ba)) (q (w 0x20ac23a84ad007e 0x60668682dd0186 0xcdc1a582890e51 0xd2e4af8ad71052) (w 0x296a228c2a10e51 0x60416e80c301ae 0x1b9c1a588108303 0x20ac23a84ad007e)))) (q (q (q (w 0x7401f8c5d0302 0x20ac05f848d095a 0xb740618d0d08ea 0xce4176417d82fa) (w 0xe6c493418183a2 0x7c17582ed0462 0xa1c394434b802e 0x1b0417283390456)) (q (w 0x1bb455483810742 0x1cee07980e10dce 0x604216834b02c9 0x1bb40bf41658922) (w 0x2fc01f873518ba 0x343406187d514ce 0x20ac23a84ad02fa 0x74412d82ec82ff))) (q (q (w 0x1cd63408a288697 0x1f061a58a350e51 0x1afc227867f0839 0x32340a248db8d82) (w 0xbac17682310c36 0x236c1c2872903a2 0x124421687350f82 0xfc37786e7091e)) (q (w 0x1f064158475095a 0x1b0433f844f19c9 0x1d341e449a38d7e 0x25444e8c9a31982) (w 0x25440eb89d09453 0x6040b282cb05d6 0x20ac256803f0fce 0x123c248842d0d22))))) (q (q (q (q (w 0x5943f349d188ea 0xfc24789d10006 0x27464158475095a 0x27443f38a670e75) (w 0x11d4256803f02fe 0x5f43ed417f9056 0x75c685877882fb 0x12442168b150e77)) (q (w 0xfc3778783091e 0x27464158475095a 0x12343be8a210f11 0x29660578c429443) (w 0xf1417582cb13a1 0x311e23a849103ae 0x20ac0ea812d13a1 0x275c49349d18d22))) (q (q (w 0xbac1658145045a 0xfc0908c4713a2 0x10b4348882b095a 0x51623a848f0922) (w 0x3c43dd88a712e1 0x5f41cc87a7028a 0x1fba0a2cd0d02fe 0x124421684ad1452)) (q (w 0x34020bfc475091e 0xba40bf84fb066a 0x75c0e887c10596 0x124421684ad03aa) (w 0x34020bfc475091e 0x5943f784fb068e 0xbac17682cb0592 0x20ac256803f02fe)))) (q (q (q (w 0x11d42478491085a 0x5fe096882a82cb 0x1da456b84fd069d 0x1c7c39c8cf10ade) (w 0x9ec1a587290dd6 0xbb411682310592 0xfc0ea801705d6 0x1244216882b095a)) (q (w 0x1f022b7c475091e 0x5941cc856f02fe 0x1d7427d84e882cb 0x2b5c60d81a1089e) (w 0x1b9c40886791052 0xfc0b280f301c2 0x5f44158475095a 0x113c3ac4145828a))) (q (q (w 0x185c49386bb062e 0x1da438f8cf082cb 0x1afa0bec22d0e52 0x2ea20bfc681061e) (w 0x6862c885e10a86 0x2c5218bc37d0741 0x13a621681d503ae 0x310c118456f807e)) (q (w 0x1bb43948aa915c6 0x30da3e0c03f0dce 0x5f437f841b09c6 0x2aa4155839b073a) (w 0x5c116823104f6 0xbac17682c90f82 0xfc21681810ade 0x323434c85c2873b))))))) (q (q (q (q (q (q (w 0x1bbc3c18b150ef2 0xfc2478491085a 0xbb44158475095a 0xd3a20dc2eb0c36) (w 0x5f439c84fd09f6 0x8c41a5827b0dd6 0xb2420d8017045a 0xe7427482eb05da)) (q (w 0xfc2478491085a 0xd2e4158475095a 0x142c3b5874b0791 0xf7c2a0439d885a) (w 0x187c1e488df0e8e 0xe76216839d0d2e 0x8bc0308465015d 0x20ac096834a8837))) (q (q (w 0xe7a061cd0d0186 0x8bc1be8c43036a 0x1bb43738aa90e52 0xd2c1bc831e8697) (w 0x138c30f87610ada 0x384376847509c2 0xb8c0e881d701e6 0x285c1a544e985ca)) (q (w 0x1506330830a8697 0x15be28084fb0eb9 0x157a153c2a708a1 0xd2a228c5c50b4e) (w 0xb241708aa904ca 0xb1c45746ff8dda 0x804415812105ce 0x310c11647398456)))) (q (q (q (w 0x1b9c39482a704f6 0x249e19a8ca88e97 0x92c18a8a7f0415 0xde41be872893a3) (w 0xa14621822e93af 0x5dc39481a7012a 0x275c0d7839f0662 0x278c3ed4a298dce)) (q (w 0xdf41054a7f8fce 0xb84554822b0742 0x332418f4c1b8592 0x6546128c478bbe) (w 0x105c110829f1552 0x275c28583a10746 0x74417182e509d2 0x2fc07986ed0dce))) (q (q (w 0xfc5da876f0f16 0x105c67344e981e2 0x187c17083a89913 0x8ac621856d036a) (w 0xb2418f4ca98462 0xa9455489d7065e 0x1b9c27084e31952 0x2aa464d4cad8dda)) (q (w 0x1bfc1738339065e 0x32b428584350866 0x13a46448c250dda 0x2ed43b780f108ea) (w 0x13a605f803f01e6 0x17041d08ced1551 0x306c1734c9b93ae 0x10741ef8c9b03a2))))) (q (q (q (q (w 0x13a419e8aa50a02 0x2ed43c186ed0dce 0xfc07986e50e3a 0xce42e144e9817e) (w 0x1df43c48557067a 0x1e0c24584e903ae 0x311a274c03f176a 0xe8c1258221032a)) (q (w 0xb944eb834b0742 0x2fc37381d105c6 0xce419787c08697 0xd2c37f82e70f83) (w 0x105c2178431184a 0x1e2c05f80f3162a 0x32a21a5c03f176a 0x185c1648c1b1552))) (q (q (w 0xd2c0eb87c105ce 0x1bb423a84e9091a 0xfc07986e50e3a 0xa140d3434b817e) (w 0x9f40d344e98506 0x1bfe274822b04fe 0x1bfe37f8387186d 0x25420d81990515)) (q (w 0x1b9437a822f1886 0x9f40df81a68f83 0x1f0413fc2a704fe 0x1bec042870f0e52) (w 0x2ac15747c18dce 0x66420d822708ca 0x1f041258169063e 0x138c30f856d0ad6)))) (q (q (q (w 0x1bec285808509c2 0x1b9437a86e70e66 0x5a601f8c89184a 0x2541458199015d) (w 0x9fc04ac22f1886 0x1ca40b5861f0ad6 0x1c3c3858763142e 0x8ba13fc03f0dce)) (q (w 0x15b40cf819514b2 0xa2e01f861f063e 0x2b60df81970159 0x2b40d380b10131) (w 0x184c18e85730446 0x1b9c38786fd0516 0x266125803f184a 0x187c621856d045d))) (q (q (w 0x6640d18319015e 0xfc61285df0132 0x92c52040998496 0x6640ca831e8163) (w 0x68c0cf831e832b 0x184c15781950156 0x26411082270162 0x10ac04cc27f0496)) (q (w 0xb940b48419086a 0x1e2c3b281d105c6 0x322461286e70e66 0x2ae05f803f0ede) (w 0x2c650b874b0455 0x29c0b4c5bf04c9 0x69c0518168814f 0x28e1188c43014e)))))) (q (q (q (q (q (w 0x29e15381bf0dfd 0x2c412483870146 0x1bf43a182c905c2 0x28e61286e70e1e) (w 0x294153830f034d 0x15b4621822b0152 0x28c173861f0ebe 0x1b9c28584e109c6)) (q (w 0x992051cc89184a 0xb840b580b1014e 0x1c2c37e87430592 0x8aa053c6e70e1e) (w 0x1d8c12d861f0ada 0x2940d34169869e 0x310c11580a58152 0xc4c30f875f0ada))) (q (q (w 0x5a4054c315061e 0x10d421980a705ce 0x309405580a30832 0x1cf43c1876f1912) (w 0x28e01f80bf0dce 0x25411180ad09d1 0x297a04ac6e70e1e 0x254153827d037e)) (q (w 0x187c33e816b0e52 0x1bec0e882e3010a 0x2fc373870f0e16 0x8ac1008582810b) (w 0x310c37383dd054e 0xfc372871d19e2 0x249c4158475095a 0x113c1ef8761010a)))) (q (q (q (w 0x140427d856f0896 0x1bb43738bb50146 0xd2c01f80bf01e6 0x3c44158475095a) (w 0xb943518098810b 0x1ccc3c581d105c6 0x2fc01f8c250dce 0x2c41a38168812b)) (q (w 0xb9c05486e70e7a 0x10c46128095014e 0x105c20c8429085e 0x2ed4042848d162a) (w 0xd2c05f803f01e6 0x3c44158475095a 0x309434c8c88810b 0x122c3be88e50f12))) (q (q (w 0x2ed43b780f301e2 0x1ce4688820a812b 0x33c462182a70456 0xd2c40981d70e7a) (w 0x3cc37386e50e3a 0xfc0a2808501e2 0x30c41580bf095a 0x1ce204cc4751a1a)) (q (w 0x301c058826304ba 0x214079881303ae 0x2fc256803f028a 0x11d468680c31056) (w 0xb8434a861e8147 0x284c15385490e72 0x28c67880991886 0x254246881303ae))))) (q (q (q (q (w 0x3cc37386e50e3a 0x12b401f8145010a 0x3434061882b017e 0x294621409588ea) (w 0xc3c18988e9045a 0x25416482e713a2 0x1b9438e808503ae 0x2fc0a28d0d01e6)) (q (w 0x11d4256803f0186 0x2ae455440859056 0x1bb43738a2913ae 0xcfc1d44095835e) (w 0x33740d78095054a 0x11d4256803f017e 0x5e43ed40959056 0x343404a801d091a))) (q (q (w 0x21423a80c3028a 0x204c0908a7e812b 0x25404281451056 0x12442168b14810b) (w 0x10bc3514095891e 0x1f6c33a88108133 0x7466d40a39026 0x11d4415848d095a)) (q (w 0x1bbc3c1873a814b 0x23da053c3c50596 0x2a63d887c30386 0x26fa055cb8b1015) (w 0x1714435832d194a 0x30e11b880a815b 0x21ba0a2c4f90155 0x18b44fa88d90642)))) (q (q (q (w 0x169c228855b04da 0x1a1c4d785c50c92 0x202c1e0852102d3 0x11d40a2848d0da2) (w 0x51640980851022 0xcec3c0876d1911 0xbb42ab85c3147a 0x123c3bc84e50302)) (q (w 0x32f20bcc1d708ea 0x65609784b10072 0x14ac292841d176a 0x75c1e1819788ea) (w 0x204423a86d11442 0x204c0428179033f 0x14b40424145828a 0x252406a4145828a))) (q (q (w 0x10742ab8ce882f3 0x2044056880a8347 0x124427c83c114d6 0x2a20d3c475091e) (w 0x148440587e702d2 0x29ac40883c101e2 0x2a605487f08417 0x123427c80c31021)) (q (w 0x3c405484750416 0x1f9a061c1a714d6 0x14b406141a78dba 0xbac2ab80a68187) (w 0x29e0eb848f0922 0x3c4535819f0151 0x30c0eb8195014e 0x11d46868085028a)))))))) (q (q (q (q (q (q (q (w 0x148c29481a28153 0x6540538bb50152 0x11d40a280c303ae 0x9ba053c0851a1a) (w 0xe3c51240298052 0x1b4c3f340a98cc2 0x2eac16586ee8187 0x12443bc82eb078a)) (q (w 0x11d429581d7091e 0x67e295841c828b 0x6ea0d1c2cb0dde 0xba41ce84b10a56) (w 0x123c28089ef0346 0x68e23a849109ca 0xf243a6878117e1 0x6540e8861705be))) (q (q (w 0xf243a687608377 0x12c4229803d0aee 0x1a5c1ce88df0c3e 0x27bc0d181bb05d2) (w 0x1244272848f0a02 0x5f411a41a388ea 0x186c164834704f6 0xbac176822d0462)) (q (w 0x68c00081d5002e 0x123c24884e50a02 0x10bc0cb417d88ea 0xb8430b848b0d42) (w 0x14040cb41a385c6 0xb8c0d1848d0377 0x31a20d1c17d08ea 0x82e32e85430bc2)))) (q (q (q (w 0x8d6330838f0d91 0x2ba11bc2e50d45 0x18425882850336 0x1d2c67883e50456) (w 0xcd41a3872d0162 0x1bcc376823705ce 0x10c4372871d0dc2 0xf2420b8429085e)) (q (w 0x3cc5da874f0eae 0x122c23a81a301c2 0x170435140af82fa 0x3cc1e4874d0f02) (w 0x65417281d10916 0x654172809908ea 0x5f423a848b015e 0x2666868085014e))) (q (q (w 0x325a057cbb5033d 0xea20cfc501053e 0x67c11bc3a1033a 0x17043ad877e833f) (w 0x14ac0cf42498c3e 0x9f40df81a48497 0x19f4436816b0542 0xec117875b0c3e)) (q (w 0x12c401c804107c2 0x1074388870d025e 0x140426f84750ade 0xb94057824b0a56) (w 0x137c28081bb03a2 0x3840d18099091a 0x27bc0428d0d02fa 0x51201dc475014e))))) (q (q (q (q (w 0x75c29d8195032e 0x29c04284750076 0x266295856e8077 0x1e843f888bf115d) (w 0x1e7c45f86f8814f 0x6bc29680a7814e 0x1cdc3b5850b030a 0xc6c188822d0402)) (q (w 0x7c00b8019059e 0x1d1c1e480110006 0x139416387590e56 0x11d42478491085a) (w 0xec0428d0d0a56 0x58c09680c68007 0x2aa40b38a78815f 0x8b41188205054a))) (q (q (w 0x7c00b801919e2 0x1c840d780af0dde 0x10b43ac841d19ca 0x31e36888128033) (w 0x1394001852b0031 0x11d42478491010a 0x51600088de8033 0x58e1e4874d0e31)) (q (w 0x12c401a803d0d0a 0x446f8001089a 0x1f541c78a1882cf 0x18c453482d10fc2) (w 0x5ac16887de82d7 0x5c1168201014e 0x2bc3778011003e 0x1074672852d0a42)))) (q (q (q (w 0x123c21681670032 0xec001849109ca 0x14ac23a8d0d010a 0x2ac4094003810a) (w 0x22fc4ee401989f2 0xb444e2891f014f 0x1ebc40c88270ca2 0x7446f40af8fbe)) (q (w 0x5ae29281678a56 0x204c36881691015 0xf0406b80af0a42 0x35c0578019091a) (w 0x18cc2ad401988ea 0x34342968018815f 0xe001803b010a 0x662a185910ab5))) (q (q (w 0x5a610f86910005 0x12c401e80350d09 0x5dc0bd81a4807b 0x1c5c226803c82ef) (w 0x3d438187070e56 0x22fa01ec0050002 0x1ed416887011666 0x22020bdc7e90f42)) (q (w 0x19445e38955117e 0x1e843f487f105a2 0x50c01d87db19e6 0x5a410f80850a42) (w 0x214296817501ae 0x70c3dd417d843e 0x65e60f87ba830b 0x1f6c405817b0ca2)))))) (q (q (q (q (q (w 0xec0a1817d0a5a 0x5f606b821f010a 0x50c23a897302f5 0x87c01d87d502fa) (w 0x21429681690fde 0x33cc3ed4169843e 0x87c04285210076 0x87c042852d02d2)) (q (w 0x1a8c217816a82d3 0x11d42828343091a 0x5ee0b4821f010a 0x202a0bec12f18b9) (w 0x1f6c06b81a3999e 0x5ac21786a3065a 0x87c246803b010a 0xa9411b416b88ea))) (q (q (w 0x15b43b0419f833e 0x2aa40f1861f0456 0x67c19983410d2e 0x11342b787590e2a) (w 0x307462e80c10962 0x5a40a1803b08ea 0x140410f808509be 0xa942958726833f)) (q (w 0x67c5e781a5853e 0x5ac26f8501007a 0x50c01d808508ea 0xf60bd8169043e) (w 0x1394248852b11bd 0xf42478501010a 0x8c20b5c21f08ea 0x259400f8017034a)))) (q (q (q (w 0xf424785010922 0x11d410f808502d2 0xe10f800302d6 0xf611780350961) (w 0x1f6c0b4ccf30fcd 0x12c413e8cd682d7 0x25c65b812f02ee 0x1d7443687530dce)) (q (w 0x65438d861e812f 0x139c33d854f0a92 0x153c04b86a282ef 0x1d74373819503a6) (w 0xec0bb852b066e 0x3bc06f821f010a 0x11d424680030a76 0x32341a64097866e))) (q (q (w 0x5ee528822a82ef 0x5ea0cfc76910da 0x67c635417b8ed2 0x65462e84b1089a) (w 0x1a8c33e854f0b7a 0xec0428aa50d3e 0xf1429d821f0286 0x67e0018475091a)) (q (w 0x14fc30f867d02ed 0x3d400280c118d6 0x5f438287410962 0x30720bbc75d083a) (w 0x15240ca861f0182 0x5f6273867b0a9e 0x67c0be852b02ed 0x87c042803b0286))))) (q (q (q (q (w 0x12341e2853b012e 0x11d4247800308ea 0x1f6c3a887e6812f 0xa0c4f941778f4e) (w 0x14fc67841a5850e 0x4009801b196a 0x5ec396400181ea 0x1a4c2de861f059a)) (q (w 0x5da00dc53f0aa6 0x87c0a1803b0a8e 0x25c27c85050006 0x2b8c030822e812f) (w 0x1d6443686f71552 0x18663587690eba 0x1405f84b1089a 0x1134101803c82ef))) (q (q (w 0x1c2439586eb1552 0x5dc07a8c1d0e06 0x67c1e2834102fa 0x11d441c848d149e) (w 0x14ec01d80850286 0x318a01ec21f0006 0xdac1ac80f59392 0x42417a82ef0c46)) (q (w 0x204c3dd866105a2 0x1820bbc7a70fb6 0x6c0e9854f0ece 0x1d6409684b118d6) (w 0x11d4295800509be 0x87c29d80850286 0xc1e28097007a 0x335c3b38aa880c3)))) (q (q (q (w 0x32dc0ca84b10a9e 0x1d643a986e7025e 0xf14030852b0eba 0x137c001853b08ea) (w 0x87c0428097007a 0x6c2a5855080c3 0x11343ac8c6b0a7e 0x1405f80c10962)) (q (w 0x1c7c000400589be 0x124400280990e0a 0x50c01d847500c2 0x25c01e80030a76) (w 0x1ca2000c21f010a 0x1b9c66f822b0506 0x153c2de81950e96 0x123435180df01de))) (q (q (w 0x14141a1833712ca 0xc0a184750002 0x1a72000c21f012e 0x28c3f340038c2e) (w 0x60008810800b 0xbcc63189c906b5 0xb443308687123e 0xf655b88128037)) (q (w 0x87c04285210002 0x14b410f803b0fb6 0x1b9a000c21f010a 0x12c407780df07c2) (w 0x11d429d848f0eba 0x148452587e68077 0x33d424740619026 0x18623a80610f4e))))))) (q (q (q (q (q (q (w 0x612042c0010f95 0x25e23a87db13de 0xef41df83650715 0x1eec04cc6d70582) (w 0x11d43ed848f01e2 0x5a40428811012e 0x1f9c40980610a42 0x25e106891480c3)) (q (w 0x28e2d481e9173d 0x2e22060c0f10309 0x21b206fc5a903d2 0x228c4fa41439786) (w 0x148405441698cc2 0x282a030c81300c2 0x219c1ab89ed10c6 0x18603087e682f7))) (q (q (w 0x317c12a82d70655 0x2934396417d8cc2 0x153c0f0419f949e 0xea413e83a28377) (w 0xcf4351419f833e 0x1bbc01c84b0837f 0x80e30b82e683a7 0x37409481d316ad)) (q (w 0xce439641d388ea 0x74c20e422f865e 0x123400e80610a56 0x202a118c83908ea) (w 0x2e743d382310786 0x123441c80d706a2 0x4d4443423188ea 0x2f40f581e5001e)))) (q (q (q (w 0xf8401d86e702ee 0xb740418a05101a 0x12ac3ae814105a2 0x123400e8521089a) (w 0x20e423a8231010a 0x8044ef880c8077 0x12c40908b8f115e 0x11d404282d10076)) (q (w 0x11d424681671026 0xcb40d1403b9072 0xec1e1842f0d46 0x11d4246883901ae) (w 0x33d43d3403b8a4a 0x59e101869e817b 0x1f6c0df833d0a9e 0x8c601d87da8347))) (q (q (w 0xb9c0b1c16303c1 0x10bc34f86171786 0x68c11881bf067a 0x20e4246801d0076) (w 0x2044030800108ea 0x16a42e2855e8077 0x68e29f855480c3 0x3d6343866101e9)) (q (w 0xf601d85210079 0x173444a8c4d0d65 0x1eec45185e706ba 0x3c4118c3950da2) (w 0x236450c87db091e 0xf433084750da2 0xee40985210076 0x6a01ec0f506b5))))) (q (q (q (q (w 0x6ac0a3401b8c9a 0xb0c2da824481eb 0x316407581d2846f 0x1404295841d02d6) (w 0x1e9c01d84df0a42 0x6c06b8c5882d7 0x1e9c0b58811000a 0x1601d84f90a42)) (q (w 0x6e0f281eb014d 0x1934487836d0079 0x6c0bb85051022 0x43e580050282) (w 0x16168803b0a42 0x2baa01ecb310e45 0xd6443c40a79146 0x22ba0b5c3951146))) (q (q (w 0x15c0a541778426 0x1600287da80af 0x6c41e2803900c5 0x51c66a84b10292) (w 0x12442b786f70252 0x1e9c05e852b08ea 0xec000800505ba 0xaa41bc886c80c7)) (q (w 0xcf41d483a30546 0x704453852b0f2e 0x4d444241d38352 0x404c87ca8497) (w 0x14143dd806303a6 0xec26f80050a02 0x74e0418a048133 0x4bc25883e1101a)))) (q (q (q (w 0x43e58475176a 0x1b9c2a7814484cb 0x185c165801f0d3a 0x99424882e905da) (w 0x137c23a856f083a 0x1f9c19e80630a02 0x18e002803b0132 0x26615a82bd04a9)) (q (w 0x2ce2031c52b00c5 0x26ec61141458252 0x1a1c05586d114da 0x137c27c847519ca) (w 0x18c408852b0076 0xdf443640ab8a42 0xea41d182c904b2 0xcec078895105da))) (q (q (w 0x140c05487e7035e 0x137c290852b0156 0x18c40880050076 0xee09480f4800b) (w 0x18e3e880a90f89 0x2ae32881ed121d 0x20aa002c0051025 0xae40be40f58242)) (q (w 0x5f61c783b70562 0xfdc22e845f0d89 0x24c4230853484cb 0x228c62f426f9432) (w 0x1b442e6877684ff 0x1844148835a8507 0x172c2358c4b0d5e 0x5ac18442858c9a)))))) (q (q (q (q (q (w 0x1aca143c6610212 0xaf42e6824704da 0x202a145c6d10b6a 0xa863ed8291973a) (w 0x20ac09089e30fcd 0x1e9a153c0050fb6 0x29441d242af8252 0xabe157882a859b)) (q (w 0x44c00742cf800a 0x67a16fc79b0202 0x2fc07786ed035e 0x29423a848f0686) (w 0x12b401f8141091e 0x1eea052c82b08ea 0x5da077c7cb050e 0xa74446417785a2))) (q (q (w 0x48400080ee833f 0x1f6c05285051056 0x6c1b682f0814b 0x3be32682d113ba) (w 0x1f2c408882b0242 0xa9c16780a50002 0x27ea052c7db000a 0x3bc5ea82f50192)) (q (w 0x6e32682d10036 0x3be13f80830515 0x6143dd8c3317f1 0x1b4c1b383b6850f) (w 0xae414389671022 0x1f9c1c7827f0496 0x3d607a80010f96 0x1b9c0d489d70745)))) (q (q (q (w 0x35c05f80f317f2 0x252145c33d0242 0xb2c00f869d0a9e 0xba417684910c2e) (w 0x95c14542a788ea 0xcf4153812104fe 0xa2e01f80010f96 0x144421285b516e9)) (q (w 0x1b4414182bd112a 0x9fc07887bb06e2 0x9fe00087cb0242 0x123c27c812101dd) (w 0x12b4145881104fe 0x20ac00087cb08ea 0x1405282cf01ea 0x29616c8b8e800b))) (q (q (w 0xea41d182a913ad 0x3be571822f036a 0x16742f082bd0c11 0x18ec2ce879481eb) (w 0xb445c7427f971e 0x1600288128507 0x296c408428b8a5a 0x187c2b58c6a854f)) (q (w 0x113c01f812d02ca 0x13ec23a84ad0d76 0x19e441c882b0a02 0x268443e4165800a) (w 0xaba154c64d06c6 0x26412242cf8516 0x16bc43182468133 0xc22170c1ed158a))))) (q (q (q (q (w 0xddc196812110c2 0xa9c414895f136a 0x2a5c12542a7830a 0x59400788111652) (w 0x59606b80fd021a 0xb3c0428005054e 0x8e41da42a78516 0x257c3dd430f85de)) (q (w 0x55c187832d06c2 0x20a441583770242 0xb3c14582a7000a 0x22f454f430f810a) (w 0x79443082d11306 0x2042188c2ef03d6 0xa9c187831106c6 0x8f2153c085059e))) (q (q (w 0xa9a187c20f00d6 0xa2c167808502ca 0x27320b2c7db0fce 0xa242ee42a78cca) (w 0x1bbc00e8cb8859f 0x113c1488a6d083a 0xe04309867f0d82 0x12b401f808512ba)) (q (w 0xa2c41580bf08ea 0x236a188c00502ca 0xf141c0812d0dde 0x11d4256803f0522) (w 0xc4441c8491085a 0x594145882b08ea 0x30ba148c085000a 0xa74405800f0b5e)))) (q (q (w 0xf144c5833f074a 0x113c0d786ef18d6 0x19fc36089a311b6 0x27844ae8381025a) (w 0x11d4256803f14ce 0x124421680051056 0x35c07e810d1072 0x11d414580850522)) (q (w 0x2f6c3d3408582ca 0x140b280850523 0xb5c04c40858fb6 0x85413f8b8f0802) (w 0x98417340998b6a 0xb7405e849082cb 0x623 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544992735355641897),(1,68726724984883),(2,567520080482197589),(3,25389360799403214108672004),(5,117657945956485),(12,1099008066954502340),(13,1148557005348479129),(16,544758906216522944908151144581),(20,98967322140813),(29,47830702170132),(30,66497598579374392717058196),(43,144128933447737351),(48,1139536612960837796),(49,9408839369076446330920),(57,8560068465856640852101),(66,544992735355641908),(70,7563957791726800871560),(73,4422080338314117699579800034803847),(74,30226281806164425760096260),(75,869298644079419559),(76,127008157016214),(80,13825794191),(81,1099004218327802025),(82,127004935635091),(83,9408947460968484798633),(84,140204712902849),(85,125906699329705),(86,77380587539282838314983444),(87,9261364533069216522436),(88,17282053177007426723718187985863229444),(89,53199193175658590463164552),(93,1148557008569802909),(94,98966247743509),(96,7121168376110237786133),(97,141304359002176),(99,17249050750),(101,102265051635861),(108,1823973793681547270),(111,125907236135081),(113,1153060607123431581),(119,1819671957122490385),(122,9445881513402145546409),(124,468430992672219143),(143,954862087519248519),(153,7969961830870668173448),(161,2535529008627396288674104045092910),(162,47832312815641),(176,972865490711109768),(177,30225949706237499448532996),(178,490925348289396781),(179,563000534983155748),(180,140754602934444),(181,9408699764637844086932),(183,9224371956933029240979),(184,51682885394454),(187,1148517422124417159),(188,42207248647614553676782130088520089747),(189,1153060605781156000),(190,633902378359451046648762146968),(191,69825297096763),(192,292763115857453076),(193,140199880605846),(194,106113677860892),(196,62870636581021727692275848),(202,3837314625581896466439),(203,1098984424098398236),(207,105015239254048),(208,140203236565190),(209,468430992873914404),(210,69827377356839),(211,17249050688),(219,130618134431408136),(221,88255606532848564664836100),(222,292768063391211537),(223,563009333223759925),(233,140203236073625),(238,454892702778163205),(239,722988418740655753939327975428),(257,67623992074276),(260,2140029502325107515398),(261,140203236565158),(264,1108012515215138985),(279,1819489987679658030),(280,1148557009240973340),(281,959372835650085017),(282,1153061709118423233),(283,92919873806472),(285,69826371051545),(288,4706083583113257583045430704406660),(292,302090316577803481804960055340),(293,104464947290247),(294,37478951172067865758367772),(306,633902378359595182179548192902),(309,633902378470266619079974944941),(311,77380661434359819338956990),(319,127006881947798),(321,127005741097110),(322,9445872513899539570869),(323,7121204404911619489820),(325,544992735892529237),(328,83571407249473),(336,92918665478196),(339,127005741146262),(340,9445872497404247711892),(343,83569192656981),(349,9445872506202622533789),(358,257522661737749244834262409248),(359,1648378493358686271),(367,6678405983748827086872),(368,1031430429688012936),(375,103366241058964),(380,99517413433477),(384,12752044182),(388,135252682383510),(391,6494042136800291659911),(392,684593878107979829),(395,35738154827823),(426,106115557081245),(428,103915996954781),(429,139100905971886),(430,139100905914525),(442,9408969986663605567636),(453,140200686117036),(476,140200686035104),(477,77378373754336014173970577),(510,140204444541154),(526,224306412503116),(539,70126110225840184721842312),(542,125359158239381),(552,139103590449316),(556,77380624464302782478155950),(591,990910679573102740),(595,77380587570808037050065044),(603,75264635322568359554629783),(605,609138438938087863865838977175),(607,999917878962077846),(610,9002984002601855647877),(644,3431499767861163425820),(652,139103053660317),(667,17047478486),(672,1148522370530853014),(678,9002826343625522135142),(683,468429892825489444),(687,1062977070777794724),(690,1071984270166614182),(695,1783494178157273166),(700,1153058409375523029),(701,140204578291884),(719,136905574113495),(725,16711983319),(731,140754200232105),(744,76473561146694288360972484),(745,9335097462319832473764),(778,68725651431484),(810,17114800357),(823,139104932790487),(825,140754200363223),(833,1044928033289609351),(851,9482765981703577444505),(857,1153060608667254972),(859,382838957635182617),(865,1076430138117963838),(869,1153061708313116862),(870,125355601207437),(880,213856219611140),(881,47830903496724),(883,218254266122244),(884,414377898519330836),(885,213858904293420),(886,222652312633348),(887,224851335888900),(888,1153061707843117231),(900,3318037),(906,3252517),(914,216057927548972),(916,217707194990636),(917,213861052039244),(918,222105241501740),(919,224854020571180),(922,8523595835),(927,1148536666665402575),(930,136901815607429),(932,3252549),(934,3318085),(938,3318087),(942,217709342736460),(947,68726725025851),(952,127006345101462),(953,3763397025106856566790),(954,69521204589670400624230553),(956,3984965149811403989012),(958,3984965149812410720297),(964,3837377668281373466665),(966,18135842856281024290144260),(967,1031443076219535496),(968,604183655912792297255614988436),(969,1044962122311188646),(970,1044962122311188649),(985,810733700538114069),(987,689132662241525788),(1021,1067469668241670228),(1034,1035953266741813289),(1044,69827377741886),(1045,51682885672982),(1046,6383316631413488566420),(1047,68726255427661),(1048,69825297276990),(1049,9408812373322977894598),(1050,77380587633871627382128813),(1051,9445881522748330311893),(1052,50583374045204),(1053,69827377725500),(1054,972894631594729605),(1055,270245118056046617),(1056,495453140528439366),(1057,119305065365528),(1058,14563606552),(1059,9408979022452780179644),(1060,66498890031610683836121220),(1061,14563876948),(1062,14563876950),(1063,9335151507164830122197),(1064,9003074083391570215081),(1065,1040449725516685462),(1066,572017632124526614),(1067,1139529467276443853),(1068,9445881522748867313852),(1069,125352446599271),(1070,17181909208),(1071,837769048171552933),(1072,135802303979668),(1073,106115355779241),(1074,972894631258988692),(1075,1153027620096778400),(1076,136905573990569),(1077,1153060608197492924),(1078,3320765255823988736044),(1080,1098981675319402643),(1081,1098995419684708499),(1082,1153027620231151785),(1083,118210855846020),(1085,9445881513402212679855),(1086,9445872513898734166197),(1087,1121523864993710215),(1088,140200484683926),(1089,140200686010518),(1091,140199679328406),(1092,3837386660635610390535),(1093,77380587606836832189685934),(1094,105007722922016),(1095,9335025395928627650708),(1096,134153036538004),(1097,105015844151461),(1098,1153060606586618013),(1099,972894631258988691),(1100,1040440926672175236),(1101,1071984270166769830),(1102,1071984270166769833),(1103,139100368904345),(1104,104465350074518),(1105,17114325164),(1106,1044941227764777096),(1107,88521223381056),(1108,1153060607592603709),(1109,47834460618772),(1110,14161330326),(1112,46733808001044),(1113,1153060608667254963),(1114,8560158544446727987336),(1115,572008835561537558),(1116,118209446723734),(1117,1153052358101770376),(1118,84122774061188),(1119,10268893316),(1120,106114214838408),(1121,9445872482559699689625),(1122,74357940935342691024781490),(1123,7932820611758193541265),(1124,121504424476732),(1125,7969714102104837128325),(1126,1044961022799683748),(1127,1044953875101622408),(1128,136905708339413),(1129,45633759518740),(1130,1148554810553598168),(1131,69823350833184),(1132,9445881522749001547998),(1134,2140029502323630850052),(1136,554002134774620196),(1137,136901345706132),(1138,3837386693623106936873),(1139,9224471042172615540923),(1140,3837377660034230853670),(1141,12013912236),(1142,139100368904325),(1143,76473634987712128990462130),(1144,414377900465627165),(1145,1153058410315186357),(1146,4612100396326712680473),(1147,140750441676957),(1148,77380034150470326601253037),(1149,562985691106377760),(1150,1067421839351357493),(1151,604184865318429943426855182458),(1152,67626139820052),(1153,9187541525778134745284),(1154,1153027620096827559),(1155,77380550686333686760472748),(1156,83015275585556),(1157,563017029805252677),(1158,69823350931488),(1159,134153036538020),(1160,1040433780048076967),(1161,1099004215777730733),(1162,106115557138606),(1163,563000536661000252),(1164,9335151507164830122148),(1165,382843355278901268),(1166,1098981675319574661),(1167,1098977826827509908),(1168,382835108740366361),(1169,71333560125763489279221905),(1170,139104933036263),(1171,68723436593188),(1172,1153061708783009985),(1173,589329282504707858800415850583),(1174,1126004373065261210),(1175,81915763957782),(1176,9445881522749001547966),(1177,88516524711956),(1178,8560320698775009263749),(1179,238708374114467845),(1180,62870636653085369849487502),(1181,68725651243059),(1182,563000534983155732),(1183,136904768676053),(1184,8449599696438547423365),(1185,454896551270359060),(1186,1071986469257216049),(1187,9224480056518695886995),(1189,1121531562716471449),(1190,1121530463204860057),(1191,9335025395928627650713),(1192,382841706011574301),(1193,999917878962200729),(1194,623995531359238162279860240532),(1195,990910679572062229),(1196,9002984003701568995476),(1197,562985690770677785),(1198,69827176357953),(1199,572025877857533981),(1200,486445941139071012),(1201,292763116058705949),(1202,562997787881611284),(1204,1153052362061488304),(1205,136905708437720),(1206,562997787881611289),(1207,140754200477925),(1208,16980123808),(1210,139650863194285),(1211,16443228326),(1212,1148549312122667180),(1213,9298023809294114586780),(1214,69823350874141),(1215,118207634522244),(1216,127005539614855),(1218,1121531563521908952),(1219,9003038032051945513128),(1220,135253286338695),(1221,38387490413869084560539692),(1222,140754200355032),(1223,222657480679500),(1224,73752444805181622010978437),(1225,1153027619291398301),(1226,140750441848992),(1227,74357424264355398253084825),(1228,9076838540034976899143),(1229,972865490711134341),(1230,972894630654935133),(1231,136904567349401),(1234,127006345150639),(1235,140200686010534),(1236,4949452701291341344343972727504932),(1237,103366240837765),(1238,9076843046387409870919),(1239,1153060609606852796),(1240,69827377684542),(1241,7969952822025031950489),(1243,1031445275242807444),(1244,124807187701924),(1245,1153061709118496990),(1246,604179122219675351011686326332),(1248,1144019871287713966),(1249,77380661420818231446536326),(1250,1031423832416747653),(1251,9445881521099733713007),(1252,135255970693295),(1253,1153061709319479477),(1254,135252078354582),(1255,1139548706582134934),(1257,127006345175190),(1258,76775866442597092035838100),(1259,217707664891948),(1260,572025877857574941),(1261,135251876954175),(1262,140199880654998),(1263,544992186539229222),(1264,69827377684545),(1265,140200686035094),(1266,1148553160883183793),(1267,959375034069352613),(1268,972894629648466067),(1269,136901949825159),(1270,139101174472878),(1271,562996688168853533),(1272,9445881518900173586611),(1273,69827377872958),(1275,77380661402830222222934182),(1276,140754200363189),(1277,84122774159492),(1278,959366238378991749),(1279,1139510222869659781),(1280,92919940923524),(1281,950352440175247492),(1283,140203236540585),(1284,9445881489758954578080),(1286,9003002017000365129797),(1287,1747442840008957956),(1288,564567155771003225575670390932),(1289,4612172464368527310884),(1290,382843355748802580),(1291,31131979875570177766735876),(1292,9445881522749001416894),(1293,77380587534779238151790760),(1294,869298093987987519),(1295,9445881522747390746814),(1297,46731391868947),(1299,121501739794452),(1301,1787975784061992985),(1302,9003002018649834405909),(1303,68725651243067),(1304,14429642884),(1305,69827176046639),(1306,69825296998447),(1307,9408979022453853921468),(1308,81915763957768),(1309,1098981675319459988),(1310,4575283472122610548780),(1311,127008492937429),(1313,3099395315889445421062),(1314,1108007568553975958),(1315,1148557009711120606),(1316,1148557008100319422),(1317,140202632290485),(1318,563000535318634528),(1319,68725651284027),(1320,468430992873758767),(1321,382828510462550021),(1322,486445941273698340),(1323,9076843046387410583687),(1325,139101174407316),(1326,486445941273698372),(1328,139101174407332),(1329,200664764760108),(1330,37480722140567033904218156),(1331,69825297129531),(1333,141295700901952),(1335,1153061707843354814),(1336,1108016365720871127),(1337,140203236540631),(1338,468430992873545735),(1339,1044943978355630216),(1341,572025876515348512),(1342,108312969494662),(1344,68723839295520),(1345,77380587620352029118341288),(1346,1130501373072236638),(1347,468396903785209861),(1348,1148555359436914878),(1349,127008023158934),(1350,35737349513248),(1351,1148557007965880501),(1352,118210252152982),(1353,140203236450473),(1354,105011884277854),(1355,12953575596),(1356,69826370846779),(1357,623995532318581461697774715028),(1358,9445881522748866920621),(1359,1107991623152009366),(1360,4095636594410358423596),(1361,631424986680919950936589779111),(1363,1148553160413692070),(1364,1819489987478298665),(1365,1108013067185963183),(1366,140204712566957),(1367,117110941851805),(1368,1153027620096835759),(1369,9408947493957323702462),(1370,118761685926023),(1373,1148553159809441964),(1374,131400163344478),(1375,1786065),(1376,1153060608197230779),(1377,9187505472788638302376),(1378,1031430430090764457),(1379,9076798001593164415123),(1380,1121517267924459668),(1381,12953534641),(1382,119861197504711),(1383,959366236432547972),(1384,118211795656837),(1385,73752444949314404689027219),(1386,122060287959175),(1387,69827377872990),(1388,9445881521099733713071),(1389,1153061709319676109),(1390,959366238379032733),(1391,604181540181999570305777287332),(1392,16711688373),(1393,4362461201),(1394,562985690770808864),(1395,3837386693622905561120),(1396,4021840609817492029444),(1398,1148538315999994054),(1399,8560104498502151766149),(1400,563017030878896181),(1401,136904768684225),(1402,16711876801),(1403,17181909205),(1404,1035950524204638342),(1405,972877036053012613),(1406,1153061709319880876),(1407,122601385640006),(1408,1153060609606852828),(1409,140203236270257),(1410,1044961020786016365),(1411,9076798002144061571225),(1412,9408979023553902420158),(1413,104465349918855),(1414,9408979023550479843517),(1415,140204444549336),(1416,972895730300928153),(1417,84122438541444),(1419,8412674663849263308932),(1420,73752887527039391577047172),(1421,959370086871089300),(1422,9003056068993060610221),(1423,9003074085041173471396),(1424,140754200477940),(1425,5903665252851260727429),(1426,1121526065091354820),(1427,9076770979996407218326),(1428,1139516820744937641),(1429,9076834016644946051240),(1430,125908847091925),(1431,1035925232349929606),(1434,9187469459386929922181),(1435,66498779337639292866560134),(1436,29139004497942),(1437,1153061707239112879),(1438,990910679572783237),(1439,9076870068535266394319),(1440,1071984270166999255),(1441,70126147096801536703266948),(1442,77380587633871626241056925),(1443,1031443076219551892),(1444,9335178530960543547549),(1445,9076770979996205965462),(1446,140204444647640),(1447,9002984002601856114836),(1448,292768063391268881),(1449,1076417492459208774),(1450,1153058410180960472),(1451,47833118089224),(1452,9076798002144061571207),(1453,17114800359),(1454,81917643235378),(1455,139102651064525),(1456,1044953874698895496),(1457,9445795942808658911401),(1458,1031445275242569881),(1459,968373436022988947),(1460,9003002018649833898131),(1461,9445804952206936891567),(1462,125908376821907),(1463,1071984270166909094),(1464,127008022667411),(1465,9187469458837173674137),(1466,1153061707910340784),(1467,9445795942808726134960),(1468,1153051262549876912),(1469,125908511531215),(1470,1062977070777794597),(1471,9076798003793396162710),(1472,9003074085041039106244),(1473,135251071516819),(1474,118757994471559),(1475,136904768790744),(1477,140204712960220),(1478,140200685912214),(1479,127005539770518),(1480,959366238378950809),(1481,1103508916796055702),(1482,972895727280791687),(1483,139652943691981),(1484,1139527816666587289),(1485,626473226745202394264494555204),(1486,125906229469332),(1488,99516071190662),(1489,1031427681311695017),(1490,127006345150630),(1491,140204712976574),(1492,9408911461862038323398),(1494,604186074354943536044875022504),(1495,1044931332160127112),(1496,88859885128367218314510342),(1497,1139540462862344349),(1499,77380587633871626241040558),(1500,563017029805056045),(1501,9002826357370961207429),(1502,69824827506713),(1503,51682885672985),(1504,720660063086346385),(1506,69824827367446),(1507,1031423832416788613),(1508,105007723020320),(1509,1107991623152033961),(1510,562985691710226461),(1512,9408965512754617655486),(1513,103912372183072),(1515,8560104494653659848837),(1516,106114617516182),(1517,69824827367449),(1518,959382181498790021),(1519,631424986976139899957829845014),(1520,69823350931481),(1521,140203236565207),(1522,972895727750684807),(1523,9445881522748867059900),(1524,9335097462319832539309),(1525,125908511531156),(1526,544996034964398118),(1527,8560104498502420471974),(1529,140204444647637),(1530,136904701550745),(1531,135252682432678),(1532,761196308224721044),(1533,17181942009),(1534,140754200461544),(1535,1044931881915957381),(1536,972895727750684820),(1537,9445881522749001154735),(1538,544992186538844167),(1539,544994935452770340),(1540,75566940623003356736667826),(1541,47833453633555),(1542,140754200338601),(1543,9408979022453182972082),(1544,423386199231766547),(1545,9371702663459204046949),(1546,572025878461669447),(1547,117110136283270),(1548,73752592523266994566766726),(1552,50033618206745),(1554,3763487110841554223108),(1555,8006756218936638054553),(1556,1022438075987951764),(1557,1044931881915957401),(1558,122610379309262),(1559,1044931881915850887),(1560,16980582569),(1561,86321931657350),(1562,139652943814862),(1564,130857387729065),(1565,8412679160296561352741),(1566,136904701567189),(1567,901257829137551587253078556713),(1568,1071984268623061157),(1570,1475820599486753849348),(1572,136904567357609),(1573,1153060608801571021),(1575,122060287959187),(1576,633901773675279400087896686748),(1577,454892702778335252),(1578,118211661512857),(1579,8707908163811694452869),(1580,47833118089236),(1581,1787942797505085444),(1584,562996686692458525),(1585,9408965512754617893036),(1586,120960574496901),(1587,8117526774614708363397),(1589,3763541157889266212870),(1590,135802303979653),(1591,1108003717779865753),(1592,13745237663752),(1593,13745371881480),(1594,382835107062530056),(1595,135252682358823),(1596,972895727750684808),(1597,68916630976864702724112537),(1598,9445881521099197178046),(1599,69827377856604),(1600,549493036447842323),(1601,707149264137011332),(1602,65287787225962336325009542),(1603,69823350833177),(1605,135252682383526),(1606,468429893160902701),(1607,391859901187923993),(1608,8560257638483614703761),(1609,31131795439656287464644612),(1610,14610393324560448962604),(1612,122601385664537),(1614,35738154827793),(1615,414377900465627161),(1616,69827377856572),(1617,1044931881915711525),(1618,90713736257556),(1619,454896551270432809),(1621,572025876515299353),(1623,19647184611749197334495236),(1625,382838957232390169),(1627,4464575992130506661895),(1629,69826370871355),(1631,68726724976693),(1633,105011884302423),(1635,35738289143825),(1636,554003234286264358),(1637,468430992672546863),(1638,7969952790685863182469),(1640,14647097629632178044934),(1641,391835709247488007),(1649,906210194384828244073138995238),(1650,4575211414528572620828),(1653,3763563672035219521540),(1659,4612176961917619044372),(1662,454899300049461268),(1665,801732003204415590),(1666,292763115253374996),(1667,3726535066004918345748),(1673,105561640091735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751536,get4 s2751536 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751536 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbb4130801f0375 0x15ba0ddc33d0d3a 0x123407080f30dce 0x92c14343138922) (w 0x6ec09487e70f4e 0xddc245856f0e2a 0xc4c4f786790242 0x12b401f8ad7089e)) (q (w 0x3cc46e41bb88ea 0x123c5dc817f01c2 0xfc14481bb1076 0x20a441584ad15ae) (w 0x1400084750cf2 0x1e5a0bfc28b010a 0x1eec45381c101de 0xfc5fc86ed0dce))) (q (q (w 0x35c07080f101e6 0x48424880ef895a 0xa2c04284751056 0x6ee04284750622) (w 0x16a42e28649015d 0x7fc11f40af9602 0x226413f424b97fe 0xc462168ce4850f)) (q (w 0xc42189c67f12b9 0x854406431187be 0x113c36083770602 0x25f4189831118d6) (w 0xc4601f8121085a 0x1f9c408818512e1 0x21ac00881fe8627 0x17c44f686ef1176)))) (q (q (q (w 0xf7c233820d083a 0x91c406840f048a 0xb0413f85b50106 0x20443f381a7025a) (w 0xb7435c831309fa 0x48421683c109f2 0x12b4188803f07ba 0x21400284751056)) (q (w 0xabc0dd817f0516 0x48407740058516 0x11d4042882b1072 0x1e9a077c0050516) (w 0x11d40428005193e 0x97c0f0400581de 0x143e5408585d2 0xe545db40018002))) (q (q (w 0x3be36a8bfc800b 0xc0c11e82691145 0x4407417f8cc2 0x1eec07387a68377) (w 0xa2e5e5891484ff 0x2572157c52d177d 0x330c18143118cee 0xa2e168828a8627)) (q (w 0x2ff218ac0110dd9 0x8da18cc5b30dbe 0x17942bf42378102 0xc762da8bae8637) (w 0x83e15a820f0489 0xad418fc5eb0c19 0x1572195c35b0d56 0x95219bc5c50b52))))) (q (q (q (q (w 0xd6c5d189b90ba6 0x16bc1218247051a 0xbba146c1ed0106 0x15fa1a5c10906b2) (w 0x217a1a6c6bd0bae 0xd3e17982ef05a6 0xd462e383cd0abd 0xd541b285e9120d)) (q (w 0xe7602a8b56870f 0xfda20bc3dd0959 0x1066208841508aa 0xf7e29483df0965) (w 0x158200fc01f1429 0x204a20dc6210c5a 0x2624007442993c2 0x10c61968a1c8857))) (q (q (w 0x184221aca630b81 0xd541df444b88d6 0x100412244658386 0xff2255c2150f2a) (w 0x25e42b244df8c4a 0x782270cba505ae 0x138e17482eb0672 0x1acc272c5cd04a9)) (q (w 0xda4158888a89cf 0xc6c12a44e99186 0x13f600a82ec8637 0xeda281c93302f5) (w 0x142e16085cd152e 0x28620bec68702f9 0xd743584005800a 0x136e26d885c8a47)))) (q (q (q (w 0x2fea292c6411641 0x32418345298db2 0x14ee19682ec8a57 0x2caa292c6db0a49) (w 0x2c222a4c303120a 0x22a43bc454b871e 0x178c44d455185da 0xe2e2e6838a8acb)) (q (w 0x6ea2b5c5e30c1d 0xf3462841bb8a52 0x15b62e286490ab6 0x18222b7c529101d) (w 0x2c0c2f08ba70716 0x15b62a1856c8717 0x15822bbc0831169 0x10921e9c3d303ee))) (q (q (w 0x2b2c1e6856196f2 0x202a2c1c55b0d12 0x17142dfc7cb0b1e 0x16fa2e0c5870c12) (w 0x16fa2e1cacb1582 0x15b62c388c30ada 0x15b22e9c6491231 0x15bc24487a70b86)) (q (w 0x17942e0456d8376 0xd5c4f685c19596 0x15b62b781bb0ada 0x170e16082151855) (w 0x9122efc2d71749 0x170c2b6461f90c6 0x6ee3d381bb0b0e 0x26bc56086330b05)))))) (q (q (q (q (q (w 0x20322b6c5c50c92 0x304c40d41bb8376 0x160e2c3856d0716 0xd5c4f68acb10f5) (w 0x161c40a85c5135e 0x170e41087cf0d0e 0x23020ddc6dd0375 0x1ea233ac083042a)) (q (w 0x15b43e6467b8ada 0x314421c86108cfb 0x202c32485c510d6 0x161c24482c11186) (w 0x161c33d867d0002 0x16342c486dd0002 0x19ee0dd856f0002 0xa5c30485c51015))) (q (q (w 0x2b2c3e580830c3e 0xd5c4f680010b0e 0x16242c6867b0f4e 0x1b740dd856f0002) (w 0xe2a33dc2af0377 0x3264054467d8b36 0x14a40dd867b104a 0x14a62d3856c8153)) (q (w 0xedc2b6cb29152d 0x25616580948cf7 0x170a33fc5291015 0x18dc54245838b06) (w 0x87c15785828b87 0x20322c1c0010b1a 0x42c6821f0b82 0x160e2c1835713da)))) (q (q (q (w 0xe2e3ee838b0fc1 0x16241c580ed0a05 0x206a1c5c0010b0e 0x12a41c5817d0a52) (w 0x5f6160867b0282 0x160c34880630fa5 0x2a41578bbf0a42 0xabc0be40638376)) (q (w 0x18e03181bb0152 0x2ba0bec20d0495 0x11d445583c1144e 0x42c3817d0f66) (w 0xd9c4f687cb10c6 0x160c1b1836906ae 0x1b740dd80a900c6 0x2a627c80ac80c7))) (q (q (w 0x1f9a056cac11595 0xfa42b2406380c6 0x2bf42e680f482fb 0xf342e840f58bc2) (w 0x92e233856a8377 0x18cc3458aab09cd 0x178c59f438b8d62 0xdc42f48afc87d3)) (q (w 0x162c52a437186ba 0x100c133861089cf 0x16944818bad0aba 0x1a2428886b48a07) (w 0x1a2c55582548a23 0x164458f45658c66 0x160e2f78afc8ad7 0x170635686331759))))) (q (q (q (q (w 0xb9a2e8c0590295 0x198c53845ef83a2 0x1a1626689528cf7 0xd4234ac2d1178d) (w 0x166c0be43518b4e 0x1a5e2c588e482fb 0xcda099c4cd0265 0x19441e943378c92)) (q (w 0x13363328aaa87a7 0x29921f4c59b07d1 0x11e461046a184ba 0x1b263308c6288f3) (w 0x30621b8c6d106e1 0x168c25546db8ca6 0x142e36e850a8957 0xe1a372c58b187d))) (q (q (w 0x190c28143878dae 0x19341b788708a07 0x101c202820e8de7 0x7ec16982550942) (w 0x156459b800904e2 0x18dc35a863d094a 0xbbc326851705e6 0x3182169c36f022e)) (q (w 0xda41c345598692 0x1bd632b8924870f 0x1ac4359868b09c9 0x183a37bc35d09cb) (w 0x103a37cc4670bd6 0x7b419b46fb87d6 0x1bfe0ea82ea8dfb 0x1b2a380c9ad0d81)))) (q (q (q (w 0x182428e828f09d6 0x2c042e285a7050a 0x26bc1ad85e90176 0x56205dc6d10d0e) (w 0x1b645aa428580e2 0xd3e1ad834e8a3b 0x20543e685890f9d 0x1c0e2c6880c8d97)) (q (w 0x228c5d347058f96 0xfa40dd84248e0f 0x2e6a385c5430c92 0x2ea2386c5c50c92) (w 0x220bc521082e 0x1c32387c56f0b7e 0xf045f4835b0aca 0x19942e286490ab6))) (q (q (w 0x1c2a388c543099a 0x9b4386862b0d12 0x150c2ad83c10ad6 0x161c38785c50c92) (w 0x1c2e2b784750002 0x150c38587111759 0x161c38785c50c92 0x1c2e23a856f0002)) (q (w 0x1c36316863b0609 0x15bc000870b0e09 0x15ac1368bac8e17 0x1c04256470f8a86) (w 0x3d2380c3810a5a 0x105c4dd40f58da2 0x204c34386d10bc2 0x15bc000858708ea))))))) (q (q (q (q (q (q (w 0x742248c24882f 0x123c2468535017e 0x8445db84f909d6 0x12bc25683dd007e) (w 0x1b445d389bb0a42 0x18b431986251026 0x1c2c23a84a9082e 0x162441040bf8ace)) (q (w 0x162440642119036 0x2fc20bc80b0002 0x216c406448d8ade 0x18ec0908b8e8e23) (w 0x11d42968701095e 0x1c2c00086650b0e 0x105c2b78063091a 0x1994380448d8ade))) (q (q (w 0x2fc000858708ea 0x15bc246854300c6 0x13e447887ba817f 0x1b445c5885906e2) (w 0x171432484751026 0x12b2380c7db091a 0x14b436085698ad2 0x423a880d0702)) (q (w 0x1c0405f856f00c6 0x2fe326834e80c7 0xb408e80c91399 0x2ac5ce836f06b6) (w 0x7b419b80610c5a 0x1c2c244848d051a 0x1894358402d80c6 0x135433540618c66)))) (q (q (q (w 0x4760eb855080c7 0x147436c85c50a05 0x1204447428d8a86 0x7144c943378206) (w 0x24d4015849e869f 0x20d441b436f87b2 0xc2a1ecc64b0d0e 0xba454b8219058e)) (q (w 0x1994196836713da 0x140e2c78778891b 0xb2c0b88ceb0961 0x1fec2ae45518c3a) (w 0x1fd432485430b2a 0x154417581cf03ae 0x334c094814900ba 0x159c34887d70f8e))) (q (q (w 0x1654466456f805a 0x75c405866b8a86 0x1742a882eb039e 0x4a466985670292) (w 0x1e9c2b787cb0fb6 0x2ffc13881fe8aa3 0x144c212456f847e 0xa3c12a47018a1a)) (q (w 0x1abc138823e851f 0xc0431b83ad152e 0xeb60bd8215171e 0x1c2e160850b0c21) (w 0x95238bcc590fcd 0xcfc396471b84da 0x18a41d6433f8662 0x51c0908b8f091a))))) (q (q (q (q (w 0x1f6c36e817b0352 0xeb62a887170b3a 0x1e9a246c2c905d1 0x18ec5d243ad875a) (w 0xf742eb83770b0a 0x12bc25988551062 0x329411f45518cca 0xea21cdc29d0736)) (q (w 0x161619c82ed04b2 0x148e32585170a45 0x18ac31986770699 0x19dc55e892a869b) (w 0x19dc54a86330c6e 0x1c7e5ed87e68e2f 0x864390c1210aa1 0xf561ea84248e47))) (q (q (w 0x1c5a37bc2190ded 0x145c37b86b10a5a 0x1c7c32587bb06d2 0xb43f983ad01ca) (w 0x174237bc71f0dba 0x1bdc3ed45d18256 0xe8c1bd8aa88def 0x160c291437b8752)) (q (w 0x204c343851707b2 0x31c1d680e50f76 0xdc444a43ad8dee 0xb41d687f286e3) (w 0x107c2108534875b 0x1e9c1d687da8843 0x160e4cc84ac8a6b 0x2f12052c1310149)))) (q (q (q (w 0x160c36046f78242 0x43c00745839062 0xc44358472781fe 0x266c1434733865a) (w 0x258465340998132 0x1ab440585b903ae 0x35c50642879602 0x1cde325811d0f12)) (q (w 0x171440581d70aa5 0xb442547398b72 0x25f43dd473b8a6a 0x2423a0c5170e7b) (w 0x5cc220806504a2 0x127c0ac847f001e 0xcdc01081930322 0xcec3dd810b129e))) (q (q (w 0x255c1764021865a 0x16fc048c1d70f12 0x28b20acc7cb1016 0x73c35a82ed0c6a) (w 0x17142c8856b0e1e 0x1d04325802102b2 0x14d437b80990e76 0x2662278aa08043)) (q (w 0x1b0441884ad146a 0xce41c0852d11ae 0x6a448681a9065e 0xeda010c5670042) (w 0x1c5c2e185ff05f6 0x1994358838b0d66 0x64654b877082b3 0xcde2e186af0b9a)))))) (q (q (q (q (q (w 0x22dc42a83851541 0x109422483370242 0xd140ac850d0a26 0x1cd43258567065a) (w 0x1c8c3b841598a5a 0xd161d5836713da 0x4840b88ca70cfd 0x1f2c0ac8345066e)) (q (w 0x25c40c2852d0cea 0x14d401081a70fce 0x204c010c80f0c96 0x136428e41598fb6) (w 0x1fcc29a864b02b2 0x19842a54159805a 0x27b41d58b0a866f 0x1aac1d8831e868b))) (q (q (w 0x18c463d438b93da 0x2e045a343ab8c5e 0x192c2e283cf0b4e 0xbb41658a42889f) (w 0x143423f849c89b3 0xe3c586451d8c96 0x15ae0eb8c068a97 0x230219bc64b066d)) (q (w 0x32c25045c38106 0x192c344847f09ee 0x17142c8870e8197 0x18bc31e830289ef) (w 0x16d4233870a8bff 0x18242e2856e8c63 0x9122b7c59d1222 0x18f610681c90102)))) (q (q (q (w 0x26a233acc2702f5 0x303a30cc4730c32 0xf642a283730646 0xc8e286847f1716) (w 0x183a1b9c5e715f9 0x79417844038806 0x1b0656f85628d57 0x129425085b50805)) (q (w 0x19e03380928807 0x192c5d3832304dd 0x1734134860c8127 0x1ac429180928647) (w 0x9bc498850d0bd2 0xc8a049c6870c96 0x16c4031426f88ae 0x192c28b8b4480c7))) (q (q (w 0x2bc34483d48647 0x15ac40640af9602 0x1f6c40787cb1016 0x1cdc31a82868a47) (w 0xf043be42878c96 0x18d42dc84a50e1f 0xa1c19686b10d66 0x476325811d01ae)) (q (w 0x148c29e866507d1 0x16fc3e585b90e72 0x1b0a143c80f0fb6 0x2b2c2a4860d06ee) (w 0x18dc33b868b07d2 0xa1c357862b0c66 0x1832143c52d08ce 0x144c21285eb08ce))))) (q (q (q (q (w 0x169c2e0468b8a1a 0x2b2c34583670b8a 0x1714325835713da 0x18322e0c5470cfe) (w 0x2b2c18f467f88c2 0x24a18fc35713da 0xf64049c6611146 0x9bc46c43578952)) (q (w 0x9be2f3866115fa 0x2a3c28683730849 0xdce56d8aad1396 0x296c0d580d70dc5) (w 0x1a2e08882f287b3 0x1b040f98ab104a9 0x2b0443586330c6e 0x192c1b189af015a))) (q (q (w 0x1c4452e46c18b8a 0x10942f5856f101a 0x32c2dc85cb0782 0x202c33a84a7093e) (w 0x93c32584e90582 0xcdc254853704a6 0x94e4f684e48197 0x1c9c08781ff061d)) (q (w 0x94c12782c10196 0xf4412040cb8c96 0x100c2038405052e 0x90612784a1094a) (w 0x18d419181450f75 0x192c12982c10482 0x203c06587a70fb6 0x6ac48488a08483)))) (q (q (q (w 0xa5e129824f152e 0x1eec1b4850b1765 0x1e9c12080d7052e 0x32e325880f0196) (w 0x10942348067001d 0x7242e581050232 0x219c35982a90d12 0x38c1b1823310fa)) (q (w 0x192c129824f0196 0x116c1c540678582 0x83454b88750536 0x17ac12782c102f6) (w 0x32e289850d084a 0x109406589ed0c61 0xd5a065c5130a1a 0x9bc54e42418036))) (q (q (w 0x12a4049c64b0126 0x1434212801b1026 0x6e4098adb0482 0x215a057c701015d) (w 0x32408d424189ae 0xa5e28b87ba84a7 0x1492154c5f10c19 0x10bc1e3430f8cb6)) (q (w 0xcb426c8ca68647 0x154c21785b9146e 0x14fc0eb8cb70d2e 0xdcc3ed4337805a) (w 0x2aa40ca86ec8717 0x187416482cb003a 0x75c653878905da 0x100e19d89630b1e)))))))) (q (q (q (q (q (q (q (w 0x1a2a202c29f074d 0x2f6c48687a7065a 0x116e0d7840785a2 0x319458b44a58f76) (w 0xe2c19b880c894f 0x202c3e5864b0cfa 0xc7c14343378b7e 0x1c0429184670b72)) (q (w 0x192c16e811d0042 0x202c2df87cb0cd2 0x863f383371026 0x2e643dd83d90f4d) (w 0x1f9c01087db01c6 0xd5c04987008043 0xe64049c4a906e6 0xf4463342878042))) (q (q (w 0xcde20387da863f 0x16fc3e5864b023a 0xa1c40980211016 0xb4437b879086af) (w 0x92e2cd824a86e7 0xdce26b811106e5 0xcda1c5c37f0809 0xd5c28b87bb0806)) (q (w 0x8440587cb0c96 0x1eea143c2871026 0x1f6c0718337835e 0x145c19b40e3823a) (w 0x202c2df828701c6 0x1092010c0210f96 0x1b042e040e38796 0x9bc380411d8042)))) (q (q (q (w 0x17143258b8b10b2 0x474689426f8042 0x2c0433b826f1026 0x6bc5e942878042) (w 0xa1c28b87bb0fce 0xa1e1378813023a 0x204c1438311135d 0x8408e87e704de)) (q (w 0x47628684248043 0x9be1e784d70939 0x2d1a143c21b1749 0x484440431189ae) (w 0x13643c44357858e 0x24da1ecc1d7194e 0x2d0c24e440380ba 0xb3c35d440798ca))) (q (q (w 0x136636e8020859f 0x572272c21b1135 0x1b745b144e9917e 0x20c2d784148a17) (w 0x2e2a289c3cf09ae 0x18e40dd45238a2e 0x16bc1e7840e8377 0xdb4053835a8a4b)) (q (w 0x2e92053c66105a2 0x1b7443a45379146 0x23322b6c3630ada 0x79429b456f8b5e) (w 0x179c22b88d88a6f 0x26bc380862d0656 0x1b4434386fd1716 0x10940dd82408657))))) (q (q (q (q (w 0x144c28e841108aa 0xf3c32584d70106 0x1a0c15e81fe8377 0x35c29d4241985e) (w 0x18cc3258c290d6a 0x784370871288af 0x161417682cb0256 0xcec07282e9028e)) (q (w 0x13f627e814c83c3 0x78619d80e503c2 0x144e30f83890bbd 0x1bac1bf85db0d79) (w 0x1b945a4877b0cee 0xcec19783390f76 0x139c21783d9065a 0x75c34b8cb70e72))) (q (q (w 0xdfe01686910a7e 0x394227884b0f4d 0x1eec19d82ed01ae 0x156c0e784570a2e) (w 0x17141e785a708a2 0xb43ed837f1016 0x69c06387cb0c96 0x247c4f3437f8042)) (q (w 0x192c0888b910d4e 0xa440d3445785a2 0xdfc22b8021018e 0xdfe40680210e0a) (w 0x102a19fc0d9067d 0x19a023c415008e 0x1f9c33481a70196 0xe8a065c37f00cf)))) (q (q (q (w 0x1ccc10983a90736 0x57c06b87270352 0x16d40418c6509d2 0x1bdc325802d1096) (w 0x7ac424439b8e82 0x1be4107831d0e02 0xad442585b50106 0xe6c3ed8111017e)) (q (w 0x90439340bf805a 0x20c2da8c6509d2 0xe6405f801a841f 0x1c0424c8b60817f) (w 0x16d4041820f02ba 0x1bdc01682dd1096 0x1f6a107c0bf018e 0x31c325820f06e6))) (q (q (w 0x32c1bf87a7017e 0x31c0498812817f 0x32c05f8bdb0732 0x2fe23d8c108127) (w 0x6ea065c1b903c1 0x24c1bf87a70b5e 0x142c5bb80ae8377 0x16a42e281a70582)) (q (w 0x148c3dd40af8fce 0x87c05785470196 0x7865ed8812834f 0x1f6a0d3c0af034e) (w 0x2bc0f081a70656 0x24e1bf80930376 0x24b2057c4d90fcd 0x19c05741a78712)))))) (q (q (q (q (q (w 0x2be646824c80cf 0x562010c0c70041 0x24c01080c78d72 0x56444f84a482b3) (w 0xa4401080670c96 0x6a010c0670042 0x24c29a80210732 0x31c40986d100ce)) (q (w 0x14dc178401b8126 0x204c10a82d1014e 0x6c01080930c96 0x6c033864b08b6) (w 0x8416987ba8043 0x1994645401b8036 0x192c4274021842a 0x6c04985430b2a))) (q (q (w 0xacc059823c8037 0x70404381eb0696 0x4e4429406780fa 0x15f447c82548127) (w 0x18cc346868f099a 0x1b5c2f08b0318fa 0x168c2c040a7871e 0x166446a40c787da)) (q (w 0x1b54031415989be 0x1e466641bb8c8a 0x83e08c89c483c3 0xc2a120c8d3091d) (w 0x17c0db42918272 0xb4e029830a8567 0x14e218ec05f18e5 0xcae25f84c309e2)))) (q (q (q (w 0xdce2f683f31751 0x4e0a58013028d 0x1ca21bfc2a515c9 0x17ba1cdca4d149e) (w 0xe42ba4457868e 0x116e602814b006e 0x121416c813b01a9 0xd0c3db82f28933)) (q (w 0x2652252c2dd065a 0x1b5442e44bf8dbe 0x137e16b8aca89b3 0x4fa1bcc3790d41) (w 0xd2417644e98192 0x23f42af44f181ca 0xbb417481cf0c2e 0x6c3f9450b867a))) (q (q (w 0x16cc4524523805a 0x14ee36a84da8a6f 0x15fa2cac4f90d45 0x7464945a38b36) (w 0x1a1c36889ae8b83 0x3860708cd08bbf 0x136a2f5c477091d 0x185424744db8dbe)) (q (w 0x187e2dc8c7e8bdf 0x522063c663018d 0x3ac3764631806e 0x194c24e40dd81ba) (w 0x19f606b899c8ceb 0x269a087c10f0945 0x1a0e16889e3009e 0x2c6a0bbc13502ed))))) (q (q (q (q (w 0x332c166468b8222 0x24ec65342cd8a7e 0x1a9e1558c9c8d1f 0x93c133827108b1) (w 0x1aee2d2893e84e3 0x1b0632d86df12dd 0x21a2361cabf0829 0x23ac54f46e38996)) (q (w 0x145428784248dcb 0x1be63298ad28def 0x1bf6131825d0751 0x63a38bc5430f25) (w 0x5ca391c0c901a2 0x64e0c9817389de 0x1be2399c05f18e1 0xcb42ca46f98902))) (q (q (w 0x15c1564595936e 0x1c9437687310256 0xea41d1827d0e5a 0x4ae4c38aca80af) (w 0x2a239bc3430d4d 0x2a6248848f0782 0x1282087c3d1021d 0x133c33744a18a1e)) (q (w 0x96c12c82ec8cdf 0xac066800e8e73 0x1d060da8b508e77 0x112a3a1c9d7074d) (w 0x108c28f444b8b9e 0xa6412a4747883e 0x18e36c80628533 0xa623a5c0090235)))) (q (q (q (w 0xc84308860f04e6 0x1d462eb8ad68533 0x167a0cdc19b1051 0x137c1db47539726) (w 0x70c504846489bf 0x1d6e36f898c8eb3 0x2b23afca2b0eb9 0x352056c2b713da)) (q (w 0x13cc31f40d585b6 0x33606480cd0982 0xf5416dc5c70031 0x15be0f7856e8ec3) (w 0x1d8e2688667160d 0x26ea3b2c6611575 0x172400c47698dae 0x1b744f685288ed7))) (q (q (w 0x1ad42f986b08edb 0x2b636e80ac8be7 0x2e5a358c0791625 0x197c523476f883e) (w 0xeee16283ba8eef 0x1dde2f385330eed 0x17c2167c2cf0d7d 0x1dee30586110dae)) (q (w 0x199c16c813b060d 0x1bc1f585248efb 0x36006874a8a4b 0x29ba3a5c25b074d) (w 0x1b4456d477f8dae 0x1634380048f03 0x2a2a3c1c64b0da2 0x23723c8c3d11462))))))) (q (q (q (q (q (q (w 0x1e5629f8a5108b6 0x9a61908269051d 0x2f5c471428f847a 0x16860f582150b42) (w 0x1e7e3128621154d 0x1f643d280e50f71 0x1ece00b83c68f43 0x295a3dbc12318b5)) (q (w 0x23121f8c66507e2 0xc841794487890e 0x34c4e947c185a2 0x1f0632880cf0f82) (w 0xca444880c913a5 0x19943e0863f064a 0xca632882d10a86 0x150c10c8b1d04a9))) (q (q (w 0x14aa3e0c3290ca2 0x14ae33287c105a2 0x7cc2ae827305ed 0x1f04295831b0ca2) (w 0xb442a186650652 0x3c2a183f08637 0xc6e18d854307a6 0xca633283f514ad)) (q (w 0xc6a1f8c48311dd 0x2454489431b8b22 0x26021fac651152e 0x221c4ea4483827a) (w 0x1f22295c2d1123e 0x1e5a3e0c7c7005a 0xa422347c5836a 0x1274287800c8053)))) (q (q (q (w 0x224a223c47f0946 0x135c0f047c785ae 0x193c1e7876a83c3 0x6de07281b68ed7) (w 0x19dc3098b530d9d 0x20a41448ad68f9b 0x1f3e32988728513 0x9ba355c35f0d55)) (q (w 0x199c148426f8c9e 0x18e32080628523 0xfd23a9c4cf0ea5 0x1b7429443f5871a) (w 0x13de32484f68a53 0x29a253cb65094d 0x9a414c40a78cc2 0x159631585648533))) (q (q (w 0x1c2a146c6410519 0x193c20346418dba 0x116e2c4845a880f 0x2fba385c5890f29) (w 0x841c48a9710c6 0x16e45be4795842a 0xf0424581bf02ce 0xa41a847d1867a)) (q (w 0xf3416d40298b8e 0x1f5618e87b085b7 0x15a6296856915ad 0x8ea3ebc8a317ed) (w 0x1a5c40647d98bae 0x1b7c47947dd9016 0x1f8601687f48fbf 0xc0a3fac2590aa5))))) (q (q (q (q (w 0xd2441f47fb952e 0x20c608682ee9057 0x1fda41ac10316d1 0x305241bc02d0036) (w 0x28c12a4839889a 0x20fe19e8cc68147 0x28e31d82d70145 0x7b45628863047d)) (q (w 0x186627c86189093 0x26da427c1ef048d 0x3f421548538a1e 0x22e242ac2d1021a) (w 0xd9c135485785a2 0x144e10a851284d7 0x175242dc6451699 0x3282222c275088a))) (q (q (w 0x1dfa42ec5bd191a 0x1cac507477f871e 0x1d0e51587428e57 0x28aa42fca2b13ad) (w 0x4a425948638362 0xf5e1eb849e90cf 0x1ca2434c9c91655 0x21c61c5886f9456)) (q (w 0x21ce1f7807f1909 0x108e20f84230a35 0x18e45a180251199 0x190c2d288d490f3) (w 0x28e31480a28b4b 0x18d42398aff0d9d 0x21f62cd80a690f7 0x221612a857b11cd)))) (q (q (q (w 0xa12445c29f0e51 0x31543b14107820e 0x2f640518304850b 0x213e03d884e8147) (w 0x1d7a447c38f13ed 0x676293819d0a5e 0xd8c32680ad0255 0x21ac50d40ad8582)) (q (w 0x1a5445f83088257 0x21ae48a87da8ebf 0x1a44ac42d1215 0x18bc2954007950e) (w 0x6c3f048998c4e 0xc9619282548fc3 0x1f6a450c7910821 0xb445c8437586ea))) (q (q (w 0xd8c05683be914b 0x12fe25f87da914f 0x1c6a262c1150989 0x102446085370526) (w 0xef41df83210532 0x16c436f82c10b6e 0x19a44228af48533 0xefe27887ba8643)) (q (w 0x202c3e581d711ee 0x1b7c18786c11022 0xa6625f83210532 0x1fcc3ff80ed1265) (w 0xa642d88af3099e 0x12aa14cc6df15ee 0xa64190430f8c4a 0xa6457087da8533)))))) (q (q (q (q (q (w 0x14c40b788768533 0xcd4517416f8d1a 0x12fe2178ae88643 0x13e434c870f093d) (w 0x197c2988b7e8a6f 0x1a661f5840a8b6f 0x2122387c08305c1 0xec431e4097812e)) (q (w 0x320231ec361122a 0x114206471b8596 0x137c2a4484980a6 0x152622185d489bf) (w 0x112a454c3491941 0x3b437448af857e 0x187e282861e916f 0x22e616886531631))) (q (q (w 0x22ee02280430601 0xaa2462c5d713e5 0x2a5c1c68acb0b9e 0x1f6a154c41f0712) (w 0x217443648d39496 0xf7c1c1850709fe 0x64e0c9818e91af 0x236e1c786d70779)) (q (w 0x1b742b683630255 0x237613082ec8257 0x131a04bc0970155 0x2dc410e44018802) (w 0x20c60f8883091bf 0x10c641484311075 0x20c12381eb117d 0x1832471c2c10b6a)))) (q (q (q (w 0x78445c48e5957e 0x16fc00087f30222 0x212c0888b469173 0xc24000862f0fe6) (w 0x22e418d83f50e0a 0x105e20b87f29173 0x16d411987950e1e 0x16d42bb42339172)) (q (w 0x1c3e46f800e8aef 0x1dbc23383db1091 0x1c3c1f78ad50656 0x2454418868b0aee) (w 0x215c4e686e507ea 0x1ffc42686671522 0x2392119c2d10466 0x245423f85491392))) (q (q (w 0x2bec5dd83b30762 0x1a2c25383ab17ba 0x43f9884b0ca6 0x1ffc00786950b7e) (w 0x4e409a813111c6 0x2672119c2d10466 0x1fcc34f83d10232 0xcb41b087bb12da)) (q (w 0x1e54388432b8cf2 0x1fcc00085870b7e 0x24721d5c6510ca6 0xcae1d582d10656) (w 0xa2c4b689e90fe5 0x3c064819705e6 0x65e1d582d10656 0xa2c0fd88c9136d))))) (q (q (q (q (w 0x3243e782f5065a 0x1fec027800f01a6 0x1cac2aa40d385a2 0x141c27f853f07be) (w 0x269441d81cf101a 0x24542df82f51016 0x27f408c820f065a 0x1eec0698011123a)) (q (w 0x65c26e8489155e 0x1e9c33c84a90756 0x1fec0278a970242 0x14142f740d385a2) (w 0xd843dd827f032f 0x9fc0a3420f865a 0xb141da81a9038a 0x1e9c3e5831d0f2e))) (q (q (w 0xb042da8aee838b 0x1fcc10789ab038a 0x1ffc09d800f15a2 0x2a5c3fd804f01a6) (w 0xbca069c12105a2 0x4ec06487ff0756 0xc4c3ff41c585a2 0xb44007813d009e)) (q (w 0x1fcc30f8276809f 0x1eec1778653004e 0x13c17c81f1123a 0x34c15f835f038a) (w 0x2abc3dd404f85a2 0x1c14000803b0fe6 0x35c00780431182 0x19944308c6d038a)))) (q (q (q (w 0x34e33387ff05fe 0x71602487510535 0x20ec0f8c4f9136d 0x235c414420f9632) (w 0x18f4388853f0862 0x83c2da80970542 0x14b40e2800f0192 0x2b2c406812105a2)) (q (w 0x1fcc48a827906a6 0x1f6c1b087bb12da 0x26f20e2c7a7065a 0x1fcc0e283d10232) (w 0xcb41b087bb12da 0xbf417f87ff01a6 0x188431786670cca 0x13e3d387db009e))) (q (q (w 0x13e418f8acf041d 0x85c000869f0fe6 0x199c18087050ffe 0x2a5c5ec86210c5e) (w 0xd7c48a8a9f0322 0x34e33c82d1065a 0x1ffc557803b0f75 0xee43080d70cce)) (q (w 0x161c38280970e21 0x1ffc01d87f30002 0x130201dc6670cca 0x1ffc41485210802) (w 0x1aac45a86270756 0xddc1688a9f0b6a 0xf9c56340978612 0x24e402580a1001e))))))))) (q (q (q (q (q (q (q (q (w 0x6ac3cb87bb08e2 0x1d7451588630352 0x1ffc52287f3105e 0x114c29085270a5a) (w 0x25c3e589f31052 0xddc1fa82bf1016 0xec1848307153e 0x2d0201dc0d305a2)) (q (w 0xddc10e859b118a 0xc1c4e680970ffe 0x31b431283ab0612 0x34c01d8009123a) (w 0x204411987a7009e 0x1f6c16882990d72 0x21d45818b2e8077 0x1d44bf404b876e))) (q (q (w 0x11142ea80b50842 0x11c4307860d0b4e 0x1ffc00087f2809f 0x53c0a981391536) (w 0x18d4279804f0392 0xa544e189290e0a 0xa2c1d885e90de2 0x12c1b0835f122a)) (q (w 0x292c4f18683134e 0x19841c786d70772 0x1f6c01d82d11026 0x112c2cd82a88077) (w 0x3a025c38f08d6 0x10ac238840d00d2 0x2e643e784970392 0x7ec2e6804b18a2)))) (q (q (q (w 0xedc0c5843d1506 0x2b4095891d0a52 0xd8c5308a5b114e 0xec36e864d0ada) (w 0xc1a01dc7db05a2 0x87426b84c90016 0xac01780090946 0x54c183400b83fa)) (q (w 0x9c10e81c90946 0x9e00483d10112 0xbe3d081470f49 0x3c183877d0242) (w 0x13e31b862b043a 0xbe090813d005d 0x13c0178a450ffd 0x11c430685f108c2))) (q (q (w 0x9dc013808f038e 0x12c1c6859b0016 0x18ac1c48acb152e 0x2e0d486370c6a) (w 0x1582013c4670849 0xe343b689710016 0x1a241c48acb0096 0x1acc28b801b0d5e)) (q (w 0x2e36e8a970b9a 0xbe29c84670cfd 0x1af43e987d50f31 0x175c10e83070242) (w 0x2afc212860d0496 0x63413b81fd0012 0x31444b888c3069e 0x18dc33b86890016))))) (q (q (q (q (w 0x1db41bb86af0c56 0xe24565804b071a 0x1b7454b85cd0d66 0xb7405e86e88017) (w 0x134404987748097 0x1fcc3ff81d70096 0x1db429187cb1016 0x192c01d84f9071a)) (q (w 0xb7400586270c52 0x2a5c2e686b30076 0xaec0e4400b8dba 0x85404183ff0f26) (w 0x190422c84710a26 0x173400585b502f6 0xe2436e8a971596 0x2e1c689ed071a))) (q (q (w 0x2c43a866709bd 0x20dc401404b8dba 0x1a629187fe809f 0x4e4034404b8096) (w 0x1b741db82bf0ee2 0x1842fb857c80eb 0x4fc0c383ed0d66 0x69c06882870392)) (q (w 0xafc565877105ae 0x1b744b883b7058a 0x18603a86650b36 0x15941f488af0849) (w 0x199403086330d12 0x1b74005804b0b36 0x124238809e8097 0x18ec14d860f0616)))) (q (q (q (w 0x13342f282190496 0x140a030c59b0cca 0xb743e488010f42 0x1ea42b587aa80eb) (w 0x222452140898f3a 0x3942a987bd085e 0xbb430d82cb01da 0x1f2c0eb8ca70f12)) (q (w 0xda419686cb1016 0x16e41f68074811f 0x86429a86091136 0x504047859b0bca) (w 0xadc1b486dd05ba 0x1b74030407593da 0x30ec2734061856e 0x1f02047c7c91002))) (q (q (w 0x6c3f08c0703ae 0x572047c04f011e 0xb64007807916ba 0x1a94354863f058e) (w 0x199c09c8545065a 0x13ac459409789a2 0x25c017c02f060a 0xa1462a8139068a)) (q (w 0x2244b8808f0cce 0x27b403082b70dba 0xa1409c802e8113 0xbe33382b70dba) (w 0xf6435082070455 0xbb421782c901e2 0x1eac0eb8789194e 0x1b2c3ce87a90f36)))))) (q (q (q (q (q (w 0x25e3f08800811f 0x16e4047802f00d1 0x1a4403a80610112 0x9e41b4832d0016) (w 0xbe01d804b13da 0x1824316863b10d1 0x19242e284f7175a 0xec16e802f0b4e)) (q (w 0xadc1b3800b0dba 0x722005c04b13da 0x5ec10685c3046e 0x12c1b489ed0016) (w 0x10bc3d9400b8dba 0x1ada017cc070346 0x8bc1bd404b865e 0x12aa030c6ed0716))) (q (q (w 0x1d62a18c0d0bf6 0x3122044c67915e1 0x185c578407580ea 0x27e07688aa811f) (w 0x1ffa056c31b0519 0x1b0426587e70852 0x2b4408854307fa 0x1f9c044881281a3)) (q (w 0x23c17340898fb6 0x16e404440d3867a 0xff4360831b164a 0x22605688110a86) (w 0x19a43ff809f1089 0x2241e080d10fe6 0x285204fc31b0fb6 0xcf404f899f017a)))) (q (q (q (w 0x2241e087e70fe6 0x1b0418d87db01a2 0x164c5c380ad1022 0x22403a8c388113) (w 0x1de406b853680eb 0xba2044c1d71426 0x25ec561408f811e 0x1a3a04fc9eb12ea)) (q (w 0x2692048c09109f2 0xe3c13540ad872a 0x204419e82ec81a3 0x4ae0eb80ed0cde) (w 0x4ac3d381390ea5 0x4ac61e87f28257 0x10a2095c0751016 0x2044334884502b2))) (q (q (w 0x4ac3ff87f3005a 0xb4408833d1966 0x75c09587ff0fe6 0x204209fc0751016) (w 0x18c26a88d50852 0x166432b813f0c8a 0x1f9a095c12b0ffe 0x4ae095813f8532)) (q (w 0x8542cf8625018d 0x5664f087fe818f 0x204c6188811018e 0x31e09587cb16b6) (w 0xc643ad82c1061d 0x4ac3e580c70fce 0x2244064842a818f 0xb442fd8269113a))))) (q (q (q (q (w 0x562095c2830042 0x914021800f0276 0x8542d082830256 0x195c32386f51022) (w 0x1b7c3f38b5b1026 0x1e5a095c59913f2 0x226c0de85f90312 0x86c04f80430092)) (q (w 0x3c21587a70702 0x1d458c80c902a2 0x191c33886f505a2 0x1f9c5ad88130cae) (w 0x1f2c2cc89f90dbe 0x12606387db0256 0x1fca04fc1b91211 0x27e04f80e711a2))) (q (q (w 0x2fd40bdc95f0fe5 0x195c3dd809f0f4e 0x1b7c3f38b5b1026 0x1bd42cc89f91022) (w 0x12dc0ac409f865a 0x1d1404f83590432 0x1b7c3f386470092 0x27e44088b5b1026)) (q (w 0x31c3ed86f50b32 0xcb40bd87ba8093 0x5663a281130232 0x4143dd89d90fe5) (w 0x26040ac800f0202 0xb4432386570a56 0x10ac27241598fce 0xb4458c80c9001e)))) (q (q (q (w 0x26941ac809e82f7 0x17ec0bd874504d2 0x204c09581590092 0x1bd45ad86df1022) (w 0x1f6c32382d113f2 0x166403a8657018e 0x178c1f9889a8093 0xb5408282f680eb)) (q (w 0x11f4265849c813f 0x1bdc1eb40c78c8a 0x11fc250412b884a 0x5ee4708af082b3) (w 0x61e2f6853311b1 0x5961a381650d39 0x62601689651021 0x23620c5c3d10831))) (q (q (w 0x197c299883308be 0x69e16c8882831b 0x1cb20d5c91d0fb5 0x17243bd40d981b2) (w 0x7162cd8b6e837b 0x71e26b83cf080d 0x1b1a08bc1170fb5 0x1f6a0fec5e916d6)) (q (w 0xb543ed41098212 0x83e26a885a840f 0x161210bc64f0ec1 0x80a119c1b901ca) (w 0x1bf41d48af104b2 0xdac3ed42038672 0x7960f287da846f 0x1f6a125c2f10fb5))))))) (q (q (q (q (q (q (w 0xc243ed425985ea 0x9de17987da84d7 0x1f6a142c35f0fb5 0xbdc3ed41118222) (w 0xa2e17787da850f 0x1f6a08dc2dd0235 0x4043ed41138226 0x3f607e87da8203)) (q (w 0x1f6a082c1050fb5 0x4643ed410d821a 0xa3632387da8233 0x1f6a14ac64d0fb5) (w 0x19443ed429b8ca6 0x7ae0f587da8553 0x1f6a15dc2d10fb5 0x7cc3ed41ed83da))) (q (q (w 0x7de0fb87da83e7 0x7fa0fcc2dd03f1 0xdb43ed41ff85ba 0xb5648787da85a3) (w 0x1f6a177c8ed0fb5 0x27e43ed42f186b2 0xbd64d987da85e7 0x1f6a17bc91f0fb5)) (q (w 0xd6c3ed42f992aa 0xbfe4ee87da85fb 0x1f6a184c9cd0fb5 0x27fc3ed430f9322) (w 0xc6655687da8627 0x1f6a18fca3b0fb5 0x2b743ed432b907a 0xd3e50887da868b)))) (q (q (q (w 0x1f6a1a9cb650fb5 0x2e843ed435996ce 0xd7e16e8b4286b7 0x1f6a1b0cad10fb5) (w 0x1b6c3ed4363973a 0xda660b87da86cf 0x1f6a08fc2dd023d 0x1a543ed436b98ce)) (q (w 0xdee4e787da86db 0x1f6a1c4c89f0fb5 0x60c3ed438d8a9a 0x2f616e80bc8307) (w 0x1f6a1d5c9d30fb5 0xb7c3ed42e185c2 0xa0e14187da85bf 0x1f6a153c2a70fb5))) (q (q (w 0xf43ed40ab8156 0x5ae0b587da807b 0x1f6a1a5c34b0fb5 0xf4c3ed43b18de6) (w 0xed634587da8767 0x1f6a1d6c2dd0759 0x843ed40bb8176 0x19e03387da8043)) (q (w 0x14d21dcc4a50fb5 0xb7412943d385ba 0xf5e33a87da84a7 0x1f6a0bbc1770fb5) (w 0x1f3c3ed43db8df2 0xf9e34187da87bf 0xa218dc31b0fb5 0x14ac3ed402985ba))))) (q (q (q (q (w 0xff616e844687eb 0x1f6a006c2dd0019 0xb7443c440190ae 0x108642a87da880f) (w 0x1f6a214c75f0fb5 0x1f7c3ed4431914a 0x111e44c87da887b 0x71a04fc09f0fb5)) (q (w 0x22c40ee41c785ba 0x187449041dd878a 0x5c00a82dd8922 0x1fe402487f6802f) (w 0x3cc00f82ec878b 0x112e07486fe803f 0x18cc31c8aa31135 0xfcc29983730bda))) (q (q (w 0xf14016880286e7 0xfce1968286878b 0x1cfa010c16b0041 0x24f20b5c47d0992) (w 0x43414544538692 0x97612e87f488b3 0x197c34685310d89 0xb6016881088c3)) (q (w 0x156a068c6d301a1 0xf361e685c70b4e 0x12862d781ed0abd 0x1822251c5a70d85) (w 0x2002252c93104d2 0x21d426f44a78bbe 0x42e08583108957 0x7d42b182750061)))) (q (q (q (w 0x1ac426b878e8063 0x10e428f41f596da 0x71e2d381c684eb 0x7d4013c439004d) (w 0x10920e3c1c708fe 0x2144208843b08aa 0x135c1e7864f0b5e 0x2db4358847f0c72)) (q (w 0xd4a0e3c1c703ea 0x11fc0fa81c7004e 0x71e5898414804f 0x143440884530f75) (w 0x2d1c06b810b084a 0x119c137843909f2 0x193c08785a7038e 0x135c01382f516da))) (q (q (w 0x6dc3d34027879e 0x15423887bb0f2e 0x9c1e784110816 0x94c051410b8b4e) (w 0x169c0138a97109e 0x28e16083cf01be 0xf3c5af851d0849 0x73c27840df96f6)) (q (w 0x1d1c1fb866b038f 0x9c40887bb0f4e 0x2d1a0fac0690216 0xf3c03d8023080e) (w 0x8e611c81f884df 0x13ac28f81c706a1 0x9bc0078c4f038f 0x1eec06f88110b4e)))))) (q (q (q (q (q (w 0xbd60fa80270f4e 0x180423088a91025 0xac2af85b90bea 0x9d42758c4f001e) (w 0x20443dd82f5082a 0xf3c0fa8beb01be 0x15e440741f58b4e 0xac20a855f0c02)) (q (w 0x2fac2d383cf0046 0xbd4627800e85eb 0x1efc06f81c685eb 0x12e44c287ad1046) (w 0x9c32780df05ea 0x1eb206fc1f50216 0x73c3df802709e2 0x182a0e3c1f51046))) (q (q (w 0x117c20c8c410472 0x1c041d68abf0056 0x71c28e844f0b8a 0x1eb408585a7079e) (w 0x37c0fa8805004e 0x39427c893c838f 0x71c22888230692 0x9c1e787ad0f7e)) (q (w 0x1b6430341c783ea 0xffc22f87470b8a 0x71c024841907ee 0x169c1e7810b01be) (w 0x18e41e6851e81bf 0x341fe8b47089e 0x9c1e7864f01be 0x12041b7811a801b)))) (q (q (q (w 0x3424e849f0c72 0x169c01383cf0c9e 0x1bc5b08424801b 0x11fc1af800f079a) (w 0x12744a088350c72 0x342d383cf0c9e 0x3c233852481bf 0xf3c240842506be)) (q (w 0x119c34c410b8b4e 0x40c00741c7884a 0x71c0858b4703eb 0x3406f85150a1e) (w 0x128a11cc3cf0b4e 0x37c287823904de 0x362d383cf001a 0x18e40e383b3001d))) (q (q (w 0x45c4328b4702b2 0x341ed85a70c9e 0xf6c00740df879e 0x9be1e7800d0473) (w 0x71e0e3846b008d 0xbd61d986390655 0xbd41e781c704dd 0x10aa0e3c5a7001a)) (q (w 0x169c17a862d0c76 0x9be1e7800d07b6 0x1eec3cb82b30f95 0x5340d887968567) (w 0x9bc20880550f4e 0x11fc5a380d7004e 0x71c007804708e2 0x169c00683db05ea))))) (q (q (q (q (w 0xacc3d3426f879e 0x11c413788cd03da 0x3c5a380d7008e 0x37c17a81c708fe) (w 0x9c1e7800d07b6 0x45c429400d8b4e 0x59c06b81f0808f 0xf3c19e850b01bf)) (q (w 0x37e06f82ec82cf 0x10920e3c603048d 0x213c50041f188fe 0x142c3f382c11182) (w 0x143c3dd426f8b4e 0x1e9c06b80e5136e 0xf3c13782b3804e 0x1a440884250812))) (q (q (w 0x1324235846703e2 0x71c25042f5801a 0x169c1e782f503da 0x1f2a0e3c00d0812) (w 0x1f9a17ac7970e66 0x1eea188c7370076 0x10941888047808e 0x1a440884710f2e)) (q (w 0x119c0f887cb0992 0x31c2188c00d08d6 0x1f2c02f83110566 0x1e5c21280270f4e) (w 0x11ac23381f108e2 0x143c08189b680bf 0xb0465184f08623 0xf3c159850b0fce)))) (q (q (q (w 0xd4e01387a70b4e 0x41404f85b90b29 0x193c1a981ed0942 0x13240348811079e) (w 0x71c18887bb0812 0x119c0f8842500be 0x9ba02fc00d08d6 0x26dc08a800f00de)) (q (w 0x2044159850f0622 0x341e784c900d2 0x73c582869c813f 0xd2441584f10c2e) (w 0x169c1e7809f0f76 0x1a440880270f4e 0x256a04fc00d0992 0x14c3f38245053a))) (q (q (w 0x3c037840f05c2 0xf3c4db836b020a 0x14e01387a70b4e 0x13e424b83f30d45) (w 0x204402f864f00a6 0x16e400684c900d2 0x233431d83cf0942 0x11c2d3809f03da)) (q (w 0x45c1504047813e 0x1bc37d40538a8e 0xdac082800f013f 0x10940298747136e) (w 0x169c1e781ed06a2 0x34264806900be 0x28c3f34053808e 0x1e9c2a387bb0196)))))))) (q (q (q (q (q (q (q (w 0x3426487ff004e 0x4540fa40a3843e 0x169c02f809f0146 0x1b5c30740a3879e) (w 0x6fc065c7e70582 0x13e463f88130bce 0x10942dc80a3136e 0xf3c20d83510abe)) (q (w 0x1a4408805f0b4e 0x3402980470992 0x179c0b380ca8147 0x1a4408805f0b4e) (w 0x73c00680530992 0x1f6430540cb8146 0x26dc27c8c7f0b72 0x1f9c3dd82c10206))) (q (q (w 0x1ffc409816709e2 0x14c26480691022 0x73c013800d0f4e 0x169c02f809f001e) (w 0x32c05181ef079e 0x32e19e80de813f 0x1f9c1608bcb0ef5 0x171c316863b0196)) (q (w 0x27c21283cd05b6 0x11c02980a3039e 0x204402f85a70c9e 0x11e00684c900d2) (w 0xf342b7810b03d9 0x11c31c847f119a 0x204a023c5a70c9e 0x117c36484ad0a5a)))) (q (q (q (w 0xc420783dd08ba 0xd7c20383cd084a 0x11cc31c847f092a 0x169c1e7864f0c6a) (w 0x11c26487ff00be 0x1d944094031801a 0x103c27c845d18fe 0x7e40158025136e)) (q (w 0x169c1e785b90b92 0x73c06587e700be 0x1a44088031008e 0x15d2029c00d0992) (w 0x2a5c20783dd18ee 0x18ec3168c57004a 0x169c1e7855b0a7a 0x8ec409409f8c9e))) (q (q (w 0x7e462085d70bce 0x644068705013e 0x169c1e7864f00a6 0x73c06587e700be) (w 0xc401387a7008e 0x13243ff80691022 0x14541df4053801a 0x204402f83cf0052)) (q (w 0x1e9c02384c900d2 0x6f2014c027001a 0x4540fc824f057e 0x13c43dd850f136e) (w 0x32c3f3805f0b4e 0xc401387a7008e 0x109426480691022 0x14c00681cf0052))))) (q (q (q (q (w 0x31fc3b48812813f 0x26dc27c84eb09da 0x1dac2dc81f90056 0xa4212809f0032) (w 0x73c06587e700a6 0x1a440883cf0c9e 0xc400680470992 0x204c2908aba8033)) (q (w 0x18740948bbd02e2 0x1ffc06582eb0fce 0xf3c2af85c90836 0x9c3d380190b4e) (w 0xacc26480691022 0x992014c00d0062 0xb1405c840f009a 0x1f9c0d480550dae))) (q (q (w 0x4a462c81470292 0x15ca015c2f50ffe 0x1c6c50b86e7192a 0xac4098679197e) (w 0x334c01481d103aa 0x106c018805f0566 0x233429e86330e0a 0x169c1e7855f0b72)) (q (w 0x64335880d0ffe 0x9c3d380470f96 0x3426480691022 0x114021830a8053) (w 0x40c00783eb081e 0x1f9c4db8a97022a 0x31fc57887bb09f2 0xc402f86791152)))) (q (q (q (w 0x16e4466863b0836 0x169c1e7855f0b92 0x109426480691022 0x641a8800d0052) (w 0x103c1ce87e68057 0x1b3c363845d0dae 0xac40985e71146 0x18cc2e48029084a)) (q (w 0x106c1a888cd0abe 0x17c2d383cf0032 0x343d384c90ffe 0xe743d34019804e) (w 0x3426487ff004e 0xae02882d28053 0x1b3c1b3863311fd 0x2be42f387cd10f6))) (q (q (w 0x103c1ee802b07ee 0x203438287e70052 0xc6c01d82bb1146 0x17c2d383cf0c9e) (w 0x132403488110ffe 0xa600c800d008e 0xae2e481f30abd 0x6401586610051)) (q (w 0x1c7a014c3cf0b4e 0x1ffc01387a70076 0xa440980190992 0x18b45594019801a) (w 0xae2eb89448053 0x203a018c6d715b1 0x3600684d50032 0x220200cc33d011d)))))) (q (q (q (q (q (w 0x196c0314047858e 0x1060208208809b 0x22da028c32f0919 0xb72029c0ed19ee) (w 0x156c2ae83c1039e 0x4dc0ab405f81da 0x1d2c1d1406580ca 0x27e0788240811f)) (q (w 0x3c44a8861d0151 0x149c297841c8147 0x28cc13d8cc88153 0xe9c01586bc8173) (w 0x32e07981dc8057 0xc0a030c40300c1 0x2ac3e540df851e 0x166c2388c4081e7))) (q (q (w 0x42e0f2823e8207 0x1f2a09bc05d0299 0xb043e54167848e 0x6fe0f687ca837b) (w 0x9620e3c83b1025 0xc220eac0fd040e 0x18dc13b41dd8272 0xec40741ed8c46)) (q (w 0x6b43cb41f189b6 0x163400041ad8f76 0x6260c487ba83eb 0x1f2a035c06b0f95) (w 0x90c3e541f98b66 0x90e299877e8413 0xef418281390391 0x183423783b706ca)))) (q (q (q (w 0x12ec2a042478b9e 0x18dc12388850432 0x1b1c31186330c6a 0x90c2128b030cba) (w 0x1dfc2f086d708c2 0x79416a4243871e 0x3a123c32d067a 0x6cc3d380a5185e)) (q (w 0x20fc3cb80730746 0xaf412383770216 0x8542f086c90052 0x1f9c07a88110c66) (w 0x1674503862510fa 0x74c43387a680e7 0x2a4c3ff80730a42 0x17842ce889d07ba))) (q (q (w 0x219c0e287fe80e7 0x178444d83dd0a42 0x1b1c0cf8968814b 0xa1c08b87f281eb) (w 0x73c12f885f065a 0xe9c1d488e90f76 0x42e0d9895b0456 0x30a40eb81170395)) (q (w 0x10fc2218553016e 0x182c3f985b9088a 0x1e5c394846f1456 0xa74155829f054a) (w 0x1b444088a810216 0x28421281b301ea 0x19742f083730a62 0x18cc43e87e70f96))))) (q (q (q (q (w 0x1cc2df853d0c76 0x12440785431016 0x2de3d380a50402 0x4c2e88a81195d) (w 0x2fc09481b30216 0x2dc3ff80691022 0x1f2c29080a50402 0x18ec3d3887d0fce)) (q (w 0x150c40580730b7e 0x1fca009c049101e 0xa7c3948a2b068a 0xd0c19987bb074e) (w 0x6cc1d18811067a 0x93c12b83770da2 0x4c36480291376 0x1f2c2f086330c76))) (q (q (w 0x1e9c43e87e700e6 0xa60eb817a8027 0x1092039c13905fd 0x9f43c640a58b96) (w 0xea401a83a30466 0x39419d814d028e 0x2fe0738196816f 0x8c17e820d01bd)) (q (w 0xaec14a83130356 0x834178402383d6 0x64a06fc2bb0606 0x94411b808b0e46) (w 0x7941a583368117 0x19c3dd40e7849e 0xbfc09881af001e 0x19e3d3817701ce)))) (q (q (q (w 0x5fc17d80df0359 0x7ac03b845902ae 0x19840d482bb021a 0x4c407e8bf881bf) (w 0x5dc0d480df001e 0x2caa033c7a700ce 0x228c4cb83030166 0x424043808b00e2)) (q (w 0x4c43dd8797001e 0x6d433082bb026a 0x6a43d38067035e 0x55c08487ba80e3) (w 0xc240c1821d008a 0x1e9c03381af00e2 0x1160d986610352 0x4e4033c1b30f4d))) (q (q (w 0x2a241c9817280e3 0x108c3668c2d031e 0xd141a581ed069e 0x424056802105e2) (w 0xaec03381310712 0x1c4022831b0352 0x24e43e24021866e 0x13bc050851b0872)) (q (w 0xf4449882d0846 0xe2408483450696 0xa0c0d482bb066e 0x9441d58183054e) (w 0x114010806705fe 0xf64f088108043 0x6bc3dd88130712 0x8609c87ff0042))))))) (q (q (q (q (q (w 0x2f0201ec0690079 0x6bc3e287bb0212 0x8603381a90042 0x2ba038c9e10059) (w 0x21e53386bf0c26 0x151431f80cf1405 0x9dc0d5828306f6 0xb540f280ab0576)) (q (w 0x9dc06b8909052a 0xaec33382950042 0x199c0118a308117 0x199c04582fd0612) (w 0x1b44601402380d2 0x204a045c6611146 0x2ae1968021121a 0xb44055808b05f9))) (q (q (w 0x216429880a48117 0x1ddc45186d11492 0xa1a055c2950632 0x2be0e782271472) (w 0x874081830d04a9 0x26c231809d049a 0x15402c80b5067e 0x11a43e58201045a)) (q (w 0x149c043409b839e 0x2224217833f147a 0x5f440684e70346 0xc7c0e786cd0136) (w 0xa9414e838101ae 0x321c1558797053e 0x21e22487cb0b7e 0x32ec1f189df0bb9)))) (q (q (q (w 0x1bbc3c387290eae 0x17411281230f6e 0xa940a6814700b2 0x11240438c87053e) (w 0x12a43e5880b0042 0x14bc293875c80b3 0x1fcc515872914ce 0x164212842716be)) (q (w 0x243464382a5053e 0x2ac14a80211026 0xaa02cc7cb00d2 0x28ac23887290d02) (w 0xa94155829f0f2e 0x342d387f3190e 0x1f2c01088130702 0x2ac02c802b8b8a))) (q (q (w 0x2ac015405980d2 0x21bc3f9402b80d2 0x1ad43dd850d0662 0x154a02ec6890a22) (w 0xa7c02e85b9015e 0x16fc4868c87054a 0x14f4409802b1016 0x8415d805907e2)) (q (w 0x22c0558667052a 0x8e01187cb00d2 0xae3e586450dc5 0x1f2a02cc38f0775) (w 0x16d43e5405d86c6 0x22e02783c4810f 0x41a04dc0c103e1 0x704591409d8382))))) (q (q (q (w 0x2ce0f88446815f 0x85a060c1150255 0x19740c340df883e 0x3d626b810e81cf) (w 0x2ea018c3910061 0xaec3fd40bb801a 0x41e19e83b88207 0x21ca066c0cf0199)) (q (w 0xa0405c40cf89a2 0x42e16c81788173 0x5a087c6d10949 0x14fc22d401781d6) (w 0x2260448090822b 0x188c17b832503d9 0xae43e541238c6e 0x55e15e87ca8257))) (q (w 0x1f2a0b9c1e70f95 0xac43e5417783ca 0x5ee2d687ca82f3 0x1f2a0bec5a90f95) (w 0x17f8b2e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,68726724984883),(2,77380661434359821083853020),(3,2109578588423922127133101053329414),(5,139654956851321),(6,1876181),(9,9408938483459802554520),(11,382835107062423557),(12,563009331411722260),(13,139102516093015),(15,46733271146501),(16,4362502177),(17,9334611014175643041817),(19,15369674905),(20,37782916828106973918961705),(21,136903627808808),(22,8322211925),(23,802221719300356454291347898377),(24,1148555360443310255),(29,12953002036),(30,963840147366535233),(32,2619698892536864374823),(34,1148544353179172897),(35,140200484454451),(36,2040039),(37,382841706414252057),(38,16980582613),(39,1139537163924217958),(40,35738087759892),(41,4612176957519572533273),(43,14456672959355533238530143528209760260),(44,9445881489759759736977),(46,125904013918248),(47,604186074354943536038498705433),(48,314456416978594864540265103366),(49,139104933036245),(50,7932820611758059298951),(51,10201079841),(52,16980295801),(53,84121834545192),(56,69824827531329),(57,1148536114023440436),(58,1044962121573064870),(66,722987208043732520057752944644),(67,1908776),(68,534854476883351222128501760041),(69,1139537163924963430),(70,7563957791726800871560),(71,35738289020960),(72,534854476883333206077973372969),(73,127008023134361),(74,247613700556247612757293187076),(75,1139536064412590180),(76,4095636590562067726380),(77,869283249036894229),(78,7969700589106730508421),(79,414377898989232157),(80,13825794191),(81,77380587539208612488847389),(82,139104127500494),(83,140203303690433),(84,224308895670348),(85,1148557007630336052),(86,140203236147375),(87,707149264204210309),(88,17282053177007426723718187985863229444),(89,950343644082241588),(91,2398315437956624752644),(92,572014334193311791),(93,140204712960052),(94,83568588398613),(95,562996686692261913),(96,8043753310768690602117),(97,141304359002176),(99,1121517267924459716),(101,55531041890309),(102,609140252142318316026823090323),(103,7932996254342885589137),(104,1148557009576534189),(105,563009331411722276),(106,7748474768760792842387),(108,17531121683041232512786438),(110,1824004580007124998),(111,1040457422635442381),(112,1787975784867209222),(113,119861063303365),(115,9445881522747994726607),(119,140204444647656),(121,125906698272808),(122,1098995421160874117),(124,468430992672219143),(126,84122639949876),(128,86321663205428),(129,1107991622749306932),(130,117107988783156),(131,73751042726502088359551037),(132,86321931657268),(133,5152252032179510928849073786224787),(134,84122639835188),(135,77078356160950272977076413),(136,117108257234996),(137,86321663090740),(138,4464575992126815543303),(139,117108525670452),(140,117107988668468),(141,5756068780064155664437),(142,1139532216055480524),(143,954848892909838389),(145,138000387440692),(149,106114751766568),(153,968391028141875336),(155,184665178586120197),(159,2039872),(161,2535529008627396288674104045092910),(162,47832312815641),(171,11879686184),(172,9002997515050206601364),(176,972865490711109768),(177,30225949706237499448532996),(178,563017027187785773),(179,1044931881580167208),(180,140754602934444),(181,140202162692303),(183,77077138554231571340304516),(184,51682885394454),(185,95118829854760),(187,95118829191208),(188,106114751782952),(189,136904835899432),(190,15638241320),(191,128108608659496),(192,292763115857453076),(193,140198873841716),(194,106113677860892),(196,85767746134036),(197,574473699433001616000639090821),(198,77380661434343326463181007),(200,127006546428054),(202,3837314625581896466439),(203,562996686692261908),(205,572025876313808919),(206,38386900036986235108270105),(208,140203236565190),(209,468430992873914404),(210,69827377356839),(211,140200685781139),(213,1098981675117879348),(214,10470162465),(219,238706724847099912),(221,140204444664021),(222,12953460776),(223,125905154768936),(226,130857387614374),(227,139646366089276),(234,1098968479300739124),(238,1108003717578432564),(239,722988418740655753939327975428),(240,117108257243269),(245,92919806599220),(248,12953264180),(249,125905692565556),(250,544992185599828009),(251,125905155432500),(252,16712015912),(254,77380661420849021664755887),(255,1026915284114505781),(257,562985691106353184),(259,12013690932),(260,1044926384022028328),(261,140203236565158),(263,17114800341),(264,9371981942711529709673),(279,1819489987679658030),(280,1148557009240973340),(282,1153061709118423233),(284,7969952814324289404980),(285,69826371051545),(288,414377898989232148),(289,140203236450497),(292,302090316577803481804960055340),(293,1098981675118133300),(294,37478951172067865758367772),(297,5756068781163868618805),(300,1098976176620339252),(302,468429893160804397),(308,12819341489),(309,135252682129460),(312,9445877007603427811493),(314,1135028616763678876),(315,1098981675118002228),(319,85772108210197),(322,106115557072948),(324,69827377741871),(325,103365100077108),(326,16712114228),(328,968378385436033177),(330,16980549684),(331,139103053717532),(332,2040001),(333,16443416628),(340,16443547700),(343,69824827531289),(349,1466420),(358,31435871794158843229233184),(359,13503588686185123004494),(360,139100905906228),(362,134153036398644),(367,5608481308422950846488),(375,139098758094900),(376,103915527053364),(377,140754200363060),(379,1098976177224319028),(380,623995531359238160629116338228),(382,139100905914420),(383,140199276494900),(384,12752044182),(391,73752444791660927054290996),(394,222660030251014),(395,35738154827823),(396,140204712501300),(397,15504023604),(398,22541666271249),(400,68725651234869),(401,1459226208289464324),(404,1044962122311327879),(405,972894631594336308),(418,959364588843016244),(422,9261310487120478986302),(426,106115557081245),(427,140200483643415),(428,968358592548855860),(429,84122639843380),(430,139100905914525),(432,118211795263540),(435,8117526774614909304884),(436,117107988676660),(438,125904350126132),(440,1153061709319610525),(442,9408969986661927780404),(444,37480722140570883134464046),(445,1139548705977974836),(447,562985690569449504),(451,77077581316609641717039261),(453,571992889958408224),(454,9002700241185077510196),(461,14610384306913283522592),(472,139098758209588),(474,959370086669557812),(489,1139537709519003701),(490,1031444175731146949),(491,8117540287063797563444),(492,257522056647699677509469937670),(495,117110606028852),(499,140200685658164),(500,135255434215631),(504,76473634987712128990503090),(506,9076897068137361604660),(512,118208641286196),(514,292768063793995808),(523,1035953272848851031),(528,1107994920008982580),(532,1108011415166459956),(533,1107994921686679684),(536,117108995465268),(538,4021840609816753848364),(539,70126110225840184721842312),(542,1121531562716307508),(549,238718270792998917),(555,562979093835259945),(560,1153061708313092311),(562,9445602257236074406041),(572,6107619353),(577,127008022872199),(579,74357940935342691024519315),(582,32989308690452),(588,118207835963539),(591,990910679573102740),(595,9408979005957957517398),(597,9445840977704414331068),(607,490947339595644932),(610,9002984002601855721605),(620,17114800344),(621,16711688345),(624,9408884439711766380710),(625,722987208486467894123423760388),(627,486445391383175204),(628,963853893275656326),(632,562979092895604761),(638,2213847997219260760069),(641,4464598510126361813012),(644,3431499767861163425820),(648,9335151509363181977757),(652,139103053660317),(657,16979533911),(669,17114800281),(677,1148557009710751933),(680,8523143429417253658646),(683,468429892825489444),(684,68725181423645),(692,4686036002406920806482),(701,140204578291884),(705,609136323133165828765366542398),(706,292763115857379348),(721,1108016365720846502),(722,140204444524760),(725,16711983319),(731,1148538315999994006),(736,255036504018761268568699232277),(744,391835709717291015),(745,1139538264443338916),(751,140204712960188),(757,50583239294995),(761,9335178535360335151292),(767,14161526950),(778,68725651431484),(780,604179119931864728865178542116),(792,175654130839355399),(810,17114800357),(823,16980582615),(825,140754200363223),(829,130857387729111),(830,972894630654484501),(834,122060220833945),(839,4612140932571314167849),(843,463926291520200745),(851,35738154770449),(857,1153060608667254972),(861,136904567349461),(864,16711983297),(868,1148555359906676908),(880,213856219611140),(882,1107991622883573910),(883,218254266122244),(885,213858904293420),(886,222652312633348),(887,224851335888900),(888,1153061707843117231),(891,121510330744989),(896,139103053717710),(897,126451958226985),(899,140204712976556),(900,3318037),(901,20106662774517447867734071207283277828),(902,15235268758),(904,126459139006569),(906,3252517),(907,1044962122512515238),(909,549493036447866899),(912,8523143442613607841879),(914,216057927548972),(915,117108257235078),(916,217707194990636),(918,222105241501740),(919,224854020571180),(922,8523595835),(924,29140346839060),(925,98417364869254),(926,85770430324789),(928,35738288988177),(929,25692071959737426325536793),(932,3252549),(934,3318085),(938,3318087),(940,9445881489758954430617),(942,217709342736460),(945,122060220809369),(947,68726725025851),(953,3763397025106856566790),(955,140204712845519),(956,3984965149811403989012),(958,14429765779),(960,140204712829133),(961,9408979023552426246357),(964,3837377668281373466665),(966,18135842856281024290144260),(968,127008023158981),(975,140204176105638),(985,1459212463857246217),(987,218254736023556),(994,9664208929),(995,105015374389413),(1000,574473393843658247406673633301),(1003,1148553157460459686),(1006,1035953263184617513),(1021,1107991623152009382),(1034,1035953266741813289),(1044,69827377741886),(1047,68726255427661),(1052,69827377619015),(1053,69827377725500),(1056,495453140528439366),(1057,119305065365528),(1059,9408979022452780179644),(1061,14563876948),(1062,14563876950),(1070,4686036001857030864941),(1071,25692072027291420736094233),(1074,972894631258988692),(1075,51682885550105),(1077,106115557081140),(1078,3320765255823988736044),(1079,25691813696313195137073177),(1080,314462462050491363246976794649),(1083,118210855846020),(1086,17114652865),(1087,1121523864993710215),(1088,140200484683926),(1089,140200686010518),(1090,77078024051996352979517612),(1091,140199679328406),(1092,3837386660635610390535),(1093,14610114072242869862441),(1094,105007722922016),(1095,9445881518900173611174),(1098,68727664648261),(1099,972894631258988691),(1104,70126220906306277253628040),(1105,17114325164),(1110,14161330326),(1115,414377898519330841),(1117,12751806599),(1118,84122774061188),(1119,10268893316),(1123,7932820611758193541265),(1125,7969714102104837128325),(1127,1044953875101622408),(1129,140202632290356),(1133,140200685994144),(1134,490925348289355796),(1140,3837377660034230853670),(1146,4612100396326712680473),(1149,562985691106377760),(1152,67626139820052),(1158,69823350931488),(1163,563000536661000252),(1165,382843355278901268),(1168,382835108740366361),(1169,71333560125763489279221905),(1171,68723436593188),(1175,81915763957782),(1182,563000534983155732),(1185,454896551270359060),(1187,9224480056518695886995),(1189,1121531562716471449),(1190,1121530463204860057),(1192,382841706011574301),(1196,9002984003701568995476),(1197,562985690770677785),(1198,69827176357953),(1205,136905708437720),(1210,139650863194285),(1211,16443228326),(1214,69823350874141),(1221,38387490413869084560539692),(1223,222657480679500),(1229,972865490711134341),(1235,140200686010534),(1240,69827377684542),(1245,1153061709118496990),(1248,1144019871287713966),(1251,9445881521099733713007),(1259,217707664891948),(1261,135251876954175),(1263,544992186539229222),(1264,69827377684545),(1266,1148553160883183793),(1271,562996688168853533),(1272,9445881518900173586611),(1273,69827377872958),(1277,84122774159492),(1290,382843355748802580),(1295,9445881522747390746814),(1297,46731391868947),(1301,1787975784061992985),(1304,14429642884),(1305,69827176046639),(1306,69825296998447),(1311,127008492937429),(1321,382828510462550021),(1331,69825297129531),(1333,141295700901952),(1337,140203236540631),(1338,468430992873545735),(1339,1044943978355630216),(1341,572025876515348512),(1342,108312969494662),(1344,68723839295520),(1347,468396903785209861),(1349,127008023158934),(1350,35737349513248),(1355,12953575596),(1356,69826370846779),(1357,623995532318581461697774715028),(1360,4095636594410358423596),(1364,1819489987478298665),(1370,118761685926023),(1375,1786065),(1380,1121517267924459668),(1381,12953534641),(1382,119861197504711),(1387,69827377872990),(1393,4362461201),(1395,3837386693622905561120),(1398,1148538315999994054),(1415,140204444549336),(1416,972895730300928153),(1427,9076770979996407218326),(1430,125908847091925),(1434,9187469459386929922181),(1436,29139004497942),(1437,1153061707239112879),(1438,990910679572783237),(1445,9076770979996205965462),(1447,9002984002601856114836),(1451,47833118089224),(1452,9076798002144061571207),(1455,139102651064525),(1464,127008022667411),(1465,9187469458837173674137),(1466,1153061707910340784),(1473,135251071516819),(1474,118757994471559),(1477,140204712960220),(1478,140200685912214),(1482,972895727280791687),(1490,127006345150630),(1491,140204712976574),(1496,88859885128367218314510342),(1502,69824827506713),(1508,105007723020320),(1510,562985691710226461),(1512,9408965512754617655486),(1517,69824827367449),(1519,631424986976139899957829845014),(1520,69823350931481),(1521,140203236565207),(1522,972895727750684807),(1523,9445881522748867059900),(1525,125908511531156),(1526,544996034964398118),(1529,140204444647637),(1536,972895727750684820),(1538,544992186538844167),(1539,544994935452770340),(1540,75566940623003356736667826),(1541,47833453633555),(1561,86321931657350),(1562,139652943814862),(1570,1475820599486753849348),(1573,1153060608801571021),(1575,122060287959187),(1577,454892702778335252),(1580,47833118089236),(1586,120960574496901),(1591,1108003717779865753),(1594,382835107062530056),(1596,972895727750684808),(1601,707149264137011332),(1603,69823350833177),(1607,391859901187923993),(1608,8560257638483614703761),(1616,69827377856572),(1619,454896551270432809),(1621,572025876515299353),(1627,4464575992130506661895),(1629,69826370871355),(1633,105011884302423),(1649,906210194384828244073138995238),(1662,454899300049461268),(1665,801732003204415590),(1666,292763115253374996),(1667,3726535066004918345748)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751536 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f2a0c3c59d0f95 0xad43e5418f8586 0x1f603e87ca8327 0x1f2a040c0810f95) (w 0x1dc3e540838106 0x1be03787ca80ef 0x1f2a0cfc1eb0f95 0x8543e541b5841a)) (q (w 0x74e0f487ca8397 0x1f2a0f2c1ef0f95 0x84c3e5407b80f6 0x7a611f87ca83cf) (w 0x1f2a0f5c23d0f95 0x87c10e41ed848a 0x7ee10f81fa83df 0x7b2106c1cb0b01))) (q (q (w 0x190c4a64213837a 0x21c0408a76842b 0x8763308812842f 0x87e04180870821) (w 0x12aa0aac15502cd 0x896330838f0dae 0x223a113c38f0955 0xc0a116c6610dae)) (q (w 0xed2119c66113e2 0x199410642378576 0x163c0298778841b 0x193c2b1423d83ae) (w 0xf6430e8194847f 0x1b9c1cd419585ce 0xbaa122c11515ce 0x560748149002a)))) (q (q (q (w 0x96012877d001d 0xf2204ac61d0129 0x822123c491085a 0x1ec518424f8106) (w 0x1324545841104a3 0x5cc54b425f8f22 0x31d2132c209174a 0x31ba137cc05006e)) (q (w 0x13f405b427d8cce 0x3a05bc0e50676 0x6e405b428383ce 0x3742f586ec8373) (w 0x131c1fc84c0850f 0xa860ab8166851f 0x64e0ab819304a9 0x30cc1f781e71621))) (q (q (w 0x20c268813902ba 0xac60e581ec854f 0x2600484d70315 0x269a0c5c6d106e1) (w 0x263c39642b38396 0x3fe07f815a856b 0x5860b089fb02bd 0x22a07fc13101fd)) (q (w 0x22e25483d30036 0xc1c1bb863b0b05 0x72c2a881210602 0x1ac00742b98cca) (w 0x2f94641416182c2 0x70c15ecc011336 0x2e5464142bf8272 0xb0609c815f02b6))))) (q (q (q (q (w 0xe601c803f0291 0x3c27580c9093d 0x119c037807b084a 0xfe205841108d6) (w 0x8e2064caed0849 0x126c24c423986c2 0x2b3427984f50c7e 0x3c593854505b2)) (q (w 0xf2c5188791051e 0x11f455a866707a2 0xb0e37b8b3c851f 0x45c43281590849) (w 0x143c0b741178536 0x5660b582c315da 0x163c0b7c33d0121 0x22041ca81ee858b))) (q (q (w 0x3c5b882d90efa 0x57403c808300da 0x5b406a406d8272 0x18142fe846080f3) (w 0x5b60bd821481ab 0x5ee0ae887f1865 0x35c0768beb0fe5 0xb4e2d2880a842b)) (q (w 0x1c0216dc7810849 0x192c0618847031a 0xd2419d88110fce 0x2fb2061c47d065a) (w 0x220c1008637138e 0x6361c78661171a 0x1a34441814f1535 0xb7631186350c6e)))) (q (q (q (w 0x24c09c86270719 0x10e435942e18ace 0xbae0cf843085cf 0x105405084410169) (w 0x107c043818f03da 0x2e32050c1cd08da 0x228205ac13503ce 0x10320e6c18707da)) (q (w 0x2d7c1e583d704ea 0x5ac23e8aed084a 0xfb42a2848684eb 0x3438082071536) (w 0xfbc1b3887706d2 0x197c14d832b04ea 0xfa13ac16b08fa 0x2bb459384bd01c6))) (q (q (w 0x21c0b5847d0cbe 0xf2c1fd80c8807f 0x250c40540c982d6 0x30e07280c3001a) (w 0x8e41f78043164d 0x197c06480c301c7 0xbd4061827485eb 0x32407140c38f76)) (q (w 0x8e2064c65f04ea 0xb5c13240e3851e 0x4ac0bc81ff04aa 0x61c0e581ed0412) (w 0x79c393815c8257 0x241098179917e 0x72c45641ff810e 0x64a049c1390126)))))) (q (q (q (q (q (w 0x8e613e81ed05ae 0x996086819f0515 0x11f455a800d01c5 0xc1414981ee81c7) (w 0x9d616c813b0efa 0x7b213ec1f91295 0xa4e18083070f8e 0xb5c18081b504a9)) (q (w 0x204a17ac8871146 0x1fcc01689e10a76 0x196c26d87e71296 0xf440743098b62) (w 0x5e201ec4a90612 0x7fa0bcc1ed0012 0x1fcc2b3884b0106 0xc2440784a90002))) (q (q (w 0x3a0ffc03d0fce 0x6140088b8501fe 0x1c6c49383490162 0x32dc0eb809110ba) (w 0x212c013880b0a7e 0x43f986790282 0x7fc25480691022 0x1f9c0f88309101e)) (q (w 0x15a4408403d807a 0x1fcc23a84a900d2 0xf42b38711004e 0xae201ec309101e) (w 0x2c601e880d0a5a 0x1dc00781311705 0x330c18040ff80d6 0x61625480691022)))) (q (q (q (w 0x20440f889e10fcd 0xc2440784a900d2 0x2034390818483ff 0x12cc22b8098830b) (w 0xa2456b81ff02e2 0xf4058852d0e6a 0x203c25480691022 0xc5400740998612)) (q (w 0xc1412b82d90e5a 0x484097812d0322 0xddc0c2821b0132 0x26c414487350fce) (w 0x199433c852d12ba 0x1a4408803d101a 0xf6184880f0952 0x1c442c781cb0f3d))) (q (q (w 0x1fcc15480011016 0x203c15d823704ee 0x26601e88130612 0x44408481890fe5) (w 0x1f415840b181ae 0x2fb43cb880d030e 0xa74140827b0546 0x203c02e880b074a)) (q (w 0x2c404c832d0612 0xdf4202837d0042 0x61c0f640998042 0x22f417a412d8396) (w 0x74c0f281e7025f 0x202c0be816703da 0x1f4096880d17da 0xa0413d82a30f2e))))) (q (q (q (q (w 0x1f619e8317053a 0xc5a0c2c58f11d1 0x26419e807d053e 0x12a403488110fce) (w 0xf44098309101e 0xf443e881280fb 0x202a0c4c07d0133 0x1fcc5f68191804e)) (q (w 0x7fe184880f0002 0x7bc31b81351105 0x175c36b822d0d8e 0x1634330838f03fe) (w 0x203c0c4880d040a 0x9e401e88130612 0x54c441418980fa 0x11941de863705ba))) (q (q (w 0x175c36b81bd0d8e 0x3a102c66104f2 0x17fc4bb813101ea 0x8140ff8201171a) (w 0x12a403480010fe6 0x204c05a8309101e 0x8160c4807d007a 0x74c0f288bd0dc9)) (q (w 0x1c4404181bd02ce 0x198405a82050b0e 0xf44098309101e 0x203403e818904f2) (w 0x1f401e8813071e 0x21c00488be8313 0x1c9c04184d702ba 0x21f40c44009816a)))) (q (q (q (w 0x1f601e881300fa 0x12ba05ac3350919 0x2f420c4c4b1089a 0x18dc10081ff0bae) (w 0x19841c78883171a 0x20342c6803d1026 0x816184880f0132 0xef43ac815305b9)) (q (w 0x175c36b89e50d8e 0x163400087f303fe 0xf4409838f0cc2 0x20342548069040a) (w 0x7fe184880f0132 0x8042ff897701e9 0x4d4098800f03fe 0x43f9838f040a))) (q (q (w 0x204c184880f0b1a 0x3d604c880d007a 0x1d6423a89ef0f75 0x1b5c01381bd0fe6) (w 0x203c03488110e22 0xf440984a90612 0x7fe07a809903e2 0x7fc00080090fe5)) (q (w 0x204c184880f0952 0x2607a8099007a 0x5e204cc131034d 0x212c0418087025a) (w 0x203c25480010fe6 0x79409740f58612 0x1c44041816703a6 0x4be2c381cb03ce))))))) (q (q (q (q (q (q (w 0x161c09780ff03d9 0xc24407866101ea 0x105a07ac03d1026 0x1f1447d82eb06da) (w 0x72c0f38131001e 0x203c034881105ea 0xf440984a90612 0x3fe14e80090fce)) (q (w 0xf440986610fad 0x55c0c9818f01fe 0x212c16240f581ea 0x1a440880090fce) (w 0x1fcc2548309101e 0x3fe3f980f50322 0x4be0e882e30491 0x86412b857b0d91))) (q (q (w 0x1a4c0978927086a 0x74415a412f901a 0x148409780d30ece 0x245c1ee8501095a) (w 0x1f442f0820b0342 0x163c2c6880b101a 0x3fc00084750b0e 0x1f401e8813067a)) (q (w 0x204400487e701ea 0xc2440784a900d2 0x202c18d880c81ff 0x3d4097c58f0b1a) (w 0xfd20bcc309101e 0x204c330836d117e 0xa6c06b8009007a 0x203c0bc80010fe6)))) (q (q (q (w 0xf1a0c8c0ff0612 0x2aa400885bb0e9a 0xea40fd84e70346 0x2a0408382f7039e) (w 0x1f9c01082bb0862 0x12a403488110012 0x203c00087f30536 0x3d40d0c80b0612)) (q (w 0x64407f817901ae 0x155429e85a2834f 0x764543801d0402 0x1c2423d80f6803b) (w 0x228c0918aa917be 0xbdc05681210752 0xaec1c68a81020e 0x19742f0801d0042))) (q (q (w 0x64440581a7101a 0x5e400087f30536 0x204c0a080d701fe 0x243f380f5007a) (w 0x203c25480691022 0x186430a401d8612 0x1784056812317be 0x7dc40581a1101a)) (q (w 0x4d409888a3001e 0x41c17b81cf0242 0x198415d843107ea 0x204407a803d1026) (w 0x1f9c05884a900d2 0x43f9829b0012 0xf6184880f02f2 0x2d40eb84330869))))) (q (q (q (q (w 0xbb40c08019127a 0x3d400e803d067a 0x204400487e700fa 0x12a4184880f00d2) (w 0x72c0bf87168013 0xf60fc80ee803b 0x1f6181826903d1 0x2b62de81db0aa5)) (q (w 0x204c3f382431019 0x3be00687108163 0x1c04002853105b5 0x181c08782e6800b) (w 0x178429884250b96 0x39c343865d1376 0x3d632f854a81cf 0x202c3f983d5047d))) (q (q (w 0x7c4174818d0136 0x220c163838f0e1a 0x14cc1de826d04e6 0x8d456582550a62) (w 0x220c31b82d70062 0x21f44068139071e 0xba204dc32d0cbe 0xcb40768047808e)) (q (w 0xe3c02340f7871e 0x10942648b4e808f 0x2cec311868d0a66 0x3943dd83550062) (w 0x1fcc23e804701ae 0xe3c196865f01ee 0x1540468796808f 0x51c63a81a90362)))) (q (q (q (w 0x109406087f301da 0x2cec3468533096a 0x1eec1aa82b70062 0x4ec09e800f1672) (w 0x1e9c32f80470242 0x89c01d838f0136 0x40a018c87d0cbe 0x11e142886b036a)) (q (w 0x7f2011c0231021 0x2f9c35682fd0872 0x23614a86870b96 0xc6401180730f4d) (w 0x8e40880690fce 0x329c5f685c11a0d 0xcec406880b0fba 0x28c28687f280e7))) (q (q (w 0x8c412b80731716 0x287c4dd85d702d2 0x1a1c034853108c2 0x75c051880a80e7) (w 0x1e043f980f11a0a 0x1a43bb8073084a 0x26c0c587ba8137 0x1f9c0118073084a)) (q (w 0x8e40880690eee 0x287a039c18701cd 0x109429884610462 0x1a43dd87770316) (w 0x192c002409b9022 0x1ab2002c65f0eee 0x102052c3f1014a 0x2fb442087c5059a)))))) (q (q (q (q (q (w 0x312c30885d7031e 0x30604385cb08d6 0xddc3d3870b073d 0x14c450f8763035e) (w 0x29431380c1084a 0xb2467e824109f2 0x254407882c70596 0x151404d833b0196)) (q (w 0x197c3bb86871016 0x1cc40680050fe6 0x1f9c40880690046 0x1eec2f4835c80e7) (w 0x177c051817d021e 0x197c3f380730b8a 0x1a400287f30046 0x17a423040059022))) (q (q (w 0x197c04682fd084a 0x27c3f140738eee 0xcb427c850d0137 0x1ddc5c585190f6a) (w 0x27e2ef807301ea 0x27c21287810135 0x14643da832d09f2 0x1cc07a87771716)) (q (w 0x79c109409b8bbe 0x7a204fc06f010e 0x6d411940a382ee 0x54c17a40a58bd2) (w 0x1ac03b800e8183 0xa4c0b9828280d7 0x39e0bb82d481cb 0x3c609880fd07e9)))) (q (q (q (w 0x3de15d830f02c1 0xfd40c1810d0505 0x96207fc66101e2 0x4f42004103833e) (w 0xb44073410783ce 0x243ff40e7852a 0x5440a780f6821f 0xaa402e80ff01e2)) (q (w 0x9741d440f78cc2 0x2044368800481ff 0x6d417887ba8247 0x35c196807d032e) (w 0x5f402e81bf01e6 0x2f2418241318576 0x3d607a8226826b 0x4f636b865f1022))) (q (q (w 0x53e17a80e502cd 0x1b5c32f80f50f5d 0x89c052835481eb 0x156436b879b071e) (w 0x2b32052c65f01ea 0x39421b80fb0142 0x21c0ab815503a6 0x31e403682f50b6e)) (q (w 0x1344041865f0272 0x311457187288143 0x39651181270f6e 0x3b42c2804b002e) (w 0x6cc076814d028e 0x28605087e70f4e 0x1404130854f02c5 0x6400f82ed142a))))) (q (q (q (q (w 0x3d6076833d11ea 0x6605a84350031 0x2042050c0a10fe5 0xcb419e802d094e) (w 0x204407a87a6824f 0x1f9c0508069021e 0x3d645f82f48143 0x2fa0a8c0a10fe5)) (q (w 0xaec1f840bf8686 0x2ec0468545084a 0x197c14a87770da2 0x10da046c1511022) (w 0x134407b806d0842 0xa82036c65f0106 0x15409082ff02ee 0x77a05dc14d028e))) (q (q (w 0x37412287190916 0x14fc08a80bb01d6 0x4c43d3880b1446 0x234043802100da) (w 0x1f9c406865f02a2 0x59a036c0010ffe 0xea40a6829d00aa 0x3cc02e832d01ae)) (q (w 0x8407b87a7037e 0x1b42c381510e22 0x7aa036c7f30fce 0x51a046c2fb04d2) (w 0x53a05dc2e906ae 0x198404180990272 0x2960de8087014a 0x29f413680c1043d)))) (q (q (q (w 0x21c041809902ce 0x1b5c1c783bd013e 0x2941fb87a7037a 0x89c04f808716ea) (w 0x1b40de86d70cc2 0x26407680ba8133 0x89c1de832d0352 0x1b5c0de8661071e)) (q (w 0x1b401d87f300da 0x26608787a680db 0x7b413388a309c1 0x72c0c38083049e) (w 0x18ec0688884813f 0xacc37889770bfe 0x296369838f0396 0x286050887d00d9))) (q (q (w 0x18940cf807d05a9 0x1df4083857f001e 0x17840c382bb0396 0x2ee050806d0cba) (w 0x306037807b001d 0x824145806f09d1 0x2e94451817700fa 0xaec0e5809f060e)) (q (w 0x28403681870cba 0xaec159406d8176 0x1b603687f280df 0xe4c45181930145) (w 0x61c15d81cb174a 0x2860338742813f 0x2202051c0e10f19 0xaec0108139111a)))))))) (q (q (q (q (q (q (q (w 0x3461e484908177 0x163c40a8ba71031 0xe6401140e180da 0x3ae40886d100da) (w 0x1ffc00282430279 0x1635c8a6b005a 0x3845f1809b103d 0x1ae4535806d0b1a)) (q (w 0x3ac01687ff000a 0x1cc055400586ee 0x29ac01687ff1022 0x1607580050d72) (w 0xce0198c33118d 0x1ce1be80a313ad 0x8ac16382010521 0x1ca04dc1d108ae))) (q (q (w 0x1eec09c809b0066 0xea40d480670f8a 0x1b42ac8377003e 0x202a00fc005067a) (w 0x163c406803397c6 0x7e036801f0b1a 0x7c04c81b311f5 0xd04050401f800a)) (q (w 0x8405d83a90f4e 0x7c09780010ffe 0x9aa002c00500da 0xc43ff401f8272) (w 0x1b5c406858d0002 0x1b400287e710fa 0xc636b8030800b 0xe9c1cc81230041)))) (q (q (q (w 0x19c19e802080cf 0x19e00283a70742 0x2e9c3f3854b044d 0x197c35c8a6b1022) (w 0xc403387e680e7 0x26e01887e680cf 0x8e01186d11021 0x19e00080670ffd)) (q (w 0x19a050c021074d 0x163c019806d0e06 0xe82051c06d00ce 0x19c2c78005024e) (w 0x1405180a100da 0x286381806c800b 0x2842c380a70fcd 0x3242002c067000a))) (q (q (w 0x62033c139019e 0x1e9c05e88f50a02 0x1eec2d3847100ce 0xaac2a385590f2e) (w 0xe6401182a5053e 0x8a00cc06d000a 0x2a0443740678732 0x10a4055c7a70147)) (q (w 0x1b414f82a50cbe 0x248a05dc045000a 0x17240f987bb065a 0xddc4518bcd0746) (w 0x3ac3cb80450176 0xa7403682ab0032 0xbb200cc09b000a 0x75c34780bb8916))))) (q (q (q (q (w 0x33e405833d0fba 0xa7c32f801f0155 0x114002806d054a 0x60c03281ee8157) (w 0x1e9c09c81090382 0xe545e687bb0146 0x33c02280ab06ee 0xa7c15280eb0f2e)) (q (w 0x64002806d0556 0x1cc1c780228033 0x6404d402380da 0x6605080010ffe) (w 0x19c00080230ffd 0x2ec3c4402380da 0x11619e81d70d1e 0x29cc17086250025))) (q (q (w 0x2f8c40580450b36 0x159c35c80b10046 0x1b400087ff0032 0xb402980d28027) (w 0x1f9c3ff8099025e 0x163c114887d0066 0x1403680190026 0x4e0eb8194800b)) (q (w 0x21da002c0050fe5 0x20c0f084c30266 0x66264847d0272 0x1e043bb811d0f05) (w 0x14240a140238cbe 0x21dc44b8acc8067 0x5ac26482c302b2 0x81c2438a9a808b)))) (q (q (q (w 0x21dc1b4804506ce 0xd845ac84bd0a8a 0x11f432f84c9001a 0x1eea033c29b0046) (w 0x236c3f387a7016e 0x2afc06a81c9035a 0xf4403d841508e2 0x12f4627800f008a)) (q (w 0x197c04384c916b2 0x1b6002868508fa 0x1ce14d836907e9 0x4ec00781190205) (w 0xa6c15d810700e6 0x197c002806d11a6 0xc416287e680db 0x2044264800d1016))) (q (q (w 0x8e03680050046 0x8c0028a3f00cd 0xc606f880a8047 0x19e0438083119d) (w 0x2043dd81b70f2d 0x1e9c467804500aa 0x13240338087007e 0x8c2998531084a)) (q (w 0x1454061403f800a 0x13240138b2d0f4e 0x24419e809a804f 0x204426480271016) (w 0x14c4212800516be 0x3ba013c0230a66 0x14013858f0062 0x8c2998531084a)))))) (q (q (q (q (q (w 0x45c0644027807e 0x8c29984c9004e 0x15140664023800a 0x171402f4027884a) (w 0xaf2018c5430b22 0x1e9a01fc13909a6 0x204a022c33d17c2 0x132c022805f85a6)) (q (w 0xcf456480d71286 0x2dcc3f940678fe6 0x19c01587f280db 0x13e4337881100da) (w 0x11602288108057 0xcf4022894300bd 0x17e26780bd1022 0x11440986d50ce5))) (q (q (w 0xac337805f03f2 0x1e5c19e86a68057 0x5ea01fc03f0382 0x7e409c84d30106) (w 0x19bc408802b007e 0x2cb41e580268057 0x1914129811b1696 0x31c2658ac9166a)) (q (w 0x1fcc32c804908fa 0x14143378810804f 0x13e4013803f8f76 0x1aec40540278056) (w 0xf04024880d0d2e 0x11432c827c808b 0x9c01f87f3018e 0x4fc40784f90056)))) (q (q (q (w 0x262c56b4027901e 0xcd41a387288057 0x187422584be807f 0x3b424784930d36) (w 0x1aa022c0ed1202 0x17e0af815b01f6 0x71a033c13f101d 0x19c3378811067a)) (q (w 0x133c587880f004e 0x4aa013c80f0b62 0x9c3ff406b8182 0x19b432287f280db) (w 0x323c40781f90cb6 0x2042039c06700da 0x1ee40780730db2 0x20603389e100d9))) (q (q (w 0x1cc36a881300f6 0x3440d4073901e 0x136026880e80f7 0x13602680811021) (w 0x203c14c82af0fc5 0x1fca040c04d00da 0x2040368071009a 0x20840dd87f6809b)) (q (w 0x5bc41340498092 0x1ec26a80630b16 0x13402480730ffa 0x83c033880f0cb6) (w 0x1b464787f3101e 0x9e013809900ce 0xc82024c04f103d 0x15ca026c0b50cfa))))) (q (q (q (q (w 0xc0a020c5710082 0xc174404f836a 0x5240cc819a8007 0x18ec2414063829a) (w 0x84c0f480250652 0x960e58187037a 0x19e41080231005 0x201a018c6490061)) (q (w 0x1f92036c8270046 0x2022038c7f10046 0x1c40c380a7004a 0x1ee011881280e7) (w 0xe144f940818ffe 0xce45f0409b8bb6 0x9c09188128143 0x29e29188108147))) (q (q (w 0xe1a388dd0005 0x16ec27f80a90055 0xd2433c8ca10d3e 0x2a629f80ac8057) (w 0x9c51981a50309 0xd40a640ab8cf2 0x1df403540ad828e 0x2940e5880900d7)) (q (w 0x2c60d98a8c814b 0x2de40f800b0fd5 0x1f9a05dc00b0fc9 0x1ffc05b8025804a) (w 0x19a05bc0270d72 0x19e01380b700e6 0xd3431285190be5 0x72c1068075038a)))) (q (q (q (w 0x2f841c0832d0f76 0x6e440883ed030e 0x19c40687ff00e7 0x19e03383990146) (w 0x2a03ac00b0fc5 0x532051c0270046 0x12c065814701ca 0x97a05bc1b301da)) (q (w 0x202a05ec3ed0b0e 0x2f43f98031016e 0x19c40680251022 0x22c40840258ffe) (w 0x1f9a012c027004a 0x72c106863b0ff6 0xfb40c3866304ae 0x19e01280a1101a))) (q (q (w 0x2a2c26482510399 0x1ff407685848117 0x29403881b30116 0x12a41f68067003a) (w 0x9440680270046 0x1fec03987ee803b 0xfb40e5820d0c76 0x198c00e806d030e)) (q (w 0x95c01384a9101a 0x2ec013401d804a 0x19e1e986b90142 0xf4c03387071011) (w 0x74024802504ae 0x18200ec811004e 0x3b40d98a23015a 0x18614b849c804b))))))) (q (q (q (q (q (q (w 0x192c09087911672 0x19e23e8a8b0992 0x182038c0a30fcd 0x132432581b90f22) (w 0x6cc438406188fa 0x18402887f300e7 0x28607687f28117 0x203403880610116)) (q (w 0x9c0118813003a 0x140c00587e880e3 0x3b401882ed04c6 0x9c011806700ea) (w 0x184050403183a2 0x7440680310302 0x1ffa00ec81100e2 0x9c00e804907a6))) (q (q (w 0xc405388068063 0x1f9a00ec027003a 0xc635c80270016 0x3b404a80851241) (w 0xa1c06282468093 0x1c4c38c86e10e9a 0x277a024c0ed0092 0x9c076803904de)) (q (w 0x12a4018808080c3 0x321a018c02700d2 0x16e0a6805b055a 0x1045d885d907c5) (w 0x1cc40d9805a8083 0x15d202dc0510e4a 0x1bb401c80f90c62 0x16c271861b0596)))) (q (q (q (w 0x14439686eb0e26 0x16c39c8c8680b7 0x1cb43aa804080b7 0xc2020c7250e3a) (w 0x854405406780b6 0xdc4ef406780ce 0x29d401bc0390292 0x12a40288cfd0082)) (q (w 0xe629f80270062 0x1d340d183230aa5 0x2f8429f822f05ca 0xc4033803901d2) (w 0x2e46434039803a 0x18467e804080a3 0x3b4025805b0a7e 0xc425480510072))) (q (q (w 0xe60138069003a 0x159c025c0ef0fe5 0x14600e80270072 0x53400b80350091) (w 0x1440d980ed028e 0x9c01c85890062 0x9d40074039803a 0x199c55a87bb098a)) (q (w 0x6e4264864b08fa 0x9401885670fe6 0x7401c80690062 0x1ec034401d804e) (w 0x76408801d004e 0x963e180230f71 0x52018c0050ff9 0x1c5c035401582e2))))) (q (q (q (q (w 0x1ffc0c383ed0396 0x2b3201cc80d0fce 0x219424f82170a1e 0x6c43dd80d70f2e) (w 0x29d408a802b006e 0x14fc05480410e5e 0x1324147880b009a 0x159c3f9804b001a)) (q (w 0xae013809b0ffe 0x246c60385010791 0x59c0e78053116e 0x3b40138055002e) (w 0x2d4397874f00c6 0x6f401580ed0006 0xe43f3809b010e 0x5e0138081003a))) (q (q (w 0x1e2c37683e1059d 0x594397872d1072 0xe0c1c28867002a 0x26c4296861d08f6) (w 0x560948679177a 0x1b5c1db800d070d 0x1eec0de8005071e 0x9c04387e71026)) (q (w 0x7400b8145002a 0x2a041018056802b 0x36c074833d0366 0x5462c801d002a) (w 0x9c6558080802f 0x5600b8015003a 0x18c30d87b30aa9 0x9c2c781d718a6)))) (q (q (q (w 0x1bdc1f487dc802f 0x256424f83c70c4a 0x1d2400b80d701d2 0x13c401f85bb0f76) (w 0x163c05580910112 0x34405828f03ae 0x9c33384c90912 0x8f401340178ffe)) (q (w 0x19ec406402b81da 0x2b5a01bc5d71316 0x140401b89f3033a 0x2d4405804509f6) (w 0x1fcc076802b0006 0x7400a80170ffe 0x225434b880a8007 0x20e4019800d1542))) (q (q (w 0xe0c1c287f308ae 0x8ec0b884b308ea 0x26c4296814508f2 0xc33c8129177a) (w 0x9a001c015003a 0x4a00bc0030102 0x163c014868f0866 0x202a014c33d004e)) (q (w 0x5400e8029001a 0x4a014c489002e 0x163c0eb868f0aae 0xcb402c4013804e) (w 0x1b5c006880b0026 0x204c3cb87bb0fce 0x1224001801d0052 0x5c094831d028a)))))) (q (q (q (q (q (w 0x144094013802a 0x1e9c0018013004e 0x2032009c10f0007 0x5600180130126) (w 0x17c45f80771195 0x159c00a40178006 0xc0e18016802b 0x4c15387ba802f)) (q (w 0x25f43f3401d8006 0x6d41cb401d803a 0x12143be8079060a 0x1f9a014c66705b2) (w 0x74040402b8e7a 0x7600980270952 0x9c2019c4d10005 0x1cec3728305075e))) (q (q (w 0x21c11c8167036a 0x57463c8667037a 0x57408f81390106 0x5401180830032) (w 0xc09c8667004e 0xcc00e8013002e 0x126443b40158026 0x14e461a84f518ca)) (q (w 0x8c55a87270d0a 0x11f45a58b27004e 0x70416040178cce 0xac3a08797013a) (w 0x5400181390702 0x1ec01340158fce 0x5600184d1002a 0x20443f985590f75)))) (q (q (q (w 0x4e426880168033 0x2c00c40178006 0xc00a84d1057e 0x4c0138023002e) (w 0x81c08282588007 0xc003400b8006 0x82413488ba800f 0x4e0be81e703d2)) (q (w 0x5600184c901c5 0xa7c62c8a8101b1 0xc125401792b6 0x7600182588033) (w 0xa2a013c00304ed 0xc07e402b8006 0xde00181048067 0x46201cc0030219))) (q (q (w 0xc146403f8006 0x1260018294808b 0xaa2025c0030535 0xc15d404d8006) (w 0x14e00181e280a3 0xbba02bc00305a9 0xc43540598006 0x17e00182f280b7)) (q (w 0xbe2030c00305ed 0xc17e40638006 0x1a6001837480cf 0xd12035c0030499) (w 0xc0d540718006 0x1e6001835880eb 0xdea03dc00306d9 0xc16f40858006))))) (q (q (q (q (w 0x22600183b0810f 0xf9a045c00307bd 0xc1fa40918006 0x25600183688127) (w 0x100204dc0030635 0xc21e409d8006 0xee001803a8143 0x402051c0030165)) (q (w 0xc1ad40a58006 0x2ae00181088153 0x44a056c0030221 0xc0df40b38006) (w 0x2de00181f0816b 0x8205cc003033d 0xc0bb40218006 0x2f600181dc8177))) (q (q (w 0x3ca060c00303a9 0xc02e40c38006 0x316001826480bb 0x39a063c00301e1) (w 0xc08340c98006 0x11e00180468197 0x4ba037c00300dd 0xc04f40cd8006)) (q (w 0xe001801e813f 0x1fe200fc0b3001d 0x20440740318062 0x201400288088167) (w 0x34e0b687a6819f 0x263d380090165 0x3563d680050f61 0x343d180130151)))) (q (q (q (w 0x4e02e80c3016a 0x1ffc333817d00f9 0x19c0da8013005a 0x30c05a80511022) (w 0x51c0908134805b 0x35c061832d00a2 0x174c316802100ba 0x2d4016881102fa)) (q (w 0x1ec060800e805b 0x35203ec0b5009a 0x30c196800d1076 0x141406980cb00fa) (w 0x174065807d010e 0x4e04c802d0026 0x53402a817d02cd 0xcb405a83a9053a))) (q (q (w 0x8402e80d70186 0x6d40f440138026 0x5f43f381bd00b6 0x4e00980c3016a) (w 0x104a016c00d0fe5 0x169c03f84710856 0x1e5c03d80c7109a 0x1341c087410f4e)) (q (w 0x12a4333839900a2 0x169c305405b8026 0x176213842508d2 0x17440685d90eb9) (w 0x1eec2eb85270a22 0x17141988cbb14ce 0x20443cb8a2b00e6 0x1d04196829d054a))))))))) (q (q (q (q (q (q (w 0x1341c0890d190e 0x4c010802d0136 0x17625480b300b6 0xa1c23b850101a1) (w 0x33444480dd0dda 0x4c04d8547101a 0x1d2402d8a5300a6 0xe2c394872d0e2a)) (q (w 0x842a3837f14f6 0x92029c013005a 0xddc05583a30686 0x1ec45f80030126) (w 0x199c0108399009a 0xe9a026c4a900a6 0x217c5158a811116 0xb402680d506fe))) (q (q (w 0x14c00680130042 0xb62d5880f00ba 0x26c41081f51049 0x4e00680310026) (w 0x1ffa026c02d0131 0x136026802d17b6 0x4c029c005101d 0xb4006804d019e)) (q (w 0x13432a8812801b 0xec006c7e7001a 0xe0c54c4013901e 0x4c360800c805b) (w 0xfc05c801c801b 0x4ec04940138096 0x32c009800f006e 0xde333804b00a2)))) (q (q (q (w 0x563f980150ffd 0x134404180a902b9 0x952026c0cb0272 0x1e401583270176) (w 0xce062800f0066 0xe402b897503f5 0xc05e809300ce 0xe600680490cce)) (q (w 0x3a026c04d0f4d 0x2bc05180650216 0xc09c80ab0382 0x204202dc667017a) (w 0x16c3dd8bcd0072 0x1341d382ab0f2e 0x1e9c09c800306ee 0x1aa01cc0210cce))) (q (q (w 0x96c5338829146a 0x22402c800e809b 0x20bc519886c80b3 0x16440886790666) (w 0x96c026852f0a4e 0x5d41c08c8717c2 0x13600680cb1016 0x23c29f83310081)) (q (w 0x1c4440683a315ce 0x27418281cb06ee 0x51c0a68121006a 0x14402687bb04fe) (w 0x50440580210cce 0x23c0394035801a 0x8453380418702 0x277a026c6b90072))))) (q (q (q (q (w 0x1bbc110875707c6 0xf0c29f81150aaa 0x1e1c3ae802d0bba 0x28ac020852f0a4e) (w 0xe2c5298c871446 0xd4066880b009a 0x5435c80390042 0xca00ac7e7001a)) (q (w 0x54407402d9382 0x2e401540158ffe 0xce045800f007e 0x5200fc0a5003d) (w 0x28200ac80f0076 0x1144b5403583f2 0x1ffc00a84cf0cb2 0x79c0338032802b))) (q (q (w 0x196c01a4039836a 0x205c04b8818806b 0x2f6c04c403f801a 0x5600a87e70952) (w 0x11ec605818907c9 0x203a020c5d1024a 0x5414c80150076 0x2140e58c08802b)) (q (w 0x3c242813b0efa 0x199c06580c900ea 0x126006804900a2 0xe9c02a829d0259) (w 0xc1c09080210296 0x19940e5830306ee 0xa4007404d80a2 0xc05e802c8053)))) (q (q (q (w 0xe05b80cb0cce 0x1043738007026d 0x1cbc39487730eae 0x2e404640078ba2) (w 0xce0238032805b 0x8e3d280230f61 0x10600a8ce317d9 0x2022011c0150045)) (q (w 0x2b4009806101ea 0x54028804b006e 0x1400180ce80ab 0x541cc802300aa) (w 0x3c03489468007 0x8740494023812a 0x4c3d380ad117e 0x15600a80510096))) (q (q (w 0xc400282110001 0x159c1cc800300aa 0xc0a001c015001a 0x32401c86611146) (w 0x54028806d1012 0x24c0f380948073 0x19840258051060e 0xde202cc015104e)) (q (w 0x15541d183a9085e 0x9c0e7832d180e 0x4840a380d7003a 0x2b9c01c801b00b2) (w 0x8401f853f0b12 0xe6401b804b0006 0xe54027401b80a2 0x204a00ec66100a2)))))) (q (q (q (q (q (w 0x12c0114027802a 0x24bc03140238cc2 0x79c18383030242 0x198400e80710046) (w 0x4c00d8691004e 0x159c2a283990096 0x34001802100a2 0xe8c0da89da8037)) (q (w 0x144024832d00ce 0xa201bc6670042 0xa6065801f1462 0xac394832d01fd) (w 0xa400880b90dce 0x9400f8a231502 0x2b9c01b8827017e 0x440480cb022a))) (q (q (w 0x1440d82110a7e 0xe64001801b0062 0x3400a80210ace 0x2ec04680568007) (w 0xc1c18180431146 0x4c038802303ce 0x7433080510096 0x2600a80088023)) (q (w 0x12001c003101d 0x6e00a882100aa 0x22fc03b802d0189 0x72c6818ba50f4e) (w 0x6e00a80510036 0x151441080110009 0x6c026800d002a 0x23200dc3990006)))) (q (q (q (w 0x2c00c800f0086 0x2072005c0510096 0xc00d8825013e 0x11401e4003802a) (w 0x2092001c003004e 0x5400187f10076 0x228c05d800a801f 0x19840e58ba5060e)) (q (w 0xca005c0510026 0x2c2a280110122 0x3400780310cc2 0x11c112400b802a) (w 0x143f6866100de 0xc007800b0912 0x11401e87f0800b 0xe00a8003000a))) (q (q (w 0xe00180350009 0x24334884309b1 0x2fcc4074005804e 0x163c57380408013) (w 0x88c017400b8006 0x1d3c001858f0016 0x2b9c392872f0f0a 0x1c14f80b08017)) (q (w 0xdfc5ab8a810016 0x29c0ba8003000a 0x1f9c010880b019a 0x5400180810076) (w 0x5c3dd4007801a 0x841bf85d1000e 0xec04080a70fce 0x240018015000a))))) (q (q (w 0x17a002c0270096 0x1ff4003c5b10daa 0x1600a80050062 0x405940098912) (w 0x14412881b0b1e 0x14c0068003002a 0x1c01340018012 0x2)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h48 h58 h59 h64 h81 h91 h92 h100 h112 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751536 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4125,(R u1 Z3 1),(R u1 Z3 1)⟩,Z936,(R u100 Z1853 100),(R u120 Z2899 120)⟩,⟨(R u100 Z186 100),(R u21 Z1133 21),(R u121 Z2100 121),(R u57 Z3118 57)⟩,⟨Z491,(R (R u91 Z1388 91) u92 92),Z2346,Z3390⟩,⟨Z689,(R u15 Z1563 15),Z2644,Z3816⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4153,(R u65 Z62 65),(R u65 Z62 65)⟩,Z990,(R u101 Z1891 101),(R u121 Z2930 121)⟩,⟨(R (R Z352 u69 69) u79 79),Z1188,Z2166,(R (R Z3183 u58 58) u190 190)⟩,⟨Z512,(R u85 Z1475 85),Z2382,Z3505⟩,⟨(R u15 Z736 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2682,Z3925⟩⟩,⟨⟨(R u1 Z104 1),Z1038,(R u101 Z1938 101),(R u121 Z2973 121)⟩,⟨(R u1 Z414 1),(R u120 Z1226 120),Z2219,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z565,Z1515,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3604⟩,⟨Z814,Z1712,(R (R Z2776 u53 53) u56 56),Z3959⟩⟩,⟨⟨(R Z163 u36 36),(R u21 Z1083 21),(R u101 Z1998 101),(R u121 (R u91 Z3038 91) 121)⟩,⟨Z469,Z1294,(R u37 Z2284 37),Z3317⟩,⟨(R Z617 u92 92),Z1538,Z2591,Z3668⟩,⟨(R Z906 u17 17),Z1785,(R u120 Z2837 120),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4132,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z957 u17 17) u27 27),(R u100 Z1862 100),(R u120 Z2907 120)⟩,⟨Z285,(R u21 Z1144 21),Z2117,(R u121 Z3137 121)⟩,⟨Z497,(R (R u91 Z1392 91) u92 92),(R Z2351 u48 48),Z3418⟩,⟨Z708,(R u91 Z1580 91),Z2649,Z3823⟩⟩,⟨⟨(R u65 Z67 65),Z1002,(R u37 Z1906 37),(R u121 Z2934 121)⟩,⟨Z370,Z1196,Z2170,Z3202⟩,⟨(R u15 Z519 15),(R u85 Z1488 85),Z2399,Z3521⟩,⟨Z777,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2686 120),Z3932⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1044 21),Z1958,(R u121 Z2977 121)⟩,⟨(R u65 Z434 65),(R u57 Z1242 57),(R u100 Z2251 100),Z3260⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1519,Z2547,Z3635⟩,⟨(R (R Z825 u79 79) u112 112),(R (R Z1735 u33 33) u36 36),(R u120 Z2792 120),Z4024⟩⟩,⟨⟨(R u100 Z174 100),(R u85 Z1104 85),(R u120 Z2047 120),Z3052⟩,⟨Z473,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2299 u173 173),Z3322⟩,⟨(R u15 Z634 15),Z1542,Z2600,Z3743⟩,⟨Z922,(R u100 Z1797 100),(R u120 Z2841 120),Z4071⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4139 u48 48) u112 112),Z35,Z35⟩,Z969,(R u100 Z1868 100),(R u120 Z2911 120)⟩,⟨(R Z296 u69 69),(R u85 Z1159 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3158⟩,⟨Z501,(R u21 Z1452 21),Z2365,Z3475⟩,⟨Z720,Z1588,(R u120 Z2674 120),Z3868⟩⟩,⟨⟨Z87,(R (R Z1015 u28 28) u148 148),(R u37 Z1912 37),(R u121 Z2938 121)⟩,⟨(R Z379 u136 136),Z1213,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3207⟩,⟨(R u91 Z541 91),Z1503,Z2420,Z3546⟩,⟨(R u15 Z782 15),Z1646,(R u120 (R u100 Z2690 100) 120),Z3939⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1062 85),(R u37 Z1971 37),(R u121 Z2981 121)⟩,⟨(R u65 Z443 65),(R u121 (R u91 Z1265 91) 121),(R u100 Z2258 100),(R u120 Z3292 120)⟩,⟨Z595,Z1525,(R (R Z2562 u58 58) u178 178),Z3644⟩,⟨Z894,(R u100 Z1753 100),Z2796,Z4032⟩⟩,⟨⟨Z178,(R u85 Z1109 85),(R u120 (R u100 Z2056 100) 120),(R Z3102 u92 92)⟩,⟨Z478,(R Z1336 u92 92),(R u101 Z2313 101),Z3328⟩,⟨(R (R Z665 u69 69) u79 79),Z1546,(R (R Z2615 u59 59) u179 179),Z3756⟩,⟨Z926,(R u100 Z1801 100),(R Z2858 u117 117),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4146,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u91 Z980 91),(R u37 Z1875 37),(R u57 Z2926 57)⟩,⟨(R Z323 u5 5),(R u85 Z1170 85),Z2161,Z3178⟩,⟨Z505,(R u21 Z1462 21),Z2375,Z3495⟩,⟨(R u15 Z730 15),Z1606,(R u120 Z2678 120),Z3917⟩⟩,⟨⟨(R u1 Z92 1),Z1027,(R u101 Z1933 101),(R u121 Z2942 121)⟩,⟨Z404,Z1219,Z2213,Z3211⟩,⟨(R u91 Z548 91),Z1511,(R (R Z2432 u79 79) u112 112),Z3598⟩,⟨Z789,(R Z1655 u92 92),Z2753,Z3951⟩⟩,⟨⟨Z149,(R u21 Z1077 21),(R u101 Z1987 101),(R u121 Z3028 121)⟩,⟨Z460,(R u121 (R u91 Z1277 91) 121),Z2265,(R u120 Z3301 120)⟩,⟨Z613,Z1532,Z2586,Z3661⟩,⟨Z899,Z1758,Z2823,Z4040⟩⟩,⟨⟨(R u100 Z182 100),Z1129,(R u57 Z2076 57),(R u57 Z3106 57)⟩,⟨Z484,(R Z1340 u92 92),Z2329,Z3359⟩,⟨Z678,(R u15 Z1556 15),Z2630,Z3774⟩,⟨(R Z930 u81 81),(R u100 Z1846 100),(R u120 Z2893 120),Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4126,(R u1 Z5 1),(R u1 Z5 1)⟩,Z942,(R u100 Z1855 100),(R u120 Z2901 120)⟩,⟨(R u100 Z187 100),(R u21 Z1140 21),(R u121 Z2102 121),(R u57 Z3124 57)⟩,⟨Z492,(R (R u91 Z1389 91) u92 92),Z2347,Z3412⟩,⟨Z690,(R u15 Z1569 15),Z2645,Z3817⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4165,(R u65 Z63 65),(R u65 Z63 65)⟩,Z992,(R u101 Z1895 101),(R u121 Z2931 121)⟩,⟨Z354,Z1190,Z2167,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z513 15),(R u85 Z1478 85),Z2394,Z3506⟩,⟨(R u15 Z741 15),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u100 Z2683 100),Z3929⟩⟩,⟨⟨(R u65 Z116 65),(R Z1039 u92 92),(R u101 Z1939 101),(R u121 Z2974 121)⟩,⟨(R u1 Z420 1),(R u120 Z1227 120),Z2220,(R (R Z3237 u59 59) u191 191)⟩,⟨Z567,Z1516,(R u121 Z2516 121),Z3609⟩,⟨Z815,Z1729,(R (R Z2777 u53 53) u56 56),Z3960⟩⟩,⟨⟨(R Z164 u36 36),(R u21 Z1085 21),(R u101 Z2000 101),(R u121 Z3039 121)⟩,⟨Z470,Z1296,(R u37 Z2285 37),Z3318⟩,⟨(R u15 Z619 15),Z1539,Z2592,Z3670⟩,⟨(R Z908 u17 17),(R (R Z1787 u33 33) u36 36),(R u120 Z2838 120),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4133 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z962 u17 17) u27 27),(R u100 Z1865 100),(R u120 Z2908 120)⟩,⟨Z287,(R Z1154 u151 151),Z2135,(R u121 Z3138 121)⟩,⟨Z498,(R u91 Z1393 91),(R Z2353 u48 48),Z3445⟩,⟨Z710,Z1583,Z2651,Z3825⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1011 u28 28) u148 148),(R u37 Z1907 37),(R u121 Z2935 121)⟩,⟨(R Z375 u136 136),Z1199,Z2188,Z3204⟩,⟨Z521,Z1496,(R u15 Z2400 15),Z3522⟩,⟨(R u15 Z778 15),Z1635,(R u100 Z2687 100),Z3933⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1050 21),(R u37 Z1959 37),(R u121 Z2978 121)⟩,⟨(R u65 Z437 65),(R u57 Z1245 57),Z2252,Z3261⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1520,Z2548,Z3637⟩,⟨(R (R Z826 u79 79) u112 112),(R u100 Z1749 100),(R u120 Z2793 120),(R (R Z4025 u48 48) u112 112)⟩⟩,⟨⟨Z175,(R u85 Z1106 85),(R u120 (R u100 Z2049 100) 120),Z3099⟩,⟨Z474,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3323⟩,⟨(R Z643 u5 5),Z1543,Z2606,Z3746⟩,⟨Z923,(R u100 Z1798 100),(R u120 Z2842 120),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4140 u48 48) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u91 Z970 91),(R u100 Z1869 100),(R u57 Z2923 57)⟩,⟨(R Z298 u69 69),(R u85 Z1166 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3166⟩,⟨Z502,(R u21 Z1455 21),Z2372,Z3488⟩,⟨Z723,(R u91 Z1592 91),Z2675,Z3871⟩⟩,⟨⟨Z88,Z1016,(R u37 Z1913 37),(R u121 Z2939 121)⟩,⟨Z400,Z1214,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3208⟩,⟨Z542,Z1504,Z2425,Z3547⟩,⟨(R u15 Z783 15),Z1648,(R u120 Z2691 120),Z3944⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1066 85),(R u37 Z1972 37),(R u121 Z2982 121)⟩,⟨(R u65 Z447 65),(R u121 Z1268 121),Z2259,Z3294⟩,⟨Z598,Z1527,(R (R Z2563 u58 58) u178 178),Z3645⟩,⟨Z896,(R u100 Z1754 100),Z2797,Z4033⟩⟩,⟨⟨Z179,(R u85 Z1111 85),Z2064,(R Z3103 u92 92)⟩,⟨Z479,(R Z1337 u92 92),(R u101 Z2316 101),Z3351⟩,⟨(R (R Z670 u69 69) u79 79),Z1547,(R (R Z2616 u59 59) u179 179),Z3765⟩,⟨Z927,Z1808,(R u120 Z2887 120),(R (R Z4115 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4147,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u91 Z982 91),(R u37 Z1879 37),(R u57 Z2927 57)⟩,⟨Z333,Z1180,Z2163,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z506,(R u21 Z1464 21),(R Z2376 u112 112),Z3496⟩,⟨(R u15 Z731 15),Z1608,(R u120 (R u100 Z2679 100) 120),Z3918⟩⟩,⟨⟨(R u1 Z101 1),Z1031,(R u101 Z1934 101),(R u121 Z2943 121)⟩,⟨Z405,Z1220,Z2214,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u91 Z554 91),Z1512,(R (R Z2433 u79 79) u112 112),Z3599⟩,⟨Z791,Z1656,Z2770,(R (R Z3952 u48 48) u112 112)⟩⟩,⟨⟨Z152,(R u21 Z1078 21),(R u101 Z1988 101),(R u121 (R u91 Z3029 91) 121)⟩,⟨Z462,(R u121 Z1280 121),(R u100 Z2269 100),Z3303⟩,⟨(R Z614 u92 92),Z1533,Z2588,Z3663⟩,⟨Z901,(R Z1763 u97 97),Z2824,(R (R Z4041 u48 48) u112 112)⟩⟩,⟨⟨(R u100 Z183 100),(R u21 Z1130 21),(R u57 Z2080 57),(R u57 Z3111 57)⟩,⟨Z486,(R u91 Z1384 91),Z2335,Z3375⟩,⟨Z683,Z1557,Z2639,Z3810⟩,⟨(R Z932 u81 81),(R u100 Z1848 100),(R u120 Z2894 120),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4130,(R u1 Z9 1),(R u1 Z9 1)⟩,Z943,(R u100 Z1858 100),(R u120 Z2905 120)⟩,⟨(R Z272 u5 5),(R u21 Z1141 21),(R u121 Z2106 121),(R Z3129 u53 53)⟩,⟨Z495,(R (R u91 Z1390 91) u92 92),Z2348,Z3415⟩,⟨(R Z692 u142 142),(R u15 Z1573 15),Z2646,Z3820⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4166,(R u65 Z64 65),(R u65 Z64 65)⟩,Z995,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2932 121)⟩,⟨Z359,Z1193,Z2168,Z3193⟩,⟨Z516,(R u85 Z1482 85),(R u15 Z2395 15),Z3517⟩,⟨(R (R u15 Z745 15) u143 143),(R (R Z1630 u64 64) u160 160),(R u120 Z2684 120),Z3930⟩⟩,⟨⟨(R u65 Z117 65),(R Z1040 u92 92),(R u101 Z1941 101),(R u121 Z2975 121)⟩,⟨(R u1 Z421 1),(R u120 Z1228 120),Z2221,Z3258⟩,⟨Z576,Z1517,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3613⟩,⟨Z817,Z1732,(R u120 Z2790 120),Z4019⟩⟩,⟨⟨Z172,(R Z1102 u150 150),(R (R (R Z2032 u36 36) u48 48) u56 56),(R u121 (R u91 Z3040 91) 121)⟩,⟨Z471,Z1305,(R u37 Z2287 37),Z3319⟩,⟨(R u15 Z621 15),Z1540,Z2593,Z3696⟩,⟨Z920,(R (R Z1788 u33 33) u36 36),(R u120 Z2839 120),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4134 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z967 91),(R u100 Z1866 100),(R u120 Z2909 120)⟩,⟨Z288,(R u85 Z1156 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨Z499,Z1447,Z2361,Z3449⟩,⟨Z712,(R u91 Z1584 91),Z2656,Z3854⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1013 u28 28) u148 148),(R u37 Z1910 37),(R u121 Z2936 121)⟩,⟨(R Z376 u136 136),(R Z1205 u56 56),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3205⟩,⟨(R u15 Z525 15),Z1500,(R u15 Z2401 15),Z3524⟩,⟨(R u15 Z779 15),Z1640,Z2688,Z3937⟩⟩,⟨⟨(R u65 Z127 65),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1969 37),(R u121 Z2979 121)⟩,⟨(R u65 Z440 65),(R u57 Z1254 57),Z2253,Z3262⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1521,Z2551,Z3639⟩,⟨(R (R Z827 u79 79) u112 112),(R u100 Z1750 100),(R u120 Z2794 120),Z4026⟩⟩,⟨⟨(R u100 Z176 100),(R u85 Z1107 85),(R u100 Z2050 100),(R Z3100 u92 92)⟩,⟨Z475,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3325⟩,⟨Z650,Z1544,Z2610,Z3747⟩,⟨Z924,(R u100 Z1799 100),Z2849,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4141,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u91 Z971 91),(R u100 Z1870 100),(R u57 Z2924 57)⟩,⟨(R u15 Z308 15),(R u85 Z1167 85),Z2147,Z3167⟩,⟨Z503,(R u21 Z1456 21),Z2373,Z3491⟩,⟨(R u15 Z725 15),(R u91 Z1597 91),(R u100 Z2676 100),Z3872⟩⟩,⟨⟨(R u1 Z90 1),Z1018,(R u37 Z1914 37),(R u121 Z2940 121)⟩,⟨Z402,(R u120 Z1215 120),Z2203,Z3209⟩,⟨(R u91 Z546 91),Z1507,(R (R Z2430 u79 79) u112 112),Z3557⟩,⟨(R u15 Z785 15),(R Z1653 u92 92),(R u120 (R u100 Z2692 100) 120),Z3946⟩⟩,⟨⟨Z141,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1985 101),(R u121 Z3026 121)⟩,⟨Z455,(R u121 Z1271 121),(R u100 Z2263 100),(R u120 Z3295 120)⟩,⟨Z602,Z1529,(R (R Z2565 u58 58) u178 178),Z3649⟩,⟨Z897,Z1755,(R Z2804 u117 117),Z4035⟩⟩,⟨⟨(R u100 Z180 100),(R u85 Z1112 85),(R u57 Z2067 57),(R Z3104 u92 92)⟩,⟨Z480,(R Z1338 u92 92),(R u101 Z2317 101),Z3352⟩,⟨Z671,Z1550,(R (R Z2618 u59 59) u179 179),Z3769⟩,⟨Z928,Z1811,(R u120 Z2888 120),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4151,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z985 u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2928 57)⟩,⟨Z336,Z1182,Z2164,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z507,(R u21 Z1467 21),(R Z2377 u112 112),Z3500⟩,⟨(R u15 Z734 15),Z1620,(R u120 Z2680 120),Z3922⟩⟩,⟨⟨(R u1 Z102 1),(R Z1036 u92 92),(R u101 Z1936 101),(R u121 Z2944 121)⟩,⟨Z406,(R u120 Z1221 120),Z2217,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u91 Z558 91),Z1513,Z2488,Z3601⟩,⟨Z794,(R Z1657 u92 92),Z2771,Z3954⟩⟩,⟨⟨Z155,(R u21 Z1080 21),(R u101 Z1995 101),(R u121 Z3036 121)⟩,⟨Z463,Z1288,(R Z2272 u112 112),(R u120 Z3305 120)⟩,⟨(R Z615 u92 92),Z1536,Z2589,Z3665⟩,⟨Z903,Z1765,(R (R Z2829 u53 53) u56 56),Z4043⟩⟩,⟨⟨Z184,(R u21 Z1131 21),(R u121 Z2093 121),(R u57 Z3112 57)⟩,⟨Z488,(R u91 Z1386 91),Z2336,Z3385⟩,⟨Z684,(R u15 Z1561 15),Z2641,Z3811⟩,⟨(R Z933 u81 81),(R u100 Z1849 100),(R u120 Z2895 120),Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4131,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z946,(R u100 Z1859 100),(R u120 Z2906 120)⟩,⟨Z284,(R u21 Z1142 21),(R u121 Z2109 121),(R u121 Z3132 121)⟩,⟨Z496,(R (R u91 Z1391 91) u92 92),Z2349,Z3417⟩,⟨Z701,(R Z1575 u27 27),Z2647,Z3821⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4167,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1001,Z1905,(R u121 Z2933 121)⟩,⟨Z364,Z1194,Z2169,Z3200⟩,⟨(R u15 Z517 15),(R u85 Z1487 85),(R u15 Z2398 15),Z3519⟩,⟨(R (R u15 Z748 15) u143 143),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 (R u100 Z2685 100) 120),(R (R Z3931 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1041 u92 92),Z1957,(R u121 Z2976 121)⟩,⟨(R Z429 u137 137),Z1235,Z2222,Z3259⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1518,Z2541,Z3632⟩,⟨Z820,(R (R Z1734 u33 33) u36 36),(R u120 Z2791 120),Z4023⟩⟩,⟨⟨Z173,(R u85 Z1103 85),(R u120 (R u100 Z2043 100) 120),(R u121 (R u91 Z3041 91) 121)⟩,⟨Z472,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3321⟩,⟨(R u15 Z622 15),Z1541,Z2594,Z3742⟩,⟨Z921,(R u100 Z1796 100),(R u120 Z2840 120),(R (R Z4070 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z4138 u48 48) u112 112),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z968,(R u100 Z1867 100),(R u120 Z2910 120)⟩,⟨(R Z295 u69 69),(R u85 Z1157 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨Z500,(R u21 Z1449 21),Z2362,Z3471⟩,⟨Z718,(R u91 Z1586 91),Z2662,Z3866⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1014 u28 28) u148 148),(R u37 Z1911 37),(R u121 Z2937 121)⟩,⟨(R Z377 u136 136),(R Z1206 u56 56),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3206⟩,⟨(R u15 Z530 15),Z1501,(R u15 Z2402 15),Z3525⟩,⟨(R u15 Z780 15),Z1642,(R u100 Z2689 100),Z3938⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1060 85),(R u37 Z1970 37),(R u121 Z2980 121)⟩,⟨(R u65 Z441 65),(R (R Z1256 u17 17) u27 27),(R u100 Z2257 100),Z3263⟩,⟨Z592,Z1524,Z2560,Z3641⟩,⟨Z883,(R u100 Z1752 100),(R u120 Z2795 120),Z4027⟩⟩,⟨⟨(R u100 Z177 100),(R u85 Z1108 85),(R u120 Z2053 120),(R Z3101 u92 92)⟩,⟨Z477,(R Z1335 u92 92),(R u101 Z2311 101),Z3327⟩,⟨Z651,Z1545,Z2613,Z3749⟩,⟨Z925,(R u100 Z1800 100),Z2850,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4145,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u91 Z979 91),(R u37 Z1873 37),(R u57 Z2925 57)⟩,⟨(R u15 Z317 15),(R u85 Z1168 85),Z2156,Z3168⟩,⟨Z504,(R u21 Z1458 21),Z2374,Z3493⟩,⟨(R u15 Z729 15),(R Z1603 u79 79),Z2677,(R (R Z3909 u48 48) u112 112)⟩⟩,⟨⟨(R u1 Z91 1),Z1019,(R u101 Z1932 101),(R u121 Z2941 121)⟩,⟨Z403,(R u120 Z1217 120),Z2205,Z3210⟩,⟨Z547,Z1510,(R (R Z2431 u79 79) u112 112),Z3560⟩,⟨Z788,(R Z1654 u92 92),(R u100 Z2693 100),Z3950⟩⟩,⟨⟨Z146,Z1076,(R u101 Z1986 101),(R u121 Z3027 121)⟩,⟨Z459,(R u121 (R u91 Z1274 91) 121),(R u100 Z2264 100),(R u120 Z3299 120)⟩,⟨(R Z612 u92 92),Z1530,(R (R Z2567 u58 58) u178 178),Z3651⟩,⟨Z898,Z1756,Z2806,Z4039⟩⟩,⟨⟨Z181,Z1128,(R u57 Z2074 57),Z3105⟩,⟨Z483,Z1339,Z2325,Z3353⟩,⟨Z677,Z1553,(R (R Z2619 u59 59) u179 179),Z3773⟩,⟨Z929,(R Z1817 u97 97),(R u120 Z2889 120),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4152,(R u1 Z45 1),(R u1 Z45 1)⟩,Z989,(R u101 Z1889 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z348 u69 69) u79 79),Z1187,Z2165,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z510,(R Z1470 u157 157),(R Z2379 u112 112),Z3501⟩,⟨(R u15 Z735 15),(R (R Z1627 u28 28) u160 160),(R u100 Z2681 100),Z3923⟩⟩,⟨⟨(R u1 Z103 1),(R Z1037 u92 92),(R u101 Z1937 101),(R u121 Z2945 121)⟩,⟨(R u1 Z408 1),(R u120 Z1223 120),Z2218,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z560 u79 79),Z1514,(R u57 Z2490 57),Z3602⟩,⟨(R Z803 u48 48),(R Z1658 u92 92),(R (R Z2774 u53 53) u56 56),Z3958⟩⟩,⟨⟨Z158,(R u21 Z1081 21),(R u101 Z1996 101),(R u121 Z3037 121)⟩,⟨Z466,Z1293,(R u37 Z2278 37),(R u120 Z3308 120)⟩,⟨(R Z616 u92 92),Z1537,Z2590,Z3666⟩,⟨(R Z904 u17 17),Z1782,(R (R Z2830 u53 53) u56 56),Z4048⟩⟩,⟨⟨(R u100 Z185 100),(R u21 Z1132 21),(R u121 Z2096 121),(R u57 Z3117 57)⟩,⟨Z489,(R u91 Z1387 91),Z2339,Z3388⟩,⟨Z687,Z1562,Z2642,Z3813⟩,⟨(R Z934 u81 81),(R u100 Z1851 100),(R u120 Z2898 120),(R (R Z4124 u48 48) u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
