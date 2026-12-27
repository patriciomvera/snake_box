import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (lf 57349) (lf 1396146124410372118) (lf 1843297) (lf 10201096216)) (node (lf 110511187435657) (lf 118211393167559) (lf 1957999) (lf 15436374118)) (node (lf 963870385950048390) (lf 16040845519) (lf 3416479) (lf 1925187)) (node (lf 26940786663433) (lf 123709622493385) (lf 3375445) (lf 26940786663433))) (node (node (lf 1409359877) (lf 136901614280873) (lf 6913040483) (lf 11275567144)) (node (lf 7674638256168252833928) (lf 119311039013063) (lf 1153054011731837104) (lf 123156577386536)) (node (lf 102814874558611) (lf 123709085556937) (lf 3490073) (lf 136352864600136)) (node (lf 1925293) (lf 14967070875) (lf 3473761) (lf 1925293))) (node (node (lf 79187223900077411688054791) (lf 105015844192430) (lf 130857387475110) (lf 12214255646)) (node (lf 99516339626131) (lf 1695939) (lf 1007707) (lf 15436513382)) (node (lf 88521156264080) (lf 5839151123) (lf 3178801) (lf 131955757547606)) (node (lf 4228243495) (lf 1008927827197329612) (lf 3375481) (lf 4228243495))) (node (node (lf 22541666230281) (lf 46734143692805) (lf 8121098281) (lf 1474595)) (node (lf 47830433718279) (lf 15906480325) (lf 1153061708313116862) (lf 131953610063926)) (node (lf 30239724216359) (lf 119311441649815) (lf 3547567) (lf 15435915366)) (node (lf 7583703057) (lf 69825364451359) (lf 3441023) (lf 7583703057)))) (node (node (node (lf 548883) (lf 105015642742935) (lf 193520556818512) (lf 117657945423896)) (node (lf 86321394720901) (lf 127007083520135) (lf 110620845065368920025317422) (lf 16107462768)) (node (lf 1261021641035644936) (lf 53331750412305) (lf 3358983) (lf 16643981379)) (node (lf 101716168335497) (lf 136903762026649) (lf 3539285) (lf 101716168335497))) (node (node (lf 10000343173) (lf 12819325083) (lf 1892455) (lf 1597596)) (node (lf 1812127763) (lf 936859236700815496) (lf 1007699) (lf 15771959336)) (node (lf 720662262378037388) (lf 123709085556881) (lf 3522847) (lf 14227898452)) (node (lf 1532067) (lf 6510321755) (lf 3228003) (lf 1532067))) (node (node (lf 11208351879) (lf 516145) (lf 6913040425) (lf 14227767326)) (node (lf 99516071190661) (lf 1053962173398220994) (lf 69826438225983) (lf 16644472952)) (node (lf 303139) (lf 1531270608053633044) (lf 3309875) (lf 126458870415456)) (node (lf 11879702695) (lf 1826911) (lf 3506553) (lf 11879702695))) (node (node (lf 84122371432583) (lf 117111747322053) (lf 893035) (lf 548899)) (node (lf 47832447049751) (lf 1695823) (lf 141304358904033) (lf 13423370312)) (node (lf 56628540137479) (lf 122060287959190) (lf 3342661) (lf 139653412798566)) (node (lf 132503030833321) (lf 69825364353055) (lf 12080775184) (lf 132503030833321)))) (node (node (node (lf 1335429) (lf 104465886920854) (lf 123710025113761) (lf 10201423896)) (node (lf 43432789811215) (lf 7896134315035445444742) (lf 140203907735759) (lf 17046986878)) (node (lf 7969714099905612644488) (lf 62128917192777) (lf 3293453) (lf 116561655005256)) (node (lf 828755251310133384) (lf 136903761928345) (lf 3490135) (lf 828755251310133384))) (node (node (lf 13221798021) (lf 4228309023) (lf 6912794663) (lf 1278052)) (node (lf 84672462880915) (lf 745549) (lf 2040021) (lf 12215287862)) (node (lf 10551816850382935736334) (lf 132505178546321) (lf 3326247) (lf 131955623329876)) (node (lf 15906250925) (lf 6510321741) (lf 3309933) (lf 15906250925))) (node (node (lf 13356032135) (lf 581699) (lf 6912811049) (lf 15435874334)) (node (lf 1237015) (lf 7315529805) (lf 1720444884026638398) (lf 109963377180726)) (node (lf 1351843) (lf 52232641372183) (lf 3506487) (lf 136354475212896)) (node (lf 16040452263) (lf 53332690001999) (lf 3375485) (lf 16040452263))) (node (node (lf 110512261111943) (lf 954875284410613892) (lf 1941739) (lf 13423108168)) (node (lf 100615582834823) (lf 6375989319) (lf 3162371) (lf 14362894422)) (node (lf 127005338443943) (lf 119311441764553) (lf 3424585) (lf 16644923512)) (node (lf 1080961229026328720) (lf 123710025195735) (lf 136349106503696) (lf 1080961229026328720)))) (node (node (node (lf 1597575) (lf 101717107875993) (lf 8302034753247350751392) (lf 139648178307096)) (node (lf 26939175854089) (lf 40136939708425) (lf 9372022478413690945710) (lf 13087604776)) (node (lf 7969822190145161560200) (lf 123709085573321) (lf 3277077) (lf 126457259802696)) (node (lf 163834346455074) (lf 6376087635) (lf 3318163) (lf 163834346455074))) (node (node (lf 4764803079) (lf 8523341855) (lf 15973802182) (lf 286750)) (node (lf 1243006692703223812) (lf 12175328519692063703106) (lf 3080313) (lf 14228553812)) (node (lf 88521223381137) (lf 5839167571) (lf 3244331) (lf 14362116182)) (node (lf 1433647) (lf 121510733455517) (lf 3482023) (lf 1433647))) (node (node (lf 40133852209159) (lf 1630403) (lf 8121000009) (lf 16643981342)) (node (lf 17044108140551) (lf 14027432133) (lf 140203773386943) (lf 12214632502)) (node (lf 95119098552453) (lf 1540282755446259734) (lf 3408193) (lf 1925220)) (node (lf 3288719377) (lf 53332689936415) (lf 3539325) (lf 3288719377))) (node (node (lf 92919001325701) (lf 47833655336967) (lf 7584194637) (lf 15033720928)) (node (lf 118209782145159) (lf 14966989007) (lf 3260675) (lf 1597540)) (node (lf 6715398561535624495238) (lf 123709622509721) (lf 3293515) (lf 139654083887216)) (node (lf 1499191) (lf 140202833862863) (lf 10939990040) (lf 1499191))))) (node (node (node (node (lf 155653) (lf 1396149973036613654) (lf 1585320401457348688) (lf 13087473688)) (node (lf 110512261177481) (lf 127007486189767) (lf 69826572574823) (lf 1925155)) (node (lf 1253401) (lf 1712209) (lf 3449251) (lf 1597547)) (node (lf 3288670247) (lf 123709622493337) (lf 3391829) (lf 3288670247))) (node (node (lf 4630585349) (lf 136901614280857) (lf 106993846205060452603936802) (lf 1474716)) (node (lf 1204243) (lf 114912455614601) (lf 1085498367919390896) (lf 11275108392)) (node (lf 120407060603027) (lf 132505178579145) (lf 3522841) (lf 139651399532616)) (node (lf 1433763) (lf 122060556427418) (lf 3490145) (lf 1433763))) (node (node (lf 10134560903) (lf 139650796044470) (lf 7584145509) (lf 548894)) (node (lf 86321931657349) (lf 1794255) (lf 8523833435) (lf 1474667)) (node (lf 123156108116112) (lf 1744981) (lf 3244337) (lf 136353804124246)) (node (lf 7449468967) (lf 1008927827197329564) (lf 3408249) (lf 7449468967))) (node (node (lf 40133852274697) (lf 55531042086981) (lf 7583899689) (lf 1474723)) (node (lf 47832447000599) (lf 13758931085) (lf 140203706269886) (lf 136351656640566)) (node (lf 56628540153895) (lf 122609976533143) (lf 3178821) (lf 15772467302)) (node (lf 11216124826914795094032) (lf 69825364418639) (lf 3506559) (lf 11216124826914795094032)))) (node (node (node (lf 9518817198302440767492) (lf 104465954168998) (lf 193520556802128) (lf 123155503644696)) (node (lf 95118293082253) (lf 127008023109831) (lf 140203907735783) (lf 16643981347)) (node (lf 153933305790472) (lf 53331750395977) (lf 3383707) (lf 16644595832)) (node (lf 101716705222793) (lf 136904298930377) (lf 3359063) (lf 101716705222793))) (node (node (lf 11074084997) (lf 12752216218) (lf 6913024039) (lf 13423050824)) (node (lf 3422740499) (lf 972888033719779464) (lf 1007667) (lf 131952670539816)) (node (lf 990879889489084564) (lf 132505178579089) (lf 3309861) (lf 126458065109076)) (node (lf 1925307) (lf 6241869909) (lf 3424615) (lf 1925307))) (node (node (lf 13355835527) (lf 21475344432) (lf 8121098343) (lf 14362001438)) (node (lf 117110136316053) (lf 1679437) (lf 1720444884832075870) (lf 17047126142)) (node (lf 319523) (lf 1531274456545656852) (lf 3359031) (lf 15033262176)) (node (lf 16040468655) (lf 53332690034775) (lf 3539321) (lf 16040468655))) (node (node (lf 110510650499207) (lf 112713432342661) (lf 909419) (lf 1597475)) (node (lf 47832446984199) (lf 5436465223) (lf 141303956250849) (lf 14227767363)) (node (lf 88859811084653856798556166) (lf 118761685827734) (lf 3227975) (lf 16107044971)) (node (lf 132503030800529) (lf 105784551419033653416149022) (lf 9664225296) (lf 132503030800529)))) (node (node (node (lf 1597573) (lf 101717107974313) (lf 141302345490593) (lf 15771828248)) (node (lf 9961593105863934074886) (lf 8486430125394151096454) (lf 140203907735727) (lf 12080971816)) (node (lf 7969822190145161576596) (lf 53331750363153) (lf 3211535) (lf 117661166649416)) (node (lf 828759099802173576) (lf 8265118743802991411352) (lf 3539287) (lf 828759099802173576))) (node (node (lf 1006706695) (lf 8523341879) (lf 61029808136231) (lf 15436316774)) (node (lf 1220629) (lf 647235) (lf 2039989) (lf 1474627)) (node (lf 10551960982613777399830) (lf 132506252353681) (lf 3522857) (lf 136353669906516)) (node (lf 11611185293) (lf 6241820749) (lf 3211631) (lf 11611185293))) (node (node (lf 1122313) (lf 680003) (lf 8121098341) (lf 876574)) (node (lf 17044108140563) (lf 6241755205) (lf 141304358887647) (lf 116560447045686)) (node (lf 1368227) (lf 1540282755446358086) (lf 3522871) (lf 139653010145376)) (node (lf 16040583343) (lf 69825498701911) (lf 3391869) (lf 16040583343))) (node (node (lf 84122371432581) (lf 1630279) (lf 1958123) (lf 14228414548)) (node (lf 118207768879239) (lf 7449731143) (lf 3187075) (lf 15033172035)) (node (lf 100616656707719) (lf 136903762043093) (lf 3162443) (lf 17046683755)) (node (lf 3691405331) (lf 140202833862875) (lf 10470227992) (lf 3691405331)))) (node (node (node (lf 1335443) (lf 136901614297257) (lf 9445746397716005191840) (lf 1277982)) (node (lf 44533509398537) (lf 4899528713) (lf 1974385) (lf 109962437656616)) (node (lf 1269787) (lf 132505178595529) (lf 3375385) (lf 13422649416)) (node (lf 1433773) (lf 104576584825608357357961242) (lf 3375457) (lf 1433773))) (node (node (lf 2617434119) (lf 69823216672799) (lf 15973802150) (lf 1335326)) (node (lf 1243039678052057092) (lf 1695949) (lf 17249018041) (lf 14362771542)) (node (lf 123705863938201) (lf 6107603027) (lf 3260715) (lf 126458199326806)) (node (lf 3288719399) (lf 123709890928845) (lf 3359091) (lf 3288719399))) (node (node (lf 13745036271621) (lf 1613893) (lf 8120999977) (lf 17046683678)) (node (lf 30238650343447) (lf 14832771277) (lf 140754603065566) (lf 126456051843126)) (node (lf 99517145063557) (lf 12617996332616565440534) (lf 3440961) (lf 16107044964)) (node (lf 7583703087) (lf 69825498701855) (lf 3359103) (lf 7583703087))) (node (node (lf 110511187370117) (lf 56630687948871) (lf 7315693645) (lf 819235)) (node (lf 819738705199775878) (lf 14966972615) (lf 3293443) (lf 15435874371)) (node (lf 8486285992611741450374) (lf 136903762043081) (lf 3342667) (lf 139654620758136)) (node (lf 11437260579116744491030) (lf 140202699612375) (lf 92369177608216) (lf 11437260579116744491030))))) (node (node (node (node (lf 155655) (lf 105015777091751) (lf 193520556818524) (lf 109961363914776)) (node (lf 110512261243017) (lf 127008023060679) (lf 69826438291535) (lf 1335403)) (node (lf 1261021641035644936) (lf 53331750412361) (lf 3514795) (lf 16107044931)) (node (lf 10920688686960707141640) (lf 136903762026697) (lf 3424597) (lf 10920688686960707141640))) (node (node (lf 2483200005) (lf 136901614182553) (lf 6778806341) (lf 12215091254)) (node (lf 1543675923) (lf 972891882211819716) (lf 1153054011731607728) (lf 126455112319016)) (node (lf 120409073885339) (lf 114912724066449) (lf 3244315) (lf 117661971955796)) (node (lf 1532079) (lf 1810525) (lf 3514795) (lf 1532079))) (node (node (lf 11208302727) (lf 139650796044462) (lf 8121016421) (lf 1597470)) (node (lf 99516339658901) (lf 1925327) (lf 208915397443676) (lf 1925300)) (node (lf 123156108083344) (lf 1531274456545771588) (lf 3309873) (lf 139652339056726)) (node (lf 4228243471) (lf 995415378645057692) (lf 3424633) (lf 4228243471))) (node (node (lf 40134926082057) (lf 55531042021381) (lf 8120770601) (lf 12214255651)) (node (lf 47832446984211) (lf 15906611405) (lf 141304358969585) (lf 139650191573046)) (node (lf 30239724199943) (lf 122060287959238) (lf 3227973) (lf 131956831289446)) (node (lf 132503030849705) (lf 52232641437727) (lf 3539327) (lf 132503030849705)))) (node (node (node (lf 1106053) (lf 104465954168982) (lf 141302345490653) (lf 10201366552)) (node (lf 112710479126669) (lf 127008023044231) (lf 132507192058063) (lf 16644333688)) (node (lf 153933305774088) (lf 62128917192781) (lf 3178761) (lf 17046683715)) (node (lf 828759099802173604) (lf 123709622395033) (lf 3408215) (lf 828759099802173604))) (node (node (lf 13221568645) (lf 1564735) (lf 7449927751) (lf 14228357204)) (node (lf 10134659219) (lf 972891882211819656) (lf 679987) (lf 136350717116456)) (node (lf 990878240020267148) (lf 132506252353737) (lf 3227943) (lf 14227955796)) (node (lf 1053944579064430754) (lf 53332555767885) (lf 3309929) (lf 1053944579064430754))) (node (node (lf 11208417415) (lf 1597507) (lf 8121016393) (lf 15033171998)) (node (lf 99516339626117) (lf 5436448837) (lf 1720444884832075838) (lf 12214362166)) (node (lf 417827) (lf 990910679573102740) (lf 3408183) (lf 15772418144)) (node (lf 12819226791) (lf 69825498701915) (lf 3187075) (lf 12819226791))) (node (node (lf 92919001325703) (lf 117111478853765) (lf 876643) (lf 1335363)) (node (lf 100615582834835) (lf 6376005711) (lf 141304291786976) (lf 14228676692)) (node (lf 88859811120685952352403462) (lf 122060220711062) (lf 3293511) (lf 16108052592)) (node (lf 797232803100295312) (lf 105785658228184424664121374) (lf 116557896908816) (lf 797232803100295312)))) (node (node (node (lf 1204359) (lf 101717107974297) (lf 141302345441441) (lf 131951596797976)) (node (lf 113261375774854) (lf 8486466157489704943750) (lf 8855513644349823500462) (lf 100066832859176)) (node (lf 7969822186296669536392) (lf 62128917192721) (lf 3178773) (lf 123158724870216)) (node (lf 828759099802157192) (lf 1794139) (lf 3391835) (lf 828759099802157192))) (node (node (lf 1543577607) (lf 4228243487) (lf 13208364209366475784230) (lf 16107405424)) (node (lf 46730922074131) (lf 745551) (lf 1745077) (lf 1597620)) (node (lf 10551960982613777399822) (lf 8855446076609906966728) (lf 3162411) (lf 139652204838996)) (node (lf 15906218149) (lf 123709890978005) (lf 3285391) (lf 15906218149))) (node (node (lf 13745036271623) (lf 811075) (lf 7584129097) (lf 1925150)) (node (lf 30238247673875) (lf 7315497029) (lf 141304358887615) (lf 117659958689846)) (node (lf 1315106069256880132) (lf 1540282755446358038) (lf 3350935) (lf 15435874404)) (node (lf 1450033) (lf 53332690001951) (lf 3416479) (lf 1450033))) (node (node (lf 92918464454789) (lf 47834058006599) (lf 1941613) (lf 14362001443)) (node (lf 118209782161559) (lf 7449862223) (lf 3227907) (lf 15033983072)) (node (lf 127005875314855) (lf 123709622509769) (lf 3195211) (lf 17047576702)) (node (lf 1378131176212152338) (lf 123710025162959) (lf 10200793112) (lf 1378131176212152338)))) (node (node (node (lf 1597587) (lf 136901614297241) (lf 9445746397715736690848) (lf 1277987)) (node (lf 7674638247921714299016) (lf 5436416069) (lf 132507191877809) (lf 116559507521576)) (node (lf 155033153003538) (lf 132506252353743) (lf 3408153) (lf 15772221512)) (node (lf 1417379) (lf 14967087323) (lf 3408225) (lf 1417379))) (node (node (lf 4764917767) (lf 140200551866551) (lf 130857387475110) (lf 11274616862)) (node (lf 86321931657363) (lf 1679555) (lf 140754200232120) (lf 15033860192)) (node (lf 123705863938193) (lf 5704933395) (lf 3309867) (lf 14362173526)) (node (lf 4228259887) (lf 123709890928797) (lf 3391859) (lf 4228259887))) (node (node (lf 22541666164741) (lf 46734412161093) (lf 6778593321) (lf 11274616867)) (node (lf 47830836387863) (lf 15906513101) (lf 140754603065534) (lf 12214689846)) (node (lf 810742502000967812) (lf 122610110881991) (lf 3506497) (lf 16643981412)) (node (lf 3288670225) (lf 69825364451415) (lf 3383707) (lf 3288670225))) (node (node (lf 110512261111941) (lf 56630687883271) (lf 13429734148749317144652) (lf 1335396)) (node (lf 963853893275631750) (lf 16040714439) (lf 3326211) (lf 15436636262)) (node (lf 8486322024707295297670) (lf 119311441666201) (lf 3457357) (lf 8486322024707295297670)) (node (lf 1396149973036711974) (lf 140202699579599) (lf 12080840728) (lf 1396149973036711974))))) (node (node (node (node (lf 548871) (lf 105015777091735) (lf 1585320401457348688) (lf 116558433779736)) (node (lf 147335631970308) (lf 118210990497927) (lf 69826438291503) (lf 1925283)) (node (lf 153933305790484) (lf 62128917192783) (lf 3547567) (lf 16107724912)) (node (lf 101716705222823) (lf 119311307448473) (lf 3490133) (lf 101716705222823))) (node (node (lf 4630683653) (lf 833265998702641304) (lf 7315693637) (lf 1278019)) (node (lf 3422724115) (lf 7969930299079227113608) (lf 1153054011597390000) (lf 11275165736)) (node (lf 119857237680274) (lf 132506252353741) (lf 3293467) (lf 123159530176596)) (node (lf 1925295) (lf 53332555817045) (lf 3539297) (lf 1925295))) (node (node (lf 13355786375) (lf 139650796011694) (lf 6913040457) (lf 13422362654)) (node (lf 117108525703317) (lf 1794243) (lf 2089087) (lf 16107602032)) (node (lf 1335331) (lf 1531274456545771540) (lf 3227955) (lf 15033204832)) (node (lf 7449600047) (lf 1008927826794610844) (lf 3449251) (lf 7449600047))) (node (node (lf 79791760605864921497911300) (lf 97926681079912863791333380) (lf 13282196226605658472488) (lf 12215148598)) (node (lf 47830836371463) (lf 15906480269) (lf 141304358969569) (lf 13422362691)) (node (lf 56628540203047) (lf 999917878962077846) (lf 3293509) (lf 136354877866086)) (node (lf 97318390276241) (lf 69825364418591) (lf 10470162448) (lf 97318390276241)))) (node (node (node (lf 1204357) (lf 101167352037526) (lf 123710025179297) (lf 126454038577176)) (node (lf 112710479093893) (lf 8486466157489772093634) (lf 132507192058031) (lf 17046683683)) (node (lf 101715631349911) (lf 53331750395921) (lf 3227913) (lf 17047249022)) (node (lf 792726454291169416) (lf 136904298930329) (lf 3424599) (lf 792726454291169416))) (node (node (lf 13221666949) (lf 4228309039) (lf 7449927719) (lf 14362574934)) (node (lf 10403111059) (lf 972891882211803272) (lf 1666398938913718322) (lf 139649252048936)) (node (lf 990879889489035404) (lf 123709085524113) (lf 3309863) (lf 15772319828)) (node (lf 11879686309) (lf 6510321749) (lf 3178861) (lf 11879686309))) (node (node (lf 13355901063) (lf 565315) (lf 8121016361) (lf 819230)) (node (lf 117110136348821) (lf 6241787981) (lf 1720444884831944766) (lf 13087719478)) (node (lf 811043) (lf 1761367) (lf 3424567) (lf 131956428636256)) (node (lf 11745419407) (lf 53332690034719) (lf 3219847) (lf 11745419407))) (node (node (lf 110511187370119) (lf 954873085387358340) (lf 1007723) (lf 1597603)) (node (lf 118207768879251) (lf 7449747535) (lf 141303889133792) (lf 14362001475)) (node (lf 100617059377319) (lf 123709622509781) (lf 3342663) (lf 16643981419)) (node (lf 1080961229026328744) (lf 105785658223678075989245982) (lf 117657408552976) (lf 1080961229026328744)))) (node (node (node (lf 1335431) (lf 136901614297269) (lf 9445746397716005191888) (lf 136349643374616)) (node (lf 1187857) (lf 1646665) (lf 9372026984762365821102) (lf 11274838056)) (node (lf 7969822190145161576584) (lf 101553901283135817486237712) (lf 3227925) (lf 13422592072)) (node (lf 876591) (lf 6376104027) (lf 3211615) (lf 876591))) (node (node (lf 2617319431) (lf 8523341871) (lf 131407143297191) (lf 16644276344)) (node (lf 46730922074117) (lf 745539) (lf 2039929) (lf 13423247432)) (node (lf 10551960982613777367054) (lf 8855446076609906966672) (lf 3195179) (lf 123159664394326)) (node (lf 15906218125) (lf 123709890977949) (lf 3342703) (lf 15906218125))) (node (node (lf 22541666164743) (lf 1614019) (lf 7584129065) (lf 16107044894)) (node (lf 47830433718291) (lf 100344827939109294114897932) (lf 141304358756543) (lf 123157516910646)) (node (lf 99517413531813) (lf 1540278906820018198) (lf 3375425) (lf 876644)) (node (lf 3288719401) (lf 69825498701903) (lf 3441021) (lf 3288719401))) (node (node (lf 110510650499205) (lf 56630687899719) (lf 7584194661) (lf 14362632278)) (node (lf 118209782145171) (lf 14027448519) (lf 3252619) (lf 819267)) (node (lf 127004935774343) (lf 136904298930391) (lf 3244363) (lf 136355548954736)) (node (lf 101167217803412) (lf 140202833862871) (lf 10200834072) (lf 101167217803412)))) (node (node (node (lf 873787397950718084) (lf 101716973658265) (lf 9445746396616225063072) (lf 1335452)) (node (lf 7674638256168252850312) (lf 12101424440460528091144) (lf 1153054011731837136) (lf 117659019165736)) (node (lf 155037179535378) (lf 123709085573265) (lf 3424537) (lf 131954818023496)) (node (lf 1532077) (lf 14832853147) (lf 3440993) (lf 1532077))) (node (node (lf 4765048839) (lf 140200551833775) (lf 15503769766) (lf 1474590)) (node (lf 99516071190675) (lf 1794253) (lf 1040507) (lf 1474660)) (node (lf 123705863905425) (lf 6107619411) (lf 3326251) (lf 15772336214)) (node (lf 7449485359) (lf 123709890863261) (lf 3252619) (lf 7449485359))) (node (node (lf 40133852209157) (lf 55531042054213) (lf 8121098313) (lf 11275624488)) (node (lf 30238247673863) (lf 14832738501) (lf 140754602934462) (lf 15772074038)) (node (lf 1368103) (lf 122610110881943) (lf 3522881) (lf 17046683748)) (node (lf 7583703081) (lf 52232909938719) (lf 3408255) (lf 7583703081))) (node (node (lf 92919001391241) (lf 98531217785703672605851654) (lf 130307833036972) (lf 15435874339)) (node (lf 963870386017198214) (lf 13893165199) (lf 3350935) (lf 876611)) (node (lf 1384489) (lf 136903762043033) (lf 3178833) (lf 1384489)) (node (lf 1396149973036711958) (lf 1144037465621479630) (lf 100065759117336) (lf 1396149973036711958))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1df613d83d106a5 0x1dfe28f85c70b3d 0x8ec3c0c4bf099d 0x1e1619c83548f07) (w 0x1e1e26284a90689 0xd623c4c4a9099d 0xff41b2478b87aa 0x1e3e2ee858a8f1b)) (q (w 0x146c3c8c5dd0a95 0x1e561ed87828f27 0x16743cbc5d50ba5 0x4b23ccc405098a) (w 0x41a3cdc2e305be 0x120c266479d81c6 0x1e7e3c7851a8907 0x1e8626784ab03fd))) (q (q (w 0x140c28285e10aa2 0x1ab23d1c58f0b22 0x1a403685f103ba 0x1e9e25683548f4b) (w 0x1ea61fc83f30591 0x176a3d5c339068d 0x1ebe2e887ad8bba 0x1ec619c80e906ad)) (q (w 0x3a41f387a306a9 0xa041b347b38672 0x3743c547b587ea 0x1adc1c286b88f17) (w 0xe3c38a43858d92 0xe3439047b78722 0x182a3dbc7b70ea2 0x1edc30b86050716)))) (q (q (q (w 0x176c2ee85c08f6f 0x173c2ba47b98972 0x1ef62ee859a8f77 0x16ec25747bf8bb6) (w 0x88c35645bb8a16 0x122c26e47c1843e 0x1f162ea85828f87 0x1ef42c547c78b3a)) (q (w 0x1f260ba843e8f7b 0x18142fd87cb850a 0x1f362ff860f0c12 0x15743e7c5a50b45) (w 0x178c3e784068fa3 0x1f56142836a8fa7 0x1b223ebc4a90995 0x1f063e08693044a))) (q (q (w 0x155a3ecc233099d 0x11143a347db8bba 0x1f7e3c885568fbb 0x1f8631180cb0c59) (w 0x1f8e35b83910d91 0x17223f2c32d083d 0x1f9e2d184b90a0a 0xae429e85990af1)) (q (w 0x124c0d647e98332 0x5cc107449388e6 0x1c8425986b68fd7 0x1fbe143801e8fdb) (w 0x14fe0cc84ff0a7d 0x92a3f8c78906a5 0x31c35c47f3845a 0x92a3f0c7e1018a))))) (q (q (q (q (w 0x86435847f58fa2 0x85434a47f78d26 0x189234ac7f7043e 0xab2312c6210432) (w 0x7a16cc2ab05b2 0x1d0a385c68d0e16 0x1c4a3fbc37d0722 0x1fde3fb872106fe)) (q (w 0x18543fcc4530c19 0x1ff60ba84408ff7 0x176a3ffc23d0359 0x1f6e12585db8fb6) (w 0x1fba2c3c5a50b0d 0x4ec32647ef84b2 0x5440a981909003 0x17162e385c49007))) (q (q (w 0x1f142e148058ab6 0xce4403c4b90692 0x202e26184ce9013 0x64a29ec53d0331) (w 0xbf424c480d82ee 0x2046170849e901f 0xe8a409c175041d 0x176c24148158246)) (q (w 0x18ec322801e8907 0x54c10786668c8b 0x206625986ba902f 0x85e2fe82170bfd) (w 0x85c10e82230d61 0x88e0618118842f 0x122415c87bb0b65 0x17842c887f08b67)))) (q (q (q (w 0x153c2a885030a0a 0x17fe11983d303fa 0x17842c7c5c70b1d 0x12b43ec83530fe3) (w 0x17fe1e985ff0956 0x153a40dc2390495 0x207e2f0881d8b8e 0x14e4410c5bf09e9)) (q (w 0x20842bb48238016 0x15da410c2b90016 0xf4c1a948258b7e 0x20a6119824a904f) (w 0x133a0e7c1cf0129 0xf6c204882b8f7e 0x13fc27e482d8472 0xd1425681fc89fb))) (q (q (w 0x1e541ed87d289ff 0x1f4e25985fc8f2b 0x1544417c5a50b21 0x20ce2cd84049063) (w 0x162c1a94835875e 0x20d619c88350a16 0x162e2c5850b1065 0x12fc262483386a6)) (q (w 0x14142a88202906f 0xce407183530b22 0x8b41e482730d76 0x7ec25683448a0b) (w 0x142c280854b0b06 0x36c202859b0b3a 0xa1435b863f04be 0x12cc35886bf0a0a)))))) (q (q (q (q (q (w 0x8b41e483af02be 0x7ee3e9843709ba 0x1adc282c3110815 0x14042ce86bb050a) (w 0x7ec26d45918ba6 0x81426e41fb886e 0x12940d8849e9073 0x1e2e2c5878a8363)) (q (w 0xf241ae863f0d76 0x20e425e84b309b6 0x10dc13983af03f6 0xd7426d41fb8fa6) (w 0x12c435c435d897a 0x11fa41ec4b31077 0x5e241fc49f0362 0x20f20c3c1c9030e))) (q (q (w 0x88435d41fb83f6 0x148a420c15302f2 0x156441445238a0e 0x210e0ea85d30a02) (w 0x1fb4031825f053d 0x7ac18182a10bd2 0x11d423b86c7093e 0xebc1398843098a)) (q (w 0x1284363429f897e 0x1b1a150c47508ee 0x102c2c88303094a 0x174c280859d0bfe) (w 0x12f414f82a1098a 0x10dc0af8273096e 0x12cc0ba86b1075e 0x97c1a2429f897e)))) (q (q (q (w 0xa1425687ed0b23 0x17fc119884103fa 0x12dc2a78571053e 0xebc028815f04e6) (w 0x5d425986b102e2 0xa840ea8828853f 0x12fc2ad85d7098a 0x140c2c2829e8543)) (q (w 0x12cc35886cb0542 0x1afc0ba83af086e 0x13dc27a800a853f 0xa7e259829e8543) (w 0x1a4c27ac45d0d7d 0x129416e847e89ef 0xf6c31f454f8942 0xa7c25984f68ae3))) (q (q (w 0xa7e3e981fb107a 0xce41e9858b104d 0x1fb436582850d76 0xebc13984b70966) (w 0x174e1e988348b17 0x13fa030c0610215 0xa7c2c544ff8b0a 0x13fa0fdc1fb107a)) (q (w 0x175c28585030a96 0x13d435b429f8ba2 0x97c35f44f58d26 0x11d425144ff8d6e) (w 0x162e20584c50606 0x1404281859d0bae 0x140e1d785830b0a 0xebc2cd85d10b15))))) (q (q (q (q (w 0xb5616a84c48b0b 0x92a2c5c4b309fd 0x16162ab858503aa 0x14ca2c5c2850b15) (w 0x141c2a945338a0e 0x154e14284f48a0f 0x14040ea85590495 0x12b41a285830a06)) (q (w 0x1614285854b03fa 0x154c0ba86b10466 0x131c276843702be 0x12fc1d7858b0802) (w 0x1c5a280c1fb0966 0x662281c26504c2 0x118c363450b9046 0x1de422a875e8a97))) (q (q (w 0x14e40cc45538e46 0x15de2bb82b88a73 0x13942c2c4550d8d 0x1adc365858b8d7e) (w 0xa140fd85010966 0x14060cf824083f7 0x1adc2e8c4550d7d 0x17fe2ad824a8baf)) (q (w 0x133a411c0db0405 0x1e4c085483d8956 0x1472420c2030f27 0xeb41a248438f8a) (w 0x13cc278800a908b 0x13ce11d882289e3 0x1e743cfc79f06ad 0xd623cec33901c6)))) (q (q (q (w 0x1e2c31f484781a2 0x21261ea863e8f17 0x12cc1d782730f16 0x41a3c5c4b30d76) (w 0x1012421c3471086 0x37c085484b8792 0x7ec3c587d2909b 0x147e2e3851e83f7)) (q (w 0x92c083878b8ab6 0x213e11c863e8fa7 0x8c410148518496 0x61e0a9818690a7) (w 0x190242ac339104d 0x9a4157485781ba 0x216e256835690b3 0x8323c5c78b0215))) (q (q (w 0x7ec35c44bb8976 0xf241b441fb8966 0x7ee25881fa90bb 0x217e1ac87bd0811) (w 0x1f4420548619092 0x218e23186b68fa3 0x1ce2432c4630d25 0x219e3fb874108aa)) (q (w 0x21a639484570e61 0x1eca435c07f013d 0x89425e486d8476 0x8e4267486f8722) (w 0x21ce23b84c490e3 0x1eee15c87bb0b2d 0x21408c43ef87de 0x21de418835690eb))))))) (q (q (q (q (q (q (w 0x1b1a43cc0f506d1 0x162c35b487b8ba2 0x1e241a2458b8966 0x16942ea85e30b06) (w 0x8e420285a30b3a 0xebc27f863f07b6 0x20ec2c584b30d96 0x20d22c1c2850966)) (q (w 0x12c435c82731092 0x21aa2c1c5830d76 0x12cc2c1458b83d6 0x9cc2e986ba8b07) (w 0xbec26d86b90d96 0x12f41bf83910522 0x5e411284b30962 0x10dc028825902a6))) (q (q (w 0x219a2d1c58303f6 0xdfc13984b70ba6 0x1a722a9c3910aa6 0x154c388872908ba) (w 0xbec17b84db107e 0xe4414882c50576 0x87425884bd06fe 0x10dc028825902ea)) (q (w 0x1f620fdc58303f6 0x20d61e98553897e 0x1a74258854f10d1 0xa7c26248498962) (w 0x1afc27f823308ee 0x12fc1d786b10d8e 0x153c2e98819050a 0x2124139815f0966)))) (q (q (q (w 0x66c0d381c902e2 0x10dc2c181fb0b46 0x1d7c22b8778853f 0x137414f86af0a9e) (w 0x69c0e481cd02e2 0x160c0fd85a30336 0x153c3bc41fb886e 0x1abc3af819b08ae)) (q (w 0x874112818702f2 0x1d4c3ba838f097a 0xbec148418782a6 0x12f41ae839109b6) (w 0x8940bc429f84b2 0x13740e6829f043a 0x61e0288153030e 0x54c0bc81cd09b9))) (q (q (w 0x1e7435d429f80a2 0x13fe2fe86b90d62 0x153e12587df0405 0x7c05880b309fd) (w 0x1ea419082af04d6 0x3fc12081ab0452 0x137413981530716 0x136c17d82910962)) (q (w 0xa7c25981710312 0x1af40288259086e 0x1af207fc1fb0966 0x12cc07f84db07ee) (w 0x10dc41c81fb086e 0xa441c586bc81ff 0xd7425984db05f6 0x14412c80ff097a))))) (q (q (q (q (w 0x1b2a07fc1fb086e 0x61c07f81898966 0x106207fc43703f6 0x12cc35e418785ee) (w 0x7ec07f818909ce 0x6261f3887081ff 0x6ae25282dd0941 0x8cc06d87931045)) (q (w 0x12cc10586b08453 0xa7e1fa83648483 0xdaa16ec3f106c9 0x3dc385435d81ee) (w 0x13c028820e886f 0x121424387e88943 0x12840e6817a89ff 0x3d41b5820f041a))) (q (q (w 0x168e1f387828b07 0x160e2c180f5102d 0x44a3bcc07b0445 0x12f23c9c1170052) (w 0x9cc21f47a989d6 0x20663c785c08fbf 0x7da411c7f10f09 0x10fa014c0290056)) (q (w 0xcb4252402b808e 0x13f627e800a9073 0x2126230845b0eb5 0x13423ffc23f0ffd) (w 0xfdc1b448678bb6 0x157e2b0855e90d3 0x282435c7ff0419 0x1fc41aa48718666)))) (q (q (q (w 0xab23f8c3e70312 0x171c2d5487d865a 0x14a62b085288b57 0x21f22b0c38b0979) (w 0x12fc0c445c78512 0x12e4402824a8313 0x137a43fc239100b 0x220625581ff045a)) (q (w 0x99c15c88250ac9 0x62411c87da904b 0x22161f387809107 0x1262024c049039d) (w 0x96414a41cf88e6 0x12562398494852b 0xa4a147c259051d 0x964148429384b2))) (q (q (w 0x9c612b82708523 0x1ed2137c25704dd 0x54c0bc449986ea 0x5f60a9817c82f3) (w 0x125a0bdc15302f5 0x11c423f449788e6 0x5760a8815c88ff 0x15823dac473101d)) (q (w 0x11a423e480f89d6 0x5b60a5816c88fb 0x7d20b5c14b02d5 0x93c13341f5829a) (w 0x9fe128827e84cf 0x108a244c46b0911 0x5240aa442388da 0x556038880c8293)))))) (q (q (q (q (q (w 0x13fa406c0e910a5 0x12cc31144ff88d6 0x160e0fc8582910f 0x2a27dc4fb0015) (w 0x1424020400b89f2 0x13e629a81988083 0x662284c5370331 0x151c0fa41998a76)) (q (w 0x7d62a481f48a6b 0xae229bc5730571 0x15e415c453b8aea 0xae62bd82b88a8f) (w 0xe6a16bc57d05ad 0x16a4211439b8b2a 0x12be2de84ae8847 0xe6a020c5dd0081))) (q (q (w 0x1754257439b8baa 0xb5e2dc82d6895f 0x13e2290c5a50a41 0x173429b44f98b9a) (w 0x14262e785088a6f 0x143a29dc5cf0a75 0x16fc28b450f8b7e 0x14b62df852c8a2f)) (q (w 0x15aa2a4c5bf0ac9 0x16fc29a45658b7e 0x108e2df84228a6b 0x662005c5b50015) (w 0x166428841998b6a 0x149e2cc85268a23 0x15b22b3c5990acd 0x166427d456b8b32)))) (q (q (q (w 0x151e2cc854689f7 0x7a298c5550a61 0x95c00f42c18582 0x1556335801e84af) (w 0x7a2b6c703003d 0x96400f424d849a 0xaf615e801e84b3 0x7a163c2c7003d)) (q (w 0x1be400f45738d32 0x15e6374801e8aeb 0x7a2bdc6ed003d 0x1c1c00f457d8e1e) (w 0x1666378801e8b2b 0x7a2d2c6cf003d 0x180c00f45a98dfa 0x16e637a801e8b6b))) (q (q (w 0x7a2dec6b5003d 0x74164401f8c52 0x16fe33782c8803b 0xb22009c0130591) (w 0x1a1c2df40198032 0x15560a385548593 0x9322b6c6850ad9 0x53c211424d8cda)) (q (w 0x108e32f8572829f 0x15e22b9c67d0ae9 0x19cc2bd45758ce2 0x15ee348857c8af3) (w 0x16622bec6890b29 0x199c2d245958cee 0x169634085a88b33 0x16e22d4c5f90b69))))) (q (q (q (q (w 0x198c2de45b58cf2 0x7e30f801e8b73 0x1c5a2dec06f0b8d 0x1c2a2dfc46508b6) (w 0x1dc40098019003a 0x3c407682568b8f 0x8c407481fe8b9b 0x179428381fe8b9f)) (q (w 0xfcc1fc80188bab 0x6440d7815c8bbb 0x1b020aac17702aa 0xa82301c6b704ee) (w 0xd541ac834104f2 0x8e411886e48c3f 0x1b1c22986be8c53 0x1b6422986e08cd7))) (q (q (w 0x1c8c22c875e8cdf 0x193c22c86468d0b 0x114c22f87168d0f 0x1b6422c86d08d33) (w 0x1ca422c87108d6b 0x1ca422987308d9f 0x111422987648dc3 0x1adc22c86be8dd3)) (q (w 0x3c407685b88ddb 0x1bd60ba843a8de3 0x36c32c46f98916 0xcf419d88208dfb) (w 0x1c0e06a82a0867b 0xae2383c3cd1015 0x1012387c307061a 0x1efc2024711879e)))) (q (q (q (w 0x1d960f981fe8e63 0x115c3ae40d581aa 0xe9c1a2480b88c2 0xe9c1e684049043) (w 0xe9e1d387109113 0x1c4605a80d3020d 0xd1c445c4ad03fd 0x147428d87c50f22)) (q (w 0x1962446c0db020e 0x8e432c488f8462 0x224e1ed86589123 0x1e82005c00b0a31) (w 0xd941b583c901a2 0x225e140878c912b 0x282448c8910495 0x12ac0fe48998112))) (q (q (w 0x4c00c857a9137 0x1dc050489d8eea 0xc3420540898112 0x15c06c810a861b) (w 0x1c0e06f8702913f 0x22862f285290265 0x141c3d0c7ad0f41 0x102a451c5a70b36)) (q (w 0x11bc26248a5875e 0x10de07c8436914f 0x22a60de81bf0999 0x22ae129824f0689) (w 0x22b60de81bf09a1 0x6f40dd889b1151 0x22be27c85409137 0xc5e18b85370afd)))))))) (q (q (q (q (q (q (q (w 0x80a29bc28506c9 0x229a0dec1bd0376 0x14d4257457f88d2 0x2e00580ba8a6b) (w 0x229e02e80b70219 0x150a020c0410a35 0x122c25245438542 0x11bc23584ca9163)) (q (w 0x22d614284389167 0xbbc26548b78916 0x95a45cc3d70812 0x15c42648bb8062) (w 0x7400c8572909b 0x122c27748bd8026 0x9c245fc4df09c6 0x54445d48c185c6))) (q (q (w 0x230e11a824a9177 0x962462c49109b5 0xb443c348c7803a 0x16c423e48c9859a) (w 0x16dc24448cb8a8e 0x227c388850a919b 0x233e0eb8523114e 0xe9c46482ed0fd1)) (q (w 0x169c2ec840b080a 0xebc0eb88cf0b12 0x19ec3ab864f0bb3 0x116c25a87290dee) (w 0x1c4411a850a919f 0x148c12588a7113e 0xebc20285a70abe 0x234624584388a17)))) (q (q (q (w 0x23443af887f0c9d 0x1d541428849119e 0x233e22d85bf089e 0x10ea469c77f0215) (w 0x75c29e48d58916 0x236611b824a91af 0x233c46dc45b0e71 0x4c00c8594919f)) (q (w 0x133a46ec73f003a 0x196246fc5570f5a 0x1a2c25a87330bb2 0x1cca2ecc7090ede) (w 0x9243c048e1896a 0x166c2af87ad1122 0x92644984050b4e 0x1dea398c7310fb1))) (q (q (w 0x2382448c8b71126 0x1a2c32c85d90a16 0x1d9c44887090ede 0x1d7422e87210892) (w 0x233c40587770e86 0xa1c07c836a8a17 0x224619d83448bb3 0x229a433c8670495)) (q (w 0x144c04948938a46 0x144e3c887a08127 0xab23d0c3710a6d 0x12cc28548cf850a) (w 0x1c4445382a08a17 0x122c26d489f913e 0x352471c4e511c3 0xcec410481f903e))))) (q (q (q (q (w 0x1dd400e889c9043 0xbde17b83348eeb 0x102a44ec3af0809 0x1dfc20448e5861e) (w 0xa0414388c691cf 0x7400c857c918f 0x9ac15748e98eda 0x1312476c32511d7)) (q (w 0x9c415548ef8982 0x8cc28948f185b2 0x10e40e881788a27 0x1dc47648f3887e) (w 0xab401682a480ef 0x23d613882a491db 0x1f1e20287c7068d 0x137c26d81d30929))) (q (q (w 0x12fc241824a892b 0x10143df84ca8907 0xa9e13882a691ef 0x132a47cc303080d) (w 0x124441f48fb897e 0x1efe3df878091fb 0x23fe35182130db1 0xd12461c1d91185)) (q (w 0x1f9c2024901884e 0x24163f3840a9207 0x22ac37549078606 0x36c11881fe9213) (w 0x99c2b385b09217 0x159e1a3802708fa 0x1f1423d82630f0d 0x22bc0f145b18f2e)))) (q (q (q (w 0x22be0ea81928f0f 0x24360b7823f0415 0x1022487c48b0945 0xfec1b2491187b2) (w 0x1f142e184b89227 0x214a48bc8ab122b 0x3fc21d485381b6 0xf0a07fc4c70872)) (q (w 0x17221e1c3c7057e 0xc4c20443c78f9e 0x90c0d282469233 0x90e1e48352834b) (w 0x91e41785e30999 0xd52015c0450055 0x1022022c4050f7a 0x114c35543c7878e))) (q (q (w 0x139425e46ab8d46 0x246e1ea80448f7b 0xdac1b482fb0525 0x247e0748784923b) (w 0x248608980430231 0x158e278856304cd 0x248e21c81fb0875 0x13f2415c82b0809)) (q (w 0xae430f80d701c2 0x1ffc26f461f8aee 0x249e19684a6924b 0x112494c78f06ad) (w 0x24ae1d483cb067e 0x24b625f87b90999 0xdd4497c32d0839 0xe5c1cc83469263)))))) (q (q (q (q (q (w 0x52c0a681fc872f 0x53607183568297 0x4f408580630bd5 0x60403187868733) (w 0x606334824b0216 0x4c429e8527023d 0x42c2f5824b0132 0x24ce3138669027a)) (q (w 0x53449ac8190971 0x1bda49bc25304a2 0x1e442e0493988a6 0x7fc49ec4b91277) (w 0x25063e28344927f 0x3ea111c0790445 0xebc4554943815e 0x25161a486ea9157))) (q (q (w 0x155a4a3c4b30d65 0x8c412549299252 0xd5c07486429293 0x248a4a5c25304a2) (w 0x2454455494d8902 0x254622286fa929f 0x12e24a9c0e91235 0xdd420b49558b82)) (q (w 0x24dc3774957865a 0x256e06d864292b3 0x1b9a4aec4590ded 0x24e4382495f88b2) (w 0x6041ba86e69273 0x201437781bb06d2 0x3ec49b885301b6 0x148c2af86ff0c02)))) (q (q (q (w 0x172c28386430462 0x1bba0c0c6cd0972 0x1ec612883790f62 0x1ec420c832d12bd) (w 0x48c32181810276 0x12e42e0878f0c4e 0x12d4375839f0742 0x1acc37b84530e0a)) (q (w 0x48e4a387090d9a 0x4c428480990125 0x148c29481bd0216 0x12e440285cb0a0e) (w 0x1c37f86690566 0x46c32180db0462 0x1aca049c601000f 0x1e3c4a54181896a))) (q (q (w 0x1bbc159c4b90b82 0x253c0c086ea873f 0x48c49bc6f30a13 0xd5a091c9470e12) (w 0x1e043864961926a 0x61a4b1c3c907ee 0x23c097418787ea 0x1c0412681270026)) (q (w 0xd940578187011f 0xda2097c3f710d2 0x61c04780af12c6 0x170428387ad112a) (w 0x4bc38684b90b96 0x23e321823106f2 0x23c097c13b0c4d 0x61e09d8126811f))))) (q (q (q (q (w 0x23c126c0b3100d 0x604375824f04a6 0x94c1288356811f 0x1c0623286968303) (w 0x24dc047894b0ddd 0x23e49a86cd0246 0x24dc04783bd0c4d 0x12e44a085c28247)) (q (w 0x1bac1d28916900f 0x1b9a047c08f0246 0x23d2091c6fb0faa 0x23c049489591da) (w 0x1e3c42a408f8d9a 0xdfc1a286ef0b02 0x2156127825304a2 0x101247ac31f0839))) (q (q (w 0x12c438448a39146 0x24de0ee824a922f 0x1c224b1c28505b1 0x23e0478965928e) (w 0xda24b3c2330999 0x49a4b4c365009e 0xdec1b5496b818e 0x1341b5496d809a)) (q (w 0x11062408440809b 0xa24258802b11e1 0x1154382496f801a 0x25c607f86f70916) (w 0x1c224b9c0630215 0x24fa284c9470a12 0x934088493f8956 0x1c22126c24f04a6)))) (q (q (q (w 0x5dc21f439f873e 0x49a4bbc28912eb 0x141c48541278742 0x25ee1bc896892f3) (w 0x17043c787b10c85 0x1ec61c184b90dd6 0x24c1d0897b073d 0xa344ba40938e12)) (q (w 0x49c06286b2851b 0x3cc143811106ce 0x49e1c6806f002a 0x2cc404896b0dd5) (w 0x61c09386ef049e 0x49e0038601002a 0x1184156832d0e09 0x13c359821f0d2e))) (q (q (w 0xe3409381190222 0x1c300818700de 0x1bcc04980150e12 0x1b3404789470a12) (w 0x12e440c8180824f 0x60606880f30dde 0x93437580cb0d65 0x1b438040cb8222)) (q (w 0x540c381810196 0x1b9c3d880070c02 0x24c0038601024e 0x1b3404789470e12) (w 0x1062003c5090de6 0xef448440158642 0xdd44ac408f874a 0x256c1cc40938d9a))))))) (q (q (q (q (q (q (w 0x12e42e585230256 0x24c37386cd000e 0x2cc0678944800f 0x1f141278253000e) (w 0x1e25c85c30d66 0x1c2e187c5011d 0x1b9a003c6270972 0x18041c6809392ba)) (q (w 0x1ee43ec4007800e 0x13a438680cb897e 0x33e20c841f0792 0x24ca093c5c90971) (w 0x17ac06d88c30462 0x14a4313813d0c86 0x1bfc2e5855f0a46 0x12e436682b70012))) (q (q (w 0x1bbc46789508013 0x18020c0c32d0566 0xcb406780850012 0x1b3400386f70302) (w 0x2622d8696800f 0x1bdc4af86f7000e 0x1f140478626800f 0x24e400384b90b86)) (q (w 0x23e1188804800f 0x190a003c00712c9 0x25b421f40cf87aa 0x2820c0c28511e6) (w 0x1bca0c3c32b011a 0x251c3848007129e 0x93625c8708800f 0xace37f86690f0d)))) (q (q (q (w 0x1acc00384b50dd5 0xade2298708800f 0x1012195c0850011 0xa4c1b2439987aa) (w 0xe8647c82ae873f 0x14260ba8219041d 0xd4a2f5c32d055d 0x12e42e0878f019e)) (q (w 0x1bbc067c25304a2 0x19a60ba81908c4f 0x1b36078806f022d 0x238237fc38d0dcd) (w 0x174c386470189d2 0x1bdc4a382b68f0f 0x12f42728786856f 0x1b9c37583910f0f))) (q (q (w 0x1ec612884470962 0x12c437582510f0d 0x21544b8870c8f0f 0x1e1c1c886e7075e) (w 0x1ec437d84b10dd6 0xadc38280cf0e12 0x2438440cf8dee 0x33c004c21d0432)) (q (w 0x1a067c6f7000e 0x111409140098012 0x48e00380f508b2 0x116c37d81750d2d) (w 0x257a15bc007088a 0x33c377812306fa 0x3d410647878dee 0x16741d047b1800e))))) (q (q (q (q (w 0xa4c0bd87c5010a 0x12840fd88ab075e 0xda41b583c905f6 0x734003837f01ea) (w 0x243c387090f62 0x1bac06786ef0dee 0x2400380f5041e 0x2606786ef0dee)) (q (w 0x260048787122d 0xcb4067c085055d 0x1c143738697039b 0x1bdc229845908b6) (w 0x251c38480090de6 0x1bcc37b84590dfe 0x264a387090012 0x1c2437b82b7041d))) (q (q (w 0x1bda0fdc0070962 0x864384869708b6 0x1c0fd82b7843a 0x1734136809283f7) (w 0x24336800703f6 0x251c1264093922e 0x2cc1a487c50b86 0x9360ea880483f7)) (q (w 0x251c384837d0245 0x251c38486270dee 0xbc09781188247 0x1c33685cd005a) (w 0x48c379838d0012 0x1c2419581148013 0x1bcc1c686f7128e 0x94c0fd80090246)))) (q (q (q (w 0x257c04986eb049e 0xadc4a387090dee 0x1f40c84009800e 0x23b41708270805b) (w 0xc7447e4093854a 0x802091c4e90576 0x742bc412f8f4e 0x7ee39780190026)) (q (w 0xa52136c33912c1 0xa9415782fd008e 0xb8610d84bc856f 0x4c00c801d0b51) (w 0xc8400c432b8c26 0x1e9c0ff437f8632 0xe863c7879101c6 0x17363b6801311d1))) (q (q (w 0x184e19c83af0089 0x24d41aa87b90f11 0x19ea313c3e70472 0x5d4105466d888a) (w 0xa7614e840a8dcf 0x201237fc0f90fd5 0x3b42aa4705845a 0x111433f472f81e2)) (q (w 0x56c03c86690f0f 0x1a2c109867b0e5e 0x5d43c346698966 0x84c33d8669041e) (w 0x1872334c4b30d16 0x33430e472f8182 0x83c0b9872f0aaa 0x1484093461d8426)))))) (q (q (q (q (q (w 0x344397c107024f 0x17dc259868b0c3a 0x189a30ec0b30cd2 0x2bc07e462781ba) (w 0x82c11581730f0f 0x55c43587ff035a 0x84c341814703ee 0x189c347834f0c3a)) (q (w 0x17dc259868b0c72 0x189c347890d0cd2 0x84c259868b0c72 0x7da0a3c6690bee) (w 0x83c07b855502b6 0x155610986ff0c3a 0x15540ba866d0cfd 0x12cc34581470cea))) (q (q (w 0x155619684a2828f 0x51c32e845b0cf5 0xd520a3c4b30d16 0xfdc26f45f78fae) (w 0x52c11886388c3b 0xf4c265414b927a 0xebc3d54639897e 0x51c0a586648cbb)) (q (w 0xa420a3c4b30d16 0x19820a5c43b05fa 0x52c3e44147828e 0x3fe24580fe8cc3) (w 0x1f92332c38f0979 0xe342f54669871a 0x19d61c688748cdb 0xc32330c1750cc1)))) (q (q (q (w 0x214088430d875a 0x19fe17c841e8cf7 0x1072341c0ef0fa9 0x222345c13f0666) (w 0x1802044c13d065e 0x9540a740098012 0x9561be8682829f 0x258a2dec38d0b79)) (q (w 0xecc2d8460186f6 0x48e16281228b63 0x556038800d02a9 0x23c2162c3b31191) (w 0x1d52017c2ab005e 0x17c2341c44f08b6 0x1c2a347c6ad0106 0xdaa3d5c6ad00e2))) (q (q (w 0x51c2b147b1815a 0x1e443c7812e8ac7 0xd0406b8356825f 0x150a3f2c2770faf) (w 0xace0a381e30566 0x105a2a1c7591179 0xd523f5c32d0702 0x116c357485581ae)) (q (w 0x14ec2cb83ec90eb 0xae41d5834487db 0x14ee0a384fd0ac6 0x158e07281f30401) (w 0x1f141d982d50689 0x145405c42d58f2e 0x44a05cc14709e2 0x1c7a28ac0ef017e))))) (q (q (q (q (w 0x165e34c875b08b2 0x2e233fc67f0835 0x3ae07180e501d6 0x10e021804706cd) (w 0xd5216ec28505b9 0x13321efc0dd07be 0x15bc13f471f927e 0xf741f187e88adf)) (q (w 0x37408548ab828e 0x10241678404917b 0x13fe0a384fe859f 0xcf2278c14709e1) (w 0x51c27e433d828e 0xa860a382a089fb 0x14f227dc14709f5 0x51c29f453d828e))) (q (q (w 0x14e60a385388a7f 0x66227cc14709f1 0x51c3f44199828e 0x23260a388d68fd3) (w 0x2a44fc147113d 0x51c381400b828e 0x51e0a3861e8e07 0x187e36c84450db5)) (q (w 0x143246bc4fb0a79 0x16d2278c06709e2 0x1d3400e80130032 0x23a627e82b88a1b) (w 0x2e247cc0f706d1 0xf2c2bb40a5814a 0x6fc24440b987a2 0x138e3ff84e291fb)))) (q (q (q (w 0x15962bb856504fd 0x462484c0f5041d 0x13fa486c117015a 0x245e266878107c2) (w 0x10f2264c4c90405 0x38c097493384e6 0x24f607183589273 0x211a2b7c4fd0add)) (q (w 0x532423c21104e6 0xd5249fc201095a 0x12cc362494581ca 0x13ac199849e8d8b) (w 0x11c423989230e9a 0x25461ea8654928f 0x251c3b8845b0eb1 0x30c05e8258928f))) (q (q (w 0x1aa24acc1390222 0x6840f781ed128e 0x11cc37a41a1834e 0x38c445814c834f) (w 0x17043c785cb0a0e 0x7be362877083db 0x1952445c1a70dbd 0x222c0f781d5011e)) (q (w 0x11143ac41a18342 0x6844a3c7631117 0xe7e4b4839e8343 0x1fca4adc2450421) (w 0xeac26247f383aa 0x144026495d8982 0x257e29f85b6809b 0xd120d0c1a103dd))))))))) (q (q (q (q (q (q (q (q (w 0x1e9c2ea41ef8672 0x38c2eac5530f46 0x12c14947a38466 0x24f61e9893c92c3) (w 0xf1a4b1c3ab1121 0x1cfc18184b912a2 0x25960e1853e92a3 0x1c3a4b5c32f0831)) (q (w 0x25b620284090752 0x25c606b80e109f9 0x102a4bac8130525 0xdc49f43ad875a) (w 0x14f24bdc0e30072 0xce416a497d846e 0x26060af820292ff 0x1dc44c1c4590eb1))) (q (q (w 0x11cc2aa49858d8a 0x15563a681a108e2 0x15543b684530eb1 0x1b143b889850e3a) (w 0xbbe17787e88aab 0xf5407487a70b9d 0x1d361d888e48b9f 0x254232ac5cf0ca9)) (q (w 0x1d8c38e84a3116a 0x118422784650eda 0x68423884730d52 0x6862aa86c50ee2) (w 0x1b143b881a7128d 0x195439f41a18342 0x17043c785cb0a0e 0x1dc40d086df0972)))) (q (q (q (w 0x1c720d0c5550d8a 0x1d8c0d088b51306 0x11cc36287711116 0x69e01c84f08343) (w 0x25c427e827d06ad 0xd4c17988fa88e3 0x15c08542f387c6 0xa64412447381c2)) (q (w 0xd5c08482f10046 0xd241698785072e 0x80a169c339068e 0xe408543978866) (w 0x195606e863e8aab 0x7d2354c8bd0c7d 0xcb415246c589f6 0x11bc23685ba8dbf))) (q (q (w 0x130e26182b888db 0x15da2ddc13b0cd1 0x14e2334c3b30756 0x12ac262471d846a) (w 0x1d661c6892e8e7f 0x6b23b1c0e50ec9 0x68441f41ad8342 0x1db60d087fe8ecb)) (q (w 0x4a3b8c1a110d5 0x68400c40138342 0x760d0801c8033 0x231a2eec1a10bb9) (w 0x68449247ff8342 0xdfe0d0837e907f 0x1a020d0c1a109c5 0x54c348868911aa))))) (q (q (q (q (w 0x21ae00985b889c7 0x39e00480e70149 0x14f21f6c2f107d9 0x64435488b845e) (w 0x7421148c7803a 0xe3433d48e58026 0x19d609d86748cf7 0x24961c6808510f9)) (q (w 0x186a0e6c38d0399 0x4f42f4461b9002 0x2141c681149003 0x7940f481ac928f) (w 0x1f3c44e4951831e 0xe6a4c2c5c91307 0x19542fe439b8982 0x6ee0dd81fc8983))) (q (q (w 0x179e09d813f0bcd 0x2012472c01911c9 0x5aa4c3c22f03b6 0x158c3b189898382) (w 0x25c417582b89317 0x2dc2048889059e 0x13f2175c25107a6 0xb4a4c6c0b5016e)) (q (w 0x19ea12fc34904be 0x31433a467b8276 0x52e0a5843e8ceb 0x263e09d838f0225) (w 0x1f3c3c282eb06a5 0x1b1a175c339105e 0x264e360899181fe 0x1f142ce83990c7d)))) (q (q (q (w 0x265e247843a932b 0x171a4ccc3b70b8d 0x266e1fc83f3077e 0x107a4cec91b0cb1) (w 0x3a432c499f8666 0xebc19c899c9343 0x9cc1ad499d9342 0x268606281f686b7)) (q (w 0x13324d1c03f0add 0x141c3d681ff0956 0x269e11b8780934b 0x210a4bdc97b0215) (w 0x11e43f449a9875e 0x52c006815c88f3 0x5760c88193035e 0x26ae1db83bf0039))) (q (q (w 0x4ec3bc890d0b71 0x8cc3d98658935b 0x8c1a447b38dc6 0x76c12549af8212) (w 0x26ce118863e9363 0x26624dac38f0f51 0xfe42e34999877e 0xf2447045c787e6)) (q (w 0x26e61c884bc936f 0x1e1410082f11345 0x9624d1c33906ae 0x7240be44a18942) (w 0x7260ca819102fb 0x26ee1d983ab0fd1 0x129a4dec327083d 0x8944da49bf8646)))))) (q (q (q (q (q (w 0x24be1c5892e9383 0x5d4330802b02b9 0x38c42b402b8436 0x198629680b882bb) (w 0x215e0a881530319 0x9f613e827b11d1 0x92a220c2730881 0x76443349c383c2)) (q (w 0x271610d881290cf 0x1af4363880f0d6d 0x1d7422a8776938f 0x272e22d87469393) (w 0x1d7a355c8490d55 0x1184271487590ea 0x114c3a344e38cbe 0x21440149cd8e9e))) (q (q (w 0x116c30648038ce2 0x274622d8692939f 0x20643c249d38d7e 0x1d5240cc0e30972) (w 0x129a4eac75b0896 0x112436049d78126 0x276e224876693b3 0x57c22049dd8eba)) (q (w 0x277e22886c08883 0x1afa4f0c3390f8d 0x254c31f49e388ae 0x1de4378811692a7) (w 0x4ec20f49e58272 0xdd416e49e7871e 0x27a61fd836c85bb 0x19d24f5c2131025)))) (q (q (q (w 0x13ac4974675843e 0xcf6129833c925f 0x2921efc33f07bd 0x9442b740a58012) (w 0x39e06e80e68adf 0x1592127c24f1049 0x11a423c456584a2 0x9f6128827c88d3)) (q (w 0x26b223cc0051315 0xcf429d4825871a 0x252e4a589a28a77 0xb5a4c5c0dd1235) (w 0xc640094087810e 0x23240c242d78642 0x26b602982a89347 0xe6432049ed8216))) (q (q (w 0x246e19c891a93df 0xc5618a87d11385 0x19643e8c0dd0fe1 0x270e1d085568fe3) (w 0x1e443c7851f12f5 0x15ba4bdc5570ab6 0x38c0a68203007e 0x27c63b18339016e)) (q (w 0xfcc2ee801d10d5 0x1afa435c3f90bbb 0x76c29f49f3888e 0x1a6e2df869a93eb) (w 0x18f44fbc45b0c9d 0x1a8c22286a493f3 0x273c2fd46a58d06 0xf4c45982ea8bf7))))) (q (q (q (q (w 0x1a6c22c86a285d7 0x24d448f469b8b7e 0x1a9c230876a923f 0xb4c1f189f088c3) (w 0x148c283881901c6 0x1e3c2e187c50b96 0x1da2169c4b90b82 0x1b024e7c75f088a)) (q (w 0x1d224f8c6bf088a 0x1f7c41347498fba 0x111430747dd8f1e 0x1114318460f8c1a) (w 0x19f422286808fbf 0x1164222871893f7 0x1c5c226875493fb 0x235434849fd93fa))) (q (q (w 0x96421c469182a6 0x1ba637489d493ff 0x18d24eac76d0415 0x2752500c63108a6) (w 0x114c33e4a0382ea 0x1204423843c940b 0x12a43c484cb045a 0x1eb43c783d30fba)) (q (w 0x24cc0f644a982ea 0x1eb438f84b90902 0x38c3c8898101c6 0x4bc22085f68e3f) (w 0x38c3c787ad127a 0x94c413444187a6 0x205400e425384a2 0x1e26473810a8bef)))) (q (q (q (w 0x251219fc33f06a9 0x117c3a747dd8682 0x205629f88cc8e9f 0xa42413c4450ead) (w 0x1e3c2e7484785f6 0x18c39045cf8f22 0x66c28040638be2 0x183422c86048a03)) (q (w 0x239e0eb824a919b 0x175611d80e90ba9 0x24ce2e7859b0731 0x18f211bc23711cd) (w 0x1744b8493d8732 0x22ce459877280bb 0x71e26581c70911 0xd4c1aa803d0ac9))) (q (q (w 0x31e063834c8913 0xd36139835113d9 0xa82265c22f1361 0x15ac2974945806e) (w 0x12e418183c68a5f 0x15ae222864e878f 0x1e3c097843106b1 0x260622c8630825f)) (q (w 0x27b6360844d0d6d 0x1932063c387018d 0x3a42894a07901a 0xc8c0094a0987ce) (w 0xd0442a431b8636 0x215609e896a8683 0x10e421d80510521 0x23e047864c92d7))))))) (q (q (q (q (q (q (w 0x82a38fc2330e3d 0x19c2505c1750426 0x1502506c67d08b2 0x1d722a0c1e309f2) (w 0xf9c2ea4a0f888e 0x117c3e5871a8bab 0x1c6a230c76b08c2 0x1be445a86a708ca)) (q (w 0x632230c4610916 0x136421e4a118426 0x81c26f44d986da 0x284e1bb83f7097a) (w 0x1f543b584550e35 0x1daa50ac75701fe 0xdec38d80ff08c6 0x1b744e286a7142a))) (q (q (w 0x11543b544638ee6 0x1a9a38dc71b01fe 0xd9250ac21b08ae 0x285425e88b509a6) (w 0x23b4489831b0ed6 0x1d5c38d828506f6 0x118c07b80f90ada 0x1b0a231c7730dba)) (q (w 0x118c39e44d38966 0x118c230876e88c7 0x1b7439e87730ec2 0x134c3b74461904e) (w 0x8e4496446188c2 0x134c3b7846b0ca6 0x8e4268446188c2 0x134607a821088c7)))) (q (q (q (w 0x14842c3882f04bd 0x114c39c425f8672 0x1c4c22c873889a7 0xdd414083648adb) (w 0xfd447a458787ea 0x1c4e00680fa8ca7 0xd2a38dc06511a5 0x148c05b810d0046)) (q (w 0x1dae2ce87c50b4e 0x23d607c80f704ad 0x13a4468884709c1 0x42c010810689c3) (w 0x147c06a84fd0043 0x13f62ab855b0f22 0x166c085809b0811 0x211e07183a10a36))) (q (q (w 0x80c01089450215 0x169c283852301aa 0x211c1e882b90e9a 0x92c0ec85390a7e) (w 0x23a2423c0e31256 0x84085874d006e 0x1f3c06a820307a2 0x15743c883a10a3e)) (q (w 0x24ac42385570ab6 0x14446a484781c6 0x8c19e48e991a2 0x4341a58347006a) (w 0x76c18b4023820e 0x24ec0de403583b2 0x235a19ec8050972 0x80c010810b006e))))) (q (q (q (q (w 0x141c06a8523067a 0x226a49dc4b90b96 0x12cc01547b98f72 0x226e4a688fa8057) (w 0x1ea207ec0ad01f9 0x54c21f47a986ee 0x231a33bc677050a 0xb2247dc3fd07f6)) (q (w 0x13944dc4945876e 0x26e6118863a929b 0x16e233ec4570cf9 0x5c3468a158966) (w 0x1a2250bc01b0022 0x26e42cc4a1988be 0x6c11684d11373 0x13460a980170022))) (q (q (w 0x28624a2c3bf1289 0x10ec240892d0d22 0x442ba84d102a6 0x1346340801b002e) (w 0x13440a980170295 0x1eec1f5414b8d02 0x134611c863a87d7 0x18ee401821f0b71)) (q (w 0x4400d892d09c6 0x26e23ddc297002e 0x134427188030432 0x5c008801b0f76) (w 0x10ec240814b052e 0x197a0a5c1530d02 0x6c0a5844f0c76 0x134614b80170022)))) (q (q (q (w 0x6c268844d0ae9 0x17e40a580170022 0xefc00a414b942e 0x134622f8a16802b) (w 0x1c2a271c3a911dd 0x5c00d8011140a 0x215c04181f08bf3 0x54c0a8819d0322)) (q (w 0x8842dc41518346 0x5c008801b02a2 0x126c26886710bf2 0x54433e842282a3) (w 0x54600b80110036 0x150a0f8c0370211 0x235a211c70b08a6 0x42c01080d500b2))) (q (q (w 0x1912268c51f103a 0x2dc27d454381b6 0x74424b45f9816a 0xcda0e8c43f0872) (w 0x18ee15282ab0106 0xb041638a150845 0x25a2211c151057a 0x1d8c005467187e2)) (q (w 0x108a33ec1f9000e 0x742e6c5cd0026 0xfcc190c32106fe 0x139c20d867f083e) (w 0x19843ee437f8716 0xec4205447988f2 0x217a33fc30b0cc3 0xd92340c3d1060a)))))) (q (q (q (q (q (w 0x42a180c4390602 0xa7a01dc0590076 0xfc41b4429f8516 0xafc1ff83688f77) (w 0xeec4de43ff8576 0x2b405781288fbb 0xa2403582a88253 0xa26178856480d7)) (q (w 0x1b7a19ec22f0679 0x1340e446df850a 0x13a4458404d8322 0xddc50988688393) (w 0x1c74473480389ce 0x157c291889f0a72 0xf2444e863f0b4e 0xda242bc6c30d66))) (q (q (w 0x1a4c42b84df040e 0x7e425e821b042e 0x12c435c88030d7a 0x22c622386c090bf) (w 0x137c35f8209087e 0xdec1af83610d6e 0x37448d420990be 0xebc162890486bf)) (q (w 0x1ffc1408012858b 0xbe416d88c68fff 0x110c35f42f9873a 0x239e0c4863e90bf) (w 0xc7e194831f118d 0x1f04311813b0445 0xe3c25b89e30d26 0x23be22b87c08447)))) (q (q (q (w 0x874080818109e9 0x88c36389c1136a 0x1aea080c00d001e 0x1eb4504855310ba) (w 0x1cc4ac86228303 0x6042ab89370bd2 0x85c365823111e6 0x3fc349863f043a)) (q (w 0x40c33189c1136a 0x1ce080800d071e 0x12dc0c0c9e30f81 0x88e09d8622843b) (w 0x4041c7821d0f26 0x442039c0730d8e 0x11243e040c38186 0x1afc03986c1096e))) (q (q (w 0x87622186c68203 0xe3c08084bd09d6 0x1ce03986c10d7e 0x12fc3c187af10e5) (w 0xc9c4f386228203 0xdfc431478389ce 0x12dc25e87c10446 0x1e0c36384e7071e)) (q (w 0xefc311437f8d96 0xfe4463837f0f07 0x1ae21bfc6cb07e6 0xef4074858f0f0a) (w 0x154c311863f0bc2 0x12f410b837f0792 0xef6081838f081a 0x1aec1fa8783118d))))) (q (q (q (q (w 0x1ada1cec39d077a 0x16e4366806d10ca 0x4ec4c78117017a 0x1bc40818217071e) (w 0x23ba1dec0730d62 0x55441246cd896e 0x110c35b86c1010a 0x1b344f1869308aa)) (q (w 0x267a0aac6bf0c46 0x774441413f827e 0x154c2ed89368d9b 0x1a4c1bf83c90476) (w 0x4fc2f4863f1382 0xe740aa86c709d6 0x85c4da413f871e 0x40c0aa86c7027e))) (q (q (w 0x5560878368827f 0x1b1c25b88ef0cc9 0x3bc2dc437f8d7e 0x100427b89c6873b) (w 0x19961bf89c10936 0x4fc35f88e113b1 0x1e4e1bf89c10d26 0x18fc3c988830d95)) (q (w 0x4fc34585e903ba 0xdfc4e08693071e 0xe3c0aa892e8d17 0x199434586bb09ea) (w 0x55609f837f1382 0x1b021bfc0f30739 0xdfc1b4439d8886 0x13ac1ce86c68ccb)))) (q (q (q (w 0xd6a345c1550d7e 0xc6435c81d10672 0xe9420c85d70962 0x188c080858f0276) (w 0x18fc2d183e70bc2 0x1aec06886f10d62 0x1b1c27386cb0cca 0x1cc09f815509d6)) (q (w 0x406345838f0d7e 0xef44c7886d0fc1 0x1b2c33286bb0c46 0x55427586c709ce) (w 0x4041c78073027e 0x13ac36388ef0c7e 0x1ce25b86bf02aa 0x231a080c5130aad))) (q (q (w 0xc7a09fc31d064e 0x55620d841f07e2 0xedc32983bf118d 0x12520aac13d02aa) (w 0xfdc1b28281050a 0x74218fc37509ce 0x1adc24d82850b0e 0xe3e1d789e086b7)) (q (w 0x264a1dec8730a75 0x14ee35f85d1088e 0x1c022d1c0ff13bd 0x9a446345d187ee) (w 0x27c414f86df05ba 0x42a14fc6ed06de 0x2142fe8127824e 0x1f5406888cf00a6)))))))) (q (q (q (q (q (q (q (w 0x274c3d083c9078e 0x1bb21b7c6ed13e2 0x19aa1b7c36f06e2 0xa7e1b786bd053e) (w 0x1b1a180c28b0601 0xda21b7c6b708be 0x16415043c791f6 0xe94483405f80be)) (q (w 0xdf443c46538d7a 0xf601e80a48ccb 0xd141a98785004e 0x166c3e2878f068e) (w 0xce41e984030b3a 0xc0c3ca863e814b 0x234447482908d17 0x254a3c9c9ed0523))) (q (q (w 0xedc31147a18672 0xb6c18c88c70f5f 0x1ebc09f47e18ca6 0x1f8435b845f0d8e) (w 0x175c363445f8ca6 0x231c09f83190baf 0x194e35e87af05b6 0x7fc26284ad1201)) (q (w 0x141c3e287971102 0x1afc20585a70b3a 0x12c410486b90d62 0x8b432983a50606) (w 0xbe41b480d109be 0x1302104c45f0d92 0xf0c43080d112b2 0xcdc151896f0962)))) (q (q (q (w 0xc0c33180ff066a 0x100422f86c905b6 0x14fa151c2730ca6 0x16c415c824b03b2) (w 0x16741e884c18abe 0xce420588330b4e 0x17a435f86b90f5f 0x125414783310962)) (q (w 0x1b0c35982730546 0xb0c32983a50606 0x1b2426f822d072a 0x82435d82f908be) (w 0xcc422386b6851f 0x1b0424a87af0bd2 0xe9418186c30d66 0x8b41ca82c30ca6))) (q (q (w 0x17f2151c2f909be 0x1ac447980e3044a 0x1ebe4b7843f040a 0xa8c07f833510c2) (w 0x194c20082db0606 0xa3c17c84df0586 0x82435d845f0d92 0x96c4a0854c8547)) (q (w 0x5e4358863b0406 0x1ebc21f815f040a 0xe9407f833512de 0x1b24329840105b6) (w 0x5e619c822d08be 0x102c2d384c10b39 0x125413d83310bd2 0xa8c0bc86c10c06))))) (q (q (q (q (w 0xe9418186c30d66 0x8b41ca82c30ca6 0xbe426f84db03a6 0x20ec14782090d76) (w 0x1afc25e845f0d92 0x18fa0bcc45f0d92 0x14ec3f142059266 0x18fa104c45f0d92)) (q (w 0x22c2147c3391316 0xdec35b833511c6 0x8242fe828f0d76 0x5e425886bf0d72) (w 0x100416d82f9074a 0xb0c22f86c90ca6 0x8e43df840682f3 0xa8e31f820987b6))) (q (q (w 0x194c181882d0c7d 0x5e60bc86cb097e 0xf02260c37306c9 0xb6c0bc863b8962) (w 0x117c36486530802 0x12c414786b882f3 0x117c3648653074a 0x18ee161863a851f)) (q (w 0x1b24329840105b6 0x2044f247af88be 0x1efc25883c28f7f 0xb6c19a83370722) (w 0x117c36486530802 0x12c405286b8866f 0x1ebc19b84e50d96 0x1ac414785fd042e)))) (q (q (q (w 0x1b2432983a50606 0x1ae2052c17908be 0x231c1d283b90f42 0x188c32982db014a) (w 0x194c20082db0c76 0xf02052c45f0d92 0xcd417b82c30982 0xe94151428f85b6)) (q (w 0x5e414784e50d96 0xc0c17c80a50d76 0x194c200845f0d92 0x13fc25682d4851f) (w 0x12fc119896703fe 0x139442f86c68547 0x18fc36482090d96 0xdec1b282850d82))) (q (q (w 0x5e405286bb051e 0xbe422f86c90ca6 0x1b22052c303074a 0xf6c2314179853e) (w 0xa3e013824e8413 0x18fa16ac345068e 0xe9c31f42db90a6 0xbe645d82aa85ef)) (q (w 0xd2219ac1d510a1 0x5260a48261004a 0x133a12ec25d1089 0x1d444c41c7838e) (w 0x1074052841a84c3 0xd2607b820e866f 0xb5619c83cb05a9 0x1b221afc3af06bd)))))) (q (q (q (q (q (w 0xf0614f83b98962 0x231a1e1c3db1145 0xfd446343bb8776 0x8d43f443f187e2) (w 0x4f420c43f58496 0x117e18289108837 0xeea231c4930341 0x74c24b43b5876a)) (q (w 0x18ac062860483a7 0xa1417c43bb8d6e 0x49a17cc37d04aa 0xfdc1b2449381a2) (w 0x34c06c82a0892f 0x13060e9843a81a7 0x15f2302c1890c99 0x1f6c26644238846))) (q (q (w 0x30406684228afb 0x194e3c5881a8c77 0xaaa027c04f087d 0x26223c5c25904ae) (w 0x1a2213fc27f0a5e 0x198a297c1510d22 0x225c4a24691896a 0xcb41fb8375082e)) (q (w 0x5460a8868909d2 0x1a26263852f13f5 0x38c0f684310405 0x80a3d0c5cb0a0e) (w 0x1c0c15080bb03e2 0x19fc3f441f18a2e 0x3dc4ba835c8a2f 0x1ee44af47af8dfe)))) (q (q (q (w 0x21dc10147bf91fa 0x1b7a3edc33901c6 0xfc13f46df86ea 0x1f86235881484ff) (w 0x138213ac2750d01 0x65c01a44e191d2 0x15fc29c40358fd2 0x15ae2b58650832f)) (q (w 0x1a061f388231109 0x1b6a3f1c32d0391 0x19aa368c6d1089a 0x19d650086ab0cea) (w 0x34407189eb0cdd 0x19ac39788158dd2 0x1cbe35586750ff6 0x2dc05a85550add))) (q (q (w 0x9b43c282f10e5e 0x1ba43358429102a 0x172c29182970ff6 0x19d425c85c10f1e) (w 0xfcc38045558d56 0xd1c2bf828e8ceb 0x93c404428f868a 0x1222001c003014e)) (q (w 0x186c20c424f9166 0x224230dc401071a 0xac41d5895d0ace 0x170c3cb87c50672) (w 0x96446842b18972 0x1dd400e80190026 0x18a6314893a8acf 0x259c3d0846b05a5))))) (q (q (q (q (w 0xb4e2e087ad0466 0x26b2344c6890ed9 0x148c404810904b6 0x9b413984b90b96) (w 0x15bc41382b88213 0xecc0938039131a 0xd3412d83450756 0xbc408480b7016a)) (q (w 0xce4136878504a2 0x148c2aa832d052e 0x1e3c2e187c50b96 0xae2128c4b90b82) (w 0x38c4b886c508da 0x224206bc0e101ae 0xeac4ae82b1084e 0x12e42e187970f8a))) (q (q (w 0x94406e856a81c3 0x186c074862484a3 0x2cc1d2867b128e 0x20241a280d10792) (w 0x9cc12d826d06a6 0x9443078925039a 0x1a0c2aa832d0672 0x1e3c2e187c50d4a)) (q (w 0x186a128c4b90b82 0x142410f86b101d2 0xf2405983a5128e 0xd4c404834501a2) (w 0x734139825b04da 0x15541968339124a 0x1e3c2e187c504a2 0x13720e6c4b90b82)))) (q (q (q (w 0x13a40e481d50e0a 0x2012158c32d0916 0x12fc455897d1152 0x184421484890a8e) (w 0x18342d880e10012 0x1864179849b0b86 0x1e3c2aa82510562 0xce425c85c10f5a)) (q (w 0x20da0e6c297039a 0xa3c3cb87c51202 0x93c1f389f88563 0x38425f82f312fe) (w 0x155424d82970672 0x1e3c2e182510852 0x131c25c85c10f5a 0x9cc1218416869b))) (q (q (w 0x1d9424f809305ca 0xd3443a848b09d2 0x1e3c0e685fb071a 0xce41a184b90b82) (w 0x7361288555065a 0xac2121c8110ec9 0x7d2158c7970f8a 0x151c0a784af0006)) (q (w 0xac43ab82d30cd2 0x1e3c17984bf12fe 0x170c07085c10f5a 0x422001c3390972) (w 0x29e0fa80a70156 0x9b413987c90c81 0x109440480b701ae 0x1eb43c782f3095e))))))) (q (q (q (q (q (q (w 0x1c7c1f383390b62 0x12e42e184bf0b82 0x3842a380a68157 0x1eb43c782f3052e) (w 0x170c2d883390b82 0x8b450540a78972 0x11ac36e86c3125a 0x93c38f80ab014e)) (q (w 0x170c2d8842905e6 0x12e42e087ad0f1e 0xce414b84c701c2 0x16c412783e70c86) (w 0xa5c19c80e105e6 0x10a42aa832d0936 0x1e3c2e181cd04a2 0x131c25c85c10f5a))) (q (q (w 0x1bdc00140a7869a 0x155424d8297014e 0xe0e682510852 0xf243b688190db1) (w 0x13a40d888e109ba 0x1554196875f0916 0x944001852f039a 0x1db40ae8784814f)) (q (w 0x13a447084dd0792 0x1e3c0e685550916 0xc29784b90b82 0xf942b240ab84a2) (w 0x22f413687850072 0x10a44f5865b01a2 0x17043c785cb0a46 0x69436587730972)))) (q (q (q (w 0x38443a8251039a 0x16c414b85550936 0x170c05380030156 0x18a41f640d78972) (w 0x1b940718819029a 0x1e3c0e683390802 0x38438687730b82 0x16c414b85550936)) (q (w 0x12e42e180a70006 0x29c50586ca814f 0x944055887501ae 0x55c50840ab8006) (w 0x29c0f481750d96 0xc128855510ea 0x13a40d840038156 0x94405580030916))) (q (q (w 0x159a001c555065a 0x19d40d8831d064e 0x67427484c70916 0x122c27040a793fa) (w 0x29c1a7868913fa 0x4bc4aa40a78006 0xc226864701d2 0x2ac48f86508157)) (q (w 0xfe414880030da2 0x29c001834f0792 0x29c38089fc814f 0x29e00185970006) (w 0x17043d681890d0d 0xc05386850972 0xae41ee81c68007 0x2632053c4c30b6e))))) (q (q (q (q (w 0x2ae086810b01be 0x3aa06bc30b0759 0x16743e28345004e 0xce444e87c7008a) (w 0x12fc4394045875e 0x3bc07985b48213 0x53e1448354825f 0x5320cec4311295)) (q (w 0x696218842f048e 0x13020e3c71b0a09 0x5d437384e709d6 0x7361c582e10436) (w 0x30a0fac1e11051 0xb7c44a40c380f6 0x543ff4247854a 0x9fc12e8478849f))) (q (q (w 0x158c3b1826d0862 0x1622072c33901ca 0x1282128c9711126 0x22d212ec0c9017e) (w 0x3bc434427f893a 0x5e435c428986f2 0x11ca0bcc6b90962 0x26344b880570082)) (q (w 0x9444d44041816e 0x7040e28041068e 0x151c3f488c90496 0xf2c1e883390572) (w 0xd1413186be8083 0x1ae435d8339132a 0x99c22b899080af 0x16440a48184838b)))) (q (q (q (w 0x1df436081c500ca 0xe6c25c85770d92 0x167c08e878f0b8a 0x8d40e0859d0b36) (w 0x8dc12584050d96 0x14f446485250172 0x17e415085690a56 0x148c2998473131a)) (q (w 0x15c35986c30abe 0xd1c05b80b5068a 0x2e635d86b90672 0x1b1c0e3845705a9) (w 0x11c44b886c111c6 0xf2c36486cb0572 0x12e41e483d307a2 0x164c2d385cb113a))) (q (q (w 0x15c35986c30172 0xce41a380b7016a 0x41a05cc6b90d76 0xf2c1a882b9131a) (w 0x11cc44e804107a2 0x1f142af85230b3a 0x1ae402b80b90b12 0x10635d86b30d86)) (q (w 0x15e083805d0219 0x198202ec3b90d71 0xf441e582b90e1e 0x173c31f40b992da) (w 0x17404289d2823b 0xb9c23f41498d6e 0xf4c4d34185836e 0x1f744358336836f)))))) (q (q (q (q (q (w 0x52442c41c189d2 0x1e4a0a4c6b90d6e 0x231c0018149052e 0xfcc1fc840f0d76) (w 0x1cc36483f70822 0x1c044f841498d7a 0x71e03986c9038b 0x1061a183af0081)) (q (w 0xe941d780c70d71 0x11dc271870e818f 0xe1402086bc846b 0x12dc35b837b0716) (w 0x5e61d7817884a3 0x18fa131c0ff0a95 0x98c36582918baa 0x98e35884510d82))) (q (q (w 0x271a158c3d30f45 0x10441d42d393c6 0x5fc113826305a6 0x1f6a020c103069e) (w 0x69e0718841034e 0x234a131c35f0c7d 0x14fc15080b9006e 0x15bc49442d38a72)) (q (w 0x76c0b381650496 0x2d405b81a705a6 0xce4022884307a2 0x1160718847075e) (w 0x5943e784fd0171 0x76c125854f0aba 0x1140f8416581c6 0x148c26887630042)))) (q (q (q (w 0x2e42d3859f0a0e 0x38c02085390a7e 0x1b0c35986b102ca 0x2e6071897a808b) (w 0xdc01c87db0175 0x14071810b020e 0xfc42d40058002 0x1e443c7820303fe)) (q (w 0x66428c80050a36 0x38c05c824b03b6 0x14b4218816a800b 0x12b40ed83570a72) (w 0x157410181ff0496 0x146c29087910f1e 0x9dc0b540378d86 0x14e4287852d00ce))) (q (q (w 0xef201cc1e103b6 0x12ac4bf86690536 0x7fc33e82f10542 0xe843e287970ec6) (w 0x92c2ab85590f22 0x41c08586b30072 0x1b0c00280370042 0xe635880e30082)) (q (w 0x1e443c7885b03fd 0x1f944188762807f 0x14b4150806702d6 0x7840ed85390a1e) (w 0xe401f85570496 0xdc010810b0d66 0x38c02086c3000a 0x17e441d40398d62))))) (q (q (q (q (w 0xe42a781db0a7a 0x1401b81070d66 0x1ac407180410d86 0xde4f18692800b) (w 0x17f400284e705c2 0x77c2ff403980e6 0x19c28f86a880cf 0x1cc2fe86b700ca)) (q (w 0x2ee3e8863e80cf 0xe40b2c6cb097e 0x1ae419c80670716 0xe603985fd0962) (w 0x1f2421d82fd0399 0x5d435f84550d6e 0x5ae42f86c080cf 0x1401c869300ce))) (q (q (w 0x1ac2002c0730bfa 0x1403380399366 0x259a002c03702d6 0x1f6c283842d0bca) (w 0x38c19c81a50406 0x263412f40678466 0x151c2d6846704f2 0x141c4bf85e5014e)) (q (w 0x66625f854d0aa2 0x664101815f087d 0x38c0bf86b304e6 0x1e8c1ee83e30466) (w 0x1ac425f80670d82 0x259a0ccc4b70d86 0x25fc2f180a712ca 0xd5c3ed858d105e)))) (q (q (q (w 0x8cc1f180670332 0x1435984bf0f46 0x1b0c25886b90672 0x1ac403985fd01c6) (w 0x1b2c002899080cf 0x17e44d740a780ce 0x7cc29c853d0542 0x5a40b3842b095e)) (q (w 0x26cc0ff41998f8a 0x1b0416d81990956 0x16342838523014e 0xce4359814d0b26) (w 0x38c36184b10d72 0x29e35880730bfa 0x24c0a6c18b124d 0x271c1c5832d10fa))) (q (q (w 0x100421482770c06 0x12c400286c709d6 0x3fc360409384e6 0x29c00286c70126) (w 0x22c2033c0670d96 0x15844e386bf0056 0xd3c20080670436 0x19e00286c709d6)) (q (w 0x1ae425f83390175 0x17f407f84b10d96 0x24e00286c700e6 0x18fc06e879f1179) (w 0x19425886b90672 0x19c34980730bfa 0x19604982970c06 0xa5416f83b70031)))))))))) (q (q (q (w 0x136c12382b70c46 0x1844004093882e 0x164c1df8523083e 0xfcc4438355118e) (w 0x18fc06e80930792 0xcb41a780ff0246 0x13ac34985fd04a2 0x19c1dc86b90672)) (q (w 0x12dc00286c700e6 0xce40b280650d6e 0x17f425b83b90d72 0xbf43b2400580e6) (w 0x231c275837706ca 0x13ac1f88417076e 0x188c00286bb06ee 0xb940a685ea80c3))) (q (q (w 0x257408f406585be 0x249c29e84750a4e 0x35409981d5037a 0x141c29487970496) (w 0x36c2f285df0abe 0x1b2c31f82390aa6 0x19420b83c907ee 0xddc03985fd0d86)) (w 0x12c435c806109d6 0x1aec3d4821b0d62 0x65800a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,123703179010133),(2,136904298627159),(3,1491011),(4,548888),(5,3099350253504691224580),(9,119860593524869),(10,68010268680581851062206621),(12,119860593524871),(14,119860593524883),(15,85771705958532),(16,153933305790469),(17,6896712543703496560642099014475796),(20,101167217582213),(21,9187518997882446733481),(22,7416419872882549883013),(23,7969948313477736210568),(26,262470492148165809933201719345),(27,12080971889),(28,12215287871),(29,1261048030455603207),(30,319768769226514436),(31,15237402456538739040278),(32,9187298302801423441945),(33,999917878961578119),(34,616549152330248669152697368601),(36,13825794191),(38,569517707998462830522475511944),(39,127004734316679),(43,123622995624126564679229460),(46,12080578644),(47,14647043593583743614985),(48,9187564039926571434164),(49,9150485859658302169097),(50,75264524615078472987345065),(53,8523332621290379026567),(57,136904298627225),(59,972890232943943813),(67,8620687650057408584839783952547844),(68,8301940153461960220805),(71,1008872843427373104),(82,14832771252),(85,123622995615119366364012552),(92,1445703312832929799),(97,65289410570969868984828037),(99,60755754370046265031139421),(101,69827109306423),(103,7969930299079092674713),(105,14647012049144898576388),(106,1396149973036507155),(107,1585320400853246025),(112,4464616519029595217992),(114,31243389046602041788113370570550386203293647175699),(115,391830211555139588),(117,3210030736638981873668),(126,963853893275656326),(127,140204444623079),(128,1445725305682976790),(132,1711437684973281372),(142,1860085608660787255),(145,140203907621071),(147,66522131382280),(148,720662262176702604),(151,8265109703064537825376),(159,1085491219885858996),(163,465523892125557326400555437718122614956036),(164,77077913335477821647298656),(165,1335320),(167,465523892287816603229916375061740881362950),(168,9408852905719019888797),(170,77379554463065165572317329),(174,100061396803607),(181,15436513393),(182,10847144912193109417990),(188,118209580376157),(189,1035923583082487942),(190,1035927981732978822),(192,833264897378680945),(194,1941645),(195,72845344589573134576918664),(196,210015244443679),(203,217728804421678),(206,3813849393540797158159399038710991291710324740),(208,9408911456361258516642),(213,1153054011731583152),(214,102266259734690),(216,1153054011731607725),(219,1720444883154165807),(221,11437260579116744581167),(222,1396146124343336982),(224,77077913344504815601221792),(226,9408924968812025380985),(227,9408924968812025381017),(228,9408924972110761820336),(231,1144045712428351662),(232,1144046262251274438),(233,1144046262788145343),(246,13909236883231651323929),(247,1531274456680013892),(250,1441221707330674705),(253,981901280825409620),(258,810701265415364663),(260,1720444884026662943),(267,136901613240344),(270,131953475772517),(273,123707139039385),(276,4685720713594532995080),(282,1010273924179175291839989817410),(283,175930383654953),(288,1121500773169283126),(289,1153054011731607749),(292,1116962534630105180),(294,11879260222),(295,37389040616189916651943964324111057053),(297,1540300898059345987),(298,1040449724912705683),(299,887298196832829572),(300,896305396087570564),(302,60150848751905175040630933),(304,62870636635070971340005509),(305,810701265079803929),(307,11953940561512800755716),(310,544983389372465174),(311,116561655931012),(312,116561924366468),(314,436896997912944662),(318,262474421489161483201370275844),(319,8892371093253453848753),(324,1148541614467260563),(326,127008022798471),(327,63145226066664562002598953200854335560),(328,98964570038327),(329,1035941177416278150),(334,1585320401322975301),(335,118211795648633),(336,1787965337157812228),(337,69293757928318546365356075665162952726),(339,534854177714488233604045406340),(344,572010484828921881),(345,277313379838496069447845986308),(347,72241804197143180798927044),(348,15053020595190753755202),(350,923326993851793540),(352,932334193106534532),(354,14021056786419528933453),(355,986377388634980484),(356,119860593524899),(359,193520556818509),(363,1013429776953188485),(364,972890232944377992),(366,1040455223679312073),(368,1153058408301519017),(373,1062268010808539364670174339093),(375,33551602609418087808122926),(379,1585366031391219797),(380,69823399088010775026008198),(384,127008090284239),(390,1585329197751640141),(394,508960090381336593),(395,2271892346101135253292025345753104),(397,1085487370991116421),(399,9408961005855583166665),(400,8855450585157538005193),(405,981897982155882520),(410,175933941489791),(411,9445746397715736461472),(414,66524144853014),(415,1540282755714834454),(416,1540282755445891091),(420,968375087236694163),(429,76775312954719132145557576),(430,972895730301067411),(439,131954818580601),(447,968372886200049796),(450,977380083239649352),(455,436900846740611092),(459,93695846661227923003334678),(460,1585320401323089951),(462,126455917715557),(463,8486502191785355886792),(467,1585320401255964703),(474,1013431426489106612),(477,109961162588184),(480,14430150836),(481,38386973855480030219722774),(483,9408812373322575020182),(495,1540281106178498585),(501,2150173131189928875084353894891550),(503,2555846082063747991168796903096350),(504,1013432526134935732),(506,792313664997628419433094840351),(511,9371954914522669097110),(525,68010268698602297355378833),(529,131951194325124),(539,9150553435095270719608),(544,124830113842983000930181145),(559,1585320400450560031),(560,7181353014),(561,77077913330977522031362210),(564,4169455102501000331310),(572,465557787682868470582723969438175038078995),(574,1639371844329701452),(575,15906472108),(577,572019281995743280),(585,83021248274440),(586,9445881515601102094542),(587,1148541614534877382),(588,1013428127551529110),(596,124830114095224165166227543),(605,1157562006184059030),(612,93696436993080272397582358),(613,175929444196399),(617,117655865270358),(620,77077544364577448055324822),(625,208914457829467),(632,178283314408939000453610389508),(633,11437553313091718209561),(634,13423247528),(635,12080971849),(636,26106216494),(637,1823994134176776196),(639,4685972950911753486402),(640,12819284141),(641,109956867596293),(642,1585329197751697481),(643,3547447),(645,815204864639705113),(646,1008926177124515936),(648,3318029),(649,1860056471401062422),(650,65289927187903518518485139),(651,871541827770201218354082496558),(655,3449113),(656,3514649),(657,3547417),(659,3318043),(660,3547423),(663,15503483006),(664,3350823),(665,3547433),(666,126045163959112652959432722),(667,1040453574210543817),(668,26575978542),(669,140204444123209),(670,27112849454),(671,27448393774),(672,4132548081012563050512),(673,5387052824444715343895),(675,14942340130748496445506),(676,3252549),(679,279253416688271382),(681,210015244501047),(687,3547457),(693,15436029982),(694,117661166936150),(696,98964570120287),(697,80273342496868),(698,900800198816596040),(699,14610298737421724516418),(700,954843394345042004),(701,1143994578694602878),(702,572024230267830320),(703,25502244956),(705,69521204589656107308613785),(706,131953475756105),(707,123709488226505),(709,72845455238512379174199438),(711,3449175),(714,963850593599782998),(715,16107765881),(716,819735405523927094),(721,9408961006402317918249),(722,1035908187637710950),(724,684627416702812184),(725,3449191),(728,229254953082957),(729,2271904730338006202848682145497134),(730,1008886589873487968),(732,98965845491844),(733,77380144799410671112659097),(734,8892371098750474723463),(735,13422764073),(739,9408956494009484279928),(742,8855419053362740609158),(743,1860039978256883743),(744,1148550411634614487),(745,572010484829167686),(746,69824827285535),(747,16107765940),(748,972895730502393991),(749,3137857),(750,9408852910117402280116),(755,123705863905296),(757,8892344072204908527752),(763,8191345273908451582099),(764,14942245541958624911366),(765,92369178271768),(768,9187518998432538239112),(770,1720498211481452631),(775,126454038732824),(777,436900846740611094),(782,1153061707440644286),(783,126456051998774),(787,572023678968258585),(796,1720444884026662999),(797,1080963426908545158),(802,80273342496798),(809,4685689184548448026632),(810,98961885175831),(814,1531277205459083284),(818,999917328266616985),(821,16107602041),(822,8892344063958235422856),(823,131953610137654),(824,1013430327178879111),(826,1148550411634614491),(827,127007083225174),(831,193520556679241),(832,4685864854623212527638),(833,15436029993),(835,13422764062),(836,1148522920622260345),(837,7711549740569017942071),(839,9150490359409638965264),(840,1745059),(842,101715093667880),(844,13422764145),(845,13423149177),(850,15436415097),(853,16107503737),(858,109963377582134),(870,572004984183578641),(871,116561655308372),(879,8892371098751414640836),(880,131955623403604),(883,1040435979876753577),(884,16108011641),(886,13423247481),(888,824257698124193924),(890,130857387352233),(892,1148550411634270377),(894,1116958681976741911),(895,968375087236718727),(897,14647012062339038109700),(899,1720444883154198590),(901,1116972980930379896),(903,123314603042287727034376258),(904,1261054626988498963),(905,819738705199775877),(910,217710416355359),(920,4686022487209388245047),(927,208914457788467),(932,126458870571104),(934,193520556679185),(935,1080987063992189001),(940,77380144799411770624311449),(946,1153054011731607756),(949,1589821251701121029),(950,1148522920622260386),(952,9408668240540165488790),(956,65289410679057909577621637),(959,2892057),(960,210015244501054),(961,123709890863284),(962,1540282755446382614),(963,963855542610223238),(964,3579091732646768853000),(965,65289410579971019784634500),(966,1148536666665377990),(967,3383639),(968,3383607),(970,4685909894468985085983),(971,3416445),(972,549498534677430364),(973,923346236043640980),(974,3210116313280386637844),(978,9150274186628532469809),(979,1540282755446104086),(980,1121528813467656376),(981,74960817064825511073480744),(982,3383679),(983,534855084335047944535723548819),(984,972895730300788883),(985,9150404785519161172053),(986,1144045712428294318),(987,977347096280104984),(988,11437553349376742924335),(989,1013430327178879126),(990,1148554810352140472),(991,51510161002300497362832223033606201393),(992,101715094208552),(993,1153061708514517182),(994,3416405),(996,127006882062505),(997,1040449724912951465),(998,45942944668496099384033304),(999,3514721),(1001,279249566853939220),(1002,1040450275608436886),(1003,1540278906014343187),(1004,1720444884831944759),(1005,26297272838396777641328665),(1007,10469974119),(1008,504464188006580270),(1009,9408924972110761762992),(1011,2891897),(1012,3911115110478942584878),(1013,77380144799411771899814089),(1014,13422755912),(1015,7933005284632488460420),(1016,74958086838606862133903385),(1017,21476401329),(1018,23689936944),(1019,977365239832690760),(1020,83571004809240),(1021,131951596871704),(1022,1071983718196240553),(1023,8043748802220925706402),(1025,1148554809278390455),(1026,8120680496),(1027,544986138151632964),(1029,16643924009),(1030,1396163716931960863),(1031,1121528813467541688),(1033,1040432681274646678),(1035,101166009729078),(1037,175930383663135),(1038,3449143),(1039,1724912745834553363),(1040,1531277205727518788),(1044,175930383720496),(1045,4686022487209388245054),(1047,3514711),(1050,1720444883154165815),(1051,208915732987996),(1052,9445818464106471563440),(1053,16711581780),(1054,1720444882952634419),(1055,9445881505702342918306),(1057,3394583760612538630164),(1060,16107118633),(1061,193529012559964),(1062,1261038134985170951),(1063,12080635967),(1065,1396146123605008409),(1066,68010268698602296885616785),(1067,8228058558139405246489),(1074,98967321714761),(1075,4685968442362444505105),(1076,1148541614534877334),(1079,1153058407294771353),(1080,72846082459336082153635976),(1081,1711434936194211932),(1085,16107601993),(1087,69827108929567),(1088,93701196901639459355156502),(1092,1585336894333083733),(1093,222108462866487),(1094,27808430076882417189330964),(1095,136347495424055),(1098,7969948317326429987014),(1099,1148536666665377993),(1101,14094433995623429316702),(1102,193520556818517),(1103,119996218156275477900419097),(1104,14130629332913430413334),(1106,193520556744784),(1107,1261054627659587589),(1108,1720444884831576111),(1110,1720444882952527919),(1111,828755251309903921),(1114,130857387614409),(1115,1148550411634532553),(1116,14094897809210108289103),(1117,108312969494662),(1119,9408956497308086419646),(1120,116561454145668),(1121,175925014814737),(1122,1153061708514443471),(1123,119860593524916),(1125,277331515939669833294834925634),(1126,109961364316184),(1127,8523368657784785150088),(1128,140203907670214),(1130,140203907670182),(1131,3911007006491806842884),(1132,175930383663151),(1133,117655865049129),(1134,981902380337037398),(1135,1445725307562344510),(1138,981897982156013608),(1139,210018801541207),(1141,7969930301278451204229),(1142,972891882211819653),(1144,7969948313477736104068),(1146,7932987261437885997188),(1147,4686022494356415168604),(1148,999917878961954963),(1149,1148540514956050612),(1151,833265443577184296),(1153,66526963810396),(1154,66526963794000),(1156,968375087236694169),(1157,1396146124410314777),(1158,7969822190145161552008),(1159,9408924974859943542960),(1161,1148538315999994054),(1162,2793593),(1163,945824577910272761031849132063),(1164,1585320401457192977),(1166,8486475169636828758150),(1168,7969822190145161560199),(1169,136905171460193),(1170,8892344063958369771673),(1171,9445818463006959935664),(1173,53332421566486),(1174,69827109437502),(1176,77380144799411771564171424),(1178,2809977),(1179,175926021529617),(1180,15237433991081509568537),(1181,36573917050357822917910550),(1182,12987264485961411256360),(1183,846844681832268992830538719254),(1185,819740354534367366),(1186,1013431426018992285),(1188,175925551824927),(1190,9408961006403728113817),(1191,66526963736643),(1192,72844643581776435227148424),(1193,6641264766282667540535),(1194,3375225),(1195,77380144799411771899830473),(1197,9371783759592135377046),(1200,1035941177416278159),(1201,186923084324932),(1203,1720444884832075831),(1205,1071983719270170824),(1209,1261048029516054545),(1211,127007083274375),(1212,1950088878576885785),(1214,222109872504895),(1215,1878068120661958733),(1216,10469974089),(1217,235851754487893),(1218,207264452165717),(1219,66528037232687),(1222,15089819494548301324294),(1227,132506654728358),(1228,9150598491985956544632),(1229,77078171598925696362324088),(1230,9150125545847375175735),(1232,828761848245624985),(1233,122112428730973285739954184),(1234,130881457555906122228359190),(1237,1013431426018943123),(1240,175929444253743),(1243,1153061708514517087),(1245,3911128625126249611310),(1247,9445818463005617758384),(1249,11843233081519421972505),(1250,1121523313090568342),(1252,136355548954697),(1253,123153423269929),(1254,131956428709984),(1255,139653412798585),(1256,98967321780325),(1257,12080971897),(1258,9408668240540165521570),(1259,633898145864694799482356285616),(1260,126455917617193),(1261,1117019159478968361),(1262,136354877866025),(1265,12080521257),(1268,1148538315932745878),(1270,126457260441721),(1271,12987327536356194443318),(1272,15436513401),(1273,12080439369),(1274,224857712050225),(1275,8120508446),(1277,15436374137),(1278,15436677241),(1279,8781690599669909995652),(1281,77077544224957611994587298),(1283,11437990184798850048038),(1286,13423108217),(1287,136347495751753),(1291,1335416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x840de803b0565 0x92c10180d512e6 0x36c2af85070a46 0xf242a9863f0bca) (w 0x8cc24d80730bfa 0xec3c184168077 0x111c36080ff0d96 0x1afc35880650d6e)) (q (w 0xddc0bf87a90436 0x18427580050d76 0x188a032c4f50077 0xddc49b85e902aa) (w 0x8e446f80050d76 0x19e25f83c90c7e 0xefc2dc80770281 0x19c19b841711f2))) (q (q (w 0x89c40185d90d96 0xec3498065101e 0x1aec1bb807300c2 0xe8a01dc4eb000a) (w 0x19c43d4821b1286 0x4fc27a83f10f76 0xec1968327014a 0x1435d837700e6)) (q (w 0x17a2030c87b0077 0x120c31181e102aa 0x8c4365835b0d82 0x1adc17086b1063e) (w 0x1435d837700c2 0xdc31f803b0d8e 0x14f201bc03b0d8e 0xec2eb40618bf2)))) (q (q (q (w 0xa5c1ad816a80cb 0x1435d803b0d8e 0x16032803709ce 0x1e642d384ab12f1) (w 0xe7201bc3af113a 0xc542f480830c02 0x1afc25886b9075e 0xee11880050d7a)) (q (w 0x18fa032c07d11d5 0xf643f4403b8076 0xd9447d81d080cf 0xe7424d82850602) (w 0xaba01dc6bf0076 0x11fc05284a70316 0x2bc13885010746 0x23ec1e384b109be))) (q (q (w 0x18fa039c4e50f7a 0xebc11980d10786 0x1435e83c10d72 0x24e1e4882a80ef) (w 0x1ae41d7807706d2 0x1b2c25f83c10466 0x1af433187ff00e6 0xec36381f9000a)) (q (w 0xffa039c2870b72 0x1cc00286cb00ee 0x2cc08d80b0814f 0x36c44685290266) (w 0x212c31f85a70462 0x1af41d783c906c6 0x61409440bb800a 0x20c0c58145094e))))) (q (q (q (q (w 0x2bc311879b055e 0x17f405d8369015a 0x139402e87bd10de 0x16e40398323014e) (w 0x1b1c00284b7050e 0xc8c4eb405d8076 0xd9447888fb0316 0x1ce27287bd0962)) (q (w 0x1f6435c89830bc5 0x29e25f83c10ae2 0x1af402e80730d96 0x17601d86c7000a) (w 0x1ae41d7868b11d9 0x1ce00286bd0782 0xebc11984bf0125 0x1435e83c10d72))) (q (q (w 0x1e5418180ce8127 0x894026863f0062 0xf0435c83af03f2 0x1cc14280050d7a) (w 0xda407d805d00fa 0x24c006800f03f2 0xc6c032403180ba 0x3ec1e3404d8026)) (q (w 0x21bc44b804d057e 0x3401886cb09ca 0xec363805d001e 0xf6c415403183f2) (w 0x1405386bc8077 0x65c44589b0809b 0x2d402c805f09f6 0x148c3cb81070216)))) (q (q (q (w 0x14142d3859d0abe 0x89407d891c80bb 0x7e443d80ff0f7a 0x3400780310d6e) (w 0x1af2026c04d0d96 0xea032c00502f2 0x12fc31f803b8472 0x12f427286cb00e7)) (q (w 0x86c03280050d7a 0x1ac435f84550d8e 0x1af2049c6b7009a 0x29e032800500e6) (w 0x29c36587bd0439 0x1afc10d87cb0d82 0x136049804d0d62 0x13fc29c833b0a69))) (q (q (w 0x131421a847b090e 0x177c2f087970b56 0x135c36584bf099e 0x12ec0af83c9045a) (w 0x3dc1a488f904e6 0x16e421080a306ba 0x1ae43e585d90d82 0x86c17084b10d7e)) (q (w 0x1acc36180310d62 0x1eba018c04d00ca 0x16e41ae88f905f6 0xc4026821b0dfe) (w 0x1394462839e809b 0xda403b86cb01fe 0x1154363804d0d62 0x1de01886b70d7e)))))) (q (q (q (q (q (w 0xc6018853b0d6d 0xc436584bf0e61 0x1ac400286bd00ca 0xc603b83c9009a) (w 0x7f439f844908f9 0x3fc2d786c102c6 0x77c0eb86c709f2 0x157c28387970496)) (q (w 0x1b0c20285a70b3a 0x1af4018869300ca 0xb2c31f8231000a 0x1af2026c3c911f6) (w 0x17f441d800510ae 0x1ac410b858280ef 0x115c36380ff009a 0xc434981030d7e))) (q (q (w 0x136018869300ee 0x13602680a70d95 0x1afc1b2828513b1 0x13602680310d26) (w 0x13da03bc9e30d8d 0xc602686b70062 0x5d427684d50481 0xac349404d8dea)) (q (w 0x144404385468127 0xc4428285a11116 0x844b9822f08d2 0xebc23c800a810f) (w 0x8402c80870762 0x147c40e81070216 0x9d435986c30b1e 0x1435e80e31256)))) (q (q (q (w 0x14141d88546810f 0xb82053c59f1116 0x1360fc821b009a 0x1af425882630d71) (w 0x2d601886bb000a 0x2ee11b85db036d 0x1ca06ec3431075 0x1ce35e86b9075e)) (q (w 0x254c35840fb800a 0x1b1c22186c1009a 0xebc07d86cb129a 0x89419c80050d7a) (w 0xc435d80b50bfa 0x2762026c6bf0d72 0x17f2094c6cb01fe 0x4ce25b80b50302))) (q (q (w 0x8120a2c3af03dd 0x85c00286bd018e 0x17f435b80310d76 0x20d409440c7816a) (w 0xce41a285810f5a 0x96c06e86b9075e 0x1435e86bf018e 0x17f43e080310d76)) (q (w 0x1b1c05a8217096e 0x1aea063c6230266 0x85c01880dd8522 0x168c3654129816a) (w 0x4cc36380c70252 0x12dc05a85fd0f82 0x17f44a68076818f 0x99401e4077816a))))) (q (q (q (q (w 0x163c1a283470f0a 0xebc19c85d30f8a 0x239c35c85df0bc2 0x1af41e980b50962) (w 0xc601886bb000a 0x31c35b80770d96 0x12c4026403d8d7e 0xf635b803d0d26)) (q (w 0xc436587bd0b09 0xc601e80c70d7e 0xf6018838901f5 0x1b2a015c02b0d61) (w 0xf635b803d0a76 0xa6402c87d70015 0x21c08380210216 0x24ac053858f0a3e))) (q (q (w 0x38c020804504ea 0x1af435986c303f2 0xac432400b800a 0x1adc07f86c70016) (w 0xd0c35d84290bfa 0x2e01880050726 0x2ec012816d1345 0x429882b100ae)) (q (w 0x15dc0a3805f0126 0x102418282b90a8e 0x14cc2c787cf0682 0x178c1d483b10a46) (w 0x18e447b85e50bc2 0xf4c35889230902 0x2c36584bf0562 0x1adc35986c30d76)))) (q (q (q (w 0x10a400286bd0bfa 0x166c3d6889a8003 0x1ae400286bd113a 0x1af401883730ae2) (w 0x2e00086cb000a 0x964e283610f91 0x17438184cb0a71 0x14142d3855f0ed6)) (q (w 0x1b1c43280250d62 0x19435c800b01fe 0x1acc361800106e6 0x1af42fe86b70062) (w 0x1ada000c03d000a 0x4005c6c113e6 0xe4413185fc8003 0xa5c1c280050d7a))) (q (q (w 0x41bd86bb096e 0x56401640018062 0x1204427892c800b 0x436486cb0dea) (w 0x9600086c913a6 0xae1e4884f0f01 0xb600089d30d91 0x1b22018c0bd0b71)) (q (w 0x22ba01ec0010dda 0x8b4093880500a6 0x1437885fd0dce 0x204c068803d1406) (w 0x9400086c90cc6 0x243c335400582ea 0x4364812d014a 0x6d40d98623007b))))))) (q (q (q (q (q (q (w 0x1b240938053031e 0x15415040418002 0x92c2f4871d008b 0x8402081d503ce) (w 0x12e42e5855f0a46 0x2b4057863f024e 0x9435986c301a2 0x7e434a85fd02ea)) (q (w 0x4364800502fe 0xcc27840418146 0xf408d81310132 0x41c0da81b30166) (w 0x14a40c786230042 0x172c02981d50a46 0x195425c8127100a 0xa5c0bf86b30d76))) (q (q (w 0xce11680010d92 0xcc01ec28509b1 0x28c02082110c7e 0x1a542fe8175004a) (w 0x160bf81f9000a 0x56403e89510cd5 0x67c00289770b72 0x436481750cc6)) (q (w 0x9cc1ac86ba800b 0x6843fe83c906c6 0x1db40ba821101a2 0x24d40128663000a) (w 0x9400086c90916 0x433586c8800b 0x23541b74005800a 0x5d400280010d92)))) (q (q (q (w 0x436489d1004a 0x19c44e40058d7e 0x27c2012c3a7058a 0x1600086c9000a) (w 0x2632019c7e71139 0x17c086810b01b2 0x117c38882b90aee 0x1ae2020c3a701ae)) (q (w 0xb44262404d853e 0x32a02bc3b10806 0x1ca02cc6bb07a6 0x1435880590782) (w 0x16600086c90d7a 0x17600089550d91 0x1af4002811d0d61 0x261435e405d80ba))) (q (q (w 0x17435d83c10d72 0x17e00086c90972 0x1fa406d81bd07e9 0x13435d406587de) (w 0x13600086c900ba 0x229417682f700c9 0x16435986c3058a 0x157c2fe805f00ba)) (q (w 0x1e5c3e285cb0a0e 0x12e42e487cf0b86 0x1b2435e86b1009a 0x18fa026c0050002) (w 0x1ae435986c3004a 0x1f3c2e187970f8a 0x1b1c4c384b90b92 0x1aec1e080050d62))))) (q (q (q (q (w 0x436486bd00ba 0x208419e87e8804b 0x33c1b4825b01a2 0xb435986c306fa) (w 0x1e5c3e282c50792 0x102c17683030b86 0x17243e786b9075e 0xf0400286b10972)) (q (w 0x1af402e86bb009a 0x19602f80010d92 0x17c1e482ff06d9 0x13402e86bb06fe) (w 0x12c0dc809480cf 0x231c1ca89e90fd2 0x2841bf808d00ce 0x4e40f5858b04c2))) (q (q (w 0x1adc18985e900fe 0x102c18182ed00ca 0x1f3c01283af058a 0x170c2e487c50f2e) (w 0x1acc36186230972 0x164365802d0d7a 0x1341e086b900be 0x4364805d0d76)) (q (w 0x941c181c0804b 0xfdc1bc83368097 0x12c35c80030d76 0x9427480010d92) (w 0x12c0a481c68097 0x92025c0250802 0xa2c4f6404d8446 0x436483670932)))) (q (q (q (w 0xefc1db88c707e2 0x1f8202cc623004a 0x80c1f081c30546 0x170428387ad0a26) (w 0x12e449685cb0b86 0xba431f805901a2 0x1acc1df83b7118e 0x1ac4119849b004a)) (q (w 0x188c00086c9000a 0x12c36583c10d72 0x230c22687e080b3 0x1e0417a85cb0abe) (w 0x24b425c85c10f5a 0xccc2f4863f0466 0x17043d6802b0832 0x1ac424d80250972))) (q (q (w 0x1b2c00086c9000a 0x30c018402b8096 0x10641b182870222 0x1adc1968925010a) (w 0x188c01280590056 0x1b2c00286b101ba 0x1aea015c04d0096 0xe0c1bc86b90006)) (q (w 0xc601280010d92 0xae018802b0059 0x24ea016c0050071 0xfdc0e2403181b6) (w 0xe600086c9004a 0xadc3f582690bb9 0xed4005832d0702 0xe435d80030d72)))))) (q (q (q (q (q (w 0x13a400086c90922 0x93441c4039804a 0x94274802d0016 0xe600086c90072) (w 0x121c24289bb106d 0xcb4251892d08ea 0x157c3cb83350016 0x1ae425c85cb0b86)) (q (w 0x9435986c30782 0x1435882330d82 0x436480390d96 0x7b428383968017) (w 0x38c25c892d0b96 0x1ac400086c90d76 0x1204496404b800a 0x1b2c119804b0016))) (q (q (w 0x1435886c10072 0xac2fe80010d92 0xbd43df88288017 0x157c28387ad0f02) (w 0x12e449685cb0b82 0x126c35886c30466 0x10a400086c9000a 0x93425240058016)) (q (w 0x19d4245813f005a 0x2c00286cb09d2 0x19ac01280010d92 0x1252000c0010d92) (w 0xdd412740058586 0x170426489388017 0x9607185cb0a0e 0x1ffa015c2ff12c1)))) (q (q (q (w 0xae17f802b0592 0x1c1c16782ef0811 0x1eb43e78209115a 0x8e440285c10b92) (w 0x1fa40ed88ca805b 0x12e1fd83688073 0x13607c80f70845 0x18b202cc3f7107d)) (q (w 0x7ea02ec62f0006 0xa9202fc8dd0006 0x3e407b88f504b2 0x1cec001872a80cb) (w 0x1ce175865c80cf 0x203bc7ad0c09 0x884000407f8966 0x24e0c48640810f))) (q (q (w 0x4a04ac50b0001 0x1f5204cc3bf076e 0xf2c19f406580ca 0x101c11887f48147) (w 0x29e0078712814b 0x962056c4b50001 0x23b204cc0991356 0x74c21e40b585ae)) (q (w 0x7400c85cc8177 0x30e194841a817b 0x235a063c0db0215 0x8dc06a884d114e) (w 0x1c2af85070a46 0x249a065c23303f2 0x1ed40e5819b08fe 0x33e19688950eca))))) (q (q (q (q (w 0x15da06bc3d51205 0x1c441ec8317008a 0x22744528041074e 0x36c08582c50042) (w 0x1e5c3e285cb0a46 0x12e42e487cf0b86 0x1314213828e808b 0xce43cb87c512fe)) (q (w 0x12ac0ce820081b3 0x394136802701b2 0x141c1d781450cba 0x1e3c2e187c50b96) (w 0x18206cc4b90b82 0x2d2030c16702d2 0xf6c01640b585ba 0x37603f86ac805b))) (q (q (w 0x8cc2e589a50b81 0xc6118803081cb 0x2062c0c50001 0x7dc00040f782ae) (w 0x336066800081f7 0x2060c0c10001 0x32400040bf817e 0x3fe10f80008193)) (q (w 0x2085c15b0001 0x854000410d8426 0xa60148000823b 0x2094c8ff0001) (w 0x268400041318a2a 0x4fe31d80008267 0xda2000c25d0001 0x1cca0a3c413082a)))) (q (q (q (w 0x1ecc3bd414980fe 0xbd41f5414d8e86 0x55625f84cd0f02 0x55e1ba8285092d) (w 0x233a0adc3190641 0xb74002416386ea 0xfdc20e893102b6 0x59627487c2800b)) (q (w 0x1dda0b5c4bf122d 0x2bc3cd416d8886 0x1cb4018864882f3 0x17431b41818dd6) (w 0x6661f487e08317 0x101418583cf0a8d 0x1fc3a1419b8816 0x67e01684b8833b))) (q (q (w 0x193208cc0c50231 0xea420241a18062 0xfa415c41a5879a 0x1f3c45241a787c2) (w 0xfd20d9c4b90b92 0x112c18b41b5806a 0x2634069812700aa 0xae42bb8023016e)) (q (w 0x170c3e285cb0a46 0xb3401140d38972 0x1f3c49e40238696 0x1a920dcc4b90b92) (w 0x1a9c0cf86af116e 0x70631e80dd0d2e 0x133c0e2c53f034d 0x17040df85b10f5a)))))))) (q (q (q (q (q (q (q (w 0x12e443f892d0b86 0x1a9c06e8239097e 0x2b434e86a30d2e 0x1e320e3c63d0d5e) (w 0xedc47281cb8ffe 0xfdc2748417077e 0x1a841ba832d038e 0x3720e0c65f0382)) (q (w 0x3720e0c1c10d56 0x3720e0c1c10d36 0x1a7c056869d0006 0xf4406c40dd8382) (w 0x17043c780eb0f0a 0x12e42e187c50cba 0xebc0dc86ac81b3 0x1a7c06e86a100fe))) (q (q (w 0x1884056869d0382 0x6e62ea865881bb 0x70622e828d01b9 0x7e422d84590f99) (w 0x67c30580030852 0x183c2fa86110012 0x2b430340098c1a 0x2152004c009038f)) (q (w 0x1be42fd41cd86ea 0x185400486190c1e 0x117c0cd40098ff2 0x7461d786d28337) (w 0x4d20e9c3af0291 0x179209ac3e90122 0x228426741d78a52 0x14fc45488d883b7)))) (q (q (q (w 0x12fc3a681a50572 0x17043d685cb0abe 0x79e25c85c90f9e 0x1e2a0cac19501b9) (w 0x260431541ef8cee 0x3bc079870a83e3 0x111c0e0876683e7 0x454023836a8383)) (q (w 0xc4c052404781e6 0x17c41e487210cb2 0x1a4021806f0f4a 0x10e023811d0dc6) (w 0x157c09c89370be1 0x8c444e85a70c6e 0x4441b483c90cb2 0x1b8c3e080f30086))) (q (q (w 0x10e0ce8047023a 0x10a023c0f310d1 0x1ccc0238751075e 0x1d72021c19d015a) (w 0x67402187f70382 0xd3c001814c8087 0x1a603680dc808f 0x7ba036c19101b9)) (q (w 0x2961be834f04aa 0x4463a384590e29 0x10ec139815f127d 0x141c24580e30872) (w 0x4e62e0878f0b96 0x6aa0a6c15f140d 0x1f820c8c4dd0fe6 0x12ac41e896705ea))))) (q (q (q (q (w 0x17c400185ec8357 0x11142b941c18bde 0x7de44f853883df 0x7ee393819f0c91) (w 0x27ea0fec4b104dd 0x95c1a782018cee 0x105c1fb81ce840b 0x81434684eb0486)) (q (w 0x68c13882bb05be 0x2b412b834f0cee 0x816211832d06ea 0x15d40fe84590e15) (w 0x95a0fec2050ae6 0xc50b42058d22 0x7f42ca82050af2 0x80412b41fd84ae))) (q (q (w 0x81603f870b04de 0x16d412d89150289 0x1fc385857903fa 0x8045064205840a) (w 0x1a32104c2570403 0x95c10482118962 0x52c12b4209840a 0x22e40d287e88427)) (q (w 0x14bc4fd8210834b 0x85625882048423 0x170422084a90ccd 0x27ec22d80dd0972) (w 0x84c10882150e16 0x95c2b982050412 0x15ca0fec1fd0b6a 0xcb40ad420588b2)))) (q (q (q (w 0x2664a2809882b7 0x14da061c3bf0185 0xdd4002420987fa 0x608e8000800b) (w 0x22fa02cc4e900b1 0x11ac2d9421180fe 0x7e440b87708427 0x7a60f480dc842b)) (q (w 0x3720acc15901b9 0x7ac06e40f781ee 0x7960f280dc83d7 0x372041c08301b9) (w 0x1e406e4085810a 0x1d603a80dc80f3 0x372038c07101b9 0x86406e410b8216))) (q (q (w 0x43608680dc842f 0x3720b7c16f01b9 0x5dc06e417182e2 0x5d60ba80dc82ef) (w 0x37203ec07d01b9 0x3fc06e417382e6 0x21e04380dc81ff 0x3720c6c18d01b9)) (q (w 0x63c06e41938326 0x5ee0bf817a81bb 0x5fe1ba815b0549 0xdf40c7c0850555) (w 0xf2406887888433 0x86e12c836506d6 0x8642d4849306d9 0xf240fe82590aea)))))) (q (q (q (q (q (w 0xdc42bc87e7113a 0xc0c15482a500a6 0xb1c0bf850d120a 0x9642ba82bd0582) (w 0xc0c10d421d83fa 0xdc415582a500a6 0x16a410e83af0af2 0x15d40bf850d0432)) (q (w 0xb1c15e825903fa 0x40c0a542198582 0x81610285748437 0x96446881ef0b49) (w 0xe1c0c741ef8846 0x86c0fe8259040a 0x63c22d8572831f 0x12fc01d8644831f))) (q (q (w 0x40c0a581ef0af6 0x116410c403b8b6a 0x63c01d805f80be 0x52c16082c7057a) (w 0x16d201dc5730206 0x15cc01d83af00be 0xb1c15e818f0af2 0x116c081814b0582)) (q (w 0x1fc385403b8ae6 0x86201dc03b00bf 0x15cc1a784590402 0x122c29789fe831f) (w 0x16a20f7c57b0846 0x150c02f803b024e 0x256a100c03b0b52 0x54c0d181a902a2)))) (q (q (q (w 0x1eec00f817f04b2 0x7f41ba812701a2 0x166402f803b0b52 0x11940c7401f8402) (w 0x7c2ba815180be 0x54e4548540803f 0xaba0bfc18f00bd 0x5442ba832d06ea)) (q (w 0x7c02981fd0846 0x80c0e181aa803f 0x2540bf415183fe 0x16a400f85b5069e) (w 0x20dc1f7417f8076 0x1cc0f7418f89c6 0x17042e487c50f5a 0x11142d284b90b86))) (q (q (w 0x16a400185b50ae6 0x5fc2ca805f0076 0xec05685788077 0x8cc0a8896680bf) (w 0x4f44384073897e 0x214036415183d6 0xcb40b1417f842e 0x81c0ac806c8347)) (q (w 0xf603e803d0d12 0x6b20acc2171211 0x64a0d4c1e903ca 0x21415641ab82ea) (w 0x45c078805e83fb 0x3b402f4201921a 0x8fc0bd420581e2 0x17c12a8349041a))))) (q (q (q (q (w 0x45403d808500de 0x484058406f81ea 0x4860ba81588163 0xabc02482e30139) (w 0xc9415d81eb0326 0x2760f581948093 0x170428387ad00e5 0x42c07d40738b96)) (q (w 0x1b20bdc0c902b3 0x17020bec19502fa 0x3b4107407780ee 0x1a6034807900be) (w 0x1fc3a880770971 0x81e0ba88d480ef 0x83a10dc1750875 0x5d43a4421d82ea))) (q (q (w 0x87c0348192843f 0x1a603f8751042e 0x1d440c980850221 0x141c0a680ff00fe) (w 0x1a436b84b90b96 0x281a034c07f0ea2 0x1d4425c85cb0a0e 0x1b5a0a6c15f00fe)) (q (w 0x1fc3a8814d043e 0x87e4a4864c829b 0x1d4c4ea808f0dad 0x75403f875100ee) (w 0x1a40f48679029a 0x116c3a8406981fe 0x2734034874700fe 0x272034c07f0ea2)))) (q (q (q (w 0xa4c4f4407580ea 0x23e1fd866501ea 0x265a04ec0f70319 0x7940e7414d82e2) (w 0x22d20b8c9bf093e 0x43c0be418d891a 0x9ac1e2808f06d2 0xa1c3f785eb1176)) (q (w 0xdd41fb81fd010a 0x23e09d8289065a 0x7400c801300bd 0x83a00cc31d0027) (w 0x76086817301f2 0xae2034c0690e6d 0x3dc09940f993ea 0x7e40038030821f))) (q (q (w 0x2dc1338962839f 0x7960e7864c816f 0x19220f4c07900bd 0x7a110c5c10b9e) (w 0x7e00d8011002e 0x10740fe8281011d 0x13a44ab8375065a 0x1114394408f87ee)) (q (w 0x1de410042238e56 0x89622287388403 0xea113c0670006 0x3cc077817d0216) (w 0x4017422f81fe 0x434042837d00de 0x3fc11781168003 0x34a037c08506fa))))))) (q (q (q (q (q (q (w 0xedc0054117874e 0x20c42a813d055a 0x2e1ba801f065e 0xefc1db81cb0025) (w 0x13a44ab8375003e 0x1d410c408387ee 0x43447c814101ee 0x7c1fb801d00b2)) (q (w 0x16609d8118803f 0x45203ac49b0dd1 0x3fc00080c5045e 0x52c307808506fa) (w 0x1ffc0fe411993fa 0x12c0a183310092 0x3fc000806f045e 0x4642f9808506fa))) (q (q (w 0x64fe814b0dd2 0x227417681170c81 0x1e5c3e782c5114a 0x12e42e185c90f8a) (w 0x118436b86db03a2 0x1c1a789fd052e 0x15ac3ab80448093 0x109c4b1404b8e92)) (q (w 0x229417683ef031e 0x1d841d78903008a 0x12c22285b10e92 0x17243e287970f9e) (w 0x1c02484b90b86 0x34a024c34f098e 0xe9c44e88a507b2 0x1f143cb87cf058a)))) (q (q (q (w 0x12e44a785c30b92 0x16c40da404b875e 0xbb42e585c30abe 0x6cc1d3889d0972) (w 0x12c37d87550fce 0x7e4230856b0e92 0x1d41a782970092 0xea000c00113fa)) (q (w 0x12600d8011002e 0x1e5c2bf80310ad5 0x183c30f84b90b86 0x141d2801f000e) (w 0x23c274808312ae 0xfdc02482970dd2 0x600089fd06ea 0x51432e802701b1))) (q (q (w 0x89439d400581c2 0x1f143cb857f000a 0x187c1d784b90b86 0x126c14b80070e92) (w 0x4340878214803f 0xec08581328097 0x43402580f101da 0x8ac0b987868077)) (q (w 0x1a243b884630416 0x8c05980fb01ee 0x227445283c905da 0x1f143cb87cf0afe) (w 0x172c2e185c90a46 0xebc01d860f0972 0x27f400f810d0e92 0x7e37480010092))))) (q (q (q (q (w 0x89c00f87df0c65 0x162000c2230002 0x7e1c6808501fe 0xee036805102f9) (w 0x1c52024c0490ce5 0x1a4305404b8e9e 0x82416c80bc80a3 0xa14042837d1226)) (q (w 0x6bc344820a80d3 0x21410b817f0326 0x134c3a0406f82ea 0xc000859702ae) (w 0x23e10d86b480eb 0x74105803d03dd 0x19bc08681750692 0xf600084c70b2e))) (q (q (w 0x122c10d88b70d69 0x201201ec001007a 0x151c055888b0136 0x7e400383090572) (w 0xc3c25c85cb0a46 0x152411a80b68137 0x65c29f80230fd2 0x22944c382c5060e)) (q (w 0x148c0fc80070ff6 0x17243e787c50b96 0x12e42e187970afe 0x11432b40ab875e) (w 0xa5c03480ab0c2a 0x170c3cb857f0b2e 0x7e400380010972 0x12c022c03d075e)))) (q (q (q (w 0x1a40d0860a8097 0x4022874b0096 0x11601e81f9000e 0xe429e873f0375) (w 0x25240cd845f058a 0x1c5c3278231074e 0x141c2af81f9000e 0x17243e787c50b96)) (q (w 0xebc25c85c30f2e 0xf6401a840a8073 0x191c44e83a71292 0x1c01c85b108b2) (w 0x1f3c2e5855f03f2 0xebc25c85c30b92 0x12e42e187970afe 0x11401e88b7075e))) (q (q (w 0x11445b81110002 0x1c407e40398002 0x1db407b806d01f6 0x5d4037820f0416) (w 0x28c06c403d821a 0x1974013804581d6 0x1d02013c739028a 0x1e5c2bf87c5000a)) (q (w 0x9c22983af0b86 0x1f143cb878f0afe 0xebc25c85c30b82 0xf4003866f052e) (w 0xe400080490b2e 0x122c0474027939a 0xebc4f7404b8002 0x12c01e86d50fce)))))) (q (q (q (q (q (w 0x9c01c80010092 0x140c14e80448097 0x7e400381450cba 0x1f3c2e0878f0f8a) (w 0x170c3cb857f0b92 0x1162b683af0972 0x192c40283a70069 0xf241768211045a)) (q (w 0x1ce42d889030816 0x17243e781f9000e 0x12e42e187970afe 0x12037c297075e) (w 0x15fc3e281f9000e 0xebc25c85c30f2e 0x12c022829700de 0x4013849b0072))) (q (q (w 0xf409c86d6800b 0x12e43a384590e2a 0x9c002873700a2 0x1600080490072) (w 0x157c0c8402780ea 0x4c25c84e90b96 0x9c24586750246 0x1b84002c0050002)) (q (w 0x22dc00286ce804f 0x27201cc001004e 0x82c11e876d0352 0x12e201ec10d02ea) (w 0x1b4c01c87250442 0x1240008027007a 0x1e9a022c0050e4e 0x141c3c781ff136e)))) (q (q (q (w 0x172c2e080e90462 0x11427484b90c92 0xf436980390e4a 0x140248001004e) (w 0x16fa002c8490003 0x40028683116e 0xebc06b88da804f 0x272c000802713ee)) (q (w 0x13a430e40278002 0x5940334039800a 0x14000844f0072 0xe6402822d004e) (w 0x174438c80830c65 0x9c002844f08ca 0x724033403d8002 0xf40e08333089e))) (q (q (w 0x1400084b703ba 0x16013803903aa 0x14000845b0e51 0x1607c89488003) (w 0x17a013c1e50dad 0x4600d8011002e 0x200bc74b004d 0x2a408f401b815a)) (q (w 0x11ac4b38460804f 0x1f3c020403988de 0xf62ad855d0a3e 0x1c82013c027026d) (w 0x27243904045941e 0x12e03c81f28093 0x1db2028c0110359 0x4403240678022))))) (q (q (q (q (w 0x4600887ee80cb 0x1f40ca88bb0bd5 0xa1405a406f80be 0x23e45b89dc80eb) (w 0x2764b9877f1231 0x14e44be848710cd 0x15402d82a109f6 0x28e223872080ab)) (q (w 0x12fc0ef88df0495 0x1d62054c3e70472 0x2ae09d85bb1336 0x1f603e807100bd) (w 0x82a05ac1b100cd 0x6c37240b782de 0x34e0cf864a817b 0x35e23586390e95))) (q (q (w 0x196a074c2530de5 0x6c3a940eb8036 0x66193801881db 0x58a078c01b0ee5) (w 0x3aa07cc2dd02b6 0x8dc0fb410f839e 0x45e00d87228223 0x17da08cc0010e69)) (q (w 0x21407c411f8132 0x4ce04281a281f3 0x84a027c177009d 0x75410f41378386) (w 0x5bc12240dd81ba 0x4e61a480b1041a 0x1ee03d825500bd 0x1ee03d80750149)))) (q (q (q (w 0xa141be80f306d5 0x1ee2de807a814b 0x3ae003803101d5 0x1e602f807902f9) (w 0x43a0a0c0110559 0x15140f141438ee6 0x26c4c685f90e1e 0x240c20583d70046)) (q (w 0x24ec3dc80df075e 0x8cc01c88291112 0x172c29185070abe 0x17043d685c30f8a) (w 0x8e25c85c90f9e 0xd44c681690a9d 0x8c41d3888d0572 0x101445282ed01b6))) (q (q (w 0x1e440de87e8806b 0xf41d3824b0a36 0xbb406d82310082 0x10633f8405114a) (w 0x149c04880270269 0x14fc29e89bb034e 0x9e1d583b31186 0x9a048c4e90155)) (q (w 0x9e1d9816b03ae 0x33406087ab0281 0x2ae066805e8137 0x3364dd83e90a25) (w 0x8a406381610a36 0x32c2f240df81b6 0xecc11980df02aa 0x47c02f40cb8756))))))))) (q (q (q (q (q (q (q (w 0x1844dd884281bf 0x11ac0aa411f82ce 0x4dc2794135925a 0x133c496813505ea) (w 0x157c0884135897e 0x44625c85cb0a46 0x1cca09bc0db0ca5 0x3b43a841198232)) (q (w 0x13ec02d810481db 0x147c06a853d00c2 0x156c0b381690f22 0x784125854f0aae) (w 0x1d0c000874480b7 0x4001875281ab 0x47c13d879c8283 0x47e071833900c2))) (q (q (w 0x4ec02c804b0225 0x12e07f8379018a 0x2b439681fb0e65 0x1bac0cf4113800e) (w 0x7e423080ad0c92 0x52c05687328297 0x2b439341138226 0x34c39b41138226)) (q (w 0xbe401780fa81a7 0x214052828501fe 0x1a1c2b5845b06fa 0x67c1a185f50c9e) (w 0x12e42e087ad0072 0xba052c0070226 0x45405f80c90022 0x372008c37d010a)))) (q (q (q (w 0x4bc101810b02be 0x3fc042801101a2 0xd0c22c845b0e2a 0x157c119860b0e8e) (w 0x1b5c25c85cb0a0e 0x1902017c113014a 0x1c01680950046 0x12e42e087ad0072)) (q (w 0x5e089802f002e 0x1e40ca827f119d 0x3cc07781f30216 0xdf407f80850022) (w 0xb60e982488047 0x1d44089802f8686 0x7642be4017802e 0x32402f40398fd2))) (q (q (w 0xdf40428115017e 0x1e600e810d01ea 0xc5a04ac12113fa 0xb140f3810908b2) (w 0x190c32783af114a 0x1f1401983db07ae 0x1f3c44485c30f2e 0x7e423084b90b92)) (q (w 0x1fa2019c0170226 0xf8425f85b11152 0x8e440d878107d2 0x170c37987470c9a) (w 0x17043d685cb0abe 0xcc0fc84610972 0x1d4200bc113002e 0x5e0898017005e))))) (q (q (q (q (w 0x1bbc3a1873d01a5 0x56402f4017802e 0x42c02f402f827e 0x29606080aa8067) (w 0x1ca200bc07f002d 0x6dc0d240ab815a 0x1f3c02b85c10f5a 0x170c3cb84bf0b92)) (q (w 0x3a406b83d30972 0x12e42e0878f0f5a 0x1fc056802d002e 0xb403b8016805b) (w 0xec0778032802f 0x7f40428011050e 0x3fc1bc80ad065a 0x10a422789fd0023))) (q (q (w 0x183403f875d03f2 0xb600b87390eb6 0x164098892103d1 0x18c409d80c50067) (w 0xee00b837901fe 0x16fc02bc37900f5 0xb43aa803b00b3 0x5c306807f0eba)) (q (w 0x193a016c7390eb6 0xc63ab86f70062 0x1ee4402402d805a 0x12e411985cb0a0e) (w 0x1de03f875c8077 0x113c03c402d805a 0x48203cc42913fa 0x1d7403c875500b2)))) (q (q (q (w 0x1d6c00b860d00fe 0x16639c802d0db2 0x7541e488f900dd 0x1eb411c887f0f02) (w 0x5c1ba84b90b82 0x1b64094864f003a 0x444327406f8e72 0x2b4394806f00f3)) (q (w 0x1d6c4fe87570dee 0x1ee2148059005a 0x8b44b981531009 0x83c105871701a2) (w 0x1d5c094817500de 0x1ec3aa84bf0eb6 0x172c2e087ad0a46 0xb436c80590972))) (q (q (w 0x1bdc056872900f2 0xb603b80590eae 0x16600b80030155 0x42016c077005a) (w 0x4ec01940118266 0x4422c83bb03e2 0xde407f802d03f2 0x4435a4033802e)) (q (w 0x4600b8033012a 0x5c2b6801f0315 0x460568011096e 0x5c31a801f0b2d) (w 0x46016845b0022 0x1f54057879b0be5 0xa1403e832b0f62 0x68c0c686df05ba)))))) (q (q (q (q (q (w 0x5c466860f06ea 0x116c00886150c12 0x15c3b34011805a 0xce22e84490fda) (w 0x1fc00b804b0c6d 0x5c03f80328097 0x1dda019c04b005a 0xce019804b80fe)) (q (w 0x674019807f0c2d 0xad43f040118022 0x16c43d6803b026a 0x172c2e185c10a0e) (w 0x5c20084b9125a 0x1c119802d0022 0x2b40c0403383f2 0x4401684450066))) (q (q (w 0xdd403a80648077 0x6643c04057865a 0x8e443f892d037e 0x19625c85c10f5a) (w 0x19432080570ad5 0xec0168445002e 0xec03286868077 0x1c9201dc02d088a)) (q (w 0xb42228033015a 0x7540d540338076 0x344093880500a6 0x5d4105822d041e) (w 0x116c39d806f821a 0x1b540168011088a 0x195a019c03b0066 0xcc016844500ca)))) (q (q (q (w 0x76c08d812c8067 0x5c44ab81850792 0x131c06782bb077e 0xcb41ba80ad097e) (w 0x5e41b5403b802e 0x68c36f87ab112a 0x26c0568075050a 0x5aa032c375065a)) (q (w 0x1eb403ac4c508f6 0x12fc28e851b0f2e 0x76c08d812a80ef 0x5c1e4840d0826) (w 0x1e5c2f2807480f3 0x146c3d6815280eb 0x12fc3e9810700f7 0x4c092812a80fb))) (q (q (w 0x128c247848d00a2 0x5440c381850116 0x4e09e81eb0666 0x12fc063807b0ca5) (w 0x1234251407b81b6 0x54400981851332 0x17a045c07b00a6 0x29408684370272)) (q (w 0x2940ac8095803a 0x2ae263810d003a 0x9c2ab87ad02d5 0xec03c800b0be2) (w 0xcb4032809b0ece 0x1c243b784bf06ea 0xecc37180db0476 0x9e00b80ad0e66))))) (q (q (q (q (w 0x4dc28d81d90199 0x1dbc2f8806312e6 0x2fe39080db0e12 0x1f402980b30025) (w 0x1d9c05f809700f6 0xb40138721088e 0x5c05687330ede 0xe9437180db0476)) (q (w 0x68c02980ca8027 0x117422487210ece 0x1dbc01684010026 0x5c05687330e12) (w 0x4401986590dc6 0x154c40f80548027 0x9c40538146804f 0xb2c27f803880ab))) (q (q (w 0x9c1f483e100aa 0xa1c14080990832 0x40c02982af055a 0x1e400b8375015a) (w 0x9e25f823b01b6 0x13cc2a6850700e9 0x17c4013810500c2 0xec03b80790016)) (q (w 0xcb4032809b0ece 0x1c243b784bf06ea 0x8ec00b80ad0e66 0x2e371865901b6) (w 0x7642d881c50a25 0x25cc329851d0a36 0x1c243b785f100c6 0x22a013c72101b6)))) (q (q (q (w 0x9c04b833303d6 0x111c44687670166 0x1ccc3b7800b0e42 0x196411d8017015a) (w 0x214a005c6e3005a 0x155c28389490306 0xf242a985130bca 0x1c843b383750a6e)) (q (w 0x4c005845d0892 0x1b8c06d802d002e 0x2e00880330cb2 0x112439080570ecd) (w 0xb400580ab08ba 0xcc31b8033002e 0x12c019819d00fe 0x2b4367400b8066))) (q (q (w 0x2b402e4011803e 0x5c0018011069e 0x4400181c68023 0x872001c00b002e) (w 0x111c3c2876701a2 0x7c2c780470fda 0xf9c0c486370bc2 0xb400b84c70cb2)) (q (w 0x1ccc005861701fe 0x7b2001c003015a 0x8cc01280730866 0x17043d6809301ca) (w 0x46005815d0972 0x4403784450ca1 0xc016800b0c4e 0x4e0dc800a8023))))))) (q (q (q (q (q (q (w 0x2b439983390fe1 0xc0088025897e 0xb422d80038016 0x4437180130023) (w 0x1edc04082008027 0x117430b811d0e42 0x1b342f886370bce 0x185c01680170802)) (q (w 0xc00986590016 0x9400540038022 0xe03f80030022 0x1d72005c4530c2d) (w 0xa008c0030896 0x1d52008c0110886 0x4e39c860d01f2 0x114c0ce80f90ecd))) (q (q (w 0x2c00b80130006 0x4400b80030026 0x1d72005c0031016 0x1fb2009c0030d32) (w 0xc009845308aa 0x1b62005c07f0016 0x2c00184530062 0xf2408081f48027)) (q (w 0xab406d85370d1e 0xb741ba815b0cb2 0x11543b38721050a 0x2c00180170886) (w 0x202c00986e30eba 0x2ec105400b8006 0x1ba42c38175050a 0xc24d8017098e)))) (q (q (q (w 0xc34c800b021a 0xba009c0031016 0x7431b8095001e 0xc24d84c7021a) (w 0x2c00980031016 0x114c3a1400b80fe 0x1fc00587390006 0xc22980590017)) (q (w 0x21c07f8616801f 0x19642ea800a8027 0x1fc00786e3001e 0x5600a82a6802f) (w 0x2b439986810015 0x82c116820f01a2 0x443b3810d02ea 0x3c32c8017001e))) (q (q (w 0x2c05480028023 0x1fc00786590022 0xc00d875e8007 0x6c30c400b8eba) (w 0xc07f8013001f 0x3e001800e8023 0x2a00bc1d51291 0x8c0b6401d888a)) (q (w 0x1d0c30b800b015a 0x7400580a3003a 0x3c405e80eb0047 0x1f3c01a40258006) (w 0xebc2a685510b62 0x9c0308852804f 0x19641d78231111a 0x46414b876f000e))))) (q (q (q (q (w 0x8c01286e3015a 0xaa013c0030016 0x73404f8015076e 0x22409e832f0186) (w 0x16c0ea85f10d1e 0x1dbc00382311292 0xfdc21480ad0232 0x8c37186fd06ea)) (q (w 0x9c07680830eee 0xc01287430ef6 0x242c1d2873e802b 0x17c43c88797039a) (w 0x5402d85570ab2 0x1ddc23b86590462 0x3b404183f70dfa 0x1dec3b78007004e))) (q (q (w 0x1b8c05681190e86 0xc0058023004a 0x9405180250c6e 0x267407640158016) (w 0x2b408c801d0dc6 0x18da011c003002a 0x185c011801f803e 0x8e00e8045003a)) (q (w 0x8438883df04f9 0x15442d88521105e 0x47c40687db0a9a 0x1c010c23101c6) (w 0x5405681190ede 0x74011800b0dc6 0x2e00e86590006 0x10a40568001139d)))) (q (q (q (w 0x8fc05b40158006 0x29407d401d821a 0x8a012c6370047 0x85410780f702e6) (w 0x3dc0364027821a 0x5cc038820b00ce 0x1d742238721021a 0xc00a800b0ef6)) (q (w 0x19c11580508057 0x17c01180af01ee 0x1dec00e80270056 0xc00a800b021a) (w 0x9200ec0150c6e 0x43400e800d0216 0x50a005c00b002a 0x43c008400d8006))) (q (q (w 0x23c2008c0030ee6 0x2141be828502f6 0x5422c8116802b 0x2c3b4800f015a) (w 0x1b9400887450ebe 0xc372800d0006 0xc0568118801b 0x201c13280d8801f)) (q (w 0x114c22c83af01c2 0x1dcc1a183390282 0x3400780030ebe 0x6c00180070dca) (w 0x5340588050801b 0x3ec0f9805f01ee 0x1d0c3bd804302f6 0xc30b80c50026)))))) (q (q (q (q (q (w 0x3e31b800b0ece 0x2c3b380690091 0x3c30b877b0e86 0x145a007c003001a) (w 0x148c2ae85a71186 0x25cc1e783d90a42 0x1502008c0db013a 0x169c4a48507037a)) (q (w 0x36c020803d0022 0x1c45b87210cb2 0x52424d86e30ede 0x3b405681d3001e) (w 0x1d0c00587670ba2 0x46001800d0ef6 0x4e18685b10b39 0x1e443cb888110e5))) (q (q (w 0xf6400285570ab2 0x36c01b83c9079e 0x4c32c83af08ee 0x1d743b7800709de) (w 0x10040a4877b0dc6 0x2b400680110eee 0x122002c003001e 0x1dec00280ed02ae)) (q (w 0x443a1800b0ece 0x522002c003001a 0x3437180ad133a 0x2143364007800a) (w 0x64091824312d6 0x1d9c24584e90cea 0x2c00387510ef6 0x3430b8005069e)))) (q (q (q (w 0x7c3a8400f8006 0x460068617000e 0x44390800f1391 0xf244e1400f801a) (w 0x223c3b284db0322 0x122c27486750032 0x1c3a8877b0ece 0x1400586e3001e)) (q (w 0x53a008c003001a 0x1e3c01f85b107be 0xce42ab85590172 0xa0c06f401381c6) (w 0x23042e382a900d6 0x4f404480a1011a 0x7842f8868f065e 0x1c84009894903aa))) (q (q (w 0x1d443b3877b0ede 0x2b40a48637000e 0x1ddc002875d0016 0x1964118800f0022) (w 0x2724001800d0dc6 0x1da2002c00d0022 0x812003c0030036 0x83c004800d82f6)) (q (w 0x26086800702ea 0x434085802900d9 0x1bc003400f82ea 0x1e002800b0012) (w 0x132004c10d0019 0x83c3bd8207001e 0xc086876702ea 0x3ec02780fc801b))))) (q (q (q (q (w 0x19c07b8009001a 0x5d4107820b0ef6 0x1c002810d0ece 0x1603f80030016) (w 0x462003c45b0ef5 0x2600180ad00fe 0x2e002807f1015 0xc00280070ebd)) (q (w 0x1ddc45b8766800f 0x1d743a1800b0892 0x1400380010e42 0x1174002400d815a) (w 0x241ea8612801f 0x1f140a2826501ce 0xf541cc838f0b3a 0xebc000875d0cb2))) (q (q (w 0x1d4400680ad0012 0x3605680070002 0x32005c00b0eed 0x1c000875d001e) (w 0x4047400d815a 0x400580ad000a 0x1c0008721015a 0x4005400f815a)) (q (w 0x2440c5400b815a 0x1f8a008c0ad0002 0x843b38013002e 0x1c84384875d0ede) (w 0x196405680090002 0x1c840088617111e 0x2b400086e301aa 0x2d2001c00b0006)))) (q (q (w 0x13a419681650916 0x3c001872113b6 0x3400380010eba 0x1c00580ad000a) (w 0x1c000875d08ba 0x3f8005015a 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h30 h32 h44 h52 h58 h59 h62 h64 h79 h114 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1365 u28 28) u59 59),Z2435,Z3926⟩,⟨Z185,Z1796,Z2806,Z4004⟩,⟨(R Z564 u79 79),(R u101 Z1998 101),Z3331,Z4092⟩,⟨Z995,Z2260,Z3707,Z995⟩⟩,⟨⟨(R u1 Z37 1),Z1435,(R u57 Z2490 57),(R Z3943 u14 14)⟩,⟨Z405,Z1849,(R Z2907 u116 116),Z4025⟩,⟨Z650,Z2048,Z3437,Z4111⟩,⟨(R u85 Z1064 85),(R u101 Z2317 101),Z3761,(R u85 Z1064 85)⟩⟩,⟨⟨Z113,(R (R Z1600 u79 79) u96 96),(R (R Z2645 u116 116) u123 123),(R Z3965 u79 79)⟩,⟨Z491,(R u101 Z1894 101),(R u62 (R u57 Z3111 57) 62),(R Z4043 u26 26)⟩,⟨(R (R Z824 u79 79) u96 96),(R u57 Z2080 57),Z3545,Z4129⟩,⟨(R u21 Z1140 21),(R Z2376 u126 126),Z3858,(R u21 Z1140 21)⟩⟩,⟨⟨Z158,Z1727,(R u52 Z2665 52),(R Z3983 u26 26)⟩,⟨Z521,(R u101 Z1937 101),(R Z3261 u125 125),Z4061⟩,⟨Z941,Z2205,Z3620,Z4148⟩,⟨(R u32 Z1202 32),Z2398,Z3883,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1384,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3930⟩,⟨Z284,Z1801,Z2829,Z4010⟩,⟨(R (R Z589 u28 28) u44 44),Z2020,Z3340,Z4097⟩,⟨Z1023,Z2265,Z3715,Z1023⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1487 85),Z2594,(R Z3948 u14 14)⟩,⟨(R u1 Z417 1),(R Z1867 u116 116),(R u57 Z2924 57),Z4029⟩,⟨(R Z718 u94 94),Z2052,Z3467,(R Z4116 u114 114)⟩,⟨(R u85 Z1069 85),(R u62 Z2332 62),Z3769,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 (R u30 Z1608 30) 32),(R u52 Z2651 52),(R Z3970 u79 79)⟩,⟨Z499,(R u101 (R Z1904 u69 69) 101),Z3231,(R Z4047 u26 26)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2141 u44 44) u58 58),Z3560,Z4134⟩,⟨(R u85 Z1156 85),Z2382,Z3863,(R u85 Z1156 85)⟩⟩,⟨⟨Z172,Z1749,(R u37 (R u21 Z2710 21) 37),Z3989⟩,⟨Z531,Z1958,Z3298,Z4080⟩,⟨Z956,(R (R Z2219 u105 105) u123 123),Z3641,Z4153⟩,⟨Z1221,Z2402,(R Z3901 u26 26),Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1393 u89 89) u123 123),Z2470,Z3934⟩,⟨Z309,Z1813,Z2840,Z4016⟩,⟨Z613,Z2028,Z3378,Z4103⟩,⟨(R Z1039 u116 116),Z2269,Z3722,(R Z1039 u116 116)⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1559 32),(R u52 Z2604 52),(R (R Z3953 u14 14) u114 114)⟩,⟨(R (R Z455 u89 89) u105 105),(R u37 Z1875 37),(R u122 (R u121 Z2975 121) 122),(R Z4034 u26 26)⟩,⟨(R Z745 u16 16),Z2056,Z3506,Z4120⟩,⟨(R u85 Z1106 85),(R u62 Z2343 62),Z3816,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u37 (R u1 Z1672 1) 37),(R u52 Z2657 52),(R Z3974 u79 79)⟩,⟨Z512,(R u37 Z1908 37),(R (R Z3236 u59 59) u64 64),Z4053⟩,⟨(R u85 (R u65 Z862 65) 85),Z2188,Z3578,Z4138⟩,⟨(R u85 Z1168 85),Z2387,Z3873,(R u85 Z1168 85)⟩⟩,⟨⟨Z177,(R Z1763 u114 114),(R u101 (R u85 Z2736 85) 101),Z3994⟩,⟨Z546,(R u37 Z1969 37),Z3317,Z4084⟩,⟨Z969,Z2251,Z3654,Z4157⟩,⟨(R Z1232 u96 96),Z2409,Z3915,(R Z1232 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1428,Z2483,Z3939⟩,⟨Z359,Z1822,Z2858,Z4021⟩,⟨Z617,Z2042,Z3417,Z4107⟩,⟨(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u29 29),(R u37 Z2287 37),Z3756,(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u29 29)⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1563 32),(R (R (R Z2641 u113 113) u116 116) u123 123),(R Z3961 u79 79)⟩,⟨(R (R Z480 u14 14) u26 26),(R u37 (R Z1888 u5 5) 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z4039 u26 26)⟩,⟨Z814,(R u57 Z2067 57),Z3521,(R Z4125 u114 114)⟩,⟨Z1129,Z2362,Z3830,Z1129⟩⟩,⟨⟨Z150,(R u101 (R u65 Z1698 65) 101),(R u52 Z2661 52),(R Z3978 u79 79)⟩,⟨Z517,(R u101 Z1932 101),Z3257,(R Z4057 u114 114)⟩,⟨Z921,(R (R Z2195 u44 44) u59 59),Z3615,(R Z4143 u114 114)⟩,⟨(R u32 Z1190 32),Z2391,Z3879,(R u32 Z1190 32)⟩⟩,⟨⟨Z181,Z1774,(R u62 Z2767 62),Z4000⟩,⟨Z558,(R u101 Z1986 101),Z3323,(R Z4088 u114 114)⟩,⟨Z983,Z2256,Z3668,Z4164⟩,⟨Z1341,Z2416,Z3921,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1366 u28 28) u59 59),(R (R Z2456 u44 44) u64 64),Z3927⟩,⟨Z186,Z1797,Z2811,Z4006⟩,⟨Z565,Z2011,Z3333,Z4093⟩,⟨(R u52 Z996 52),Z2262,Z3708,(R u52 Z996 52)⟩⟩,⟨⟨(R u1 Z39 1),Z1436,Z2511,(R (R Z3944 u14 14) u26 26)⟩,⟨Z406,Z1851,(R Z2908 u116 116),(R Z4026 u114 114)⟩,⟨Z651,Z2049,Z3439,Z4113⟩,⟨(R u85 Z1065 85),(R (R Z2325 u105 105) u125 125),Z3762,(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1602 u79 79) u96 96),(R u52 Z2648 52),(R Z3967 u79 79)⟩,⟨Z496,(R u101 Z1895 101),(R u57 Z3117 57),(R Z4044 u26 26)⟩,⟨(R (R Z827 u79 79) u96 96),Z2117,Z3547,Z4130⟩,⟨(R u21 Z1142 21),(R Z2378 u126 126),Z3859,(R u21 Z1142 21)⟩⟩,⟨⟨Z159,Z1729,(R u52 Z2666 52),(R Z3984 u26 26)⟩,⟨Z522,(R u101 Z1938 101),(R (R Z3263 u123 123) u125 125),Z4062⟩,⟨Z945,Z2214,Z3632,Z4149⟩,⟨(R Z1205 u22 22),Z2399,Z3885,(R Z1205 u22 22)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1389 u89 89) u123 123),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3931⟩,⟨Z287,Z1808,Z2837,Z4011⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z2022,Z3341,Z4098⟩,⟨Z1032,Z2266,Z3716,Z1032⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1496 u89 89) u94 94) u125 125),(R u52 Z2598 52),(R Z3949 u14 14)⟩,⟨(R u1 Z420 1),(R Z1868 u116 116),(R u57 Z2925 57),Z4030⟩,⟨(R Z720 u94 94),Z2053,Z3495,Z4117⟩,⟨(R u85 Z1073 85),(R u62 Z2335 62),Z3787,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z127 65),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u52 Z2652 52),(R Z3971 u79 79)⟩,⟨Z501,Z1905,(R (R Z3232 u59 59) u64 64),(R Z4049 u26 26)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2143 u44 44) u58 58),Z3572,Z4135⟩,⟨(R u85 Z1159 85),Z2383,Z3864,(R u85 Z1159 85)⟩⟩,⟨⟨Z174,Z1751,(R u37 (R u21 Z2716 21) 37),Z3990⟩,⟨Z532,(R u37 Z1959 37),Z3307,Z4081⟩,⟨Z959,(R (R Z2220 u105 105) u123 123),Z3645,Z4154⟩,⟨Z1227,Z2404,Z3904,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1422,Z2471,Z3935⟩,⟨(R Z323 u5 5),Z1814,Z2841,(R Z4017 u26 26)⟩,⟨Z614,Z2029,Z3384,Z4104⟩,⟨(R Z1040 u116 116),Z2271,Z3724,(R Z1040 u116 116)⟩⟩,⟨⟨(R u1 Z89 1),(R u32 Z1560 32),Z2613,(R Z3954 u14 14)⟩,⟨Z459,(R u37 Z1878 37),(R u122 (R u121 Z2976 121) 122),(R Z4036 u26 26)⟩,⟨(R Z747 u16 16),Z2057,Z3515,Z4121⟩,⟨(R u85 Z1108 85),(R u62 Z2346 62),Z3820,(R u85 Z1108 85)⟩⟩,⟨⟨Z141,(R u37 (R u1 Z1677 1) 37),(R u52 Z2658 52),(R Z3975 u79 79)⟩,⟨Z513,(R u37 Z1910 37),Z3245,Z4054⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z2191 u44 44) u59 59),Z3579,Z4140⟩,⟨(R u85 Z1170 85),Z2388,Z3874,(R u85 Z1170 85)⟩⟩,⟨⟨Z178,Z1765,(R u101 (R u85 Z2742 85) 101),Z3996⟩,⟨Z547,(R u37 Z1970 37),Z3318,Z4085⟩,⟨Z970,Z2252,Z3661,Z4160⟩,⟨(R u57 Z1251 57),Z2411,(R Z3918 u14 14),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1429,Z2484,(R (R Z3940 u14 14) u79 79)⟩,⟨Z372,(R u52 Z1828 52),Z2859,Z4022⟩,⟨Z618,Z2043,Z3432,Z4108⟩,⟨(R u85 Z1060 85),Z2299,Z3758,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1572,(R (R (R Z2642 u113 113) u116 116) u123 123),(R Z3962 u79 79)⟩,⟨(R (R Z484 u14 14) u26 26),(R u101 Z1889 101),(R u122 Z3091 122),(R Z4040 u26 26)⟩,⟨Z816,(R u57 Z2070 57),Z3522,Z4126⟩,⟨(R u21 Z1130 21),Z2366,Z3833,(R u21 Z1130 21)⟩⟩,⟨⟨Z152,Z1712,(R u52 Z2662 52),(R Z3980 u79 79)⟩,⟨Z518,(R u101 Z1933 101),(R (R Z3258 u123 123) u125 125),Z4058⟩,⟨Z923,(R Z2196 u59 59),Z3616,(R Z4144 u114 114)⟩,⟨(R u32 Z1191 32),Z2392,Z3880,(R u32 Z1191 32)⟩⟩,⟨⟨Z182,Z1782,(R u62 Z2770 62),(R Z4001 u114 114)⟩,⟨(R Z559 u79 79),(R u101 Z1995 101),Z3325,Z4089⟩,⟨Z985,Z2257,Z3670,Z4166⟩,⟨(R Z1362 u28 28),Z2420,Z3922,(R Z1362 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1372,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3928⟩,⟨Z187,Z1799,Z2823,Z4007⟩,⟨(R (R Z586 u16 16) u28 28),Z2016,Z3337,Z4095⟩,⟨(R Z1010 u28 28),Z2263,Z3710,(R Z1010 u28 28)⟩⟩,⟨⟨(R u1 Z43 1),Z1440,(R u52 Z2544 52),(R Z3945 u14 14)⟩,⟨(R u1 Z408 1),(R Z1865 u116 116),(R Z2910 u116 116),Z4027⟩,⟨Z654,Z2050,Z3445,Z4114⟩,⟨(R u85 Z1066 85),Z2329,Z3763,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1603 u79 79) u96 96),(R u52 Z2649 52),(R Z3968 u79 79)⟩,⟨Z497,(R u101 Z1896 101),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R Z4045 u26 26)⟩,⟨(R (R Z828 u79 79) u96 96),(R (R Z2138 u44 44) u58 58),Z3550,Z4132⟩,⟨(R u21 Z1143 21),(R Z2380 u126 126),Z3860,(R u21 Z1143 21)⟩⟩,⟨⟨Z161,Z1732,(R u52 Z2667 52),Z3985⟩,⟨Z528,(R u101 Z1939 101),Z3295,Z4064⟩,⟨Z953,(R (R Z2217 u105 105) u123 123),Z3635,Z4150⟩,⟨Z1215,Z2400,Z3886,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R Z1390 u89 89) u123 123),Z2464,(R Z3932 u114 114)⟩,⟨Z288,Z1811,Z2838,Z4012⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z2025,Z3351,Z4101⟩,⟨(R Z1037 u116 116),Z2267,Z3718,(R Z1037 u116 116)⟩⟩,⟨⟨(R u65 Z65 65),Z1553,(R u52 Z2600 52),(R Z3950 u14 14)⟩,⟨(R u65 Z434 65),(R Z1869 u116 116),(R u57 Z2928 57),Z4031⟩,⟨(R Z722 u94 94),Z2054,Z3501,Z4118⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2340,Z3799,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1659,(R u52 Z2655 52),(R Z3972 u79 79)⟩,⟨Z502,(R u37 Z1906 37),(R (R Z3233 u59 59) u64 64),Z4051⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z2165 u105 105),Z3574,Z4136⟩,⟨(R u85 Z1166 85),Z2385,Z3866,(R u85 Z1166 85)⟩⟩,⟨⟨Z175,Z1753,(R u37 (R u21 Z2719 21) 37),Z3991⟩,⟨Z541,(R u37 Z1960 37),(R (R Z3314 u96 96) u126 126),Z4082⟩,⟨Z962,(R (R Z2222 u105 105) u123 123),Z3649,Z4155⟩,⟨(R Z1229 u96 96),Z2406,Z3907,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1423,Z2480,Z3936⟩,⟨(R (R Z352 u69 69) u79 79),Z1817,Z2855,Z4018⟩,⟨Z615,Z2031,Z3412,Z4105⟩,⟨(R Z1041 u116 116),Z2276,Z3735,(R Z1041 u116 116)⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1561 32),(R Z2620 u59 59),(R Z3957 u14 14)⟩,⟨Z463,(R u37 Z1879 37),(R u122 (R u121 Z2982 121) 122),(R Z4037 u26 26)⟩,⟨(R Z748 u16 16),Z2058,Z3517,Z4123⟩,⟨(R u85 Z1109 85),Z2356,Z3823,(R u85 Z1109 85)⟩⟩,⟨⟨Z146,(R u37 (R u1 Z1678 1) 37),(R u52 Z2659 52),(R Z3976 u79 79)⟩,⟨Z515,(R u37 Z1911 37),Z3246,Z4055⟩,⟨(R (R Z908 u22 22) u26 26),(R (R Z2193 u44 44) u59 59),Z3613,(R Z4141 u114 114)⟩,⟨Z1182,Z2389,Z3875,Z1182⟩⟩,⟨⟨Z179,Z1770,Z2753,Z3997⟩,⟨Z548,(R u37 Z1972 37),Z3321,Z4086⟩,⟨Z971,Z2254,Z3663,Z4161⟩,⟨(R (R Z1256 u26 26) u29 29),Z2413,(R Z3919 u79 79),(R (R Z1256 u26 26) u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1430,Z2486,(R Z3941 u14 14)⟩,⟨Z402,(R u52 Z1830 52),Z2895,Z4023⟩,⟨(R (R (R Z639 u5 5) u14 14) u29 29),Z2045,Z3433,Z4109⟩,⟨(R u85 Z1061 85),(R u101 Z2304 101),Z3759,(R u85 Z1061 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1592,(R (R Z2643 u113 113) u116 116),(R Z3963 u79 79)⟩,⟨Z486,(R u101 Z1890 101),(R (R Z3103 u116 116) u123 123),(R Z4041 u26 26)⟩,⟨Z818,(R u57 Z2074 57),Z3524,Z4127⟩,⟨(R u21 Z1131 21),Z2368,Z3835,(R u21 Z1131 21)⟩⟩,⟨⟨Z155,Z1723,(R u52 Z2663 52),Z3981⟩,⟨Z519,(R u101 Z1934 101),(R (R Z3259 u123 123) u125 125),Z4059⟩,⟨(R Z934 u114 114),Z2201,Z3618,(R Z4145 u114 114)⟩,⟨(R u32 Z1199 32),Z2394,Z3881,(R u32 Z1199 32)⟩⟩,⟨⟨Z183,Z1785,(R Z2776 u22 22),(R Z4002 u114 114)⟩,⟨(R Z560 u79 79),(R u101 Z1996 101),Z3327,Z4090⟩,⟨Z988,Z2258,Z3675,Z988⟩,⟨(R (R Z1363 u28 28) u59 59),Z2425,(R Z3923 u26 26),(R (R Z1363 u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1373,(R (R Z2459 u16 16) u64 64),Z3929⟩,⟨(R (R (R Z268 u5 5) u14 14) u22 22),Z1800,Z2824,Z4008⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z2019,Z3339,Z4096⟩,⟨Z1020,Z2264,Z3713,Z1020⟩⟩,⟨⟨(R u1 Z44 1),(R Z1441 u96 96),(R u52 Z2553 52),(R Z3947 u14 14)⟩,⟨(R u1 Z414 1),Z1866,(R Z2911 u116 116),Z4028⟩,⟨(R (R Z666 u69 69) u79 79),Z2051,Z3447,Z4115⟩,⟨(R u85 Z1068 85),Z2330,Z3764,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1604 u79 79) u96 96),(R u52 Z2650 52),(R Z3969 u79 79)⟩,⟨Z498,(R u101 Z1898 101),Z3211,(R Z4046 u26 26)⟩,⟨Z830,(R (R Z2140 u44 44) u58 58),Z3557,(R Z4133 u114 114)⟩,⟨(R u21 Z1144 21),(R Z2381 u126 126),Z3861,(R u21 Z1144 21)⟩⟩,⟨⟨Z164,Z1735,(R u52 Z2672 52),Z3986⟩,⟨Z530,(R u101 Z1941 101),Z3296,Z4079⟩,⟨Z954,(R Z2218 u105 105),Z3639,Z4151⟩,⟨Z1220,Z2401,(R Z3896 u14 14),Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1391 u89 89) u123 123),Z2468,Z3933⟩,⟨Z291,Z1812,Z2839,Z4015⟩,⟨Z597,Z2026,Z3353,Z4102⟩,⟨(R Z1038 u116 116),Z2268,Z3719,(R Z1038 u116 116)⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1558 32),(R u52 Z2601 52),(R Z3951 u14 14)⟩,⟨(R u65 Z443 65),(R Z1870 u116 116),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4033⟩,⟨(R Z723 u94 94),Z2055,Z3505,Z4119⟩,⟨(R u85 Z1103 85),(R u62 Z2341 62),Z3810,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u37 (R u1 Z1666 1) 37),(R u52 Z2656 52),(R (R Z3973 u79 79) u114 114)⟩,⟨Z504,(R u37 Z1907 37),(R (R Z3234 u59 59) u64 64),Z4052⟩,⟨(R u21 (R u1 Z849 1) 21),Z2170,Z3575,Z4137⟩,⟨(R u85 Z1167 85),Z2386,Z3868,(R u85 Z1167 85)⟩⟩,⟨⟨Z176,(R Z1762 u114 114),(R u37 (R u21 Z2720 21) 37),Z3992⟩,⟨Z542,(R u37 Z1961 37),(R (R Z3316 u96 96) u126 126),Z4083⟩,⟨Z967,Z2250,Z3651,Z4156⟩,⟨(R Z1230 u96 96),Z2408,Z3908,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1424,Z2482,Z3937⟩,⟨Z353,Z1818,Z2856,Z4020⟩,⟨Z616,Z2034,Z3415,(R Z4106 u114 114)⟩,⟨(R u21 Z1052 21),(R u37 Z2278 37),Z3752,(R u21 Z1052 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1562 32),Z2639,(R Z3958 u14 14)⟩,⟨Z474,(R u37 Z1882 37),Z3052,(R Z4038 u26 26)⟩,⟨(R Z749 u16 16),Z2061,Z3519,Z4124⟩,⟨(R u85 Z1112 85),Z2359,Z3825,(R u85 Z1112 85)⟩⟩,⟨⟨Z149,(R u101 (R u65 Z1692 65) 101),(R u52 Z2660 52),(R Z3977 u79 79)⟩,⟨Z516,Z1931,Z3247,Z4056⟩,⟨Z920,(R (R Z2194 u44 44) u59 59),Z3614,(R Z4142 u114 114)⟩,⟨(R u32 Z1187 32),Z2390,Z3876,(R u32 Z1187 32)⟩⟩,⟨⟨Z180,Z1773,(R u62 Z2764 62),Z3998⟩,⟨Z554,(R u101 Z1985 101),Z3322,(R Z4087 u114 114)⟩,⟨Z972,Z2255,Z3665,Z4162⟩,⟨(R (R Z1335 u89 89) u94 94),Z2414,Z3920,(R (R Z1335 u89 89) u94 94)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1434,Z2487,(R Z3942 u14 14)⟩,⟨Z404,(R Z1840 u44 44),(R Z2906 u116 116),Z4024⟩,⟨(R (R (R Z643 u5 5) u14 14) u29 29),Z2046,Z3434,Z4110⟩,⟨(R u85 Z1062 85),(R u101 Z2311 101),Z3760,(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1597,(R (R (R Z2644 u113 113) u116 116) u123 123),(R (R Z3964 u26 26) u79 79)⟩,⟨Z488,(R u101 Z1891 101),(R u62 (R u57 Z3106 57) 62),(R (R Z4042 u26 26) u114 114)⟩,⟨Z821,(R u57 Z2076 57),Z3525,Z4128⟩,⟨(R u21 Z1133 21),Z2370,Z3854,(R u21 Z1133 21)⟩⟩,⟨⟨Z156,Z1726,(R u52 Z2664 52),Z3982⟩,⟨Z520,(R u101 Z1936 101),(R (R Z3260 u123 123) u125 125),Z4060⟩,⟨Z936,Z2203,Z3619,(R Z4147 u114 114)⟩,⟨(R u32 Z1200 32),Z2395,Z3882,(R u32 Z1200 32)⟩⟩,⟨⟨Z184,Z1788,(R (R Z2804 u114 114) u126 126),Z4003⟩,⟨(R Z563 u79 79),(R u101 Z1997 101),Z3328,Z4091⟩,⟨Z989,Z2259,Z3689,Z989⟩,⟨(R (R Z1364 u28 28) u59 59),(R Z2432 u79 79),Z3924,(R (R Z1364 u28 28) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
