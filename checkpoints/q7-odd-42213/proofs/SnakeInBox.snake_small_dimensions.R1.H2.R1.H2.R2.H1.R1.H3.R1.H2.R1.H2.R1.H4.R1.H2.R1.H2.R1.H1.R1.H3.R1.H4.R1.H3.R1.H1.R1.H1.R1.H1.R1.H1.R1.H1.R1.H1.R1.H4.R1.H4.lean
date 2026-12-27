import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s289844 : Store4 := (node (node (node (node (node (lf 1106053) (lf 16711950489) (lf 109962437656616) (lf 1106053)) (node (lf 1286173) (lf 139104127393965) (lf 1286173) (lf 1286173)) (node (lf 401453) (lf 3416479) (lf 401453) (lf 401453)) (node (lf 127008023060679) (lf 3506533) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 92918464454789) (lf 139103322218701) (lf 1736788) (lf 92918464454789)) (node (lf 125905692598437) (lf 1859763) (lf 125905692598437) (lf 125905692598437)) (node (lf 103916265447589) (lf 3457321) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832738501) (lf 3375481) (lf 14832738501) (lf 14832738501))) (node (node (lf 10403111059) (lf 193520556818512) (lf 139652204838996) (lf 10403111059)) (node (lf 22542605918217) (lf 8523849851) (lf 22542605918217) (lf 22542605918217)) (node (lf 136351858360472) (lf 3440961) (lf 136351858360472) (lf 136351858360472)) (node (lf 1744981) (lf 3383707) (lf 1744981) (lf 1744981))) (node (node (lf 712727) (lf 131407143297191) (lf 712727) (lf 712727)) (node (lf 12685025453) (lf 1139548160517701820) (lf 12685025453) (lf 12685025453)) (node (lf 103916399665309) (lf 3539285) (lf 103916399665309) (lf 103916399665309)) (node (lf 14430150857) (lf 1245208) (lf 14430150857) (lf 14430150857)))) (node (node (node (lf 10000343173) (lf 14832853147) (lf 136350717116456) (lf 10000343173)) (node (lf 121508719730843) (lf 8523735143) (lf 121508719730843) (lf 121508719730843)) (node (lf 97318390276241) (lf 3547567) (lf 97318390276241) (lf 97318390276241)) (node (lf 963883583378350214) (lf 3457383) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 95118293082253) (lf 9298167940976811278492) (lf 1884262) (lf 95118293082253)) (node (lf 99517413499013) (lf 16712130791) (lf 99517413499013) (lf 99517413499013)) (node (lf 846776247694688404) (lf 3260715) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14027448519) (lf 3473785) (lf 14027448519) (lf 14027448519))) (node (node (lf 46731190542357) (lf 1876069) (lf 139652339056726) (lf 46731190542357)) (node (lf 101716168335525) (lf 16980599003) (lf 101716168335525) (lf 101716168335525)) (node (lf 16845873339) (lf 3547567) (lf 16845873339) (lf 16845873339)) (node (lf 186923151433748) (lf 3539327) (lf 186923151433748) (lf 186923151433748))) (node (node (lf 153933305790484) (lf 9076870068535266164902) (lf 153933305790484) (lf 153933305790484)) (node (lf 15906349229) (lf 210015244730462) (lf 15906349229) (lf 15906349229)) (node (lf 139100905971885) (lf 3473751) (lf 139100905971885) (lf 139100905971885)) (node (lf 16711950551) (lf 125354526933016) (lf 16711950551) (lf 16711950551)))) (node (node (node (lf 13221601413) (lf 9224371956933029675162) (lf 109963242962996) (lf 13221601413)) (node (lf 157236471218198) (lf 7449747505) (lf 157236471218198) (lf 157236471218198)) (node (lf 12550840499) (lf 3408153) (lf 12550840499) (lf 12550840499)) (node (lf 22012305416) (lf 3408241) (lf 22012305416) (lf 22012305416))) (node (node (lf 148437156888591) (lf 8523620447) (lf 116561655005256) (lf 148437156888591)) (node (lf 1026915284316102788) (lf 3080313) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 170427658059798) (lf 3359031) (lf 170427658059798) (lf 170427658059798)) (node (lf 1712209) (lf 3277179) (lf 1712209) (lf 1712209))) (node (node (lf 117110136283283) (lf 195720318328868) (lf 117110136283283) (lf 117110136283283)) (node (lf 8560118009301034123400) (lf 1711436586065690684) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1548349) (lf 3457353) (lf 1548349) (lf 1548349)) (node (lf 22952001623) (lf 109960827043856) (lf 22952001623) (lf 22952001623))) (node (node (lf 12416393353) (lf 136904835899561) (lf 12416393353) (lf 12416393353)) (node (lf 7449485359) (lf 9445881521099733975230) (lf 7449485359) (lf 7449485359)) (node (lf 2621500) (lf 3408225) (lf 2621500) (lf 2621500)) (node (lf 16711868569) (lf 1277980) (lf 16711868569) (lf 16711868569)))) (node (node (node (lf 1122313) (lf 68725987057693) (lf 136351522422836) (lf 1122313)) (node (lf 123705863938193) (lf 24831279154) (lf 123705863938193) (lf 123705863938193)) (node (lf 1482805) (lf 3522845) (lf 1482805) (lf 1482805)) (node (lf 1794253) (lf 3506545) (lf 1794253) (lf 1794253))) (node (node (lf 6493974569610265067656) (lf 140202699579599) (lf 139651399532616) (lf 6493974569610265067656)) (node (lf 127005338443943) (lf 141303956185273) (lf 127005338443943) (lf 127005338443943)) (node (lf 136901614280873) (lf 3522871) (lf 136901614280873) (lf 136901614280873)) (node (lf 14295916691) (lf 3441021) (lf 14295916691) (lf 14295916691))) (node (node (lf 117110136283269) (lf 24025874535) (lf 117110136283269) (lf 117110136283269)) (node (lf 1532077) (lf 141304224768189) (lf 1532077) (lf 1532077)) (node (lf 4094074909) (lf 3391829) (lf 4094074909) (lf 4094074909)) (node (lf 14430134471) (lf 139647641436176) (lf 14430134471) (lf 14430134471))) (node (node (lf 119857237680274) (lf 1941613) (lf 119857237680274) (lf 119857237680274)) (node (lf 11745419407) (lf 141304359002337) (lf 11745419407) (lf 11745419407)) (node (lf 125907840311429) (lf 3539297) (lf 125907840311429) (lf 125907840311429)) (node (lf 14295834777) (lf 138548935098396) (lf 14295834777) (lf 14295834777))))) (node (node (node (node (lf 1204357) (lf 16711753881) (lf 116559507521576) (lf 1204357)) (node (lf 10478164998020038606868) (lf 130307430383788) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 3288670225) (lf 3449251) (lf 3288670225) (lf 3288670225)) (node (lf 127007083520135) (lf 3359079) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 92919001325701) (lf 139103322218653) (lf 1753174) (lf 92919001325701)) (node (lf 99517145063557) (lf 1728691) (lf 99517145063557) (lf 99517145063557)) (node (lf 846777897163571364) (lf 3506473) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 15906480325) (lf 3408249) (lf 15906480325) (lf 15906480325))) (node (node (lf 12013756563) (lf 193520556802128) (lf 125358687682646) (lf 12013756563)) (node (lf 1333091880732508196) (lf 8523833403) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8254890043) (lf 3473729) (lf 8254890043) (lf 8254890043)) (node (lf 22817767509) (lf 3441023) (lf 22817767509) (lf 22817767509))) (node (node (lf 83573018345606) (lf 9076870068535266394310) (lf 83573018345606) (lf 83573018345606)) (node (lf 15906250925) (lf 1153060608667254972) (lf 15906250925) (lf 15906250925)) (node (lf 139100906021045) (lf 3359063) (lf 139100906021045) (lf 139100906021045)) (node (lf 16711868629) (lf 109961363914776) (lf 16711868629) (lf 16711868629)))) (node (node (node (lf 11074084997) (lf 14967070875) (lf 138549740404776) (lf 11074084997)) (node (lf 8117414157133615939732) (lf 140203773452463) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1466419) (lf 3383707) (lf 1466419) (lf 1466419)) (node (lf 1035941177416278150) (lf 3506535) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 112710479126669) (lf 1826911) (lf 2031736) (lf 112710479126669)) (node (lf 125906229436549) (lf 16712130775) (lf 125906229436549) (lf 125906229436549)) (node (lf 846777897163456660) (lf 3375413) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14966972615) (lf 3506553) (lf 14966972615) (lf 14966972615))) (node (node (lf 46732801155093) (lf 23891640421) (lf 139654889193596) (lf 46732801155093)) (node (lf 101716705222823) (lf 16980598971) (lf 101716705222823) (lf 101716705222823)) (node (lf 12819325083) (lf 3375433) (lf 12819325083) (lf 12819325083)) (node (lf 14295802005) (lf 92368640737296) (lf 14295802005) (lf 14295802005))) (node (node (lf 153933305790472) (lf 136904835916005) (lf 153933305790472) (lf 153933305790472)) (node (lf 8707709976289488437388) (lf 210015244632158) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 139100905971869) (lf 3490135) (lf 139100905971869) (lf 139100905971869)) (node (lf 15101255833) (lf 138548666662936) (lf 15101255833) (lf 15101255833)))) (node (node (node (lf 11074183301) (lf 1810525) (lf 116560312827956) (lf 11074183301)) (node (lf 157236471218190) (lf 202317522141232) (lf 157236471218190) (lf 157236471218190)) (node (lf 12148170899) (lf 3424537) (lf 12148170899) (lf 12148170899)) (node (lf 180325276262408) (lf 3441009) (lf 180325276262408) (lf 180325276262408))) (node (node (lf 113261375774854) (lf 8523604055) (lf 117661166649416) (lf 113261375774854)) (node (lf 1368103) (lf 3080313) (lf 1368103) (lf 1368103)) (node (lf 20804059158) (lf 3408183) (lf 20804059158) (lf 20804059158)) (node (lf 6510223433) (lf 3375485) (lf 6510223433) (lf 6510223433))) (node (node (lf 99516071190661) (lf 1062977070778040516) (lf 99516071190661) (lf 99516071190661)) (node (lf 8560118009301034107016) (lf 1711436586065559612) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 4094124085) (lf 3490121) (lf 4094124085) (lf 4094124085)) (node (lf 188022797295638) (lf 116557896908816) (lf 188022797295638) (lf 188022797295638))) (node (node (lf 1269787) (lf 128108474212521) (lf 1269787) (lf 1269787)) (node (lf 3154436111) (lf 9445881518900173848766) (lf 3154436111) (lf 3154436111)) (node (lf 2621488) (lf 3440993) (lf 2621488) (lf 2621488)) (node (lf 16711950549) (lf 109961632350236) (lf 16711950549) (lf 16711950549)))) (node (node (node (lf 40133852274697) (lf 68725718556701) (lf 138550545711156) (lf 40133852274697)) (node (lf 1351717) (lf 2056439) (lf 1351717) (lf 1351717)) (node (lf 1387141674136125460) (lf 3522847) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 1794255) (lf 3359091) (lf 1794255) (lf 1794255))) (node (node (lf 7674638247921714299016) (lf 1843297) (lf 117661971955796) (lf 7674638247921714299016)) (node (lf 127004935774343) (lf 17249018041) (lf 127004935774343) (lf 127004935774343)) (node (lf 136901614280857) (lf 3277117) (lf 136901614280857) (lf 136901614280857)) (node (lf 14698602707) (lf 3506557) (lf 14698602707) (lf 14698602707))) (node (node (lf 204823) (lf 24025817126) (lf 204823) (lf 204823)) (node (lf 1532079) (lf 141304224653533) (lf 1532079) (lf 1532079)) (node (lf 8389107765) (lf 3424597) (lf 8389107765) (lf 8389107765)) (node (lf 14967038151) (lf 85772107743256) (lf 14967038151) (lf 14967038151))) (node (node (lf 119859250954395) (lf 8389501029) (lf 119859250954395) (lf 119859250954395)) (node (lf 16040583343) (lf 141304358969569) (lf 16040583343) (lf 16040583343)) (node (lf 954875284611965060) (lf 3375461) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16711852185) (lf 139648446742556) (lf 16711852185) (lf 16711852185))))) (node (node (node (node (lf 1204359) (lf 1008923978503880856) (lf 117659019165736) (lf 1204359)) (node (lf 88521223397517) (lf 138554371571884) (lf 88521223397517) (lf 88521223397517)) (node (lf 401449) (lf 3482023) (lf 401449) (lf 401449)) (node (lf 127008023109831) (lf 3408231) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 92919001391241) (lf 139103053717709) (lf 1835104) (lf 92919001391241)) (node (lf 125906229469349) (lf 1126035161941164210) (lf 125906229469349) (lf 125906229469349)) (node (lf 846777897163571348) (lf 3195179) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 15906611405) (lf 3424633) (lf 15906611405) (lf 15906611405))) (node (node (lf 14161240211) (lf 9445746397716005126304) (lf 136353804124246) (lf 14161240211)) (node (lf 1333088032240467976) (lf 1702429936701104186) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 12819341499) (lf 3506497) (lf 12819341499) (lf 12819341499)) (node (lf 186923151433748) (lf 3473791) (lf 186923151433748) (lf 186923151433748))) (node (node (lf 1253401) (lf 9076870068535266394278) (lf 1253401) (lf 1253401)) (node (lf 12684992677) (lf 2089087) (lf 12684992677) (lf 12684992677)) (node (lf 139100906021021) (lf 3408215) (lf 139100906021021) (lf 139100906021021)) (node (lf 14430150809) (lf 116558433779736) (lf 14430150809) (lf 14430150809)))) (node (node (node (lf 13221568645) (lf 14698569883) (lf 139649252048936) (lf 13221568645)) (node (lf 8117414157133615890572) (lf 131407076245678) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 434227) (lf 3211535) (lf 434227) (lf 434227)) (node (lf 1646665) (lf 3539303) (lf 1646665) (lf 1646665))) (node (node (lf 918828892453707908) (lf 69825498701911) (lf 2064508) (lf 918828892453707908)) (node (lf 810742502202318980) (lf 17114783959) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 20804157478) (lf 3506485) (lf 20804157478) (lf 20804157478)) (node (lf 16040714439) (lf 3539321) (lf 16040714439) (lf 16040714439))) (node (node (lf 99516071190675) (lf 195720318328868) (lf 99516071190675) (lf 99516071190675)) (node (lf 6789194545579406164104) (lf 2072701) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12550824091) (lf 3408201) (lf 12550824091) (lf 12550824091)) (node (lf 990909030104334484) (lf 98965710602256) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 153933305774088) (lf 136904835915977) (lf 153933305774088) (lf 153933305774088)) (node (lf 3288719399) (lf 9445881521099734106334) (lf 3288719399) (lf 3288719399)) (node (lf 139100905906333) (lf 3539287) (lf 139100905906333) (lf 139100905906333)) (node (lf 16711868617) (lf 139648178307096) (lf 16711868617) (lf 16711868617)))) (node (node (node (lf 13221798021) (lf 68725987057749) (lf 117659824472116) (lf 13221798021)) (node (lf 88521223381137) (lf 202317387923504) (lf 88521223381137) (lf 88521223381137)) (node (lf 12550824083) (lf 3473689) (lf 12550824083) (lf 12550824083)) (node (lf 13490512069) (lf 3457393) (lf 13490512069) (lf 13490512069))) (node (node (lf 26939175854089) (lf 123710025162959) (lf 136352864600136) (lf 26939175854089)) (node (lf 6912548903) (lf 3080313) (lf 6912548903) (lf 6912548903)) (node (lf 170427658059798) (lf 3473719) (lf 170427658059798) (lf 170427658059798)) (node (lf 6510223377) (lf 3391869) (lf 6510223377) (lf 6510223377))) (node (node (lf 99516339626117) (lf 1062977070778040484) (lf 99516339626117) (lf 99516339626117)) (node (lf 163831125229612) (lf 1711436585126035516) (lf 163831125229612) (lf 163831125229612)) (node (lf 4094124061) (lf 3539273) (lf 4094124061) (lf 4094124061)) (node (lf 22951944214) (lf 117657408552976) (lf 22951944214) (lf 22951944214))) (node (node (lf 120407060603027) (lf 136904835670185) (lf 120407060603027) (lf 120407060603027)) (node (lf 11879702695) (lf 9408965512754617893054) (lf 11879702695) (lf 11879702695)) (node (lf 21475328048) (lf 3490145) (lf 21475328048) (lf 21475328048)) (node (lf 15101239449) (lf 116558702215196) (lf 15101239449) (lf 15101239449)))) (node (node (node (lf 40134926016521) (lf 139103053766813) (lf 139650057355316) (lf 40134926016521)) (node (lf 55528894308389) (lf 2023603) (lf 55528894308389) (lf 55528894308389)) (node (lf 1387137825643986964) (lf 3227943) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14631420108) (lf 3391859) (lf 14631420108) (lf 14631420108))) (node (node (lf 7674638256168252850312) (lf 53332690051153) (lf 125358553464916) (lf 7674638256168252850312)) (node (lf 95668787273862) (lf 1153058410315186360) (lf 95668787273862) (lf 95668787273862)) (node (lf 136901614182553) (lf 3375425) (lf 136901614182553) (lf 136901614182553)) (node (lf 14430134419) (lf 3539325) (lf 14430134419) (lf 14430134419))) (node (node (lf 5838675991) (lf 128108608413863) (lf 5838675991) (lf 5838675991)) (node (lf 12483674284) (lf 1153060609606910140) (lf 12483674284) (lf 12483674284)) (node (lf 8389107757) (lf 3473749) (lf 8389107757) (lf 8389107757)) (node (lf 9076798001593970114710) (lf 92369177608216) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 981886983818403986) (lf 139104127590605) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1450033) (lf 141304224751841) (lf 1450033) (lf 1450033)) (node (lf 1026932878649892996) (lf 3391845) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16711950537) (lf 98967321215016) (lf 16711950537) (lf 16711950537))))) (node (node (node (node (lf 9798992004) (lf 1117010369560772760) (lf 125355600674856) (lf 9798992004)) (node (lf 121506572230805) (lf 1957999) (lf 121506572230805) (lf 121506572230805)) (node (lf 401425) (lf 3514795) (lf 401425) (lf 401425)) (node (lf 127008023044231) (lf 3424615) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 86321394720901) (lf 139103053652125) (lf 1867876) (lf 86321394720901)) (node (lf 125905424130181) (lf 17114800375) (lf 125905424130181) (lf 125905424130181)) (node (lf 828761849185206420) (lf 3244331) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15906480269) (lf 3449251) (lf 15906480269) (lf 15906480269))) (node (node (lf 1220629) (lf 15504023779) (lf 138552827412566) (lf 1220629)) (node (lf 1333091880732508168) (lf 17114833147) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 12685107355) (lf 3522881) (lf 12685107355) (lf 12685107355)) (node (lf 22817710100) (lf 3506559) (lf 22817710100) (lf 22817710100))) (node (node (lf 13745439023113) (lf 9076843046387410583718) (lf 13745439023113) (lf 13745439023113)) (node (lf 15906218149) (lf 210015244730478) (lf 15906218149) (lf 15906218149)) (node (lf 103915996946589) (lf 3424599) (lf 103915996946589) (lf 103915996946589)) (node (lf 15101255881) (lf 117657945423896) (lf 15101255881) (lf 15101255881)))) (node (node (node (lf 11074117765) (lf 16846119067) (lf 1474612) (lf 11074117765)) (node (lf 157231907782670) (lf 7449976881) (lf 157231907782670) (lf 157231907782670)) (node (lf 483379) (lf 3375385) (lf 483379) (lf 483379)) (node (lf 22012362825) (lf 3285391) (lf 22012362825) (lf 22012362825))) (node (node (lf 1171471) (lf 6510338135) (lf 2080894) (lf 1171471)) (node (lf 1026919682631073957) (lf 2039929) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 20804157462) (lf 3522869) (lf 20804157462) (lf 20804157462)) (node (lf 13893165199) (lf 3219847) (lf 13893165199) (lf 13893165199))) (node (node (lf 99516339626131) (lf 23891583012) (lf 99516339626131) (lf 99516339626131)) (node (lf 8560081976655523119240) (lf 1711436586065690716) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16845856923) (lf 3424585) (lf 16845856923) (lf 16845856923)) (node (lf 1761367) (lf 1179664) (lf 1761367) (lf 1761367))) (node (node (lf 12416458905) (lf 136904835915945) (lf 12416458905) (lf 12416458905)) (node (lf 3288719375) (lf 9445881521099734106302) (lf 3288719375) (lf 3288719375)) (node (lf 1135011022429847708) (lf 3375457) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 14430052505) (lf 98966515908636) (lf 14430052505) (lf 14430052505)))) (node (node (node (lf 13356032135) (lf 53332555767837) (lf 125356405981236) (lf 13356032135)) (node (lf 123705863938201) (lf 1007667) (lf 123705863938201) (lf 123705863938201)) (node (lf 102266662445202) (lf 3522841) (lf 102266662445202) (lf 102266662445202)) (node (lf 1695949) (lf 3482023) (lf 1695949) (lf 1695949))) (node (node (lf 44533509398543) (lf 140202833862871) (lf 138551887888456) (lf 44533509398543)) (node (lf 1324114368627277863) (lf 3080313) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 101716973658265) (lf 3506487) (lf 101716973658265) (lf 101716973658265)) (node (lf 1008921229322191048) (lf 3416479) (lf 1008921229322191048) (lf 1008921229322191048))) (node (node (lf 117110136348821) (lf 1044961022799544484) (lf 117110136348821) (lf 117110136348821)) (node (lf 1433773) (lf 141304224768237) (lf 1433773) (lf 1433773)) (node (lf 8389107771) (lf 3375445) (lf 8389107771) (lf 8389107771)) (node (lf 188022797295638) (lf 138548129792016) (lf 188022797295638) (lf 188022797295638))) (node (node (lf 102265051635858) (lf 1049465172316979368) (lf 102265051635858) (lf 102265051635858)) (node (lf 12819226791) (lf 141304359002361) (lf 12819226791) (lf 12819226791)) (node (lf 125907571875973) (lf 3514795) (lf 125907571875973) (lf 125907571875973)) (node (lf 16711852233) (lf 117658213859356) (lf 16711852233) (lf 16711852233)))) (node (node (node (lf 40134926082057) (lf 123709890928797) (lf 1638472) (lf 40134926082057)) (node (lf 99517413531813) (lf 2056371) (lf 99517413531813) (lf 99517413531813)) (node (lf 101716973740197) (lf 3424553) (lf 101716973740197) (lf 101716973740197)) (node (lf 15906513101) (lf 3252619) (lf 15906513101) (lf 15906513101))) (node (node (lf 10403094675) (lf 193520556818524) (lf 138552693194836) (lf 10403094675)) (node (lf 1384489) (lf 2056315) (lf 1384489) (lf 1384489)) (node (lf 101716906541208) (lf 3408193) (lf 101716906541208) (lf 101716906541208)) (node (lf 981902380739747986) (lf 3359103) (lf 981902380739747986) (lf 981902380739747986))) (node (node (lf 5838675991) (lf 127008828350631) (lf 5838675991) (lf 5838675991)) (node (lf 4094042157) (lf 1153060609606779068) (lf 4094042157) (lf 4094042157)) (node (lf 95509714816837451367415836) (lf 3490133) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15101255893) (lf 98966247473176) (lf 15101255893) (lf 15101255893))) (node (node (lf 119859250946194) (lf 139104127590573) (lf 119859250946194) (lf 119859250946194)) (node (lf 401455) (lf 141304291885280) (lf 401455) (lf 401455)) (node (lf 127007486189767) (lf 3457381) (lf 127007486189767) (lf 127007486189767)) (node (lf 15101141145) (lf 1376296) (lf 15101141145) (lf 15101141145))))))
set_option maxRecDepth 65536 in
private def p289844 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154226c0a30255 0x114616082e8889f 0xdfc182835d0385 0xdf2229c27b04a2) (w 0x9441c88455876e 0x8bc0eb4251852a 0x434025811a8723 0x11661e0836288af)) (q (w 0xf04198445b8696 0x1a4097830f08bb 0x114222fc04b021a 0x17c03444618462) (w 0x119614482e688c7 0xc3a233c14700fd 0xa5c097446988b2 0xf0c19b846b85d2))) (q (q (w 0xd9c1b58303060e 0x11be086812e88db 0x14c003447180c2 0xf041df404d809a) (w 0x11ce03081d480a7 0x184119846d03a5 0xe4602e839088eb 0x106420881f70825)) (q (w 0xd8c1e0835688ef 0x11ee16382de88f3 0xefc23ec3c106dd 0xc2c1cd829888ff) (w 0x4dc09d84088737 0xcae22e832a8813 0xdc4240c3b706b1 0x121623e83628907)))) (q (q (q (w 0xd14243c37706e9 0xff409e8418868b 0xb1c16e43fd8812 0x102617c847a85bb) (w 0x4b420cc45d0679 0x37223dc17308bb 0xcc40964489813e 0x1236086811c8917)) (q (w 0x123e21b82f70871 0x1a248c1130249 0x5ac16f405180a2 0xd7c1bb832c8927) (w 0x4340e3811d065b 0x7bc1018444823b 0x10d40f88432888b 0x120c1214435888a))) (q (q (w 0x120e13d83e8888b 0xd7a222c4450391 0x4e415e435f86ee 0xd041d383a4892b) (w 0xe8a1d2c1730566 0xad40e384978902 0xe0e1e083828933 0xac210ec21d0339)) (q (w 0xc041994497892e 0x6140bf84328667 0x106620c81708937 0xb52028c05900a1) (w 0xbd417f405984f6 0x5d60828174893b 0x104a24fc10508f5 0x4b2250c3e50276))))) (q (q (q (q (w 0x9541f444198832 0xd02251c27904f6 0xa12252c31f074e 0xc241de44a78346) (w 0x12a60ac8418877b 0x5d2255c09b0945 0xa520bac30b067a 0x6cc08280c30956)) (q (w 0x12b61a5818e8957 0xcdc183836b03a1 0x12aa257c22d025a 0xc0c182831f072a) (w 0xd9a1a1c3410686 0x7441b3c3c3074e 0x8b4257829705d2 0x12ae1d3834e872b))) (q (q (w 0x2cc1ca437386e6 0xce41de82d0895f 0x56c086812d0946 0x2f409c80c907be) (w 0xafc16380f707d6 0x12bc1f682ed05e6 0xbb2168c0b30552 0xaec16843bd858e)) (q (w 0x120e129848285a3 0x94c12b80e70509 0x5a60b480dc81cf 0x30c1c983a7063d) (w 0x95c13c809b052a 0x58c0b4429584a6 0x78c25783e682c7 0xc2c1d982ce82d3)))) (q (q (q (w 0x90423e8330859f 0x49a09ac22f026a 0x434245431f8912 0x294244c3df08fb) (w 0x3a409584888947 0x2cc2518255050a 0x3a60d984ad0616 0xc1c04d83230185)) (q (w 0x63c142835304aa 0xf7405e810501ae 0x2cc07381cb01d2 0x6cc12f825d002e) (w 0xc041be824a81d3 0x72e0d9818f069a 0xfac07483e904f6 0xaf40b483ed05ee))) (q (q (w 0x6240cb81ab05a2 0x7dc1f181e307ce 0x98412e80170552 0x8b40e840e984be) (w 0xd641db834c82d3 0x6cc0e18285831e 0xf941f582d1842a 0xbdc1ca83ec8913)) (q (w 0x3a405984890947 0xd2c185848a895b 0x6cc059818f0917 0x2cc23d44b18216) (w 0xb2425882a48967 0x6140ce81bb0552 0x6ee12f84ad07ce 0x372258c2310481)))))) (q (q (q (q (q (w 0xb2c15244b58222 0x37425cc115096f 0x9540bc80a1000e 0x93a0bcc27d04a6) (w 0x43409644bb8136 0xf7c0b5812a897b 0x85c1ed84bb097a 0xdf40e381c3008e)) (q (w 0xc2c180833106b2 0xfa40c7834b069a 0xaa405c82bb02f2 0xf940d980170166) (w 0x12ee12e825f01d2 0xd3c181834102e5 0x12ec1ee8105031e 0x12b41f381bb03b2))) (q (q (w 0x5b406e41bb8366 0x89c10e416582ca 0x89e04e824e843b 0x8c4120847f05d1) (w 0x95c07184a688ff 0x4e4052825501a6 0xc041ac81c281c7 0x6ec0748488894f)) (q (w 0x120e13c84828377 0xcdc244c37706d5 0x8541b7823e895b 0xc2c1b181d08977) (w 0x8bc1f344bb8976 0x4fa25fc3e30302 0x8bc25d411f823e 0x6041f383eb0983)))) (q (q (q (w 0x3a41f281bb07c6 0x1c02784908987 0x274061404f889e 0x2cc25184c2813b) (w 0x6ec1f1818107ce 0x67414080dc8377 0xb8c16f82c90596 0x5ca10ec21d02ca)) (q (w 0xd0e1f181050686 0xc2c1df823105d1 0x70a248c1c306ae 0x4b4198830b06ae) (w 0xfa2248c491052e 0x9e40ce827d0396 0x5ac24982e30592 0x1244109821707b6))) (q (q (w 0x4e41ee834307d6 0xf9412f80b307be 0x6041f1818501d2 0xaa415e84af07ce) (w 0xf6a0e5c1bb04ba 0x56c0ac83eb043a 0x2cc09f80b90832 0xf9c0c2810d0232)) (q (w 0x97415482bd095e 0x4661f681cb0376 0xee4181835b0385 0x76c17682bf05a6) (w 0xd8c25f81d0827f 0x9ec16a83b30616 0x6340ca825707d2 0x56c09f83e7040a))))) (q (q (q (q (w 0x8ec09c80c907be 0xf9408c821504be 0xaa415e826101d2 0xb3a09fc1bb04ba) (w 0x6540e883630906 0x76c15f818907ce 0xbcc177822b0356 0x4fc00b80bd01ee)) (q (w 0xf9408c821504be 0x974154826101d2 0xcdc25e40e98376 0x4fe0e8836b060e) (w 0x2f409f813907bd 0x76c11580f707ce 0xb1c15e82ed05de 0xfaa09fc0170166))) (q (q (w 0x6ec08c813f01d2 0x3a6130825d0552 0x90a08cc30b08f9 0x76c179413f8366) (w 0x6ee0ed82ec832b 0x56c0b881190679 0x72e08281728233 0x32e07a80cb0179)) (q (w 0xc1c1918105018d 0x31e0d9819306a6 0xb5620282cf803e 0x75c098c4ad0261) (w 0xd4a1a1c05f021a 0x8bc1a1435b86ee 0xee608c84128767 0xfba18bc309062d)))) (q (q (q (w 0xb3c20343db8092 0x9ee13d824a87bb 0x10021efc22d0975 0x8c411f43e38396) (w 0x7c0c843e586e2 0xfa607e817287cf 0x1a19cc3090671 0x49422783eb8226)) (q (w 0x64e0d9819287db 0x12c2464407803e 0xc26184832e88fb 0x95c00681a302f5) (w 0x38e05280e304aa 0x3520d1c1b3031d 0xa5c0964327864e 0x59c0b080dc865f))) (q (q (w 0x4e40b3c3ed02c3 0x49405183ea87db 0x52418f43eb8256 0xdcc0c74149853e) (w 0x107c18fc1b30486 0x120e0c08373842a 0x6ea246c31f091d 0x10e421b81bb858e)) (q (w 0x1236246831f0923 0x5ac249829f0251 0x11c025809b083a 0xc54191806d018a) (w 0xd441a98305060e 0x2e4206801f0322 0x2cc22583fb043a 0x68a062c2170426))))))) (q (q (q (q (q (q (w 0x106c191c10d0916 0x6ec07b80bd092a 0xaa424880c5032a 0x98412e80170166) (w 0x106a062c1850302 0x1a4023804b02ce 0xaec20580b900b6 0xc1418a801707f2)) (q (w 0xb3c0d9818f06a2 0x4e41f541678166 0x6ee023804b083a 0x5940dd805b00d1) (w 0xbdc1fd840d0172 0xc1418a82cf02ce 0x2cc0d9818f06a2 0x85c062848f002e))) (q (q (w 0x60413082a9091a 0x3740de84b8818b 0x28605380a1000e 0x2b20b3c2170889) (w 0x684171812101ca 0x2b6129801502f6 0xd3208fc0c9023d 0x9f405641a188aa)) (q (w 0x41c0da8250815b 0x2c01d82cf0796 0x2c41ee80f901ea 0xa040d3819f01ba) (w 0xb2c04d80b304f2 0x6ee109831e8017 0xb8c09080e5015d 0x674056800b0376)))) (q (q (q (w 0x70408f82a50592 0xf8a005c2bd0192 0x100408280c3094a 0xaf40ec80c90016) (w 0x97c12e80b30552 0x26c07481850302 0x276082809c8017 0x2a056c359038d)) (q (w 0x11741f140af8576 0x326059810b0187 0xd640928047038d 0xcfc08683010822) (w 0xa9416c83e30186 0x30e05982a90192 0x32615282bf08fd 0xcc4185836f0961))) (q (q (w 0x2cc064810b025a 0xaa40ec80c30366 0x120c062800b015e 0x2e12f80e90302) (w 0x372057c0e50249 0x30e04f8113096e 0x12c25e83330159 0xc041be824e815b)) (q (w 0x105a064c18f069a 0x4b2064c0c9015a 0x47e086847d0656 0x3260d980b30191) (w 0x2cc064811f0821 0x1c05080c30193 0x60412f80170552 0x322050c0b90136))))) (q (q (q (q (w 0x2c05080a3014e 0x3a40c0809b03b2 0x28602d845e8017 0x29e09182d90549) (w 0x30e05981510831 0x34a064c217063d 0x12cc1f580fd0012 0x44c00380170186)) (q (w 0x2600b80a70216 0x64a053c39706a1 0x30e18a830506a2 0xcc406184bd0821) (w 0xf6a061c30f0616 0x30c036411f8096 0x10c08b40c3823e 0xf4419183cc822f))) (q (q (w 0x59401480ea8243 0x42406980190186 0x30e07e847a8053 0x454003802101a6) (w 0x37416582a50216 0x30c01d40298052 0x1c0d3819f0042 0x2cc06c81150506)) (q (w 0x8440ce40218216 0x8406e81170502 0xa416d82d7054a 0xcc12f825d0166) (w 0x372010c0170172 0x9fc10882a5029a 0x9540ce82db05ae 0x84090402982f2)))) (q (q (q (w 0x2400b80b30052 0x8612e825f0172 0x1044181834f031d 0x11ec0b9810d0682) (w 0x240108107036a 0x97c05981db03b2 0xaa412e81850302 0x4b414b82e88013)) (q (w 0xdbc1858331077e 0xa60d980218482 0x3a400582bb0011 0x43425483f28013) (w 0x2e0598411043a 0x47c056816707dd 0x1254005821d0366 0x2cc15480b90012))) (q (q (w 0x3a40c2818104ba 0x2e11880208013 0x31405980338366 0x4ca056c0e90906) (w 0xc2c19880c380b6 0x10040828173067a 0x3a40c080b3015a 0x120418840098012)) (q (w 0x13e09c804e815b 0x2624180090859 0x4ca062c2170389 0x3661b58307066e) (w 0x3a4059805f03aa 0x118c23481d481d7 0x456025810980be 0x1a208bc13103a9)))))) (q (q (q (q (q (w 0x2f208fc1c5015a 0xe9c189412187da 0xe5420e41318682 0xe4402e80d882cb) (w 0x24075842280bb 0x36616382ee8013 0x10ec075c1f70311 0x61416a849a82cf)) (q (w 0x10c4167840282f3 0x59c0c081e30327 0x2400b80b302f2 0x12bc220419f81d2) (w 0xb3c21c41a783ee 0x6d605984af081a 0x2e406c819f034e 0x24074826101ee))) (q (q (w 0x5c05e80d98552 0x4340d98134833f 0xe5420e843900be 0x73c0c481ab077a) (w 0x8ac1de8440834f 0x7dc23b8343072a 0x67c09c81a7031a 0x98400b80b3055e)) (q (w 0xaa415e800901d2 0x7dc21d418d84ba 0x5641fa419f8302 0x614086821d0832) (w 0x2cc11d82050826 0x240c6819f01b2 0x97415482bd0272 0xef4005844881b3)))) (q (q (q (w 0x59c21981ab0366 0x5c05980d903c6 0x240c6819f04c2 0x2cc0c9400b8552) (w 0x78c0bc816681b3 0x6340cf800b01b2 0x2407480170166 0x67c01984308017)) (q (w 0x240598441072a 0x10ca019c00b05ee 0x10ca06cc405059e 0x78c0fb83950052) (w 0xa601980b30462 0x2cc1a181e30891 0x78c117844882cf 0xbdc20e803302ce))) (q (q (w 0xa6074800b0052 0x2e409c816307d5 0xb3c0fb843882cf 0xbdc0598167081a) (w 0x6220c6c01700a2 0xe5406c419383c6 0x2cc0fb8193030a 0xcc014818d002e)) (q (w 0x67e05f80e90016 0x61406c822d0041 0x7dc20081930366 0x67c0b380170166) (w 0xcc0148051031a 0x2e07480170016 0x44c0e6800d000d 0x38409380d30546))))) (q (q (q (q (w 0x3602883eb013e 0xa9405181b9000d 0x3425a8051024e 0x65c0cd81210452) (w 0x5240f181f70312 0xaa405c813907d6 0x5c028825f04ba 0x78c02e8404801b)) (q (w 0x8ec00680e90166 0xa7c24e40218016 0x5d41b181d48053 0x3a405980d900be) (w 0x8411d800b001a 0x860f181f702a2 0xaec17981b502f1 0x6ac13080b30552))) (q (q (w 0xce07480170312 0x17615e80290249 0x98412e82a90066 0x8ec005800d00a2) (w 0x6240d5802101ee 0x8600b81f703c6 0x2f2019c13100d5 0x5c11d800d0042)) (q (w 0x3600484210016 0x8605c8161009d 0x2405983b9087d 0x126a004c00d0016) (w 0x2cc08c404f8366 0x3660f18008813f 0x27c06c83b3088d 0x2e00580e90166)))) (q (q (q (w 0x75c06cc4850481 0x104402f81b3045e 0x34074800b082a 0x3aa005c17f030a) (w 0x5c004800b03c6 0x6da005c1fb0013 0x25401c803d0056 0x5cc1a28242801b)) (q (w 0xf3400683ef042e 0x6cc0638019003a 0x10540c081850822 0x3e420e8105072a) (w 0x32c20d80bd05ee 0x4ec09e83fd0942 0x8ec00b82af0166 0x36005800900ca))) (q (q (w 0x106c20a82f702c9 0xae00481f10166 0x49c030810b0269 0xec04a802d001e) (w 0x6400e83d9007a 0x10e420681b3018e 0x42c0934039872a 0x254016800f093e)) (q (w 0x741ea803d0076 0x10d420280c70032 0x80c0f882af0072 0x2f406b80f505ee) (w 0x6a40cb80b302ce 0x80c0f88189035e 0x3e0048017009a 0xf5c016c0950079)))))))) (q (q (q (q (q (q (q (w 0x17400c801d02de 0x36c07a80f7018e 0x2cc05e840b01ae 0xfe201cc04d0476) (w 0xaa401c80210192 0x24130825d002e 0xac0078437087e 0x6240d581a9035e)) (q (w 0x5c00681f10406 0x592005c00b0012 0x106c20a81ab077a 0x7c4101813b0312) (w 0xaa4059800b057a 0x24130825d002e 0x3600e80c68017 0x3e202843507aa))) (q (q (w 0xc841cb83350979 0x7c40044021813a 0xe61ca84048057 0x41c1ea80250079) (w 0xf5204ec17301fa 0x56408383f7012a 0xcf404e841902e6 0x43425e83310782)) (q (w 0x6240d781a9095e 0x2c00480b3002e 0x440bd409d8056 0xf54221803b052a) (w 0x7ec00c801d0042 0xe54219804f018e 0x6bc0d48197020a 0x27405e803901ea)))) (q (q (q (w 0x2412f825d0166 0x5c01581890016 0x6cc03081348023 0xbdc2248439021a) (w 0xf6200ec00b0166 0x1c4206803d001a 0x4f4065843900de 0x4400e82bd077a)) (q (w 0x6240d581a9035e 0x5c15480b30056 0x80c004826104ba 0x18408b40118012) (w 0x2c086801d8166 0x2e008802b088e 0x1122008c2030311 0x1a00ec10d003a))) (q (q (w 0x27c00540218046 0x104c260800a8047 0xac20a800903f6 0x44c01040238046) (w 0xb2010c12701a6 0x3406383d30032 0x3d405c816f0806 0x3605980d701b6)) (q (w 0x38c1dd80590879 0x90c1ba80bd06ee 0x8640a8825f0366 0x10c4006816107ea) (w 0x2c16681a9035e 0x5c01582030312 0x97400481fb0046 0x2f407b805c801b))))) (q (q (q (q (w 0xb34014402d87d6 0xe622984428053 0xd9401c822f03a1 0xafc16983b5076e) (w 0x1c0df82a50156 0x49c04d821503f6 0x39c0584039809a 0x49c01c800302f6)) (q (w 0x35c07b80b90052 0x5440cd81fb04be 0x65c0d5802d001a 0x13401582030312) (w 0xb3415d80230012 0x5c12e82610476 0x82006c00b0552 0x51406e80e501c2))) (q (q (w 0x2f40a482ff05ea 0x6240d5802d001a 0xaec011804d0406 0x97400b82a90056) (w 0xb34004823b04c2 0x4f415e400d8016 0x5c15480bd0043 0x8e006800904ba)) (q (w 0x7ec25781f10875 0xbcc0d580108053 0xa42204011832a 0xf7c007402983f6) (w 0xabc0378071007a 0x6240d482bd03e2 0x2cc15481f10406 0x3dc008802901f2)))) (q (q (q (w 0x8c07a80b9002e 0x9741308009001a 0x1072005c00b0552 0x7c415e813b003a) (w 0x8c07b80110016 0x5c1548009001a 0x422004c26104ba 0xe9c1e1400b8092)) (q (w 0x3e1d38392801b 0xe1a008c23308a1 0xda40e8400d801a 0x761cb8388802f) (w 0xd3a011c39706fd 0xa7c092400f801e 0x71c109804705be 0x11641d040298386))) (q (q (w 0x441b381d28057 0x49a008c0610466 0x2bc093402d8542 0x3e00782928073) (w 0xc6a026c349068d 0x1340b9404f8692 0x17619280d480b3 0xa62037c32901a9)) (q (w 0xec41624071873a 0x1c61db8070813b 0x17204fc3490631 0xe7c18e405d875e) (w 0x1be1c7806e815f 0x4ba05cc4550499 0x44c09340bd80c2 0x42c09740c7814a)))))) (q (q (q (q (q (w 0x4e00981228193 0x12403680ad0391 0xb1c17840cb842e 0x35602681ca81a7) (w 0x35e143822b05d9 0x34a06dc0c90251 0x9e416e40d3855a 0x386213842f0496)) (q (w 0xcea071c05b023d 0x96a072c15f00de 0x69416f40b5816a 0x3a61d2842a81cf) (w 0x4ba075c28904b1 0x13c04840f580b6 0xce4029846a81ef 0x3a207cc37906de))) (q (q (w 0x9ec21640e9820a 0x43c0384113884e 0x4660a0812a822f 0x3b419780f105cd) (w 0x486076813281e3 0x5c2011c0230751 0x54003412382a2 0x4be0ab8170802b)) (q (w 0xb9a098c35b0755 0x1340b841338586 0x5161868030826b 0xb720a4c31700d5) (w 0x7c20f415785ee 0x5cc02d803282b3 0x129a019c159020a 0x56616382df0426)))) (q (q (q (w 0x5cc1a084ab080d 0x4c092415f820a 0xef407d828c8027 0x39c0ab416181a6) (w 0xce0f6803281cf 0x57c21940e981d2 0x27c041415f81d2 0x27e07484228107)) (q (w 0x2da074c1c30841 0x107a057c327015e 0x125c0e140b7831e 0x59e1e382ea82cb) (w 0x8c40b7c28905d5 0x74406b825882eb 0x98c004826481af 0x59e244816682f3))) (q (q (w 0x5e20bdc3a10561 0x5e6154826b048e 0xf3a0bfc05f03a9 0x6e04c806b0036) (w 0x5fc015c02b0569 0x60602584988133 0x5440ad82df0859 0x71c1b0830908ae)) (q (w 0xaec1f084210096 0x82410781f103c6 0x1ac05681c2830b 0x124c216805b042a) (w 0x108400f80cb07e2 0x78c15d841f084a 0xf841ff81ed03d2 0x614207813b0272))))) (q (q (q (q (w 0xf82056c209041e 0x47a019c1f10066 0xf220c2c049042e 0x626230823101ee) (w 0xfa2031c04100c5 0x641b080d1009a 0x12410b80cb0392 0x10b40b5844e8197)) (q (w 0x16c0508189081e 0x32c1f88075000e 0x7740c5826f0012 0x7b40f1842100c6) (w 0x66c03981f107c2 0x2b4155820b041a 0x1092004c03307fe 0x2600480a183d2))) (q (q (w 0x2b613a826f0315 0x103c0258285038d 0xbdc168842c8197 0x2b40d980cb092a) (w 0xcc1ff82ab0336 0x7c41f08009085e 0x7a421281ed083e 0x772004c1e30842)) (q (w 0xaac0f8800900c6 0x70a004c20b041a 0x115c2074063842a 0x4e422640ad82a2) (w 0x103c1ff800702d6 0x11c025801f00ea 0x614231806b07e2 0xc5c02f8063085a)))) (q (q (q (w 0x5fc1b2848106da 0x5f2065c423083e 0x11c2001c003018e 0x31e0bf836d0672) (w 0x4e4035801f07fd 0x54064812681a3 0x1ac00f83ff0006 0xc5c06880510672)) (q (w 0x17c20f817f06da 0x31c2078051039a 0x8340cc80cb0842 0x3d2001c4230412) (w 0x1c05181270216 0x1a402483f100ea 0x7cc210801f07fe 0x540238108802b))) (q (q (w 0xce402f80d10322 0xda4053836d062e 0x108200ac42502fe 0x1082028c04b03e6) (w 0x14403440c7838e 0xc2128015081e 0x107c0bf836d062e 0x312001c42300be)) (q (w 0x8b423640158092 0x5fc02f82f7085e 0xb7c24980ac80a3 0x5421683f100a2) (w 0x12040fb842100c6 0x5fc1b683650612 0x83c00181fd084a 0x68a001c4230412))))))) (q (q (q (q (q (q (w 0x2b61b48069814e 0x32620f80c588e6 0x108c00183e10406 0x116423940cb8012) (w 0x109c14381788213 0x32c212417d85d6 0x2400183e10402 0x2607b836c8007)) (q (w 0x46a065c21b0385 0x125c03140f7865a 0x5ee1cd817a8237 0x108a0c4c17f0845) (w 0x6360ef818b8132 0x60407a810f01c9 0x9c046809507c2 0x3fc0838151079e))) (q (q (w 0x1c0b9817101be 0x85c02383f100ea 0xce424080e9038e 0xad41d683a3009a) (w 0xf82013c2090842 0x7840fc842302fe 0x11641ad81a3083e 0xad403ac3a10756)) (q (w 0x272013c027011b 0x8c125406f80de 0x48c17040958566 0x19c05280da813b) (w 0x71c0c8840f008e 0xf84210841f0302 0xce40f581df03ce 0xd6c1d18481075a)))) (q (q (q (w 0x11cc21182b50756 0x48c1d2810507fe 0x27413c8095084e 0xeb41d0804d08b2) (w 0x1094104820f056a 0xc215842d004e 0x7ac2398422804f 0xad41d08459013b)) (q (w 0x17401a814481b7 0x484035808f02ba 0xc5c0278171025e 0xe941d6804d0672) (w 0xf8401ac05b056a 0x9c035c07301b6 0xd2083c0030856 0x4be1f0803580e6))) (q (q (w 0x42615a81090741 0xd41f081e50846 0x41c212811b0842 0xe001842b004e) (w 0x9e09b80a50255 0x11cc11780610011 0xfc201ac0730013 0xf402e808502aa)) (q (w 0xc4012830d0076 0x9040d88037079e 0x3f415a83ab090e 0x3bc017817101be) (w 0x5cc039804f0126 0x43c0bd4025809a 0xc4186805d0286 0x3bc01283ff0206))))) (q (q (q (q (w 0x5c40b9809301be 0x96039804d009e 0x94017c3ad0569 0xffc0138426804b) (w 0xb8413c8105012a 0x3b40374027858e 0x43425e815300e2 0x10b40238027081e)) (q (w 0x3a408d81c70426 0x54406f81e50842 0x13419c848102e2 0xad41d283ad0746) (w 0x10940128231085e 0x9e0a18116804b 0x109401a80250845 0xc611b842e804b))) (q (q (w 0x9201ac1310569 0x592012c02b013a 0x8c127402b8426 0x11640bf4023856e) (w 0xeb419c80f4806f 0x10b4012812e8077 0x2940118426807b 0x49409481410136)) (q (w 0xfc157816b0047 0x12424c405d8086 0x8a030c1df0842 0xfc157807b028e) (w 0x94001805d0086 0xec15a4023807a 0xf84011840f021a 0x28c0a04023804a)))) (q (q (q (w 0x1fa01dc1250252 0xfc40b5803b0222 0x12040e380470092 0x60415a840f0746) (w 0x6341f08421055e 0xf401283e10006 0x95a01dc023000e 0x4a408c82a104e6)) (q (w 0x107c21380ab02ee 0xb8413c81a3012a 0xeac1ad82af058e 0x3a410981c7008e) (w 0x541f8816b0382 0x103c15a83a30902 0x39202ec3e10302 0x9e013806f81be))) (q (q (w 0x10bc1d2817101e2 0x1204029801500ba 0xe8c1d0804d0672 0xb340c082b5075a) (w 0x234210405d87c2 0xec212805d010b 0x9401e8023000e 0x78c00484228047)) (q (w 0x9603981f3084a 0xee0e1848107c9 0x108c1ab845902d1 0x2f201ec1f10386) (w 0x108c1b0805d8672 0x23608681f10386 0x103c0b5813b0025 0x2a4141408d811a)))))) (q (q (q (q (q (w 0x4a40ab80e70156 0xb1c17b816b00aa 0x25602580e28127 0x2341f08093081e) (w 0x23603c803b085e 0xb8c1b282790171 0x109c04f805102fe 0x26c05583ff07c2)) (q (w 0x15409481390276 0xe6a009c16b0026 0xae40664055857e 0x30407e83ff019e) (w 0xb7c25e81730166 0x115c00c815100aa 0xce418b830900da 0xd841ab809b009a))) (q (q (w 0x43402581c7023a 0x1560f883e08033 0x1b6011842b0032 0x5cc120829105d5) (w 0x1224026836f078e 0x5a4116836d08b2 0x24c03684228127 0x8c21582f7085e)) (q (w 0xb7c165807e80db 0x119c001806d0127 0x2341098013081e 0x94210800700f2) (w 0x1e00180230856 0x119c17e82230125 0x17c024811e8027 0x7a4100842307c2)))) (q (q (q (w 0x10940098078804b 0x8c2158003000e 0x1c0a6807e800f 0x49420740078006) (w 0x16c07c823e8027 0x8d411c8425085e 0xec217406d8456 0x109415d83bd0077)) (q (w 0x78c0f481ad0842 0x1b6155806d03ba 0x1e60f180190841 0x1092036c06d0426) (w 0xffc0f481ed02be 0x73c036840f0272 0x78c04a842080db 0x49420780790426))) (q (q (w 0x104022803f00da 0x10602a819d0086 0x108415d80190025 0x10c01f82df03c6) (w 0xea009c1f107c2 0x694212842102ae 0x4c1098221044a 0x2421240138082)) (q (w 0xfc201dc0730013 0x10841098223004a 0xec17e81f305be 0x108a009c0130846) (w 0xee23a802583d2 0x13c048805b00a9 0x11d417484230792 0xec212842f0462))))) (q (q (q (q (w 0xafc163842f00e6 0x122423940138026 0x103c08680bd066e 0xee0a3807b02d6) (w 0x4c01d81f10845 0x22400c840e8077 0x20c1b0403f82d6 0xfc40248015042e)) (q (w 0x78c2128421007e 0xfe0a8807303d2 0x103c0b5800b07e1 0x5fc1b6830908ae) (w 0x7cc004400b82a2 0xfc211800b0842 0x4c01d83e100e6 0x8c2158003000e))) (q (q (w 0x1a40fb841e8007 0x108c0bf8369000f 0xf82004c42503c6 0x26004800b83f6) (w 0x10a4009c0b507fd 0x8c004842a8077 0x12041b8813e8013 0x8540f68063083e)) (q (w 0x1094011842b007f 0x242108003085a 0xfe01f84248083 0x108426080410845) (w 0xc21684250012 0x53c0a582f08013 0x119400682588083 0x804004400d8512)))) (q (q (q (w 0xf9a021c0230856 0x11605a838b06b6 0x10b40f480110845 0x1b61f383fe8023) (w 0x10ac00180110011 0x7a40c440118046 0x1ee02f80d080f3 0x7a40fe8423083e)) (q (w 0x20e08a842080ff 0x2260f481f30846 0x2402183e1081e 0x5fa046c0230856) (w 0xdea048c38b0912 0x108c1248113006e 0x7c0a4403783d2 0x1e41ff841f06da))) (q (q (w 0xbec153849503fa 0x24405a407980be 0x9c413583ff0852 0x109c012807980f2) (w 0x44217808d006e 0xc004804307c2 0x1082001c0230856 0x10940f181ed06e6)) (q (w 0x46216800983d2 0x9bc011c03307fd 0xde0d180a0804b 0x10e0b782f7085d) (w 0xffc05a80d50719 0x5ac0218028811b 0x12420783f10272 0xf141ae81c70096))))))))) (q (q (q (q (q (q (q (w 0xc4212404380aa 0x29c00e81a301d6 0x9d420f822b0086 0xe1422a80e08063) (w 0x37403e825902da 0xbb407d819b050e 0xb1c069804102c2 0x10a4155842f05ee)) (q (w 0xe2c1ad80368083 0x107c018804101d6 0x10a4046827104ea 0x440f18421004a) (w 0xf82008c003000a 0x7c420781c70096 0x1092012c2ab092a 0x741e282fd02ea))) (q (q (w 0x9641c28481004a 0x84c04a40378512 0x7c420783e10032 0xdc21782f7092a) (w 0x11420f40378556 0xffc0f881ed07c2 0xde0f18421006e 0x3201fc1e9007d)) (q (w 0xfc216400d8582 0x440f18421006e 0x26c016840e806f 0x93c15d80470096) (w 0x120422a8025038e 0xcc0d183ff069a 0x7b421083e1083e 0x109421381e303e2)))) (q (q (q (w 0x8a012c1e9048e 0x61c01282670176 0xc00880370852 0x18c21040118556) (w 0x107c03480168047 0x18a012c26d002f 0xa1c134402d88f2 0x8b41ca80b305d6)) (q (w 0x64422d817e806f 0x4ec1ff83e1003e 0x2241f0401f8272 0xfe1ef84250402) (w 0x106100807f07c1 0xe4137826b0161 0x11c02082bd024e 0x120403881c70216))) (q (q (w 0x5fc1b68365062e 0xb04154820107c2 0xf201cc03f081e 0xe42128205042a) (w 0x5f201cc4210846 0x4f420783ff044e 0xaf422a83c70276 0x81401283650912)) (q (w 0xaa411d822d02d2 0x344014403d8846 0x71c02483f102d6 0x17c2168089081e) (w 0xd94240836d062e 0x109410083e102fe 0x108401c803d0053 0x103a01cc41f0846))))) (q (q (q (q (w 0xce418b80d108de 0x17c012836d057a 0x10941f0822d02d2 0x107c01c81f303f6) (w 0x71a01cc4230552 0xf1c01b403d8096 0xf84212817f0912 0x9b40c1820303fa)) (q (w 0xaa421180010072 0xb7c10980e88003 0xfc4216816b058e 0x4217801500c6) (w 0x108c0bf83650902 0xc5c03d40018842 0x7f420f817f06da 0xaf4137806c806f))) (q (q (w 0xaa40fe841f006e 0xde0bf8369014e 0xdc21280070001 0x6211817f06d2) (w 0x80420f80c50849 0x108c00083e10406 0x68c0d082268003 0x9bc13583ff084e)) (q (w 0x63c11e81c2800f 0x11641ad835f03a2 0xde113837b0702 0x6cc082800f031d) (w 0xdc2138179050e 0x1c15e813d07fe 0x804210841f084a 0x1e15481fb0406)))) (q (q (q (w 0xf840bf805d06d9 0x4207810d000e 0x2b40b440018846 0xde06c81d0801f) (w 0x18c0bf800b0841 0xd341a5848108b2 0xbdc21681b3031e 0x4211800f085e)) (q (w 0x10b2005c0030022 0x1084028817f005a 0x107c10181f707c2 0x4400084230016) (w 0xa440b9400b8006 0x29c1e3818f05ce 0xdb41b48489009a 0x10bc216817f0582))) (q (q (w 0xbec17e83e1083e 0x2c212820103fa 0x4421180030002 0x10bc006842c8003) (w 0x10ba005c2fb05fa 0x44c12c80790512 0x103c1b4801d08aa 0x5fc1b28481007a)) (q (w 0x1084166820107c2 0x107c005802903e6 0x10940f981fd0842 0x400884230852) (w 0x124c04381248017 0x4e424a829b053a 0xfc4009816b04ea 0xf400a842d081e)))))) (q (q (q (q (q (w 0xda4240801d00c6 0xf84210817f06ca 0x44211820303ee 0x32400580010852) (w 0x3600580110846 0xf82007c22d02dd 0xb60bf80138406 0x1084031835708b2)) (q (w 0xe617b842d03ee 0x10bc0b48367001d 0x34062841f0072 0x108c00084290016) (w 0xd40d140018022 0x36084842a8017 0x3cc037400f8002 0x23c087817302e2))) (q (q (w 0xce402680c301ea 0x4840134011809e 0xce4026817302e2 0x61401e8010804f) (w 0x12040f084210236 0x108c03982b50746 0xf84000842b001e 0x44005841e8023)) (q (w 0x10ac01780010856 0x461f0805b0002 0x4400581ef083d 0x4215800f0846) (w 0x460a38076801f 0x7d4017c09907c1 0xe623a842e806b 0xd4215403d85f2)))) (q (q (q (w 0xd600784250002 0xe2002c0050021 0x108401580050812 0x10ac0018035084a) (w 0x2da001c00f0002 0x8ac12281b103fe 0xeac22c835b03a2 0x25c11182b50742)) (q (w 0x10ac00784250006 0x3c212803d0002 0xe000842b005e 0x161f0806107e1) (w 0x71c0c88067004d 0xe8c1d5848106b6 0x107c0c082b5075a 0xb340ef81e70842))) (q (q (w 0x108c002808107c2 0x1094000842b0006 0xc21181eb001e 0xf82001c00f084a) (w 0x1ac216400581b6 0x1094000842b0006 0x87c0744001801e 0x79c0c540038426)) (q (w 0x4602d801a801f 0xc5c00881230115 0x415a83ad009a 0x31a00dc00f083e) (w 0x120400d804700ae 0xad40c083a3081e 0xa00dc18d0842 0xad400d83a30902))))) (q (q (q (q (w 0x63403082068037 0x194157801b07e2 0x71a002c005001e 0x414057400f81ee) (w 0x3ac214401b8202 0xae15382a9085e 0x2da017c34b016d 0xe61c5803586b6)) (q (w 0x4d41b6403d84b2 0xf840f4842302fe 0x4404581510402 0xfc40e38003008e) (w 0x107c000842d0196 0x12041b6831703fa 0x7a4211817f06ca 0x7cc210820107c2))) (q (q (w 0xa2000c0050856 0x107c00082cd05fa 0x7cc0fe84230842 0x8ec002842b03d2) (w 0x40d184248003 0x9b401d4003814e 0x74001841f04ea 0x7b401684228007)) (q (w 0x562002c00306d2 0xef4145842102c6 0xf84217811303f6 0x5fc0b484550456) (w 0x2dc211834d004a 0xda413b82a90066 0x1420f81b30006 0x4605f8001084a)))) (q (q (q (w 0x10a400ec0390169 0x107c0d9801104d6 0x460008425000a 0x1420f81b30039) (w 0xe0200ec001084a 0x9ac2138227006a 0x44207801d0852 0x1094002841f0366)) (q (w 0x78c21040118002 0x10bc14383bd0062 0xe0c08980eb04b2 0x2dc1a6834b08aa) (w 0x1420f81b30556 0x10a41388001084a 0x7600883ff04de 0xe0c08982c701ad))) (q (q (w 0xd341a582a708aa 0x108c0b480b7085e 0x9bc1388429003a 0x107c0d9801107fe) (w 0x10940018369000a 0x841f040038002 0x11641c1817f0056 0x107c0d9802f0006)) (q (w 0xf82002c001084a 0x4f420781f70106 0x5fa008c2bd092a 0x4212822d02ce) (w 0x10a4153842f0512 0xc00280110552 0xdb2002c0050026 0x80c1f0817f01aa))))))) (q (q (q (q (w 0x103a008c00507fe 0x10a415e801f000e 0x5fc05a802b07c2 0x2dc1a584590706) (w 0xffc008841f0366 0xc0008425000a 0x84c00c842c800b 0x12c007844502b6)) (q (w 0xffc24a840f021a 0x107c1f081b30066 0x78c21081ed03e2 0xc00284230556) (w 0x5a001c001084a 0x1441f0822d0406 0x421282e505fe 0x7dc01140058006))) (q (q (w 0x6cc1b2841f0902 0x4212803703a2 0x1421782f7085a 0x4212822f0006) (w 0x140048422800b 0x140f68422800f 0x26144803c800b 0xa5c07f801b0259)) (q (w 0x3e17381330526 0x109c02c828f0495 0xe64007828702f2 0xce41a5805306b6) (w 0x2dc1a6845506aa 0x107c0d980090852 0x10bc0028001084a 0xc003842d05ee)))) (q (q (w 0x109408d80848007 0x16001842b0002 0x60400a805b004d 0x12041d680050842) (w 0x421282b50746 0xad403a80030856 0xc2158001084a 0x1e001800c800b)) (w 0x107c00281ef07c1 0x10ac00084250016 0x384230006 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok289844 : (runProg 5 (evenMask 217) (s289844,get4 s289844 0) p289844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h32 h33 h44 h52 h56 h58 h59 h64 h79 h108 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u37 (R u33 Z1878 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R u33 Z3967 33) u79 79)
  have u17 := (R u33 Z3989 33)
  have u81 := (R u33 Z3991 33)
  have u53 := (R u33 Z4091 33)
  have u117 := (R u33 Z4092 33)
  have u31 := (R u32 (R u27 (R u15 Z1559 15) 27) 32)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have good : Claims4 f s289844 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u108 Z2268 108),Z4022,(R u65 Z19 65)⟩,⟨Z671,Z2799,Z671,Z671⟩,⟨(R u56 (R u32 Z1197 32) 56),Z3331,(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨Z1799,Z3782,Z1799,Z1799⟩⟩,⟨⟨Z179,Z2369,(R u33 Z4081 33),Z179⟩,⟨Z922,(R u121 Z2943 121),Z922,Z922⟩,⟨Z1325,Z3512,Z1325,Z1325⟩,⟨(R u101 Z1936 101),Z3858,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z2460 u16 16) u44 44) u64 64),Z4123,(R u65 Z443 65)⟩,⟨Z992,(R u57 Z3106 57),Z992,Z992⟩,⟨(R (R Z1445 u91 91) u96 96),Z3616,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2117,Z3881,Z2117,Z2117⟩⟩,⟨⟨(R u27 (R u15 Z531 15) 27),Z2639,(R u27 (R u15 Z531 15) 27),(R u27 (R u15 Z531 15) 27)⟩,⟨(R u85 Z1104 85),(R Z3209 u122 122),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1532,Z3715,Z1532,Z1532⟩,⟨(R u108 Z2251 108),(R u33 Z3926 33),(R u108 Z2251 108),(R u108 Z2251 108)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 Z2311 101),Z4031,(R u65 Z63 65)⟩,⟨Z707,(R u56 Z2811 56),Z707,Z707⟩,⟨Z1220,Z3339,Z1220,Z1220⟩,⟨(R Z1813 u97 97),Z3789,(R Z1813 u97 97),(R Z1813 u97 97)⟩⟩,⟨⟨Z287,Z2379,(R u33 Z4089 33),Z287⟩,⟨Z926,(R u121 Z3027 121),Z926,Z926⟩,⟨(R Z1339 u122 122),Z3522,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u101 Z1985 101),Z3862,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨Z472,Z2541,Z4132,Z472⟩,⟨Z1017,(R u121 Z3137 121),Z1017,Z1017⟩,⟨(R u85 Z1482 85),Z3620,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R (R (R Z2143 u34 34) u44 44) u58 58),Z3886,(R (R (R Z2143 u34 34) u44 44) u58 58),(R (R (R Z2143 u34 34) u44 44) u58 58)⟩⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z2645,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1111 85),(R (R (R Z3234 u31 31) u59 59) u64 64),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1544,Z3721,Z1544,Z1544⟩,⟨(R u108 Z2255 108),Z3932,(R u108 Z2255 108),(R u108 Z2255 108)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2325,Z4038,(R u65 Z68 65)⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R u56 Z2869 56),(R (R (R u15 Z747 15) u16 16) u31 31),(R (R (R u15 Z747 15) u16 16) u31 31)⟩,⟨(R u121 Z1268 121),Z3433,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R (R Z1842 u34 34) u35 35) u44 44) u52 52),Z3827,(R (R (R (R Z1842 u34 34) u35 35) u44 44) u52 52),(R (R (R (R Z1842 u34 34) u35 35) u44 44) u52 52)⟩⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u39 39),(R u15 Z2392 15),Z4103,(R (R (R Z323 u3 3) u5 5) u39 39)⟩,⟨(R Z932 u81 81),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z3572,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨Z2011,Z3870,Z2011,Z2011⟩⟩,⟨⟨Z495,(R (R (R Z2567 u34 34) u52 52) u58 58),Z495,Z495⟩,⟨Z1040,(R (R Z3180 u58 58) u64 64),Z1040,Z1040⟩,⟨Z1500,Z3656,Z1500,Z1500⟩,⟨(R (R (R (R Z2191 u35 35) u41 41) u44 44) u59 59),Z3906,(R (R (R (R Z2191 u35 35) u41 41) u44 44) u59 59),(R (R (R (R Z2191 u35 35) u41 41) u44 44) u59 59)⟩⟩,⟨⟨(R u108 Z611 108),Z2688,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u21 Z1133 21),Z3260,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),Z3759,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64)⟩,⟨(R u108 Z2259 108),(R u33 Z3947 33),(R u108 Z2259 108),(R u108 Z2259 108)⟩⟩⟩,⟨⟨⟨Z141,Z2345,Z4047,Z141⟩,⟨Z818,(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59),Z818,Z818⟩,⟨Z1288,Z3458,Z1288,Z1288⟩,⟨(R u101 Z1891 101),Z3831,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z400,Z2425,Z4113,Z400⟩,⟨Z969,Z3096,Z969,Z969⟩,⟨Z1435,Z3579,Z1435,Z1435⟩,⟨(R u121 Z2100 121),Z3876,(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩,⟨⟨Z505,(R (R (R (R Z2615 u35 35) u49 49) u52 52) u59 59),Z505,Z505⟩,⟨(R u85 Z1062 85),Z3188,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u32 Z1512 32),Z3708,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u108 Z2198 108),Z3917,(R u108 Z2198 108),(R u108 Z2198 108)⟩⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z2753,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,⟨(R u85 Z1167 85),Z3293,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1757,Z3764,Z1757,Z1757⟩,⟨(R u108 Z2264 108),Z3959,(R u108 Z2264 108),(R u108 Z2264 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u108 Z2269 108),Z4023,(R u65 Z21 65)⟩,⟨(R Z694 u16 16),(R (R Z2802 u117 117) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u32 Z1199 32),Z3333,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z1801,Z3784,Z1801,Z1801⟩⟩,⟨⟨Z181,Z2371,(R u33 Z4083 33),Z181⟩,⟨Z923,(R u121 Z2944 121),Z923,Z923⟩,⟨(R Z1336 u122 122),Z3514,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u101 Z1937 101),Z3859,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z2461 u16 16) u44 44) u64 64),Z4125,(R u65 Z449 65)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u57 Z3118 57),(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,⟨(R u21 Z1456 21),Z3617,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58),Z3883,(R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58),(R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58)⟩⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z2641,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,⟨(R u85 Z1106 85),(R Z3210 u122 122),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1533,Z3716,Z1533,Z1533⟩,⟨(R u108 Z2252 108),Z3928,(R u108 Z2252 108),(R u108 Z2252 108)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z2317 101),Z4032,(R u65 Z64 65)⟩,⟨Z720,Z2850,Z720,Z720⟩,⟨Z1235,Z3341,Z1235,Z1235⟩,⟨(R Z1814 u97 97),Z3791,(R Z1814 u97 97),(R Z1814 u97 97)⟩⟩,⟨⟨Z288,Z2382,(R u33 Z4097 33),Z288⟩,⟨Z929,(R u121 Z3028 121),Z929,Z929⟩,⟨(R Z1340 u122 122),Z3563,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u101 Z1995 101),Z3863,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨Z475,(R (R (R (R Z2562 u34 34) u49 49) u52 52) u58 58),Z4167,Z475⟩,⟨Z1020,(R u121 Z3138 121),Z1020,Z1020⟩,⟨(R u85 Z1487 85),Z3652,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u108 Z2158 108),Z3900,(R u108 Z2158 108),(R u108 Z2158 108)⟩⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z2675,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z1128,(R (R (R Z3236 u31 31) u59 59) u64 64),Z1128,Z1128⟩,⟨Z1545,Z3722,Z1545,Z1545⟩,⟨(R u108 Z2256 108),Z3938,(R u108 Z2256 108),(R u108 Z2256 108)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2329,Z4039,(R u65 Z69 65)⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R (R (R u15 Z748 15) u16 16) u31 31),(R (R (R u15 Z748 15) u16 16) u31 31)⟩,⟨(R u121 Z1271 121),Z3434,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z1843 u35 35) u44 44) u52 52),Z3828,(R (R (R Z1843 u35 35) u44 44) u52 52),(R (R (R Z1843 u35 35) u44 44) u52 52)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u15 Z2401 15),Z4104,(R (R Z352 u69 69) u79 79)⟩,⟨Z936,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z936,Z936⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z3574,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59)⟩,⟨(R u56 Z2028 56),Z3873,(R u56 Z2028 56),(R u56 Z2028 56)⟩⟩,⟨⟨Z499,(R Z2588 u122 122),Z499,Z499⟩,⟨Z1041,(R (R Z3181 u58 58) u64 64),Z1041,Z1041⟩,⟨(R u32 Z1501 32),Z3658,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R (R Z2193 u41 41) u44 44) u59 59),Z3907,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R Z2193 u41 41) u44 44) u59 59)⟩⟩,⟨⟨Z618,Z2689,Z618,Z618⟩,⟨(R u21 Z1141 21),Z3262,(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),Z3760,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64)⟩,⟨(R u108 Z2261 108),Z3949,(R u108 Z2261 108),(R u108 Z2261 108)⟩⟩⟩,⟨⟨⟨Z159,Z2348,Z4048,Z159⟩,⟨Z883,(R u121 Z2935 121),Z883,Z883⟩,⟨(R (R Z1311 u28 28) u58 58),Z3467,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨(R u101 Z1895 101),Z3833,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z402,Z2435,Z4114,Z402⟩,⟨Z972,(R u108 Z3097 108),Z972,Z972⟩,⟨Z1436,Z3602,Z1436,Z1436⟩,⟨(R u121 Z2102 121),Z3878,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩,⟨⟨(R u27 (R u15 Z518 15) 27),(R (R (R (R Z2618 u35 35) u49 49) u52 52) u59 59),(R u27 (R u15 Z518 15) 27),(R u27 (R u15 Z518 15) 27)⟩,⟨(R u85 Z1066 85),Z3198,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R u32 Z1513 32),Z3710,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u108 Z2201 108),Z3918,(R u108 Z2201 108),(R u108 Z2201 108)⟩⟩,⟨⟨(R (R Z668 u69 69) u79 79),(R u56 Z2764 56),(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,⟨(R u85 Z1170 85),Z3296,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R Z1760 u97 97),Z3775,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u108 Z2265 108),Z3960,(R u108 Z2265 108),(R u108 Z2265 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u108 Z2271 108),Z4024,(R u65 Z25 65)⟩,⟨Z699,(R (R Z2803 u117 117) u120 120),Z699,Z699⟩,⟨(R u56 (R u32 Z1200 32) 56),Z3335,(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨Z1808,Z3786,Z1808,Z1808⟩⟩,⟨⟨Z184,Z2372,(R u33 Z4085 33),Z184⟩,⟨Z924,(R (R u121 Z2945 121) u122 122),Z924,Z924⟩,⟨(R Z1337 u122 122),Z3519,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u101 Z1939 101),Z3860,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R u65 Z450 65),Z2485,Z4130,(R u65 Z450 65)⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R Z3129 u45 45) u53 53),(R (R Z1013 u28 28) u52 52),(R (R Z1013 u28 28) u52 52)⟩,⟨(R u85 Z1475 85),Z3618,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R (R (R Z2140 u41 41) u44 44) u58 58),Z3884,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R Z2140 u41 41) u44 44) u58 58)⟩⟩,⟨⟨Z565,Z2642,Z565,Z565⟩,⟨(R u85 Z1107 85),Z3211,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1536,Z3718,Z1536,Z1536⟩,⟨(R u108 Z2253 108),Z3929,(R u108 Z2253 108),(R u108 Z2253 108)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z2320 101),Z4033,(R u65 Z65 65)⟩,⟨Z723,(R (R Z2855 u117 117) u120 120),Z723,Z723⟩,⟨(R u57 (R u27 Z1239 27) 57),Z3384,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z1818,Z3792,Z1818,Z1818⟩⟩,⟨⟨(R Z298 u69 69),Z2388,(R u33 Z4099 33),(R Z298 u69 69)⟩,⟨(R Z930 u81 81),(R u121 Z3037 121),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z3569,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59)⟩,⟨(R u101 Z1996 101),Z3864,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨Z488,(R (R (R Z2563 u49 49) u52 52) u58 58),Z488,Z488⟩,⟨Z1036,Z3158,Z1036,Z1036⟩,⟨(R u85 Z1490 85),Z3653,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R Z2168 u122 122),Z3901,(R Z2168 u122 122),(R Z2168 u122 122)⟩⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z2681,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u21 Z1130 21),Z3258,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1546,Z3724,Z1546,Z1546⟩,⟨(R u108 Z2257 108),Z3939,(R u108 Z2257 108),(R u108 Z2257 108)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2341,Z4040,(R u65 Z71 65)⟩,⟨Z814,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z814,Z814⟩,⟨(R u121 Z1280 121),Z3436,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z1846 108),Z3829,(R u108 Z1846 108),(R u108 Z1846 108)⟩⟩,⟨⟨Z359,Z2413,Z4111,Z359⟩,⟨(R u27 Z945 27),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),Z3577,(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩,⟨(R u56 Z2031 56),Z3874,(R u56 Z2031 56),(R u56 Z2031 56)⟩⟩,⟨⟨Z502,(R Z2589 u122 122),Z502,Z502⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z3184 u58 58) u64 64),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u32 Z1503 32),Z3660,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R (R (R Z2194 u35 35) u41 41) u44 44) u59 59),Z3908,(R (R (R (R Z2194 u35 35) u41 41) u44 44) u59 59),(R (R (R (R Z2194 u35 35) u41 41) u44 44) u59 59)⟩⟩,⟨⟨Z651,Z2693,Z651,Z651⟩,⟨(R u85 Z1156 85),Z3263,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z3762,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64)⟩,⟨(R u108 Z2262 108),Z3950,(R u108 Z2262 108),(R u108 Z2262 108)⟩⟩⟩,⟨⟨⟨Z160,Z2365,Z4049,Z160⟩,⟨Z898,(R u121 Z2938 121),Z898,Z898⟩,⟨(R (R Z1312 u28 28) u58 58),Z3501,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3835,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨Z404,Z2437,Z4116,Z404⟩,⟨(R (R Z983 u81 81) u91 91),(R Z3100 u122 122),(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,⟨Z1440,Z3614,Z1440,Z1440⟩,⟨(R u121 Z2106 121),Z3879,(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩,⟨⟨(R u15 Z519 15),Z2630,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z3206 u122 122),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u32 Z1515 32),Z3712,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2222,Z3922,Z2222,Z2222⟩⟩,⟨⟨(R Z669 u69 69),Z2796,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1182,Z3302,Z1182,Z1182⟩,⟨(R Z1761 u97 97),Z3776,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u108 Z2266 108),Z4017,(R u108 Z2266 108),(R u108 Z2266 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u108 Z2273 108),Z4026,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z704,Z2806,Z704,Z704⟩,⟨(R u56 (R u32 Z1202 32) 56),Z3337,(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨Z1811,Z3787,Z1811,Z1811⟩⟩,⟨⟨Z284,Z2375,(R u33 Z4087 33),Z284⟩,⟨Z925,(R u121 Z3026 121),Z925,Z925⟩,⟨(R Z1338 u122 122),Z3521,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u101 Z1941 101),Z3861,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨Z459,(R u121 Z2516 121),Z4131,Z459⟩,⟨(R (R Z1014 u28 28) u52 52),(R u121 Z3132 121),(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,⟨(R u85 Z1481 85),Z3619,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58),Z3885,(R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58),(R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58)⟩⟩,⟨⟨Z567,Z2644,Z567,Z567⟩,⟨(R u85 Z1109 85),(R (R (R Z3233 u31 31) u59 59) u64 64),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1543,Z3719,Z1543,Z1543⟩,⟨(R u108 Z2254 108),Z3930,(R u108 Z2254 108),(R u108 Z2254 108)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u101 Z2322 101),(R u33 Z4036 33),(R u65 Z67 65)⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u56 Z2863 56),(R (R (R u15 Z745 15) u16 16) u31 31),(R (R (R u15 Z745 15) u16 16) u31 31)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z3432,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R (R (R Z1839 u34 34) u35 35) u44 44) u52 52),Z3823,(R (R (R (R Z1839 u34 34) u35 35) u44 44) u52 52),(R (R (R (R Z1839 u34 34) u35 35) u44 44) u52 52)⟩⟩,⟨⟨Z300,(R u15 Z2389 15),(R u33 Z4101 33),Z300⟩,⟨(R Z931 u81 81),Z3052,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z3570,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59)⟩,⟨(R u101 Z1997 101),Z3868,(R u101 Z1997 101),(R u101 Z1997 101)⟩⟩,⟨⟨Z491,(R (R (R (R Z2565 u34 34) u49 49) u52 52) u58 58),Z491,Z491⟩,⟨Z1038,(R (R Z3179 u58 58) u64 64),Z1038,Z1038⟩,⟨(R u85 Z1493 85),Z3654,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2170,(R u33 Z3904 33),Z2170,Z2170⟩⟩,⟨⟨(R u108 Z610 108),Z2682,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u21 Z1132 21),Z3259,(R u21 Z1132 21),(R u21 Z1132 21)⟩,⟨(R Z1550 u96 96),Z3758,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u108 Z2258 108),Z3944,(R u108 Z2258 108),(R u108 Z2258 108)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2342,Z4042,(R u65 Z130 65)⟩,⟨Z816,(R u57 Z2925 57),Z816,Z816⟩,⟨(R (R Z1282 u81 81) u91 91),Z3439,(R (R Z1282 u81 81) u91 91),(R (R Z1282 u81 81) u91 91)⟩,⟨(R u101 Z1889 101),Z3830,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z363,Z2414,Z4112,Z363⟩,⟨(R (R Z959 u3 3) u17 17),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1434,Z3578,Z1434,Z1434⟩,⟨(R Z2058 u120 120),Z3875,(R Z2058 u120 120),(R Z2058 u120 120)⟩⟩,⟨⟨Z504,(R Z2591 u122 122),Z504,Z504⟩,⟨(R u85 Z1060 85),Z3186,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u32 Z1504 32),Z3707,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R (R Z2195 u35 35) u44 44) u59 59),Z3916,(R (R (R Z2195 u35 35) u44 44) u59 59),(R (R (R Z2195 u35 35) u44 44) u59 59)⟩⟩,⟨⟨(R (R Z665 u69 69) u79 79),(R Z2696 u120 120),(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,⟨(R u85 Z1166 85),Z3291,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1754,Z3763,Z1754,Z1754⟩,⟨(R u108 Z2263 108),Z3951,(R u108 Z2263 108),(R u108 Z2263 108)⟩⟩⟩,⟨⟨⟨Z161,Z2368,(R u33 Z4079 33),Z161⟩,⟨Z920,(R u121 Z2941 121),Z920,Z920⟩,⟨Z1316,Z3510,Z1316,Z1316⟩,⟨(R u101 Z1934 101),Z3854,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z2458 u16 16) u44 44) u64 64),Z4122,(R u65 Z437 65)⟩,⟨Z989,Z3105,Z989,Z989⟩,⟨(R (R Z1441 u91 91) u96 96),Z3615,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2112 u97 97),Z3880,(R Z2112 u97 97),(R Z2112 u97 97)⟩⟩,⟨⟨(R u27 Z522 27),Z2636,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u21 Z1078 21),(R Z3207 u122 122),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1525,Z3713,Z1525,Z1525⟩,⟨(R u108 Z2250 108),Z3923,(R u108 Z2250 108),(R u108 Z2250 108)⟩⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z2797,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R Z3314 u96 96) u120 120),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨Z1797,Z3780,Z1797,Z1797⟩,⟨(R u108 Z2267 108),(R u33 Z4020 33),(R u108 Z2267 108),(R u108 Z2267 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p289844 ok289844)
