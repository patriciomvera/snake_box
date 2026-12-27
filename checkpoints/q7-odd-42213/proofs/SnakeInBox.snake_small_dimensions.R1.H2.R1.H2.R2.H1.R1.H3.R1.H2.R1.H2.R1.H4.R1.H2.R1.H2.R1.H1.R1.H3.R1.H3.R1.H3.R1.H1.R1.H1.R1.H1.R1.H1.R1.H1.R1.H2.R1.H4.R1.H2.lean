import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2721609 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040468655) (lf 1728595) (lf 16577650871)) (node (lf 13490069641) (lf 1107989974220062870) (lf 53332555767885) (lf 3252619)) (node (lf 47830433718291) (lf 55531042054213) (lf 1153045214430625952) (lf 3178861)) (node (lf 123158188531856) (lf 6241755205) (lf 69826438291535) (lf 125356540198966))) (node (node (lf 11074084997) (lf 11879702673) (lf 50583239802948) (lf 68727664902236)) (node (lf 7674566190327676371080) (lf 532533) (lf 139103322218701) (lf 3178789)) (node (lf 819738705199775878) (lf 1026937276964864197) (lf 1892455) (lf 116557896908816)) (node (lf 56628540203047) (lf 6376005711) (lf 62129789829168) (lf 116561655005256))) (node (node (lf 10134560903) (lf 3691405331) (lf 51682885648406) (lf 9445881521099734106334)) (node (lf 12013723795) (lf 69823216672815) (lf 12913288357932669026382) (lf 3326251)) (node (lf 87971199107220) (lf 118211393167559) (lf 1974501) (lf 131951596797976)) (node (lf 1450121) (lf 14966972559) (lf 2023669) (lf 139652204838996))) (node (node (lf 9739988966106397196292) (lf 1098977826827436180) (lf 6376087635) (lf 141304224751809)) (node (lf 5704687637) (lf 4362477601) (lf 53332690051105) (lf 3227975)) (node (lf 2214797329) (lf 43985364615176) (lf 13429788193594314162220) (lf 2080894)) (node (lf 11611185293) (lf 101553310987325458780586000) (lf 16712114389) (lf 136354743648356)))) (node (node (node (lf 1106053) (lf 12819226767) (lf 6107619411) (lf 8523849851)) (node (lf 112709673787525) (lf 1007675) (lf 6510321741) (lf 3326211)) (node (lf 47832446984211) (lf 46734412128261) (lf 1876069) (lf 3244399)) (node (lf 1315079681447600132) (lf 3984911095072614285324) (lf 13503584176538181550126) (lf 138550679928886))) (node (node (lf 11074183301) (lf 11879686289) (lf 121510330671253) (lf 1153060609606975708)) (node (lf 1204243) (lf 1024065) (lf 1135030266232520908) (lf 3326245)) (node (lf 18143619768341) (lf 1630279) (lf 60480052543526) (lf 131951059927056)) (node (lf 12282355879) (lf 5302181903) (lf 17248952557) (lf 126457259802696))) (node (node (lf 11208351879) (lf 12148170899) (lf 122609976631447) (lf 9445881518900173848766)) (node (lf 29138736029715) (lf 140200686117051) (lf 123710025162959) (lf 3309875)) (node (lf 12483518610) (lf 127008023109831) (lf 1974473) (lf 1474612)) (node (lf 1433773) (lf 53331750412361) (lf 2056439) (lf 131955757547606))) (node (node (lf 9731907719) (lf 30239992635415) (lf 14967087323) (lf 141303956250849)) (node (lf 117110136283283) (lf 141300197744801) (lf 436900847076114464) (lf 3195211)) (node (lf 6509830161) (lf 936859236700815496) (lf 139104396091565) (lf 116560312827956)) (node (lf 1433647) (lf 132506252353743) (lf 16980549813) (lf 136354877866086)))) (node (node (node (lf 1409359877) (lf 1450033) (lf 14698586323) (lf 13946306041455445753914)) (node (lf 113809185431687) (lf 1126004372998078618) (lf 8389369941) (lf 3293449)) (node (lf 10256777044238822162438) (lf 11953940565911115702276) (lf 59930162274341) (lf 3187075)) (node (lf 15369347237) (lf 14027432077) (lf 132507191861423) (lf 117660629778496))) (node (node (lf 1105927) (lf 12953460881) (lf 1098995421161226388) (lf 2089087)) (node (lf 3422740499) (lf 1024045) (lf 53332690034775) (lf 3260711)) (node (lf 144128933447761928) (lf 56630687899719) (lf 9076870067985174806694) (lf 100065759117336)) (node (lf 15503515783) (lf 14027448519) (lf 9445818464107209818288) (lf 139651399532616))) (node (node (lf 13356032135) (lf 837769598330101906) (lf 1108007568553951430) (lf 141304359002337)) (node (lf 1677893637) (lf 140200551866551) (lf 140202699579599) (lf 3326271)) (node (lf 761883) (lf 1035945575462789254) (lf 68727060930661) (lf 1736788)) (node (lf 1417261) (lf 53331750395977) (lf 2056419) (lf 125359358771296))) (node (node (lf 13490004103) (lf 30239925518358) (lf 9224371956933029675162) (lf 9482770506747171700928)) (node (lf 117110136283269) (lf 140750441922720) (lf 123710025113761) (lf 3178833)) (node (lf 53330676293657) (lf 181425459019852) (lf 1080994217999302828) (lf 131953475846196)) (node (lf 4228243495) (lf 123709085556881) (lf 17114800375) (lf 138554572243056)))) (node (node (node (lf 4630683653) (lf 62126769446929) (lf 14698569875) (lf 17114816731)) (node (lf 26939175837705) (lf 483381) (lf 139103322218715) (lf 3211543)) (node (lf 118207768879239) (lf 125907571875973) (lf 59380406452260) (lf 1179664)) (node (lf 125906229502117) (lf 15906611405) (lf 1080995317645164718) (lf 131954281152576))) (node (node (lf 2617434119) (lf 3691421747) (lf 52232641470487) (lf 69827176546366)) (node (lf 10403094675) (lf 35738356211759) (lf 69825498701903) (lf 3195179)) (node (lf 17593863946248) (lf 56630687883271) (lf 1974503) (lf 117657945423896)) (node (lf 1368201) (lf 14966972615) (lf 811091) (lf 126458065109076))) (node (node (lf 40133852209159) (lf 29140413874196) (lf 1108007568553853078) (lf 141304358904033)) (node (lf 46730922074117) (lf 1144019321196298414) (lf 1144037465621446862) (lf 3293509)) (node (lf 761889) (lf 44535120453641) (lf 68727060930605) (lf 1884262)) (node (lf 7315234853) (lf 62128917192777) (lf 1859763) (lf 138553498501216))) (node (node (lf 110511187370117) (lf 855784546461073558) (lf 6510321755) (lf 3162371)) (node (lf 954862087049461892) (lf 1613893) (lf 1013431976714698912) (lf 3211615)) (node (lf 123708011454617) (lf 14631420108) (lf 62129856897103) (lf 109963377180726)) (node (lf 7449600047) (lf 8855378520966094717072) (lf 17114783959) (lf 139654889193596))))) (node (node (node (node (lf 155653) (lf 12819226791) (lf 5839167571) (lf 2039929)) (node (lf 13490135177) (lf 9076653868811560468630) (lf 68725987057749) (lf 3260675)) (node (lf 30238247673863) (lf 46734143692805) (lf 1859683) (lf 3309933)) (node (lf 1351717) (lf 7315497029) (lf 69826438291503) (lf 126456051843126))) (node (node (lf 10000375941) (lf 16174686383) (lf 50583239802900) (lf 139105067180253)) (node (lf 7674638247921714299016) (lf 8389140533) (lf 139103053717709) (lf 3195173)) (node (lf 963853893275631750) (lf 954875284611965060) (lf 56631493189671) (lf 117657408552976)) (node (lf 56628540137479) (lf 7449747535) (lf 62129789599792) (lf 117661166649416))) (node (node (lf 11208302727) (lf 11289668611578937106450) (lf 47834259308566) (lf 9445881521099734106302)) (node (lf 7748434236364146507923) (lf 11732417495893935570990) (lf 12913288357382577635406) (lf 3178801)) (node (lf 84122707067016) (lf 113812943986823) (lf 2040037) (lf 136349643374616)) (node (lf 96768164659336) (lf 16040714383) (lf 2056437) (lf 123159664394326))) (node (node (lf 9740205138888510980100) (lf 1098977826827436180) (lf 8255168603) (lf 141304224686305)) (node (lf 46732801122309) (lf 35738289045536) (lf 53332689952801) (lf 3293511)) (node (lf 4362346521) (lf 114912455614661) (lf 13429788191944442740780) (lf 100067638165556)) (node (lf 15906218149) (lf 101553901283135817486237712) (lf 16712114357) (lf 138553766936676)))) (node (node (node (lf 1204357) (lf 16040583343) (lf 5839151123) (lf 8389615707)) (node (lf 112161729912964) (lf 8254906427) (lf 8389402717) (lf 3350935)) (node (lf 47832446984199) (lf 55531042021381) (lf 59930162520133) (lf 3285391)) (node (lf 1315106069726666756) (lf 14027432133) (lf 140203907735783) (lf 139650191573046))) (node (node (lf 13221666949) (lf 16174686381) (lf 1098999269653364932) (lf 1153060609606910172)) (node (lf 1543675923) (lf 434221) (lf 1135028616763703500) (lf 3162407)) (node (lf 13745439023113) (lf 47834058006599) (lf 56631426072614) (lf 138548129792016)) (node (lf 11745419399) (lf 7449862223) (lf 16175177937) (lf 131954818023496))) (node (node (lf 13355835527) (lf 12550856883) (lf 118211661586583) (lf 9408965512754617893054)) (node (lf 46730922074131) (lf 106115691372719) (lf 140202833862871) (lf 3211583)) (node (lf 14631002258) (lf 118211393151111) (lf 2040009) (lf 1490998)) (node (lf 1532077) (lf 62127843434569) (lf 2023651) (lf 136353804124246))) (node (node (lf 110510650499207) (lf 34638307581975) (lf 16846135515) (lf 141303956119745)) (node (lf 99516071190661) (lf 141300197630113) (lf 53332622835744) (lf 3244363)) (node (lf 6510092321) (lf 647245) (lf 139104127590605) (lf 117659824472116)) (node (lf 3288719399) (lf 123709085573265) (lf 16443547861) (lf 138553901154406)))) (node (node (node (lf 2483101701) (lf 62126769446959) (lf 14295916691) (lf 17114833147)) (node (lf 113811198713999) (lf 4362559541) (lf 8389369933) (lf 3326217)) (node (lf 100615582834835) (lf 117111747322053) (lf 59380406698052) (lf 3219847)) (node (lf 12148056197) (lf 14832738501) (lf 140203773452495) (lf 123158187999296))) (node (node (lf 1543577607) (lf 16174817457) (lf 9003002017000365523092) (lf 69827243663455)) (node (lf 5570224147) (lf 1564735) (lf 69825498701915) (lf 3309863)) (node (lf 144128933447761928) (lf 47833655336967) (lf 15504023753) (lf 105563317338136)) (node (lf 127005875298439) (lf 14966989007) (lf 1007715) (lf 117661971955796))) (node (node (lf 7305658333200028598407) (lf 1482805) (lf 999917328870719638) (lf 141304359002305)) (node (lf 3556974613) (lf 140200551833775) (lf 1008928926708973774) (lf 3350935)) (node (lf 270357) (lf 1035945575865442438) (lf 62129722662989) (lf 1753174)) (node (lf 401453) (lf 62127843418185) (lf 2056403) (lf 126458870415456))) (node (node (lf 84122371432581) (lf 34088551759894) (lf 1810525) (lf 9482770506746634698944)) (node (lf 810731505810817156) (lf 1153027620231053472) (lf 141302345490593) (lf 3211601)) (node (lf 53330676293649) (lf 1695949) (lf 1135037413527748780) (lf 138550545711156)) (node (lf 3154436111) (lf 132506252353737) (lf 16712130775) (lf 139654083887216)))) (node (node (node (lf 4630814725) (lf 11215908654132681342992) (lf 1744981) (lf 17114816699)) (node (lf 44531361882121) (lf 8389091381) (lf 139103053766869) (lf 3277079)) (node (lf 118209782161559) (lf 125908377247941) (lf 15906676933) (lf 98965710602256)) (node (lf 1026919682631049348) (lf 14832738445) (lf 1974385) (lf 136352327729216))) (node (node (lf 4764917767) (lf 3959857203) (lf 47834326425623) (lf 69827176415294)) (node (lf 12013707411) (lf 69823350956087) (lf 69825364451415) (lf 3244331)) (node (lf 17593863929864) (lf 12027664488512367419398) (lf 2040039) (lf 123155503644696)) (node (lf 11879620745) (lf 16040714439) (lf 811059) (lf 131955623329876))) (node (node (lf 13745036271621) (lf 99517749035156) (lf 9076798001593970114710) (lf 141304358904001)) (node (lf 46732801155093) (lf 1581121) (lf 1144036915530088654) (lf 3342661)) (node (lf 761877) (lf 43985364631620) (lf 62129722466349) (lf 1966192)) (node (lf 892973) (lf 53331750363153) (lf 1728691) (lf 139653010145376))) (node (node (lf 13490004101) (lf 1107989974220161190) (lf 68725718605909) (lf 3187075)) (node (lf 954862087250813060) (lf 46734412161093) (lf 1153045214564941984) (lf 3277151)) (node (lf 123708011454609) (lf 5436448837) (lf 62129856897071) (lf 116560447045686)) (node (lf 4058562945784431820814) (lf 8855446076609906966672) (lf 17114783927) (lf 4058562945784431820814))))) (node (node (node (node (lf 155655) (lf 11745419407) (lf 6107603027) (lf 140754200477940)) (node (lf 7379382255801213173892) (lf 516155) (lf 6510321749) (lf 3293443)) (node (lf 47830433718279) (lf 55530236715013) (lf 6913040483) (lf 3342701)) (node (lf 55528894341157) (lf 5167947789) (lf 13503521126143398363182) (lf 131953610063926))) (node (node (lf 11074117765) (lf 106114751783057) (lf 46734747664404) (lf 9445872513900345131228)) (node (lf 7674638256168252850312) (lf 532525) (lf 1008927827197329612) (lf 3227941)) (node (lf 963870385950048390) (lf 1026932878649892996) (lf 61029808136231) (lf 125353990062096)) (node (lf 1324087980348203014) (lf 6375989319) (lf 62129655382064) (lf 123158724870216))) (node (node (lf 13355786375) (lf 12282405043) (lf 51682885550102) (lf 9445881521099733975230)) (node (lf 1220629) (lf 11732696719620923932718) (lf 123710025195735) (lf 3211569)) (node (lf 87971199107208) (lf 127008023060679) (lf 1876169) (lf 138548666662936)) (node (lf 385069) (lf 8781650092566125265038) (lf 2007251) (lf 125358687682646))) (node (node (lf 9740205143287027277828) (lf 134152566636692) (lf 6376087579) (lf 141304224686273)) (node (lf 99516071190675) (lf 106115691323553) (lf 53332622934096) (lf 3342663)) (node (lf 6509830169) (lf 14027399367) (lf 139104396091621) (lf 105565196386356)) (node (lf 15906218125) (lf 123709085573321) (lf 16980549861) (lf 139653278580836)))) (node (node (node (lf 1204359) (lf 16040452239) (lf 6107586579) (lf 8523833435)) (node (lf 1216014783430656015) (lf 12819325083) (lf 68725718556749) (lf 3178761)) (node (lf 10256632912558071889926) (lf 11953868503918762827780) (lf 59930162520101) (lf 3342703)) (node (lf 12148121765) (lf 14832771277) (lf 140203907735759) (lf 109964048269376))) (node (node (lf 13221798021) (lf 106114751766673) (lf 990909030104334484) (lf 1139548161054703836)) (node (lf 3422724115) (lf 8389042221) (lf 1135030266232471756) (lf 3211559)) (node (lf 18143619768329) (lf 56630151028807) (lf 60480052314150) (lf 139647641436176)) (node (lf 12282290311) (lf 7449731087) (lf 132507057660081) (lf 136352864600136))) (node (node (lf 11208417415) (lf 12282388627) (lf 122609976533143) (lf 141304359002361)) (node (lf 5704425491) (lf 140200686117047) (lf 140202833862863) (lf 3277119)) (node (lf 14631256219) (lf 127008023044231) (lf 1117024664420122824) (lf 1572928)) (node (lf 1532079) (lf 62128917192783) (lf 2023635) (lf 138552827412566))) (node (node (lf 10268778631) (lf 34088551858214) (lf 14967070931) (lf 141303419248833)) (node (lf 117108257235077) (lf 106115624206496) (lf 53332488618016) (lf 3293515)) (node (lf 35736342700049) (lf 745549) (lf 139104127590573) (lf 123157382692916)) (node (lf 4228259887) (lf 123709085556937) (lf 16443547829) (lf 139653412798566)))) (node (node (node (lf 4630585349) (lf 62125695688721) (lf 14698602707) (lf 16980599003)) (node (lf 113261375783055) (lf 532539) (lf 105181121531399715726983244) (lf 3293455)) (node (lf 118207768879251) (lf 125908377215173) (lf 59380406698020) (lf 3342715)) (node (lf 15369412773) (lf 15906480325) (lf 140203773452463) (lf 125357211287616))) (node (node (lf 2617319431) (lf 8855301943827497320592) (lf 1098999269653250196) (lf 69826438225983)) (node (lf 3025491222364862709779) (lf 35738356244535) (lf 53332690001999) (lf 3326247)) (node (lf 17593863946260) (lf 56629748359175) (lf 1892581) (lf 109961363914776)) (node (lf 1035927981531652230) (lf 16040730831) (lf 1007699) (lf 123159530176596))) (node (node (lf 1122313) (lf 3557187621) (lf 1108007568553951382) (lf 141304358969569)) (node (lf 5704458261) (lf 864796144299327662) (lf 1144037465621479638) (lf 3178821)) (node (lf 6241394709) (lf 1646665) (lf 62129722662957) (lf 1835104)) (node (lf 7315267629) (lf 62128917192781) (lf 2056371) (lf 131956428636256))) (node (node (lf 9731907717) (lf 105015642841239) (lf 53332555817045) (lf 9482770504547611443392)) (node (lf 954846693886673028) (lf 1153027620231053472) (lf 123709890896033) (lf 3342673)) (node (lf 106113677861009) (lf 1794253) (lf 1957999) (lf 139650057355316)) (node (lf 7449468967) (lf 123709085524113) (lf 16712130743) (lf 138555109113976)))) (node (node (node (lf 9463472261) (lf 11216124826914795126800) (lf 51132995624981) (lf 2072701)) (node (lf 26940249612297) (lf 1024059) (lf 123709890928845) (lf 3293463)) (node (lf 118209782145171) (lf 117111747289221) (lf 15906676901) (lf 100065222246416)) (node (lf 1368103) (lf 1695823) (lf 62129856946257) (lf 138551351017536))) (node (node (lf 4765048839) (lf 3557187603) (lf 52232641372183) (lf 69826371108926)) (node (lf 14161191059) (lf 69823350956079) (lf 69825364418639) (lf 3260715)) (node (lf 88520954929301) (lf 12027736546106405347334) (lf 1892553) (lf 125354526933016)) (node (lf 1450149) (lf 13893165199) (lf 679987) (lf 136353669906516))) (node (node (lf 40133852209157) (lf 134152566751396) (lf 6376104027) (lf 141304358772929)) (node (lf 3556941829) (lf 4362592305) (lf 1843297) (lf 3162439)) (node (lf 414348759649124364) (lf 40136872591368) (lf 68726792429645) (lf 2031736)) (node (lf 11879686309) (lf 62127843385361) (lf 9224480056518695862450) (lf 126459138850916))) (node (node (lf 10268844169) (lf 1107989974220161174) (lf 6241869909) (lf 3195139)) (node (lf 1237015) (lf 55530505183301) (lf 9445746397716005126304) (lf 3318163)) (node (lf 105563922038928) (lf 6241787981) (lf 69826572574799) (lf 117659958689846)) (node (lf 12819243183) (lf 8855446076609906933904) (lf 16577781975) (lf 12819243183))))) (node (node (node (node (lf 141838207991812) (lf 16040452263) (lf 5704933395) (lf 2056315)) (node (lf 95117487743109) (lf 483379) (lf 68725987057741) (lf 3318163)) (node (lf 47832447000599) (lf 55531042086981) (lf 15436906723) (lf 3211631)) (node (lf 55528894275589) (lf 7315628109) (lf 13503584177088541343790) (lf 136351656640566))) (node (node (lf 13221601413) (lf 12953460909) (lf 50583239688212) (lf 1153060609606975724)) (node (lf 7674638256168252833928) (lf 8389140525) (lf 1135030266232520916) (lf 3309861)) (node (lf 1253401) (lf 1026937276964839556) (lf 60480052543558) (lf 126453501706256)) (node (lf 1324114368627269638) (lf 7449731143) (lf 16175194349) (lf 125357748158536))) (node (node (lf 10134610055) (lf 12550840499) (lf 122609976631495) (lf 9445881521099197104318)) (node (lf 1677893651) (lf 106115691405495) (lf 140202833862875) (lf 3227955)) (node (lf 87971199090824) (lf 118210990497927) (lf 2040049) (lf 139648178307096)) (node (lf 163831125229612) (lf 1712209) (lf 2007219) (lf 126458199326806))) (node (node (lf 84122371432583) (lf 1499191) (lf 4501428942933745877018) (lf 141304224555201)) (node (lf 117108257235091) (lf 141300197744817) (lf 53332622934048) (lf 3162443)) (node (lf 4362346513) (lf 114912455614601) (lf 139104396091597) (lf 109963242962996)) (node (lf 1062946280693858444) (lf 114912858284177) (lf 16980549845) (lf 131956831289446)))) (node (node (node (lf 9798992004) (lf 8781505959783715618958) (lf 14430150867) (lf 8523833403)) (node (lf 96216999387271) (lf 16845889723) (lf 6241820749) (lf 3211529)) (node (lf 10256777027746147745798) (lf 11953940561512800755716) (lf 55531981545509) (lf 3252619)) (node (lf 11611185285) (lf 15906513101) (lf 140203907735727) (lf 116561118134336))) (node (node (lf 7231862348606289805445) (lf 132504104607917) (lf 1098999269653364884) (lf 1153060609204256988)) (node (lf 1812127763) (lf 1024053) (lf 1826911) (lf 3227943)) (node (lf 18143619751945) (lf 43435608825863) (lf 16040911047) (lf 1245208)) (node (lf 15503646887) (lf 4058707078566841466894) (lf 17248952497) (lf 138551887888456))) (node (node (lf 13355901063) (lf 12550824083) (lf 135804653068439) (lf 141304359002353)) (node (lf 46732801122323) (lf 140200686117039) (lf 140202699612375) (lf 3309887)) (node (lf 270363) (lf 1035941177416278150) (lf 1941613) (lf 1638472)) (node (lf 12483674284) (lf 62127843434513) (lf 2023603) (lf 139652339056726))) (node (node (lf 110511187370119) (lf 34088551858198) (lf 16846151899) (lf 9482770506747171700960)) (node (lf 117110136316053) (lf 140750441922736) (lf 123710025212065) (lf 3342667)) (node (lf 53328528744465) (lf 745551) (lf 139104127393965) (lf 126455917625396)) (node (lf 7449485359) (lf 132506252353741) (lf 16443416757) (lf 136355548954736)))) (node (node (node (lf 2483200005) (lf 62126769446957) (lf 14430134419) (lf 16980598971)) (node (lf 113261375774854) (lf 8389140539) (lf 123709890978005) (lf 3162391)) (node (lf 100615582834823) (lf 117111478853765) (lf 55531914428452) (lf 83572547584016)) (node (lf 99517413499013) (lf 13758931085) (lf 1144046262788341934) (lf 126456722931776))) (node (node (lf 4764803079) (lf 1466419) (lf 1761367) (lf 69827176546398)) (node (lf 10134659219) (lf 69823350956091) (lf 69825498701911) (lf 3162411)) (node (lf 13745371906056) (lf 56630687948871) (lf 16175128777) (lf 116558433779736)) (node (lf 1368229) (lf 14027448463) (lf 1007667) (lf 125358553464916))) (node (node (lf 13745036271623) (lf 3557072917) (lf 1108003719927611542) (lf 141304358969537)) (node (lf 29138736029701) (lf 1144019871287689390) (lf 1144037465621479630) (lf 3227973)) (node (lf 270349) (lf 40136939708425) (lf 68727060930637) (lf 1867876)) (node (lf 368677) (lf 53331750395921) (lf 1859795) (lf 136354475212896))) (node (node (lf 10268778629) (lf 105015642742935) (lf 68725987057755) (lf 9482761497348356702400)) (node (lf 954862087250813074) (lf 140750441808032) (lf 1153045214564942032) (lf 3342685)) (node (lf 123705863905425) (lf 1794255) (lf 69826572574823) (lf 105565330604086)) (node (lf 4228243471) (lf 132506252353681) (lf 17114783975) (lf 139654620758136)))) (node (node (node (lf 10000343173) (lf 12953460911) (lf 51132995510293) (lf 8389501021)) (node (lf 6493974569610265067656) (lf 4362510381) (lf 139103322218709) (lf 3326231)) (node (lf 118209782145159) (lf 125908377182341) (lf 9003074083391570215076) (lf 109960827043856)) (node (lf 30239724199943) (lf 5436465223) (lf 62129789829200) (lf 139650862661696))) (node (node (lf 2582715319200744800263) (lf 3959873587) (lf 51682885648454) (lf 141304358756543)) (node (lf 10403111059) (lf 69823216705591) (lf 12913153249393756520526) (lf 3309867)) (node (lf 720660063086346376) (lf 12027736550504854511622) (lf 16175112393) (lf 126454038577176)) (node (lf 1351817) (lf 16040845519) (lf 67076786634802) (lf 138552693194836))) (node (node (lf 40133852274697) (lf 134152566751380) (lf 8255152219) (lf 141304224751841)) (node (lf 5704425477) (lf 4362592289) (lf 53332690051153) (lf 3211591)) (node (lf 1318945) (lf 43985364631560) (lf 13429734148748914294828) (lf 2064508)) (node (lf 15906250925) (lf 62128917192721) (lf 16980582645) (lf 131956697071716))) (node (node (lf 110511187435657) (lf 1107986125593821334) (lf 8389369947) (lf 3227907)) (node (lf 30238247673875) (lf 42336097181701) (lf 1153045214564843680) (lf 3342687)) (node (lf 123156108083344) (lf 7315529805) (lf 69826572574767) (lf 123157516910646)) (node (lf 11879702671) (lf 8855446076609772716176) (lf 16577781943) (lf 11879702671))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa023fdc331087d 0x99213cc2790b9e 0x9f212dc25b0b8e 0x182431d4281848a) (w 0x1ffe20184408ffb 0x200631085b50841 0xb3e16482cf039d 0x18aa401c5b50c75)) (q (w 0x1142315c62f0b86 0x4d2317c5f909a2 0x1a840c5480581b6 0x201e00386790cf6) (w 0x18e2404c1070269 0x244051480b8aee 0x1902048c3790116 0xc92406c5cd0ba6))) (q (q (w 0x10ac21785650056 0x10442f386150c4a 0x204605c8148901f 0x1102409c5b704dd) (w 0x171421648158b7a 0x8e4137442d886a 0x179c3098624886b 0x20662018422902f)) (q (w 0x3a40dc5f908a9 0x116240ec0e501d6 0xd04229c4530b9a 0x170412f44598992) (w 0x3c418b8430903f 0x1ac638586b09043 0x149a411c5c90c49 0x194c31448258a0a)))) (q (q (q (w 0x3bc21748278c26 0x195c326879c9053 0x1fe4330879e9057 0x1c4c374482b9056) (w 0x20be0bc8754905b 0x184c3144831828a 0x20d62f488269067 0x20ca41bc65d09f5)) (q (w 0x5e43a648398ca2 0x20f61a380529077 0x1e6a41fc5b9087d 0x20ac3fa87f70ca6) (w 0x1e1c2a587789057 0x210e2dc85169083 0x115a422c54b0e9d 0x182431b4847868a))) (q (q (w 0x212e2ef86049093 0x10fc426c5b50c6d 0x2146189842a909f 0x189a429c6090c71) (w 0x17bc41448558c26 0x215e15d863a9053 0x6340e748598c12 0x217634c810e90b7)) (q (w 0x96242fc227039d 0x7cc13648618472 0xc4c21641f383ee 0x218e11982f683ef) (w 0x2196239854f0c59 0x219e3d080ef0ecd 0x1a72434c5650c55 0x175431346878d0e))))) (q (q (q (q (w 0x179c3de469d8b8e 0x3bc3e0486b8bbe 0x3bc3dd486d8eea 0x1bf4376486f8ee2) (w 0x21c60e383710d7e 0x9fa439c5f30c09 0x17d43024875835a 0x3a4124825e90ef)) (q (w 0x21ee074800e90f3 0xea61d483ad109d 0x3a1d6c23305dd 0x17a4314484f868e) (w 0x71c34586c090fb 0x21fe2e284568d83 0x9f2440c40f085d 0x6b413c48838bf6))) (q (q (w 0x63416782ee910b 0x2226126827c910f 0x73a445c5bb0a2d 0x15dc31e488d8c2e) (w 0x2246122825e911f 0x73a34fc68b0d3d 0x159c315489383ba 0x225e126800e912b)) (q (w 0x73a44cc1a904f1 0x5e43b2489b85a2 0x5e43c8489d8eda 0x13cc314489f8f86) (w 0x22862a7862a89e7 0x9fa451c60d0c75 0x11c2452c5cd0bb6 0x128427b48a78c2a)))) (q (q (q (w 0x22ae2fd827e9153 0x71a456c5bd0849 0x17c430246bf8d7e 0x179c24f8838915f) (w 0x22ce44b827e9163 0x110245ac39306f1 0x45400748b79006 0x9fa45dc1191173)) (q (w 0x44c00748bd8c02 0x13aa460c117117f 0x23043c548c3896e 0x21ee078887a918b) (w 0x512235c46b0bb9 0xaec136407f80fe 0x1e3c32b87c0918f 0xdc441687069193))) (q (q (w 0x215a466c5851197 0x184c32048cf8b6e 0x1bac387867e91a3 0x1baa469c371000e) (w 0x12dc21f48d58e1e 0x236615d82e291af 0x73c12786170bb9 0x236e2dd826c849f)) (q (w 0x25a46ec23904d9 0x1a2c3444205840a 0x1a2e2dc85128d13 0x92c2ee48df8842) (w 0x238e12581ce91c3 0x1882472c403087d 0xaec46e48e78c12 0x23ae070842291d3)))))) (q (q (q (q (q (w 0x178c3a448ed890a 0x1e54180878c91df 0x23ce0b884e691e3 0x23d63c085510f09) (w 0x73a47bc3d909d9 0x41c22248f98c36 0x3f409c48fb896e 0x23fe1ef84ea91fb)) (q (w 0x71a480c3010841 0x19fc34086bb8d76 0x19fc0034903800e 0x16d4211467f8d02) (w 0x241624186818c42 0x108a483c3df09d9 0x1c32484c2590b7a 0x3f409a490b8d82))) (q (q (w 0x1e041808778921b 0x24461c18620921f 0x2182489c24504b9 0xc0c3d3491581b6) (w 0x154431049178616 0x246e11882ec9233 0x109a48ec8f1084d 0xf641ad491f8602)) (q (w 0x5c424188f69243 0x24962d985129247 0x23da375c6eb06e1 0xc041ad492782e2) (w 0x24ae0e582d49253 0x23da496c0db04b1 0xf7c38f492f890a 0xbe4212493187b2)))) (q (q (q (w 0x24d62db863a9267 0x19e633d8679000d 0x110a33dc4850845 0x12142734937820e) (w 0x24ee30489189273 0x4d249ec4af09cd 0x184c321493f818a 0x250e02e813a9283)) (q (w 0xde24a2c23904e1 0x9c24a3c4a30936 0x110a4a4c4430b7a 0x41c4a4494b8b7a) (w 0x253e06b813a929b 0x2546209824d0bb9 0x24ba4a9c1af0eed 0x242c2c2495582d6))) (q (q (w 0x2566207845492af 0x20b61b8882d0df1 0x20c0a344c38986 0x1d6c2a8875692b7) (w 0x257e1ec875a92bb 0xf6427249618e9e 0x259625b876092c7 0x259e0b5848b11ed)) (q (w 0x10c24b4c2f90859 0x124440c496b881e 0x149a4b7c0e112db 0x25b24b8c4430b72) (w 0x147412e497381aa 0x18142e485cf0c4e 0x2dc07a49758bc6 0xbdc11682ce92ef))))) (q (q (q (q (w 0x77412e497985e2 0x7760ef86270baa 0x18da4bdc3dd06bd 0x1244211497d8aee) (w 0x26062f0860492ff 0xb5e0e481cb05ad 0x260e00580090245 0x11424c2c66b10e5)) (q (w 0x131422849878992 0x105c22b4989882a 0x2636300811d1317 0x263e18088430849) (w 0x19124c8c11d001d 0x264e30082cd0996 0x14a24cac8f10849 0x14413f49978a0a))) (q (q (w 0x60c12d4999809e 0x267625584f69337 0x267e2c0858310e1 0x5124d0c5b90a55) (w 0x15dc4cb49a38086 0x269e2d98526934b 0x12844d4c3ed0a01 0xfa426484fe9357)) (q (w 0x26be1948530935b 0x154428c49b18aea 0x26d62ea825e9367 0xb1c165822f039d) (w 0x110a4dbc2f105ee 0xcc422249b99342 0x26f6194852a9377 0x9ea4dfc2c7039d)))) (q (q (q (w 0x96a4e0c5fb059a 0x266a010c01f0042 0x19744c949c3818a 0x27162b286269327) (w 0x271e3dd85770f71 0x27263e483310f55 0x224a4e5c3310885 0x97c132824703fa)) (q (w 0x3bc218426585ee 0x27361ee83609127 0x273e2f7840f1125 0x14024e8c2010c85) (w 0x1a2400349d3871e 0x275626284528d13 0x9fa4ebc4cb08a5 0xb4c44d49d98366))) (q (q (w 0x226e103827a85a7 0x914140820304fd 0x172430b81cf13b7 0x277e265881a93bb) (w 0x49600580090249 0x27860ce82b304f1 0x16924f1c5770b41 0xb4c14049e587ba)) (q (w 0x27a6282852a93cf 0x181c31349eb8662 0x279e2fd89e693db 0x27be16685fb0501) (w 0x3d24f8c5510eb5 0x9ea4f9c00d0012 0xf7438b49f5809a 0x27de24f842e8e2f))))))) (q (q (q (q (q (q (w 0x23e24fcc2a90f11 0x27ee32486450b1e 0x1eba4fec2a90fd5 0x235436b49ff8552) (w 0xbda36bc30f06e2 0x174428f48d5845e 0x99613282f08ba3 0x191e32385c90c91)) (q (w 0x19263d783010fc5 0x244a024c0490409 0x173c40f42058bc6 0x28062f48838903f) (w 0xea2449c5ef1125 0x1a1400343a9897a 0x19f633e80068d0b 0x71a003c683000d))) (q (q (w 0x1ae40e346838d6e 0x71e35e81c68d6f 0x90a35cc6c70485 0x1b9c1b842438d92) (w 0x1b1e37483708d7b 0xdc2364c6ed06e1 0x1c5430843718dde 0x1a5e38886968c23)) (q (w 0x1b72355c7110d55 0x1c4434146dd8e22 0x1af638886bc8d07 0x19f2351c7130d45) (w 0x1c4c35b467d8e26 0x1b1e38986c68d6f 0x1aba352c70f0d49 0x1c3c37046af8e1e)))) (q (q (q (w 0x1ae638786b88dc3 0x71a003c70b000d 0x1bf434841c78e16 0x1a5637e86948d23) (w 0x1b8a36cc6fd0db1 0x1bf434246e38dfa 0x1b2637e86c88d0b 0x1aa2368c6d30da1)) (q (w 0x1b4c35a46a98da6 0x1a4e36986928d6b 0x203a0eec5e903b9 0x2404846d386ea) (w 0x1b9e26683788123 0x1b9a374c317001d 0x174c31446e7898e 0x1bb624f85e7085e))) (q (q (w 0x220a11ac1fd0469 0x38421246ef85a6 0x7541c188708dfb 0xb52385c5150a2e) (w 0x184c46886450416 0x102c199867e8e1f 0x1dba388c441088a 0x1ec2389c7710aee)) (q (w 0xb8a38ac7e50602 0x45c007476f8432 0x280e0c98260901f 0x281e2f48a05848a) (w 0x3a504c5c31369 0xfa427b4a0b835a 0x179c4194a0d899a 0x26fa508c49f141f))))) (q (q (q (q (w 0xbdc1788225045a 0x284e17c8432937f 0x27a50ac23704dd 0x97250bc1fd0412) (w 0x1b541864a198052 0x14542d986209437 0x101c20288d2943b 0x288606a8426943f)) (q (w 0x2882511c3d906c1 0x60c28b4a25890a 0x108406285b904b6 0x78c2b84a27884e) (w 0x189c314825d0732 0x2232514c5c90b9e 0x2236315862903be 0x1912515c5f31301))) (q (q (w 0x8940e74a2d8c26 0x3fc33f4a2f845a 0x28ce15982ec9463 0xdc2451c4b31145) (w 0x167a51ac3cd07aa 0x174c22b4a378aa6 0x13b443285a49473 0x28ee003869a90cb)) (q (w 0x1c0c2b14a3d8222 0x9041374a3f8d92 0x1082521c0ff1483 0x12cc2734a4588ea) (w 0x28b2524c475148f 0xb343b04a4b8bf2 0xe642b84a4d8e96 0x29462678378949f)))) (q (q (q (w 0x18a2529c5bd04dd 0x11e45234a558c2e 0x295e1cb808a948f 0x18a21a1c34306d1) (w 0xd043174a598732 0x2976251885094b7 0x149a52fc0c70d09 0x9b2530c5050aee)) (q (w 0x194c5164a638b6e 0x1b4430782c294cb 0x29a61ea84ec94cf 0x13b2535c1031461) (w 0xb343374a6d8906 0x2872537c2f705da 0x1b32538c5510906 0x71e14282c5038e))) (q (q (w 0x192a162c2b305e5 0x17bc41042f38bf2 0x29ce08f89909043 0x29d60f681ef0c71) (w 0x29de0f681ef0c79 0x158253cc65310a9 0x29d22b0c6bd0e02 0x298e0f681eb14c6)) (q (w 0xf8e1f186bd0de1 0x1bc62fe834508a1 0x29ee18686890db5 0x193c4684a7d8032) (w 0x196c16682ee94ff 0x7b40f582729503 0x2a1628285be9507 0x2a1e2ae830711bd)))))) (q (q (q (q (q (w 0x265a544c03b0a55 0x1452545c1ef03d6 0xc1c50f4a8d8a0a 0x149a547c423084e) (w 0x2a4e1d28a918756 0x2a2254ac5e91121 0x14142894a898072 0x2a661e486ea952f)) (q (w 0x1e1254dc5e91225 0x2a763c487770cca 0x2a7e1c083870a31 0x2a8637580c70cfd) (w 0x18a2551c2c30c71 0x2a962f482630baa 0x18ea553c6c10e09 0x1e62554c2b70c1e))) (q (q (w 0x1fca555c64f0ca6 0x2aae555879f0cca 0x1fc43ce865b0ff1 0xe1c2894aab9556) (w 0x2abe2f787be955b 0x18da558c5051511 0x2ace25c84eb0746 0x3a286c50d0b7d)) (q (w 0x162c33b4ab5805a 0x211a55bc6450c96 0x17a45574847881e 0x2ae63008280955f) (w 0x116a55dc2b30c75 0x12bc2294abd80a2 0x2b060c18518957f 0x18e255fc329157d)))) (q (q (q (w 0xe4c2544ac38c1e 0x2152563c431158b 0x20ca564c5e90ad2 0x2b362f48acb8c9e) (w 0x20061bd837f1001 0x2b3e36487030abd 0x9dc22d4ad183b6 0xaf41714ad38c96)) (q (w 0x2a0411789fa95ab 0x2a0632d85fb059a 0x18041a3811f08ad 0x2b66207845a95af) (w 0x9ba56dc4050841 0xb3c4fd48cf919e 0xc141ae49fb8cb6 0x2b7e11f826e95bb))) (q (q (w 0x114a378c40f0de1 0xe4c1924ae18652 0x3a4571c42f0862 0xe842734ae58016) (w 0x73c2b4862695cf 0x1144027812095d3 0xbe41ae4aeb88aa 0x10bc45a843095db)) (q (w 0x12e425986c8916b 0x12e425986ea95df 0x29162028a4495e3 0x1692579c64d10a9) (w 0x11cc2734af58aa2 0x2be624184e695ef 0x139a57dc3d709d9 0xf6c3904afd8916))))) (q (q (q (q (w 0x2b2656482ce95ff 0x116a580c5d504c1 0x237a581c0fd0652 0xde2582c4830aa2) (w 0x103c4104b078682 0x2c2630586209043 0x10c2467c2bb119d 0x286412f4b0b81d2)) (q (w 0x2c3610585989433 0x2bca587ca4b11a2 0x1041b44b1194b2 0x2c562bb87589627) (w 0x2c5e1a3811f08a5 0x205a58cc417001d 0x13aa58dc5670946 0x2c761e4835b074a))) (q (q (w 0xb8a4bfc0d512fd 0xcb45484b1f9516 0xbf42ae85129523 0x2c8e1ca83249643) (w 0xcea549ca9309d5 0x2b9c276433b807a 0xae40d0826c95cf 0x2c9e0d18270964b)) (q (w 0x1afc35d868514d6 0xe8c1cf85269653 0x3a549ca931657 0x161a596c06900ea) (w 0x133c2284b2f8e0e 0x2cce0ec81889663 0x2cd618580d9084d 0x14bc59bc3bb069d)))) (q (q (q (w 0x2ce624b83788a5f 0x2cf62158b3b893a 0x129e2568375094d 0x1e003869b0219) (w 0x5bc256c3db09d5 0x2cfe0b589388d37 0x2d060ce80fd04f1 0x21225a1c3e509fd)) (q (w 0x197c4254b458aee 0x2d1e32a88ae9097 0x16825a4c5e10861 0x3ac0a34b4b8aa2) (w 0x17a41324b4d80f2 0x25025a7c66704cb 0x13bc2794b518bf6 0x2d4e331862489e7))) (q (q (w 0x18925aac49f0859 0xc045134b578aca 0x27662ff89d8944f 0xd3a5acc30106b9) (w 0x115422b84c9008a 0x22be32b88ae96b7 0x25025aec11b08a9 0x19944db4b5f8ca6)) (q (w 0x2d861ec84ea936f 0x2d8e2ef86610c09 0x2d9608d88a508ad 0xd3a5b3c06f001d) (w 0x2dae22a8b698772 0x17cc20b8b6d88ae 0x15e4196852696df 0x2dce16782f096e3)))))))) (q (q (q (q (q (q (q (w 0x1040a34b7591aa 0x1b541874b778282 0x17bc12f4b798cf2 0x26864d087fa96f7) (w 0xacc07e8279033a 0xcc43fe8b7d9376 0x226e105889a96ff 0x28825c0c40f08ad)) (q (w 0x7642b04a218602 0x40408286888ac3 0x1bac1b887111707 0x77e0ef82ee970b) (w 0xcac1d4c3a9075d 0x1a9437543af8afa 0x2e261b984a4970f 0x23e25c5c40f0855))) (q (q (w 0xb4c32386451136 0x2e3e1808516971b 0x18aa4e6c05f1399 0x17c4bd4b91893e) (w 0x26fe0bd89be92f7 0x108a5c9c3f309fd 0x10ba5cac45d08c2 0x17845cbc42b0056)) (q (w 0x2e6e0b284ec9733 0x96c12f82491569 0x2e7e0698134973b 0x5c409a4ba182ca) (w 0x2e9625b8b3e9747 0x10ba5d3c3f309ed 0x96a5d4c4550b82 0x162c3204bab832a)))) (q (q (q (w 0xf9427c4bad8bee 0x13343234baf8992 0x2ece18c83689763 0x50a5dac5fd08ad) (w 0xc542184bb78106 0x15b42f288549773 0x2ef6352818a9777 0x13fa4fbc5e713ed)) (q (w 0xee422b4bbf87d6 0x17cc22a4bc188aa 0x115c1dc84d69787 0xe4c2184bc588aa) (w 0x2b1c2174bc7885e 0x2f261a4862e958f 0x11525e5c4d11785 0x15c2027c451009e))) (q (q (w 0xd2c2294bcd872a 0x17cc207804e979f 0x2f4e026845697a3 0x2f562b285670649) (w 0x19125ebc05f0271 0x17c4586c641161a 0x216625b885897b3 0x29725dcc5eb1771)) (q (w 0x2d5a52ec40f0bce 0x174c0274b578bca 0x274c3154bdb8b92 0x199c0bc84fa93a7) (w 0x2f7e2bb885297bb 0x30a5f0c3150859 0x4540728249082e 0x2f3e08c8bce97c7))))) (q (q (q (q (w 0x18a2453c4c5114d 0x17944e24be58cce 0x10ac2e98624938b 0x2f9e2f3838b071e) (w 0x8e45f4c2bb04dd 0x168a5f6c10717d7 0x13a5f7c21907ba 0xecc1b44bf1882a)) (q (w 0x464229806f17e7 0x2fde1a7845097eb 0x2e2a5fcc0ef1101 0x105422a4bfb862a) (w 0x2ffe309899297fb 0x300608b806f0289 0x161a601c66310d1 0x19343024c0583ea))) (q (q (w 0xb3413c46058bbe 0x127c2f3842a980f 0x127c32888169813 0x302e0d7827e902f) (w 0x303607785ef04c1 0x1804021804516c9 0x303e1ba84d68087 0x2152608c60112b1)) (q (w 0x17b413041df83be 0x20c0a24c13848a 0x304e0ca8c12982b 0x2c6260bc81504e1) (w 0x17f42298455069a 0x654123825c9633 0x217e10f885e9833 0xc9a60dc5ff04f5)))) (q (q (q (w 0x211a60ec02b0852 0x17fc47048478bfa 0xafc160887091c3 0x14ac0fa81a4983f) (w 0x15442894c218a4e 0x18841c0835a9847 0x1c62612c55707a6 0x5c43974c2782e6)) (q (w 0x126420a88a69853 0xf941f68378914f 0x2d461698b509857 0x76012801d0385) (w 0x2cc2012c5eb17f5 0x114a598c5f9082a 0x12744284bfb8236 0x2ef65de86ba90a3))) (q (q (w 0x83610683c30b31 0x42c138803d0885 0xaec25b88b6985b 0x17bc0788a02916f) (w 0x21d608f88749407 0x48a617c4cb17f5 0x9ec14881ad017e 0x30c637087088247)) (q (w 0x2fe2426c84d0881 0x982619c5e9093e 0x15c43134c358bb6 0x103c5dc4c378942) (w 0xf7c0b988649873 0xe0c1ad48658432 0x30f62f188729877 0x30fe30484b70c6d)))))) (q (q (q (q (q (w 0x116a620c48b09d9 0x17b460c4c4381fa 0x31160b0813a9833 0x4fa465c8cb0b0d) (w 0x92c13d4c4780da 0x29a62408a689893 0x23ca625c3b30a01 0x16d446b48f3896e)) (q (w 0x2d7a626cab3073e 0x21ca627c5fb059a 0x1dc0a34c518bbe 0x274e25089d298a7) (w 0x307262ac40f13ed 0x177c5794c1d8726 0x22062f0888095e7 0x2eea5e1c40f1785))) (q (q (w 0x17c43024bbb8ca6 0x2fe62f78bf88c0b 0x2f2a506c6591419 0xe345f34bcb881e) (w 0x2f962f48be497cf 0x1b4a43ac60110e9 0x17bc57246d38936 0x2a1e2468a8695cb)) (q (w 0x2dba5b2c60116c9 0x184c5884b6f801a 0x221e32988869623 0x2c3a514c5c11451) (w 0x196c5ba4b0f8bf2 0x2b2632d8ac896eb 0x2ba262bc667137d 0x18045694ae98bd2)))) (q (q (q (w 0xebe25e83ae95a7 0x2ada5c6c5fb1719 0xdcc1fe4ab78bee 0x2c07d43fd87fe) (w 0xddc26c40f781ee 0x104c57240fb89aa 0x13563268b1087ff 0xeba26cc48d1001)) (q (w 0x1c400743af8796 0x262e05b898a9003 0xdc2572c18d1535 0x297a588c4750902) (w 0x61c12c4a5f81a2 0x316e32888d098b3 0x18aa62ec5070bb9 0x4042214c5f872a))) (q (q (w 0x318e1988c618816 0x18dc342857f0d7d 0x9642db823d0476 0x9b2632c5550a22) (w 0x14a2143c285050e 0x236e0f781ed11b6 0x149a633c06d001d 0x31ae2828c698662)) (q (w 0x18aa636c107026d 0x12841bc4c6f8ad2 0x108a639c49918e3 0xd40d24c758b72) (w 0x31e6080844098ef 0x31ee006800901f1 0x10fc080833711a5 0x1be42604c7d8ffe))))) (q (q (q (q (w 0x154c2894c7f8d8e 0x320e2dc82fd1903 0x9c2642c87b085d 0x1082643c1090482) (w 0x502644c48d1222 0x51a645c11501ca 0x64c12d4c8d82f2 0x5a42764c8f81de)) (q (w 0x1d4a648c48b07b6 0x2d843ad4c9392ca 0x325e64984e6992b 0x287264cc0ef04b5) (w 0x60c3af875713e2 0xc942a4882908e6 0x176c2188bc7032a 0x3bc64c8c8f04be))) (q (q (w 0x29e464b49f18bde 0x50c2b8811913e2 0x2ddc036854902be 0x20a4007832508e6) (w 0x176c1248bc70862 0x323c07785ef04be 0x32640c681950eaa 0x323e0b4871893e3)) (q (w 0x325e1ef83db0f55 0x287a625cc4b09f5 0x155c21184270606 0x132c22d4c998c3e) (w 0x7d42d14c9b8bf2 0x131c1bc4c9d83d6 0x27060d789c0993f 0x167c2d181d5147d)))) (q (q (q (w 0x9b401c810e9943 0x1442294ca384de 0x1142294ca5809a 0xd144c44ca78082) (w 0x12ec31b4ca98bfa 0x204c31c4cab8c1a 0x1b96372833c995b 0x32be25d84bd10e1)) (q (w 0xfc61f883eb06f1 0x139a658c56d0c49 0x69a659c4eb06fa 0x135a65ac6850d66) (w 0xf643d14cb788d2 0x9fc0d481ce9973 0x32ee2e485d50c2e 0x32f603186790d19))) (q (q (w 0x69265fc07d0289 0x168a660c6bb0d5e 0x12dc31e4cc387b2 0x331e0368144998b) (w 0x14145c74cc9801e 0x33360b58afc9997 0x2b263298ac90759 0x105c300811d08a9)) (q (w 0x317e1c98c5e999f 0x189c31586150949 0x334e03d800e99a3 0x1c5e3a087170e69) (w 0x4646528ca71079 0x173408d827c99ab 0x46c60845cd8bb6 0x28bc043809e9823))))))) (q (q (q (q (q (q (w 0xe842cf4a2f80e6 0x146266bc57d0c6e 0x3366180842504ae 0x336e25e832b087d) (w 0x337625a84b10dd5 0x9e437781a911c5 0x337e169864a91c7 0x302a670c2fb11a5)) (q (w 0x3b42164c0b8bfe 0x7c1b44ce3862e 0x9ba672c317085a 0xcf2673c239020e) (w 0x9fa674c6eb0dc2 0x2dc0a34ceb8236 0x171422d4ced828a 0x2d2e2bb8b4a99df))) (q (q (w 0x14b2678c0db026d 0x15644384ae195c2 0x33d61948a6099e7 0x21c267bc63504e5) (w 0x3bc4ad4cf988ba 0x33f60bd850099f7 0x305a67fc5f70c85 0x1a243724d01820e)) (q (w 0x9c42de89368dcb 0x341608484409a07 0x5125afc5f716bd 0x1344d14d0782ea) (w 0x45407381429347 0x342e08d81449a13 0xae01580b9001d 0x9b205cc3a111a5)))) (q (q (q (w 0x294c49b4d0d926a 0x103c6044d0f820e 0x179c2078b969a23 0x229422a4d13893e) (w 0x345e12b84269a2b 0x62268cc24504f5 0x76c28a4017802e 0x46c13c4d1b83ae)) (q (w 0x347e40187fa9a3b 0x2fda690c5c704f5 0xa9c4384d23809e 0x19f442e4d25852e) (w 0x268619889a090bb 0x26e619c810b1371 0x1aea693c17105c5 0x1882694c1890d4a))) (q (q (w 0x972695c60b08f6 0x2f4a696c5c10b9e 0x1441a74bd380a2 0x34c62bd88709a5f) (w 0x2f7a699c4b716c1 0x1a143594d358576 0x139269ccc211a6f 0xc9269dc3d9096e)) (q (w 0x21c269ec5db1406 0x51269fc5550aa6 0x12c1a74d4180ce 0x350e18084248097) (w 0x3fc09a4d4581b6 0x35262418a269a8f 0x144a5bfc4b716fd 0x18da599c5171666))))) (q (q (q (q (w 0x2b6a6a5c4b90b02 0x10fa6a6c30108f6 0x353e19884090976 0x18826a8c1f50d81) (w 0x2062305c60b08ba 0x28d26a9c7ff0252 0x355627384eb08ee 0x308a6abc1d310e1)) (q (w 0x167a6acc5050602 0x35762d18d5b83aa 0x340a240c48109d9 0x340e0838037006a) (w 0x167a6afc6b70d59 0x35862ab862106fa 0x358e1d083a506b5 0x1afa6afcd5f034d))) (q (q (w 0x202a6b2c2bd056e 0x100c6444d67934e 0x35a61d383709913 0x25f46b5c5b30a51) (w 0x121c57d4d6d8aee 0x26e60d189b895f7 0x35be0f881f90a51 0x328a6b8c0ed0285)) (q (w 0x1545764a3b9476 0x35ce0ed85a495db 0x19fa421c3011085 0x11f43634d7581c6) (w 0xeac1d085a29aef 0x35ee0b6876e9af3 0x1a226bec2a51ac9 0x19445164d7f8216)))) (q (q (q (w 0x1a2419c84429b03 0xe9c4244d839706 0x5b60b680629b0b 0x3d26c3c1630275) (w 0x362654a8a9b0052 0x1a4c6c5c16100c5 0xc041858d0306e2 0x20246368b950702)) (q (w 0x24dc1d28423084a 0x363608387ff0806 0x1b5a6c7c2bb0c71 0x4dc1d2801506ae) (w 0x5409d43578886 0x1ffc5ca83569b23 0x100c21184250702 0x32b429282729b27))) (q (q (w 0x18f422f8d689b2b 0x35a63428d650c76 0x4dc09a803702d9 0x5b63498b830886) (w 0x4dc09a80371b15 0xdc43498b830886 0x2e542118381097a 0x36c21283010616)) (q (w 0x2a1419e4d8b8806 0x1bac34486e10162 0x212430483a706e2 0xcac46940b18076) (w 0x199c17b4a858606 0x35a63448d689b2f 0x16fa6ccc5a90ce9 0x27844474d9b8512)))))) (q (q (q (q (q (w 0x2aec13e49e19ada 0x73a55dc5c90c0e 0x9f4165c2c70596 0x2a942a78ac09b3b) (w 0x123c4694ac18c56 0x22aa6cfc0df08fa 0x5dc38c48ab848a 0xe7c1d3859e9b43)) (q (w 0x369617d83709b47 0xe9c6d3c60d06e1 0x1a6d4c63d0c76 0xa1431d4dab81be) (w 0x17ec1414dad8c1e 0x36be1c385628507 0x108c212838116f1 0x117c14486109b63))) (q (q (w 0x117e6d284208513 0x1fe43ba8a950f15 0x17ec1698a2c9b4b 0x2d5c31287850ada) (w 0x2a126d9c5e50c26 0xde2542c2fb0666 0x19943c94db58c2a 0xb345324db78cc6)) (q (w 0x1e043ca8db98bf6 0x36f633387da9b77 0x36fe32986510f25 0x36f66df8dbd0f3d) (w 0x33fa05ac1090169 0x1b643534cff8b16 0x3346cf430f861e 0x29060848a409b3f)))) (q (q (q (w 0x9926e0c01106c1 0x1d1c3ed879f02f2 0x164c1bc42659b7a 0x99613287749b87) (w 0x5ac1b8837b09d9 0x366a6e2c0190d12 0x2ac0034d9b847e 0x3726417872e9b8f)) (q (w 0x21c26e5c21105d9 0x373614b82a71912 0x28726e7c2b90d7d 0x367c2124dd19336) (w 0x29c40eb81889ba7 0x100c06a84229bab 0x196c3ea4dd78e5e 0x36c3a44dd98cba))) (q (q (w 0x377606d84229bb7 0x1d6c6efc5490e9d 0x378e3af8d491bc3 0x33743528dd50ebd) (w 0x378c210830b060e 0x1d6a6eac2530806 0x378e0938dc916ea 0x1d7c6e8c5511ba1)) (q (w 0x31440c4de39bc6 0x375c6ea8de31bcb 0x378e11c8c2c9bab 0x37546f3c0e10e91) (w 0x37563b0874d1032 0x2dce17b822716e5 0x2dca6f4c5410ead 0x3543974deb8cba))))) (q (q (q (q (w 0x376e6ed872e9bdb 0x37be0628bab0ead 0x375640c8dd51bce 0x97c443824710bd) (w 0x2dca443c5e904b6 0x37944434df18ca6 0x37ce07088189bcb 0x37966ea8de50e92)) (q (w 0x49c06280e104c9 0x306430b8c369beb 0x87c0ee885f111a 0x7762f48d9710c6) (w 0xbdc17882c710bd 0x25946fa8422986f 0x37542018dd71bca 0x91c3874d978e9a))) (q (q (w 0x36c398470f8b9e 0x92c0914dd58ec6 0x48e2fd88e3039e 0x1e226f2ca891841) (w 0x15243ad4df58546 0x37e6151875e9bef 0x37ee3af82a91b2d 0x1afa6fec15f0281)) (q (w 0x1d026ffc293053e 0x36c3b64e018a92 0x31c43144e038e76 0x184c2fb8c5b0b26) (w 0x8dc12f4c718ca2 0x3346e28c2d1c0b 0x20640628dfb0bd2 0x365c21084b1096a)))) (q (q (q (w 0xda2616c74b0806 0x2804041895b09ea 0xca406287550e9e 0x3f45db874e9b2f) (w 0x100c6cb8dc58886 0x30b46fd8761018a 0x20646eb830105f2 0x365e2828516985b)) (q (w 0x30b62018c2d0841 0x100c6168def0845 0x2064062825e985b 0x37ec61682450bd2) (w 0x375e1838756985b 0x37be3a7853f0eb5 0x100c6168de70845 0x379e2ba8646985b))) (q (q (w 0x30b26fdc5450e9d 0x28043af4e07890a 0x11cc2488a018eaa 0x1d247038c2d1c13) (w 0x221608b88849c0f 0x88e111822b039d 0x364a115c2531bb5 0x1d326c6cd8d020e)) (q (w 0x1d2c3af8ddb9b72 0x124470384af0542 0x14d43cb4e0b985a 0x383e60a878c9c1b) (w 0x38463bb8df10f11 0x1a842df850f0315 0x2d434486790c22 0x6c14c81510556))))))))) (q (q (q (q (q (q (q (q (w 0x3842488861084a 0x381c7058de30472 0x2d6616845d0806 0x5462f681951225) (w 0x308205ac0b50ec1 0x82404a46118a0a 0x14e1b4805307ca 0x1d32616c0fd0ffd)) (q (w 0x27bc3a64e079be2 0x354c00349ef81fa 0x10fc27380190076 0x1ffc40c80ab0842) (w 0x1e05a84850806 0xbbc10f82270245 0x38c6e34123859a 0x1cbc08387fe9aa7))) (q (q (w 0x1e05a80071c17 0x1842709c2cd0759 0xeec32046118d5a 0xd4e1a983b91c2b) (w 0x20640628dfd09cd 0x25041df84d29bfb 0xb4c47144d3945a 0x1ffc07e8dfc91c7)) (q (w 0xa242df4dfd890a 0x1a144c6890a1e 0xa22003c0b51bfa 0xa26212825918b2) (w 0x1d7a70bc18d1225 0xec6a94e198906 0x3543984e1b887e 0x1d2c4f787489c3b)))) (q (q (q (w 0x2d470580b50ffe 0x387e0bc8dea93df 0x20bc40c80c50281 0x38863ff80fd0e9a) (w 0x20d470f84910fb1 0x27bc710874d08e6 0x1db270fc0b5000e 0x387c44e87651bd6)) (q (w 0x371a3b6c00713de 0x6421f803b01aa 0x20642018421113b 0x1c70480b50ffe) (w 0x27be05a8e0b0e92 0x1fc26e3c5390eb1 0x1d5a6f5c6510cb2 0x1faa704c74f1202))) (q (q (w 0x14d43ac4e1f8a6a 0x1d3c70483311c43 0x10fc0628bb70806 0x100c3ff80fd0846) (w 0x28024f7c0b513de 0x11cc003876d0552 0x2a146e9476d93de 0x27be23e84030656)) (q (w 0x36c23b6c76d0e91 0x14d43e84a018036 0x1c3aa4a858fa6 0xda42a483fa9b63) (w 0x9641448a0087f7 0x220a500c4250846 0x220e07e874d149a 0x28024b7c96f0ed9))))) (q (q (q (q (w 0x40444189ef046e 0x8de20184230076 0x1974091c6130245 0x1d2c11b87330e8a) (w 0x1ffc4b780e1086e 0x10fc3b68db1016a 0x2d470580b50806 0xec06d8d52846f)) (q (w 0x387c3244883887e 0x354e29a87569403 0x8de3b682a1046d 0xbd26e9c0e10ed9) (w 0xbd632e82cd044e 0xf94278859911a1 0x152449983690a7a 0x20c47181c90bf6))) (q (q (w 0x13c429e835289e3 0x10dc20d8bb718f6 0x5e43bb85fb0806 0x179465843538c26) (w 0x13c6211899508e6 0x13c2499c4a11b85 0x36fc61688e306a6 0x5e43bb879d0c26)) (q (w 0xd5427843538806 0x1e7470786131b7e 0x1ffc07e88e305ea 0xbd620183531c22) (w 0x6c0eb8289100d 0x4244308423084a 0xbd411c8de30ffe 0x2d42018dd312de)))) (q (q (q (w 0x36c43b68253000e 0x1d843b682a1046e 0x2d61228c0a800f 0x8de15c821305c5) (w 0x2904144c1f1034d 0xe7c1b842f5990e 0x13ac5248cb31706 0x1cbc25b812901b2)) (q (w 0x1c46b84b70ffe 0x153c28a41298806 0x100c094867a86a7 0x13c64b9872e8253) (w 0x2d3a3b6c0b7001d 0x35439d87451b92 0x3543994807818a 0x20243a54807900e))) (q (q (w 0x37243af8a9512df 0x199c0ee497382be 0x321e39d874503bb 0x32c63bf8a950fb1) (w 0x36346588b4f0ebd 0x28a24b9c973190e 0x1d643338ccb1bbe 0x2d46ce87550eae)) (q (w 0x36240a88183016e 0x106c1228a9b15ca 0x57c6e4875f12de 0x2d3e0ee875e92df) (w 0x25cc4b78c878eaa 0x1d3409484f1100e 0x6746b641298e92 0x17a44da887c89e3)))))) (q (q (q (q (q (w 0x25be02a81c2900f 0x2eac4ad84911c11 0x1c25b882f0806 0x12dc4178c8692e7) (w 0x117a4b9c973000e 0x25ca22fcd9f0d12 0x1d524b9c96d018a 0x2d3a4dac007096e)) (q (w 0x25cc00384b7105e 0x117a4b9c129136a 0x1d3222fc0df019a 0x20ba4b9c74912e6) (w 0x26d64b981291bfa 0x25cc4da8c2d0281 0x3f46644b4f8252 0x1b40e14c2d8ffe))) (q (q (w 0x3ac61641ab8356 0x4a44da8b4f01ca 0x4a63a4874d12e6 0x25ce0e185410335) (w 0xc2419e89ef0841 0x1acc363867d0dc6 0x7d401e81a70d5a 0x110c65682730a4a)) (q (w 0xc0c67049b58806 0x10941e98dc093df 0x1c34184833d0b0a 0x1ad4363867d0dc6) (w 0x7d40d386ad0d66 0x343430683a70a4a 0xaec42b81090c7a 0x1ffc201843f0076)))) (q (q (q (w 0xc2c0b64309800e 0x1a2242bc403083e 0xd5a5a7c0cb01b2 0x2b4121435790ae) (w 0xa5c473850b0b7e 0x182400c841f0dae 0xc046c940ad8d92 0xe041ab83708487)) (q (w 0x12f425d84251032 0x10941218403000e 0x4a4201872f1bda 0x5b40b18d908487) (w 0x10944f7838106e2 0x304c3ab416d9032 0x41406a816c86af 0x100c121872f0202))) (q (q (w 0x1c25e84bb0252 0x12f425d89b482db 0x90e00382bb1482 0x1cfc285c5350e79) (w 0x215e2bf86388daf 0x239c1808d650abe 0x107c05682a71b9a 0x322436487030806)) (q (w 0x22fc05a40ad8c12 0x124421048bf8eb2 0x12f425d8403015a 0x2b64b680070252) (w 0xccc221803306b9 0xc419c88be936b 0x1d2c45fca071b8a 0x107c6cf89b50ebe))))) (q (q (q (q (w 0x5b400384bd0806 0xd5c3a549b5815a 0x26d421083578602 0x375c1b84c2d8806) (w 0x100c60988bf0d12 0x334616875f0e96 0x100c4da84210032 0x5b400384bd0976)) (q (w 0x23045db48bf815a 0x1d2c4daca070e9e 0x22fc21283570ebe 0x2b60b68403015a) (w 0x69245fc1510ead 0x16cc296880b057a 0x1e0c1988c210aee 0xc42a087850a6a))) (q (q (w 0xc0445f890f001e 0x109407580e506aa 0x158a45fc403018a 0xca44f18a61054a) (w 0x2d402982190eb2 0x45c0bb8da10eb6 0x30042a48885035a 0x1d543a7800f0106)) (q (w 0x25b445f874b00a7 0xe0436486b30e06 0x3ac40c842505f2 0x100c05680c501ca) (w 0x12f425d84b70252 0x1092056c16d000e 0x290420189ef08be 0x42c09480070576)))) (q (q (q (w 0x117e5db87a68433 0x1d6c0af876f1b41 0x152404181450e07 0x3f410c87550e9e) (w 0x5b405682bb0486 0x4a425b84bb097a 0xec6d540ad800e 0x100c3ff80ab087e)) (q (w 0x1092055c0ad024e 0x5b620180ab06ae 0x336c45f8d770d59 0x31421288190702) (w 0x4a40b680070806 0x304c5db877882db 0x11ec058421988be 0x90e5db890e8163))) (q (q (w 0x2c412189b50ebd 0x3f410c85090616 0x10941c08403087e 0x1ffc20180ab1032) (w 0x2ae0b68007015a 0x1c043ac83370d79 0x11f43a580b500a6 0x10fc07e80070922)) (q (w 0xe0417c87ff0806 0x3ac40c8425174a 0x5b405580c501ca 0x1c0948403015a) (w 0x100c6f6842480a7 0x100c44e40ab80a6 0x2c605680ab0ffe 0x5b600a8d870e5d))))))) (q (q (q (q (q (q (w 0x10fc01d82a51ad1 0x14c0b642198806 0x2c440c83810432 0x1c09480ad0ffe) (w 0x40439740ab8156 0x2b402987ff0156 0x1d2409480ad0612 0x14c20186fc80a7)) (q (w 0x1f5441789b68157 0x14a056c7930fb2 0x198c3ce40b18542 0x199c61b41298cda) (w 0x866150874c82db 0x11cc248875f17ba 0x14c6f984af00a6 0x90e00384b70eaa))) (q (q (w 0x1cba184c57f0b41 0x5644a743579bba 0x362c6c98b83002a 0xe041b8841f00a6) (w 0x1cbc00384bd0976 0xd5a055c2430156 0x14c12180ab0806 0x36b415182c28487)) (q (w 0x322423d86c70d96 0x21241d381f90c12 0x240a1abc403087e 0xab46d680cf01c6) (w 0xec0fc83570846 0x1ff43ff843f1092 0x90c02980070806 0x1ffc441842486af)))) (q (q (q (w 0x117e12180530806 0x372240cce0d1329 0x199c23e8c37170a 0x336c1988a011032) (w 0xe0420f83550606 0x2066201843f09ba 0xc2c6328da30dc9 0x4043cb85350f2a)) (q (w 0xec02980070e66 0x20be3ff8403087e 0x25f41b881f114cd 0x20bc44783371ada) (w 0x117c1c0841f000e 0x20be1218403087e 0x220e35b86cb0585 0x18f453b81d50c1e))) (q (q (w 0xe9c6d185a30c6e 0x37844f08ce9073e 0xec058881908fa 0x100c3ff80fd087e) (w 0xe041ab8243000e 0x13ac3e940b188be 0x20664db853902be 0xc0419884851509)) (q (w 0x100c21f80b108be 0x23b405648858486 0x14f43e940ad8806 0x2b44f088ed0f4a) (w 0x1ffc07e88850542 0x90c02980070806 0x1b5a056c0b106ae 0xcc45428475170a))))) (q (q (q (q (w 0xc04201843f19b6 0x206236bc3810606 0x1e5c3f587e7073e 0x35bc161481999d2) (w 0x24b42dd823b126a 0x1b447008c7d0036 0x14f440c83371622 0x1d5423a874f0076)) (q (w 0xa843ff8403087e 0x2c400386d706ae 0x90c22f8381015a 0xacc6e5435780a6) (w 0x13ac31e85a302be 0x2784674839f074e 0x1d5423a8357105e 0xec07e83810542))) (q (q (w 0x1b5c3ff8403087e 0x117c05880ad00a6 0x2b63a580070486 0x37741218e1b0ffd) (w 0x14c05684030846 0x2c60eb818a815b 0x36a2121c37d06b5 0x1a2433f86bb0582)) (q (w 0x9646d6801b03ae 0x42437e841f0702 0x8e405588e50ffe 0x14c00384031bc6) (w 0x14c20188eb015a 0x14e29d8758800f 0x2dc004811701e9 0x2b632688328157)))) (q (q (q (w 0xeb207ac4830845 0x198c5ab41098cb6 0x100e2bb89a686af 0x4d220fc17903b9) (w 0xcc4530445f82c6 0x1bf649289188daf 0x1d5a3ffc07718cd 0x243c21248198a86)) (q (w 0x136e26d84f6905f 0x1d3c1988a610eb5 0x22760b588f6910b 0x13b245fc9550fbd) (w 0x141461148e582d6 0x265653a830892db 0x216a4d3c0a9001d 0x216e12f825b048e))) (q (q (w 0x14a24dac4b70ff9 0x281e2bd8a018342 0x18e2520c55719e5 0x327465a4a6783ea) (w 0x164c2fb8c5a9623 0x11a623484a4970b 0x4da5d2c2130611 0x6e44594c2180b2)) (q (w 0x22ce5b889ee8373 0x30b629d854b0f51 0x21c24ccc999001d 0x109223dc48d08f6) (w 0x7c40e3448d8a1e 0x2a9c2af450f84e2 0x217c1738c48954f 0x31961f785009893)))))) (q (q (q (q (q (w 0x203e0a28ced101d 0x1d2a633cd430ead 0x68c4814c7d820e 0x1a8e351868e990f) (w 0x32263eb89ab0f59 0x373a658c56f06f1 0xfbc1bc4cc9856a 0xbba670c3e91997)) (q (w 0x33ce11985690596 0x35a62a3854b0f55 0x18a26bbc2171981 0x184c6388d878932) (w 0x362e0388cd298e3 0x22326c6c61710bd 0x3f44f041fd83fa 0x2eec167488d8882))) (q (q (w 0x28b26c8c6451777 0x28b63098643077e 0x16626c9cdb50c51 0x15a41674d9f840e) (w 0x36a610f82ee9b43 0x306a6d5c2010b31 0x9140d78ae50596 0x36d657282ca9b63)) (q (w 0x2126e0c5b312f9 0x57c09a4dc38082 0xb160af82c49b8b 0x73a058c0b11229) (w 0x169c5a84dcd8ad2 0x16644a04b518ad2 0x373e1e68a3e9283 0x25026e9c37f147d)))) (q (q (q (w 0x84c6ff4941945a 0x34c62bc8d309baf 0x295a64fcc9f09f5 0x177c26a4a57804e) (w 0x280e1228a0289ab 0x337a6eec5f31095 0x180468a4cdf8bf6 0x16a62d48b509a2b)) (q (w 0x1c3a5a8c5ef1909 0x1994679470f848a 0x236e0d088da990b 0xbd255dc5d51575) (w 0xafc5614005800a 0x48e329812285eb 0x26042e4849f0c51 0x28ba32fc65f0bbe))) (q (q (w 0x12142764a2f82ea 0x378e0f1862699e7 0x168a6f9c159084d 0x185c6e64dd39ba6) (w 0x4ea6e6c6290c56 0x18546c34dfd80be 0x38061c986249b0f 0x1b962be85770dc9)) (q (w 0x1612704c1db0b41 0x296442a4c319862 0x1626485858894b3 0x2d0a485cc4b193d) (w 0x242e4858c73099a 0x1f5c32887ad1912 0x32262b586e68faf 0x327e10b82130d81))))) (q (q (q (q (w 0x9f2705c0fd0169 0x216a2e5c5cb0bb2 0x29540e7485b8bd2 0x3f45f54a558bd2) (w 0x383e11e82589c1b 0x28b2708c6150c51 0xa42164e1b859a 0x2aee25b8aba9c3f)) (q (w 0x13aa711c2a10f29 0x1b944264e25989a 0xb8a372c4b7088a 0x389e6b28dd79bae) (w 0x7f617881fd05ed 0x1d42714c3d30b3d 0x179c3a84e2b800e 0x14541c18cae9c5b))) (q (q (w 0x95449a88570a2e 0x96411d85b70b76 0xa5415286be8477 0x38c615087489c5f) (w 0x154c17e83d30711 0x102430684668713 0x154c71444678976 0x1afa714ccab06e2)) (q (w 0x15fc719c2990556 0x4045c186851c52 0xc144454e29820a 0x1d32445c18718b2) (w 0x17c38c4e359c62 0x57c71bc13b0e9e 0x38e63338c57186e 0x2a143ea823b1b79)))) (q (q (q (w 0xacc1658c9303a2 0x60c12c881505da 0x30dc6f88c490386 0x4d409b815f00aa) (w 0x38a20e8c2db086e 0x1d5c526888b075e 0x3f413c875b0e9e 0x6bc2ff852103a2)) (q (w 0x14f429c87491c72 0x145a0e8ce350a6a 0x7146ff423b802a 0x7443a54a859c4e) (w 0x176460d41d18e5e 0xca42ba82b30a62 0x1104222884d1006 0x26bc21f45318bfe))) (q (q (w 0x26be31e88030aea 0x340c0eb82851abd 0x339c1388c6d03e2 0x3126083823910c2) (w 0x1cbc29081d10e92 0x36f64d5837883a3 0x42c138803d0889 0x38a61d883789c4f)) (q (w 0xde20e8c0d303a1 0xdec1ae431b8636 0x7460e887489c6b 0x1baa374c6e90859) (w 0x1c442048c830656 0x1d3a388c441088a 0x10242204e3b8a7a 0x7443974e3d8976)))))))) (q (q (q (q (q (q (q (w 0x34162058d0483a3 0x32cc2758a471531 0x12bc5ee874c9533 0x3a71fc44117bb) (w 0x390e0738e4181da 0x7f211ac2d70469 0x20ec66341fd8cce 0x3b407382a1001e)) (q (w 0x20ec0a042d783a2 0x1d240e882a105ae 0x4f40fe874c85af 0x38fa0fec49f0bce) (w 0xa840fe89f70802 0xb5c07e81d1093e 0xde20fec7550e92 0x17ec70d42d79896))) (q (q (w 0x38fe06e8c589c37 0xb34269849b0c51 0x134e30985e70bf6 0x179c24d84110855) (w 0x391606988088823 0x8cc53c8da105dd 0x391e3a68da18bce 0x392639383db0f51)) (q (w 0x242725c18d04b9 0x72c16c4e4d808a 0xa843bb4e4f8392 0x24ae0e4892a9ca3) (w 0x394e13d819d13d5 0x1c7272ac0d30275 0x179c3144e5780be 0x396e2e9842a9cb3)))) (q (q (q (w 0x24fa72ec3bf0b61 0x284c5604e5f82be 0x284e43e85d30bce 0x41c67382c50269) (w 0x127c2f38e10858b 0x159c1f785b09583 0xfbe1198ac106f2 0x179c30a85a716a5)) (q (w 0x159c5c845a7893e 0xfbe1f785a706f2 0x25ca2d3c16117ad 0x22642a489831b86) (w 0x8cc62b82cb0352 0x32d413849738392 0x144c2dd85051307 0x31c681843305f2))) (q (q (w 0x4d409c80c501a2 0x25bc09d4b53820e 0x2f5e357870892df 0x2d526e1c8b10ec1) (w 0x127c41480ef1a7a 0xf1472683509a7b 0xd461bb83730126 0x14046c38be706f1)) (q (w 0x2f9e24f85e702f2 0x201a6c3c1791895 0x39363ba81dd1cbe 0x3a451489f5001d) (w 0x36d45728a0313ba 0x1e2c6d2887d048a 0x9726d2c61d0eea 0x398643e81950baa))))) (q (q (q (q (w 0x379a162c0d30589 0x41c68789710566 0x398e1f284f69bcf 0x2f9a732c0b701e5) (w 0x2e425f3c49f1b0e 0x18a42ea8e4b0ae2 0x2e12733c5e7093e 0x31bc52a44cd899a)) (q (w 0x379c2578444970b 0xafc35f4de7820e 0x139c2398acc9cd3 0x1d245d684af02d6) (w 0x200a566c6130eb2 0x26844dd87fb04d6 0x39ae0ba872c975b 0x38ba736c1650e7d))) (q (q (w 0x12242764e6f83d2 0xcf2739c3d11ce3 0x14940fa83a71862 0x18f449a826d11ae) (w 0x22dc15d810b1006 0xa94438433d896e 0x13ac6598a47189a 0x202245bc4b71552)) (q (w 0xa2c1614c3182ca 0x2232145c88f12fa 0x1fea626c97d0b6a 0x18a273ac97d0b6a) (w 0x213272dc5e71cb6 0x15dc530888d0876 0x69435886cc8877 0xce40f881070516)))) (q (q (q (w 0x29844cb888f109a 0x35f469346cd8aee 0x35f61ea8e70911b 0x389a6bfcd051afd) (w 0x34143448d7f102a 0x15e419b8824902b 0x39de25b8e249aff 0x35b444781f10515)) (q (w 0x18dc0fc85848517 0x110401d8ce89cf3 0x3794222403b887e 0x33a63fd83310b72) (w 0x39ee258847909cd 0x9142e489f513b9 0x10244658c6893eb 0x26843fd81a10b72))) (q (q (w 0xb6c72387ec9197 0xf2446585390cca 0x39f62cd84eb1966 0x199473fc15f05ed) (w 0x371a73ece7d0466 0x36825d6ce7d175a 0x377a6d0c7610cca 0x37c43b04bad975a)) (q (w 0x179c4134e7d82be 0x139c23987611d03 0x5642724e839cfa 0x28d2742cb6107b2) (w 0x3a1e27584e708f2 0x3a1c40a8e3f0ead 0x3f43724e898472 0x1d5c0408e3f028a)))))) (q (q (q (q (q (w 0x3a240af8c8f0e9e 0x341411c8e271d0a 0x1d245d68e830eb6 0x222a040c4dd13e2) (w 0x33a46e340dd81ba 0x39fc6ef8a990d5e 0x8cc33280811b42 0x1e1426987f28dcb)) (q (w 0x1c740ba8df09117 0x134c7354bad8f16 0x222c1ef8bad186e 0x2314683488b89ba) (w 0xf7c0418ce30e5a 0x222c3298aab0f62 0x13ac2738473192a 0x39f416d84370c3a))) (q (q (w 0x14f421d87269117 0x23fc38e871f0e4a 0x514023800e918b 0x23fe3bc8ce319da) (w 0x203e3d38ce3101d 0x18dc186859d0a25 0x16f42da85b91c7e 0x291c35e86d50076)) (q (w 0x203c21d8cb309d6 0x1f40ba80a511fe 0x32543ad88c50462 0x13ac27383c708e6) (w 0x56469d403b9c4a 0x14f421d8758901f 0x203c3a5874f0eae 0x222c003803b0eb6)))) (q (q (q (w 0x27c43a480810dca 0x20541b8403b89ba 0x11e427583c91966 0x374711408189ce) (w 0x1d82040c03b0102 0x232c040874d159a 0x32cc2cd803b0792 0x1d82040cddf09d6)) (q (w 0x1d32040c0810c9e 0xec04080dd82d6 0x10ee01d80dc8103 0x336c0d38bd70b09) (w 0x200c08581f50ff6 0xaec4678d0d0c7a 0x2042cd803b0e9a 0x42c19e874c8217))) (q (q (w 0x2062cd803b0102 0x102c35986870219 0x1fec67489bb0072 0x352c375410b9342) (w 0x33a42da84090d5e 0x42c6e3410d8ff6 0x391a085c081024e 0x166c30e879f1556)) (q (w 0xcf601d82a1034f 0x1dd42c2c64f141d 0x2a542a487788d67 0x139c23986b301de) (w 0xec0d3833d02d6 0x1e320d3c10b0102 0x15243b3433d8a92 0x1b96737885a8d67))))) (q (q (q (q (w 0x291c36486b301de 0x86419e8cb31c4a 0x69e0d3803b0216 0x256c6008ced1c81) (w 0x5ac3c687770106 0x20408581a702be 0xec3a640818076 0x1b92085c2a10077)) (q (w 0x1d241e680ef0d92 0x8dc71741a78eb6 0x39ec0d3433d8d92 0xec0858cb309d6) (w 0x23040a1403b8102 0x42e07787488103 0x1d6a01dc43b0075 0x150401d41a78a82))) (q (q (w 0x10ec742875a8877 0x1ace5d587488877 0x1d3a372c9f10e91 0xee01d85450876) (w 0x1e143b8886f1825 0x203e60987788877 0x205621b8e811925 0x36843ad486f8076)) (q (w 0x21bc23984ed07b2 0x21be3a6803b096e 0x3bc42d488b8542 0x7d4597485b8e92) (w 0x231663589eb0d8e 0x39cc465c6c91c5d 0x21bc445885b03d2 0x21be01d84b50962)))) (q (q (q (w 0xd7c1ad80150621 0x233e6ed874a9117 0x23fe0af816b1c0d 0x21be01d896510de) (w 0xf7c27684731029 0x194c72387190eb6 0x381c3a6815f02ea 0x256e15088158076)) (q (w 0x232a4b2c6c91bfd 0x216c3ad81e91afa 0x232e6be833c90b7 0x12c425a8ddf10b5) (w 0x256c40a886f0076 0xec21b8c9311fe 0x2aac723875a8077 0x1cba40ac6310c3a))) (q (q (w 0xcc46f3485b82ca 0x13ac1ac844490df 0x2a8247fce7319ba 0x32cc222839f08f2) (w 0x39c223cc4eb09ce 0x18c23c8cdd07ae 0x19fc33e868f11fe 0x340c1ebc011018e)) (q (w 0x216c08381350272 0x1cba23cc03b0e5e 0xb4c60d468f8076 0x23fe63e8b9e90b7) (w 0x4e420580d71979 0x25024adc441026a 0x1d3452686531132 0x22662fd863101fa))))))) (q (q (q (q (q (q (w 0x2264222833912b5 0x166c5b083df11fe 0x1a3c23c84eb102a 0x134a40ac03b03a2) (w 0x20543b187650ca6 0x134e23c84dd086e 0x377c23c810d0ec1 0x4363ad84d31966)) (q (w 0x15dc3658cab0d8d 0x4341e687610516 0x134c23c84eb1966 0x43601d81d10eb2) (w 0xf5a269c4790e95 0x4e409a8445006e 0x1b2453b888c87af 0x39dc6598e7b116e))) (q (q (w 0x436718810c8ecb 0x324c2578479119d 0x436150810d086e 0x1d2240ac5450ead) (w 0x31f41eb410d821a 0x385c4f3488d8d1e 0x4341eb80fd111a 0xd42446c68f0bce)) (q (w 0x82c2b383790a92 0x3734637862b0c2a 0x2bdc1d6823310fa 0x3ec0bf88c3078e) (w 0x1ddc3c28a9d10c6 0x179c21b861d0f16 0x43423c803b09ba 0x36d433283ac81f7)))) (q (q (q (w 0xd46086874d0417 0x14144fa83530c59 0x3a40c187df001e 0x2b946da8a9b02a2) (w 0x11cc1a88799152a 0x3ec50185e709ce 0xa2a07dc10d0a42 0x11e43c58e870da2)) (q (w 0x32f2145c88d01f6 0x11143f280370476 0x16e42058c4d0266 0x8ee1ef83d90882) (w 0x8ec07e8a0b04f1 0x54406280e90306 0x1a3c54a8db51536 0x13ac0868a03111a))) (q (q (w 0x8ec626879e8477 0x3ee145888d01f6 0x3ec23c87650f15 0x18b211dc68f111a) (w 0x6344ee86291b32 0x137430185e71226 0x11cc07e823b05b6 0x223407d84e707ae)) (q (w 0x1bba07dc10d0d1e 0x244c062818d121a 0x134c11dc2451122 0x324c347810d0bce) (w 0x146207dc43701f6 0x1e7a145c013002a 0x63442d43518a62 0x48c489879712a6))))) (q (q (q (q (w 0x3ec3ac4353848a 0x36c407e8350875b 0xd4c1d680b5035e 0x11e401d85e7086e) (w 0xf5a01dc10d01f6 0xd463f380b501fa 0x3f405a87650fd9 0x11cc1a88acb07ae)) (q (w 0x2aec314435189ce 0xf5c07e80b50fda 0xd442cd823b0cea 0xec16d84e708e6) (w 0x1a3c26e86030bce 0xee08684d301f6 0x134c01d823b1925 0x43434785e7086e))) (q (q (w 0x302201dc68f02ca 0xd6c3fd82f90802 0x140427d83c7095e 0x3ee198849f02f2) (w 0x38ba086cb830db5 0x35ec1f0423b94be 0x1b243638d650de6 0x16842d185550aa6)) (q (w 0xd4e436874686a3 0x2f9a1d6c03b0ea9 0x1cbc1d6874d0cce 0x11e6709874a87af) (w 0x24c3a785a70e31 0xfbc0ce8591041e 0x339c13882b31b9a 0x127c2f38239020e)))) (q (q (q (w 0x25cc3a540938466 0x49c2f384371b9a 0x24e0498253093e 0x174c0af854f16a5) (w 0x7a45f281dd1722 0x127c2f38dcd0e92 0x25cc3b141e98126 0xfbc105874a87df)) (q (w 0x3734093843703d2 0x127c2f383d70126 0x1d5c01d8db7075a 0x3962049c74d0a92) (w 0x199c24f82c51b1a 0x31ac31a89ba83d3 0x1de436b8784858b 0xfbc0698e3887df))) (q (q (w 0x1dc20f4c1e90ec2 0x284a269c7670dae 0x393426981dd1cbe 0x199c508849f020e) (w 0x199c24f8da48b23 0x3a44fa800e8d1f 0x36d45018ae517ca 0x1a3c1f784d3152a)) (q (w 0x284424f81e90b22 0x7a63ab83ad0cce 0xfbe4d58c4b1b25 0x134e3338a110ec1) (w 0x4d4366843d14c1 0xfbc0af84d30eb6 0x1bb4062849f0bce 0xeb43ab81e90cce)))))) (q (q (q (q (q (w 0x24e3a6809307ae 0x347c31984390b7d 0x272a0f4c50518d6 0x9a40f443d794a6) (w 0x32b20f4c9eb07ae 0x320c63f4269887a 0x9ac4dd89cb0812 0x396c0768b2287df)) (q (w 0x198c24f8b910dda 0x10e41aa8dde8873 0x35fc1f789ea8873 0xfbe15d87f30f62) (w 0x2d5407e8aed0285 0x1ec41a9833107ae 0x9a444744d3800e 0x1eac2bb826994c2))) (q (q (w 0xec1f784d303d2 0xfbe15d876083d3 0x57c0bb876f0e59 0x134e3f9877519f6) (w 0x9a63b8871304d1 0x134c134870319f5 0x22c415081e907de 0x1d5c1d680930872)) (q (w 0x379416241e98e5e 0xb12134c5050662 0x15243a789eb1682 0xfbe159874b0eae) (w 0x347c2578ce109ed 0x198c24f86d30e9e 0xeb46e183ef0a92 0x370c1d643ef83d2)))) (q (q (q (w 0x2040778e308873 0x1d2c442808319c6 0x278a040c757093e 0xce46608d3f042e) (w 0x29846bf89971956 0x134e15e82b70aee 0xfbc21c80810e5d 0x2061d6809303d2)) (q (w 0x41c15d8d951a1d 0xfbe3428dfe83d3 0xb141348ab11a6d 0x17456e426998c6) (w 0x377c1988269058b 0x244c0c1870a84d3 0x1d2c0b182e3052a 0x347c2c185810976))) (q (q (w 0x179c3a4874f18d6 0x7a415082690a0a 0x152404080930872 0x102c63c42698eae) (w 0x164611d845e8817 0x18ce1988c631a71 0x134e0f484d30eb5 0xce41a88a8b1aed)) (q (w 0x1b5c65589971586 0x1d6c2bb8d7f14c2 0xd460f4803b09a6 0x134e082833912e1) (w 0x9a421c83510ead 0x14b2040c0930102 0x31a2049c97104d6 0x9a62bb86390b66))))) (q (q (q (q (w 0xcc43ad85770125 0x2042a085450e9e 0x199c07d426b8872 0x1ddc5ee8c4c81f7) (w 0x1d3c24f80fb0f32 0x1cbc04085410a8a 0x9ae1d6843904d6 0x3ee3cc80fb0f55)) (q (w 0x18e42d98c690e9d 0x15042a280fb0aee 0xeb4135872f0102 0x278a07dc2a10872) (w 0x1ab410b86c70ab6 0xe4135c1a51982 0xcc41d789710a5a 0xaf415b85771956))) (q (q (w 0x22c41a9826486a3 0x1e62132c03b000e 0x1e322adc771083e 0x39d2347c767083e) (w 0x9942ad868f17ba 0xeb42a0849f01f6 0x30d2132c0810a8a 0xd4c3ba89f7032a)) (q (w 0x9a43ad43538bce 0x30d4414468f8576 0x1b363b38867032a 0x10ec134c35104d1) (w 0x22c41a986cd0d1e 0x179c003854504ca 0xeb42a0849f01f6 0x199c73040fb8102)))) (q (q (q (w 0x3ee07d872e84cb 0x339c4dd863512e1 0xd7a1a8c331020e 0x1b1c33e83d300ba) (w 0x18e40f881a50d5a 0x32ac634852d0b66 0x1d6c2bb83af09a6 0xcc4631843906a2)) (q (w 0xc5472d41a58a82 0x1d3424f86670e9e 0x11120d2c3ad034a 0x41c68789710c6a) (w 0x1d34132874886a3 0x6941d6849f0bce 0x36ca0d2c08101f6 0x1fcc40b86511912))) (q (q (w 0x1ac463b4265893e 0x13041e986fb06be 0x16e4204852b18fe 0xd4e19889bb1396) (w 0xbfe17f805d06b9 0x7141098dd31749 0xebe15e826a838b 0x19f221dc2a10349)) (q (w 0x130463f86f905fe 0x25c422284090756 0xcc408389b9126e 0x15e41a942ff98c6) (w 0xd4e19889710af6 0x1d241a9815118f9 0x150401d82ff04ca 0x6543a44265875a)))))))))) (q (q (q (q (q (q (w 0x2f844078766832b 0x9961328dfa86a7 0x9aa260c0c508bd 0x10f40e28d6d1552) (w 0x7162bb8cab066e 0x202c25e82b7075d 0x14b429385b31b82 0x32ac1a984c1038a)) (q (w 0x1d6c2bb826909a6 0x187421d826503d2 0xeb42a0849f0a12 0x1d6407d81a50102) (w 0x20401d81fc8103 0x15c462f843281f7 0x2f9431581e30ba6 0x127c2f38667154a))) (q (q (w 0x297c4a18684834b 0x7a6083845e838b 0xc74007883b16ed 0x3bc69e83ff16aa) (w 0x7720fec0fb075a 0xec0fe87331b92 0x20201dc0fb075a 0x31f449f41fd8a72)) (q (w 0x36c40ee81a502be 0x3ec1d680810e9a 0x20429e81fd0076 0x20a42ed825e8077) (w 0xeb4397849f0bce 0x3bc39741a581f6 0x9ba0d2c0fb034a 0x41c21c82bb1c0a)))) (q (q (q (w 0x69401d80fb0bce 0x9a62ff8d1884cb 0x1d2a135c1010389 0x3ec2f382651122) (w 0x117c705878a84cb 0x6bc13442b79072 0x117c1358e2e84d3 0x1de4007803102c6)) (q (w 0x9a615982bd04d2 0x2d43bc81c50d7d 0x41408082a50426 0x117c14a82e301fa) (w 0xadc134875b02c6 0x31407480f103d2 0x179c0fe81a504ca 0x3ec1d6849f0102))) (q (q (w 0x14d4040853d0076 0x39d43cc403b8102 0x20625b87970f1a 0x3ee30782bf0c75) (w 0x11420d2c3011609 0x18044c985d30996 0x7f603c8d7083d3 0x14740f185a90ae1)) (q (w 0x9961028af309aa 0x18f2134c40f08a1 0x9e468a82b3095e 0xade20b8b5a84d7) (w 0x21da1a9c5c508a1 0x100422d43ad8bc6 0x10ce06b867e875f 0x10e659583a1107d))))) (q (q (q (q (w 0x2c3a21dc1a1132d 0x204401744c18ca2 0x3c0e581e503c6 0x13c2b8836306ce) (w 0x18ac2e085e508a2 0x1d4a017c0bf0c52 0xd9422941e5800e 0x229c27b83f3005e)) (q (w 0x18541ba81e5082a 0x13c1a7402f8932 0x18a42e08d2286c7 0xfe42d5862a86cb) (w 0xddc27b84fb02ee 0xd9e01783750932 0xfdc1b3817d09f5 0x18aa269c49909ee))) (q (q (w 0x13c05f8121190a 0x229c1b285fd17fa 0x1c1bb8739082a 0x12642698615005e) (w 0x16b417744d586ce 0x4840a4862b058e 0x17f45fe804f017e 0xddc20a88a706ca)) (q (w 0x147624c84f70c2a 0x1e8c02f830106c1 0x135428e87230f8a 0x18541ab83f709a6) (w 0x1c24c84f7078e 0x15c21abc02f06ce 0x18ac0e583678bca 0x2ff405f81490c52)))) (q (q (q (w 0x105445383650bfa 0xddc017835703ca 0xbe24c861506ea 0xbe0178ac10ea1) (w 0xd5e09c8b0306bd 0xba1b2c03b0ea1 0x134e3338375898a 0x348226ac5c50c51)) (q (w 0x1704314451d8b82 0x1d4c0038e2c8b53 0x1f2c003886a8b57 0x18a426985aa8b5b) (w 0x134e33386150932 0x16ae390805f0f41 0x1d742f1c65f0ea1 0x1c1b2460f800e))) (q (q (w 0x82c4b98dcc8d1f 0x1ac62f3849f0cce 0x1d72366c85f05dd 0x1b4e3a8803b0cbe) (w 0x27da36bc34108a1 0x1bb62078d1301e6 0x3952379c4c91cc5 0x3f45cf46f982be)) (q (w 0x185c16586cc8df7 0x199c5c886290ada 0x302a381c5e7093e 0x18e42bb87c70df6) (w 0x185c42f82ef0566 0x18a43e785d50c0e 0x57c24f85e70246 0x1ac43e48667186e)))))) (q (q (q (w 0x1b4c3b586d30e72 0x36d46d48a548247 0x127c333812315ca 0x82c62f8e668247) (w 0x317c1bc420b8cce 0x1bb466784c90c0f 0x1c0c0918d110416 0x2a5a091c4d30cce)) (q (w 0x174c2e286270a9e 0xd0429e84510f72 0x317c1bc83210992 0x1804269866705f2) (w 0x2c5c669420b8f6e 0x333c1f2834106d2 0x16ac37c43218992 0x14f44f187b88d63))) (q (w 0x1eec16582ef0422 0x18ac2a78c850ade 0x1ac4190837918e6 0x199c61b84d30416) (w 0x1da45ff87c118ae 0x417 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1324114371378864147),(3,712789),(11,1315079681447600149),(14,96768164470917),(16,12147826821),(18,1031445275377049801),(21,108312298430598),(23,1153060607929073883),(29,139102516093015),(33,968374535467376775),(36,13825794191),(37,1035941177416278159),(39,1108007568553951367),(41,2039910),(63,905311496300576913),(64,594280739471172763566899650624),(72,539804728798110070748749037703),(73,4058747614811174461495),(85,954863736451145863),(86,1148557009912496348),(88,88255274563518880117104644),(90,127005875413142),(92,28715308994614063085436932),(110,12885696545),(122,563003285440184340),(123,116560313385109),(125,69825297080375),(132,140203907358910),(133,117108257234996),(134,1463717709329129476),(145,76472860084831300382556244),(146,117659959222405),(148,1157557610485874752),(168,15369429173),(182,1139534413736370336),(202,15369281588),(210,4612194980717128228937),(211,1876080),(213,792729752691744903),(220,9076622325469475291268),(226,14942191480071398768646),(227,567488741649006636),(232,1139537711398584407),(238,1139534413736353952),(239,77380661434358718149410989),(242,1753173),(244,9408852905718818807991),(249,30239925592079),(251,990909029768831124),(254,959377231817392261),(258,136901480063140),(261,42041460313225602324953750875732082713),(262,131957436235919),(268,1572917),(273,16174760113),(277,83568588398613),(282,9372026958920956649616),(283,508942495712141344),(285,292759266224414726),(289,418877101442646084),(295,626472017819337755739647475859),(301,12148048020),(306,1148557009911996597),(308,1108007568553976006),(309,7932924201696448471150),(316,104465886920854),(320,1107989974220185750),(321,9408695262138332397718),(323,3959873574),(324,1324114369768120326),(325,59380405968901),(347,609136020865038153478327918729),(354,454903699236659205),(357,106115691372716),(359,140200686117036),(361,140200551833772),(363,9445746396616359248032),(377,9408965508355497582782),(378,69826370822199),(383,38084963779533401053650969),(388,572019282331172911),(391,10810242428942808555524),(397,1031444175731146949),(400,8302003220902126846135),(413,12027664488512367419431),(414,34155475169369098644021280),(417,7674777890300112208007),(424,4685936913317299150873),(425,1108020213407473862),(427,4990022472863264430258459691393032),(433,609136020754357694537387278535),(434,139096341798996),(435,9335156015163040694444),(440,224306412503116),(442,1153060607929049303),(452,4169419074803425943564),(468,38387453479846891496267846),(470,140754199961781),(471,9076798001593164415059),(491,3800421132488084480022),(497,33853243727977340482420752),(503,2398315445652467793924),(504,123709689569425),(509,554659404806737431020709216392),(510,1080987069898621072),(511,1026937826452086931),(513,572024780225306694),(517,51682885181459),(520,139102919499972),(527,1139534413736353945),(534,120960574849172),(537,14646953499050939400198),(538,34088551882774),(540,463918595811434566),(541,495452590638030895),(553,122060220711062),(556,1013428127551529110),(559,35735805804564),(563,572007736318550042),(564,1008928926910283980),(565,74357940935342691024781490),(572,1153061708514205750),(573,37782363340203724858834988),(576,436895898468458528),(582,3726688205987186515988),(595,138553499295956),(598,436900845800652817),(608,631425893449107672498691563726),(609,4649007398023202455628),(614,1148557008704381135),(617,139103322202305),(618,1153060609606779091),(620,68725181653069),(621,633902075205685974649395609806),(632,752170964343382110),(633,9335178535359395651745),(645,127003794374680),(646,4501496501875354517541),(647,38083524784859270275760150),(654,134702926586022),(663,131405062922374),(664,69822218338743175975985174),(685,76473413541174712199544884),(688,37480832969667857997201445),(706,1148557009375428821),(708,38085258954455229361668140),(712,292759266224422918),(723,40133852315665),(724,1153060609607000284),(725,7822320286348798533641),(726,1139547061610004600),(741,124807321936022),(742,968389931113570457),(744,9261364533069014925476),(753,139104932864084),(770,17114833145),(771,1153060607459180741),(773,68726725271643),(775,139103321391191),(776,14462711280079942893574),(789,140754468831452),(791,1148536116574019782),(793,255045269985431156330751639556),(803,1153061708313116862),(804,9298185943824139460677),(815,139104932864213),(828,213856219611140),(829,53332018872340),(830,216055242866692),(831,218254266122244),(832,563009333223923732),(833,213858904293420),(834,222652312633348),(835,3318039),(836,224851335888900),(837,59380406575172),(839,16979533911),(840,3318025),(841,3350793),(842,3318031),(843,3186967),(845,436900845800595473),(846,140754468831411),(847,3350807),(849,2400521),(850,3252517),(852,3350821),(853,3186983),(855,3252519),(857,15369142324),(858,3350823),(859,216057927548972),(860,14646976032994075500562),(861,217707194990636),(862,213861052039244),(863,222105241501740),(864,224854020571180),(867,216060075294796),(868,222657145061452),(870,140750441922746),(872,3350847),(873,139103321120852),(875,9076798001593970188489),(876,3318085),(878,3187015),(880,3252551),(881,3318087),(882,1008923427472613428),(883,140202833862860),(884,8117526769663684526214),(885,217709342736460),(886,76472860093849494552248466),(887,1148518522240204950),(888,1040453574143418569),(889,9445746396616157946057),(894,4612194984565687418948),(903,77380661434346623454322867),(904,34155881069802362142638084),(906,9371972920119111884869),(907,8855337958878606925848),(950,83023128215684),(1003,77078356169914583492591688),(1022,69827377741886),(1023,10268852361),(1024,110510717608068),(1025,69825297276990),(1026,382835107532316694),(1027,1153060607593193620),(1028,391843406298685460),(1029,572024230469492798),(1030,1153061708313116883),(1033,67624126308374),(1034,1646692),(1035,1148557009039925461),(1036,2039908),(1037,1148539965200285846),(1038,99516071190662),(1039,16577372308),(1040,968391031363379333),(1041,9445872512251077689564),(1042,60480052568134),(1043,1148557009576755393),(1045,1157494381789249600),(1046,192970331111500),(1047,68916151235365213707878420),(1048,869278850789474400),(1049,1153061709319930076),(1050,1148557007965921461),(1051,9408852909568585900192),(1052,1148557009576796380),(1054,64987179143083960426365063),(1056,100063611781174),(1057,454910297179234340),(1058,2039880),(1059,1040449725718405270),(1060,69827377872990),(1061,139104933036257),(1062,572017632124526614),(1063,968384434159108228),(1064,9003024534998502449353),(1065,69827377872958),(1066,1153061709319930092),(1067,572024230469156911),(1068,4686035998007800373303),(1070,3172948079714691497988),(1071,12953534641),(1072,30240126828564),(1073,140753663172768),(1074,76473782561602588071436305),(1075,7379386762146062336052),(1076,1153060609002873052),(1079,77380660758732454326886425),(1080,3320765255823988736044),(1081,140754200461527),(1082,118209782366343),(1083,140754200461495),(1084,134154714259603),(1085,117110136283270),(1086,1153060609606779061),(1087,1108020212937572502),(1088,1121517267924459668),(1089,2361467000100808409132),(1091,1148557006153883796),(1092,1107989974219931795),(1093,97926681115946059326627910),(1095,572019281996005438),(1096,134152700993684),(1097,959382182505652377),(1098,1153060609002799309),(1099,100617327526020),(1101,1108016912255041711),(1102,508960090381426753),(1103,7895931627206777421888),(1104,140754468700269),(1105,69825498669118),(1106,116010759012502),(1107,1139534415481462938),(1108,9445872500154973159629),(1109,1148518522441482390),(1110,46733808001044),(1111,140204444647617),(1112,140204712927445),(1113,2292167330482734923580456246067206),(1114,9002993009801110864020),(1116,968358042658717828),(1117,118207768879236),(1118,968374537145335958),(1119,72543961342588656793755713),(1120,100615582834820),(1121,572010484829126688),(1122,2555860939762476901350322098241609),(1123,571992890495352870),(1124,9482747966750613733440),(1125,34155733477830425617817632),(1126,33854018585810625662386222),(1128,9445881522749001547998),(1129,3320765255821304053764),(1130,1153054008711422112),(1131,572010484829143110),(1132,571992890495336480),(1133,56628540219439),(1134,34088551882790),(1135,486444291267928132),(1136,75566866777478066511241399),(1137,140200014872726),(1138,53332488618049),(1139,69827377856604),(1140,571992890495377446),(1141,50583239802933),(1142,53332018872373),(1143,16712114228),(1144,8412616123095850721344),(1145,4685909894469454929945),(1146,8855464076159572877366),(1147,508960090381426720),(1148,140204578291884),(1149,4685909891719534927897),(1150,83015275585544),(1152,454914145604223049),(1153,2140029502323630850052),(1154,563009333559468052),(1155,508960090381090833),(1156,414377898519330836),(1157,77380661434348273527234720),(1159,8412616117598292582454),(1160,563017029805252677),(1161,134152700993700),(1162,382836208453320729),(1163,1026930671908069381),(1164,563017031214735452),(1165,106115624075409),(1166,68916151280405058473689108),(1167,454914145604149268),(1168,508960089106333764),(1169,37783101264013718066831385),(1170,67627213692996),(1171,4169401060404647960601),(1172,454910296977907782),(1173,105565935550637),(1174,382835108740366361),(1175,508960089911664672),(1176,900799097895395409),(1177,77078356129421226556498138),(1178,69825297104947),(1179,391858252256043033),(1180,53332622876704),(1181,572025879736918108),(1182,122602056810528),(1186,30240126844950),(1187,139103053717710),(1188,391851654179504150),(1189,47833453846550),(1190,391851654179504153),(1191,238708374114467845),(1192,75566940623001156706558099),(1194,508960089911664705),(1195,33854018585804027250196524),(1196,1108007568553975958),(1198,131956697178221),(1199,131947905556553),(1200,131954817900625),(1201,508960090515800137),(1202,3320765255824458555438),(1203,563012082338439233),(1204,120960574455877),(1205,1098996520874180756),(1206,563012082741321796),(1207,6494001601646006837268),(1208,495452589698629654),(1210,1153060609539743925),(1211,954846694020915332),(1212,1153061705292710033),(1213,508946894765105169),(1214,572024230469492830),(1215,68725181661209),(1216,140754200477909),(1217,252556392589118862280223670276),(1218,1121530462735098049),(1219,9076811512392852299974),(1220,1108009218089869510),(1221,1108003719121903763),(1222,118210789040275),(1223,454910296507842580),(1224,968374535333134468),(1225,9408965501208202059959),(1226,572024230469533743),(1227,60480052568102),(1228,9076694401208206639236),(1229,12147916837),(1230,633901470742785174533928779980),(1231,38387490413869084560539692),(1233,91819959591047),(1234,572019281996062758),(1235,8993669139),(1236,9445746396615486808224),(1237,9445872500153832251552),(1238,9445818456958974943392),(1239,609136323133165828765366542398),(1240,9076838540034976899143),(1241,563012082606833700),(1242,572025878663061566),(1243,1139543209829392544),(1244,56630687752199),(1245,463922444504735766),(1246,109408319979558),(1247,1153045212618481809),(1248,1148544911525994674),(1249,12147007509),(1250,1153060609606951141),(1251,8855473099851636269140),(1252,8855401035659521876039),(1253,463918595878494230),(1254,508946894630887441),(1255,968391031027835033),(1256,77380661420849018577494191),(1257,1153060607928934560),(1258,1013430327111630998),(1259,1148541614467629206),(1260,1040432131183132807),(1261,1107986125795221654),(1263,1148541614467727510),(1264,6752183940748373975134),(1266,508966136420106257),(1268,56631627399206),(1270,1153060609204256891),(1271,27203967239142594794635270),(1273,116558434312327),(1275,1139534415078768788),(1276,138550679445558),(1277,9408947495606255362220),(1278,138553900974145),(1279,138551887462465),(1280,495452590436704303),(1281,117110270763141),(1282,1098978926540259461),(1283,508963389318815791),(1284,16845807764),(1285,100616522317956),(1286,1148550411231920335),(1290,98410451886102),(1291,7047444454062500708488),(1292,134152566751365),(1293,14315051745353585434628),(1294,563009333827960868),(1295,3136320334185749331972),(1296,454914145604149273),(1297,508960089106317320),(1298,53332018757657),(1299,815207064065974345),(1300,9445872512250809188533),(1301,140754200223957),(1302,9445881522749001294014),(1303,58337533764408135539343493),(1304,14646962506250328260612),(1305,106114684551231),(1306,1837530776884428881),(1307,508967237811044429),(1308,1130538760830238870),(1309,212944427136656475319624056836),(1310,3173083187703512612868),(1311,37480722248671019093557292),(1312,37783101318059662709833774),(1313,34088551653395),(1314,53332421550148),(1315,69825498669088),(1316,572010485097603104),(1317,9445881522747390746814),(1318,106115690905654),(1319,1080994217999442092),(1320,1148540514956067020),(1323,13221855373),(1324,9445881522749270032589),(1325,1148536116574019785),(1326,1139528917520589001),(1327,222652782518278),(1328,572019281996062790),(1329,69822679752751),(1330,9408979023552426025150),(1331,572024227046481959),(1332,508960089911697440),(1333,1787959290313760772),(1334,563003285440167968),(1335,623996742056093833370260603040),(1336,4612194980717128228900),(1337,118209782145156),(1338,69827176046639),(1339,69825296998447),(1340,1148557009576886465),(1341,25390246441303524050518020),(1342,25390246441303524251942918),(1343,9408979023553701462238),(1344,1148550411030372535),(1345,30239858483222),(1346,14905541230836763238432),(1347,68726255427661),(1348,56631425687559),(1350,59380540940324),(1351,30528771529027799841030148),(1352,463924644064911433),(1353,463924644199129120),(1354,139100503318676),(1355,59380540940356),(1356,14610393316863263711264),(1359,55531578957860),(1361,787368252881775604444546121774),(1363,33853944789819433645621292),(1366,454917444675936324),(1367,134702322122836),(1368,56631627014151),(1369,572024229395554336),(1370,108312969494662),(1371,5172638446277990141194655717916862),(1372,968378385771700374),(1374,74357129229057801099329671),(1375,118207567093831),(1377,69826370846779),(1378,1135030266232520901),(1379,76171329655755785862004884),(1380,1148557009375207605),(1383,33853944789827131569438764),(1384,4132561619851944771660),(1385,5172633490890096238072543470608551),(1386,571992890025566240),(1387,968389382095954055),(1388,9076798001594171441302),(1389,50583642480708),(1391,34088820334614),(1392,8191322725117680476198),(1393,73752887671172173986431108),(1394,139100503318701),(1395,53332488609824),(1396,77380587633869974691815598),(1397,74357129229057802105979026),(1399,1824027674583752780),(1400,1783495277937418316),(1402,563012082606932016),(1403,121502545199136),(1404,563003286044188704),(1405,563003284902903825),(1406,68725987065888),(1407,7822068058931142991945),(1408,1130537659036631188),(1409,9076798001593969074199),(1411,981902929958609095),(1412,68726725247067),(1413,9002970490152766840979),(1414,633902378359595187678180262094),(1415,633902378470248625024578281678),(1416,34155917900213722808369156),(1417,7674750867053080666247),(1418,126452360945775),(1419,999917328266616967),(1420,1040453574142902404),(1421,9445881522748665798861),(1422,436892599463739424),(1423,3800484178484821090336),(1424,563005485335814217),(1425,1067478469435760772),(1426,463906499438460975),(1427,463901001544548359),(1428,2089231806845254059076751080964100),(1429,56631426162767),(1430,9799082121),(1432,140202431144134),(1433,10773353456489376153604),(1434,454914145603756037),(1435,1076486768202145926),(1436,1013431426489106636),(1437,123709890928846),(1438,9003024534998502457540),(1439,53332622876737),(1441,9445746397715132653728),(1442,572025879736934494),(1443,140204444647649),(1444,1121513419298078868),(1445,4686036006804967432240),(1446,905323041642455173),(1447,1842018978516606982),(1448,990909030104211590),(1451,9445872513900143747292),(1452,454910296508121096),(1453,609136020865038158979241525385),(1454,9076798001593969991833),(1455,9408979019154983493822),(1456,508960090515644448),(1457,139104933036225),(1458,968382783818088601),(1459,905307647540011140),(1460,1035950523265114246),(1461,609136020496080754009288392838),(1462,74357424376962982666748038),(1463,9187514494832574906515),(1464,508963389319012425),(1465,140754602696864),(1466,140203907358880),(1467,87971199090823),(1468,30225949719762040749342724),(1469,117110136520852),(1470,55312156700034667538595903),(1471,55313042283370591749333065),(1472,1108003720128938134),(1474,9445872508950931742894),(1475,161084493905996),(1476,1008927827197329615),(1477,1098999269787607236),(1478,9445881505702342967468),(1479,454917444139032612),(1480,1153060608667295957),(1481,9445818456959444656288),(1482,52232909922324),(1483,1098999269653364869),(1484,1121517267790217349),(1485,53332488618009),(1486,1098986623121653894),(1487,29139205824534),(1488,53329870921750),(1489,436884899660742676),(1490,572019282331312175),(1491,9445818456959444811977),(1492,67103500524395383366008980),(1495,8302025743298712903840),(1496,9445881514501254799550),(1497,8449545644995674964101),(1498,1040449725517054102),(1499,110511187476628),(1500,1031441426750709908),(1501,1148557008569901247),(1502,3689610048812018343940),(1503,9445746397715132317841),(1504,1108003719927685270),(1505,1121518367436087446),(1506,76775866352539395421782166),(1507,1098995421161300116),(1508,1148544913002610895),(1509,9408960992110882447510),(1510,1080994217999245484),(1511,999917328669024391),(1512,1121518367436087431),(1513,1108003719927357575),(1514,9335137999112780685444),(1516,633902378359608698477062373582),(1517,138003609215111),(1519,572025879736934462),(1521,968373436022988947),(1524,571992890495352854),(1525,571992890495377430),(1526,4685864843627626668057),(1527,508967235931873297),(1528,1108007568822427783),(1529,8228180212511533465736),(1530,64987400661665223802036359),(1531,609136020754357694537387278470),(1532,990910129817165977),(1533,999917328065290393),(1534,1108007568822427798),(1537,1139543212245655772),(1538,13503584177088541343783),(1539,1148524020133838998),(1541,127005875388566),(1542,959366238378950809),(1543,1144037465621381325),(1544,999917329071923353),(1545,125906363785364),(1546,110511657263254),(1547,423386197419933718),(1548,15369461941),(1549,1040435979809603750),(1550,125359158239381),(1551,38386715538020300621275180),(1552,328776518169952263),(1553,563012082607079492),(1554,4612235519709502054470),(1555,79171347292193),(1556,83569393803297),(1557,123709689569481),(1558,16710942792),(1559,9408852905718818726041),(1560,436896996301938708),(1561,9335065929424987136153),(1563,140750441865376),(1564,1031442526463664276),(1565,490936345016475718),(1566,140754200223925),(1567,572025879535558743),(1568,68725986951200),(1569,9076798001593970114583),(1570,13745237663752),(1571,720660063086346375),(1572,3763527634444456501268),(1573,1153045214430617760),(1574,6752080350259691896919),(1575,1148557009173881015),(1576,140754468937943),(1577,87971199090821),(1578,1139534415213011092),(1579,1139534413736370321),(1580,454892702778163205),(1581,9408979023553500029150),(1582,75566940623003356736667826),(1583,140754468577477),(1584,47833453633555),(1585,463918595274121235),(1586,9445818456959310471328),(1587,1026867449788178452),(1588,495452590436966473),(1590,391843405828882440),(1591,1153060609002799277),(1592,77380661434358720699834590),(1593,139103322218702),(1594,54432000286740),(1597,116560313360519),(1598,100061396803607),(1599,4649011904371877331020),(1600,508962289807368260),(1601,508962288800735305),(1602,1139543212782264503),(1603,255033179546521786635035754500),(1605,968373436425642131),(1606,1013416029299310728),(1607,9664471073),(1608,68725986893841),(1611,1080973868241920017),(1612,309519165997522238921827844102),(1613,9408852905719624155286),(1614,62127776063527),(1615,1842034374364053553),(1616,307043285955912527111399260236),(1617,84023517582450822507331602),(1618,122060220457095),(1619,122060220211335),(1620,1040455223679312073),(1622,572017629976780822),(1623,38386900045993434027507756),(1624,1139541012484047021),(1626,3763342978061292322820),(1627,1144037465621504206),(1628,7896107245602079424593),(1629,1139548706716352662),(1630,2656412220204165152772),(1631,87971199107217),(1632,2140065532221906542598),(1633,508967237542551600),(1634,572017632325853246),(1635,87971199107207),(1636,1819489987813892140),(1637,1085491219885859022),(1638,68725987065921),(1639,122060220588179),(1640,77380587606845630698913996),(1642,8191322753158112985223),(1643,572024230469533775),(1644,3984951630218375274549),(1646,1783478785128718412),(1647,9408965508355497320620),(1648,132506252427473),(1649,990909029500002437),(1650,8117526773515532419205),(1651,391847256133115929),(1652,10847149437785721086006),(1653,9076766458802244731033),(1654,87971199082632),(1655,9076901588234025877654),(1656,382835107062530056),(1657,53332018855968),(1658,896286152419237989),(1659,4685972946511357853718),(1660,28715419661567709145317420),(1662,9445746396615688069265),(1663,9445881521099398504638),(1664,423386197419933721),(1665,391843405828792327),(1668,968391028141875336),(1669,968374535937269896),(1670,572008833883758630),(1671,391851654649405465),(1672,1139534415213011140),(1673,1139534415213011077),(1675,414377899526103077),(1677,6778798125),(1678,968378385771577497),(1679,4685936917166730846270),(1682,4612091385279905538094),(1683,436884902143983641),(1684,2140056525022651785220),(1685,68726725238869),(1686,16577372324),(1687,1035941177416278183),(1688,34156250045217882449068076),(1689,4685981954812271992864),(1690,4686036006804967137335),(1695,34156176249234388490338350),(1696,720660063086321799),(1697,454910297112125460),(1698,3726625153942532038681),(1699,247715573369307155),(1700,6678284360168126455881),(1701,572024229798355023),(1702,563005484866117705),(1703,572013783632502857),(1704,1842033274382549031),(1705,1892452),(1706,15053106176229332729888),(1707,3320765255823988760622),(1708,4612194981816908292169),(1709,508967236401504301),(1710,62129789599789),(1711,3763397025106856566790),(1712,563017031214809165),(1713,52232104517700),(1715,4685981961960171290686),(1716,16711024712),(1717,67627347927078),(1719,56631426015279),(1721,62127776071725),(1722,14647097629632178044934),(1724,62128782958640),(1726,62128917159968),(1727,508963389520404559),(1728,9408979023552627589310),(1729,123616465476733266517180420),(1730,572025878461669447),(1731,9445746396615620960409),(1732,9335007365035497554066),(1733,13490077833),(1735,572024230267854903),(1736,633902378470293669817414828225),(1739,56631627382820),(1741,53881573171255),(1742,9076667379610442629270),(1743,1080995317645164711),(1745,62129655373895),(1747,1837538475210555468),(1749,1080995317645164721),(1750,8523595835),(1751,13429788191944442880044),(1756,1148557008100139191),(1757,77078356079876674463203382),(1758,77380587521267340966174880),(1759,1157565308946088000),(1762,88512363937812),(1763,1974374),(1764,106113677393944),(1765,106115624075313),(1767,2515298598248603998723620597235756),(1768,6678387956154769383516),(1770,6715425574331791884309),(1771,14905478154053499658272),(1772,1157565304919687264),(1774,139104932864215),(1776,917576),(1777,9445872513900344615077),(1780,1974372),(1781,1157565307067269232),(1782,10201243669),(1783,15368847432),(1784,140204712665248),(1785,46733807853588),(1786,1135007166018011189),(1787,1646704),(1788,16911966261),(1789,1876040),(1790,328780366661976081),(1791,222105711321134),(1792,77380587633871627314897093),(1793,8264952076524132671509),(1796,62129789337645),(1798,680113367083835445),(1799,29139474219027),(1800,1153060609204125915),(1801,1153061708514205879),(1802,77380661420849020725223623),(1804,138544975421525),(1805,9445881522746383933623),(1806,819738700769837077),(1807,990909029164556421),(1808,1876070),(1812,119860794851527),(1813,1736791),(1815,27112513582),(1817,27112415278),(1818,364833905914200072),(1819,900799092458987540),(1821,1892424),(1822,69825095983126),(1823,55528894382085),(1824,959350843269857414),(1825,117108257235078),(1826,391843407708028953),(1828,8486403073003550941265),(1829,134152566751405),(1831,139650796011693),(1832,105565330522165),(1833,609123930057148818479163039817),(1835,6715263401312416636937),(1838,77380144848951916751347888),(1842,810731505945059460),(1844,14905541203348301398060),(1846,1035911484024823841),(1849,53331481927712),(1850,4685981958111276752969),(1852,906210496653181138927253831743),(1853,53332421566496),(1859,1837530776884461600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721609,get4 s2721609 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721609 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xde4639856b0c55 0x16ae2d5813a8d63 0xc6458b8ccf001d 0x1ac426485ab0642) (w 0x57c62b84d30416 0x199c3b480d3186e 0x362408e8d9c8417 0x82c18cc24515ca)) (q (w 0x48c3d987370c02 0x180418c41238da6 0x30c163814c8417 0x93420b811d04fa) (w 0x32c431540c38c02 0x9f622c845509de 0x115c69784c908a9 0x30dc30084d304fa))) (q (q (w 0x11642a6427d8cce 0x12842b68c8506f2 0x174c2e284d50c4e 0x302c6ce827f04fa) (w 0x134c3338ddd0c02 0x176c279845484fb 0x180413e85d50b8e 0x1b3213ec667186e)) (q (w 0x217a13ac24b04ea 0x4ca163c2ef0522 0x78e0f181c300aa 0xb1c16582e504ee) (w 0x52c61b815f0c4e 0x199c13a80fd09a6 0x63c00e81e68633 0xc86311801d801e)))) (q (q (q (w 0x9dc19081e30c55 0x185c42f82ef0596 0x35461b815f0632 0xc6608f80fd0cce) (w 0x35461b815f03c5 0xb9413b801d0cce 0xc642e182c70596 0x30c0a58c3704ea)) (q (w 0x47c07e84d30cce 0xc0454b401d84fa 0x82c07b801c8187 0x16c200ec1230836) (w 0x7439740f78776 0x740f28122803b 0x47e26486d6803b 0x2d0a091c2ab0315))) (q (q (w 0x5e40b641e38992 0x17e462d401d803a 0x82e2648bbe82db 0x5e4333823105ed) (w 0x9de4ea837884eb 0x208a13ec49906f1 0x199c4e942c78b82 0x199c1ba837902f2)) (q (w 0x109c2f2890e8633 0x1e144f2854f0c4e 0xc8621a87790e3a 0x3f419084350ef5) (w 0xd4a190c2b308a6 0x279438d43538b82 0xb6c19087670ab6 0x11cc13a81dd003a))))) (q (q (q (q (w 0x8441788c4b093e 0x189c2a789ad05ee 0x5e427f83b106a6 0xa3c33383190992) (w 0xbc4629885f018a 0x45408c800f05ee 0x199c27f83b108a6 0x9d618c84c902f2)) (q (w 0xa3e0f183751b79 0x9d6333817904ea 0xda4193851b0c4d 0x127c1a98bdb194e) (w 0x30ac1bc86f30992 0x199c1ba8b07001e 0x10462f83688633 0xc861a3866707da))) (q (q (w 0x1892269c5c91471 0xb1e26982c710fe 0xb1c1ca807106d1 0xfb425083470642) (w 0x1c618c800f0cce 0x135a163c0090241 0xc66229845708da 0xc8625c857d0c79)) (q (w 0x11b609c80110269 0xce60d183391299 0x360204ac3c10129 0x2a3a1e0c5f90996) (w 0x2cd409a813b0066 0x18b4309867489ab 0x11dc1b8455b8c56 0xcc00a8a1e8b57)))) (q (q (q (w 0x4d409d84270846 0xd401b852a8b63 0xb8a311cab10272 0xd448146259506) (w 0x9cc2368139047e 0x11b6521862504de 0x19d62e785db08a1 0x1ac63be80070ef5)) (q (w 0x158a366c0070f21 0x28da2b1c6c10e0a 0x12dc73a43d587aa 0x1b5e698859e8da7) (w 0x1ed222fc0d308bd 0xb2a37cc0070076 0x1bee55c82451c96 0x294212fc25f0e91))) (q (q (w 0xe04121470389a2 0x1c2e41684be8487 0x115a0b6c4cb02d9 0x180408d8c1116d2) (w 0xcb41ad4713881e 0x2f1c192471b9656 0x184c32789c48e47 0x33c0718a3a8ec7)) (q (w 0x33c6ba47658472 0x68c19a852c8ecf 0x1dae20384228ed3 0xec41a7476f819e) (w 0x1dd624e89a88ee3 0x1fee32e84cb09fd 0x203e35b86c50435 0x20461af809d0435)))))) (q (q (q (q (q (w 0x149a411c12108b5 0x2c2219dc5290676 0x132c4ac482988ee 0x11cc4508512905b) (w 0x20ee6a184270b72 0x1a1241fc5f308a1 0x10aa065c0cb01b2 0x120c272485b8bde)) (q (w 0x21b632b8a2a90d7 0x21c243fc5b51231 0x11fc14e82b1132a 0x182c21f48858926) (w 0x1324027443f8812 0x2266262804e911b 0x110a41bc179106d 0x194401748b78b6a))) (q (q (w 0x19b41fb8cfc805f 0x233e076843087ef 0x18244738cd71109 0x3bc5bd48858aa2) (w 0x240e2488a2691ff 0x2c7a486c0c90cf9 0x108248cc5051ade 0x1c8c44948439086)) (q (w 0x16431947238bc2 0x121c276463380ba 0x387a49fc3d11127 0x12d4222402d805a) (w 0x25065038a40888b 0x13fc24b849d1c51 0xefc229494389f6 0x32421949538776)))) (q (q (q (w 0x17f41a489868867 0xb659d802c8693 0x103c26284971751 0x25ce2f78b0a92b7) (w 0x4e24c3c49d18c9 0x10d24cac0590206 0x31c53e49a18566 0x25ce20989729353)) (q (w 0x9ba0f0c1e114ad 0xdec188450f8a1e 0x27562628bfc8623 0xfa61f4866909ed) (w 0x10ba467c317119d 0x27762f7841301d2 0x278e01480bb001d 0x136624184d909d9))) (q (q (w 0x115a4f3caef0d7d 0xddc25449eb822a 0x84417b49f186e6 0x18344be49f59696) (w 0x1b7c37086c715e2 0xa1e65a82868dc3 0x2b8a507c00901e5 0x13146704a119cca)) (q (w 0x2ce2509c4fb0a02 0x261e50989ad130e 0xbba4d6c175014d 0xcea321c6431b56) (w 0x11bc2ee46e18dc2 0x2ee05b80bb08aa 0x11be5988bf1069d 0x284e02e80590cfd))))) (q (q (q (q (w 0xde251bc60116b9 0x20343174a399952 0x32fa406c3b50762 0x15dc6b3417782ee) (w 0x29465448b269477 0x28b62fc8bbb1459 0x294e32985f91b21 0x130a52ac6531459)) (q (w 0x149a23ac4eb08ea 0x10042dc84510652 0x204e4098d8e94fb 0x1302545c03d1981) (w 0xe5470044c18996 0x2a3e2e2844706d2 0x303a03cc07916cd 0x17e453f4a9b86e6))) (q (q (w 0x2496492863a94ff 0x29fe2c684d114fd 0xcfa54ece790c75 0x2a861ad8361006e) (w 0x2a9625c83c909c9 0x1082554c1191829 0x27ea555c0d9143e 0xd345da4ab18bf2)) (q (w 0x93408e827e9577 0x2a6c192424d8c02 0x2f443b68bc29583 0x14660eb85189597) (w 0x36b443882a70585 0x182431d884903f2 0x27a2367c6c90d9e 0x345074acd833a)))) (q (q (q (w 0x10ac0158470941f 0x2b760e982e28057 0x2b960b882bb08da 0x2c3254ccaf11531) (w 0x193c58d4aed8c32 0x2e64565888095e7 0x82404b4881881e 0x9c1cb83228413)) (q (w 0x15443458d42804f 0x35c48643238602 0x2436020800e872f 0x17ec32585d504f5) (w 0x10e61cf8438960b 0x11444eb84170241 0x21824ebc5f90996 0x253e4a780d70026))) (q (q (w 0x1e3a20cc41908d5 0x128c316446b8552 0x45e08b89d89613 0x276639b80070e71) (w 0xa84585c2af0f39 0x1ef400387ca962f 0xdc01a89488f97 0x82e0bd820a806f)) (q (w 0x18aa4a4c0d31889 0x3014412456f8ade 0x17e44164b1b93d2 0x9bc1448270905b) (w 0x32c2038d428513 0x17435086a70cf2 0x2aac2134b1f80b2 0x239c1bf8c3a9557))))))) (q (q (q (q (q (q (w 0x7e44244b278486 0x177c2d64b2f8ffa 0x2cc63298e1a8b5b 0x314243bc5e110ed) (w 0x17bc43c4b358cc2 0xbe263802e90f3 0x1fea517c1cb145d 0x105444c47fb82f2)) (q (w 0x27ae20b89ea9133 0x2c22406c4d11019 0x3bc3914b098bce 0x1116195844481df) (w 0x383a391c3011085 0xae431248438192 0x2a3e2e98a8e8c4b 0x25a59dc16b1195))) (q (q (w 0x28605380a103fe 0x7fe3a280db0ee5 0x1c341b884bb1539 0x1c3db44bb9b4e) (w 0x4e40818b4e8ee7 0xf442404a9d8276 0x1a245a78d4687a3 0x120654e805d00b2)) (q (w 0x72c0e6859919bd 0x2d06165827a953b 0x218a366c6cd0f1d 0xe8c4ab4b438cda) (w 0x13944cf81f90b3a 0x3a2cec7fd1092 0x3ac12d4b4b8232 0x15942e889c4969f)))) (q (q (q (w 0x13a2e8c5e50cca 0x2e424e2c5f90996 0xec3dc4b538cc6 0x18043c14b55800e) (w 0x2d9e2b1859e96bb 0xd3a5b4cb950e15 0x13dc5ed845107da 0x2dee2e985c906e6)) (q (w 0x21225c1c3a51b09 0x14b25d4c3a30742 0xd725d5c1f103f2 0x13fa188c35f0622) (w 0xd8c1a94bad901a 0xde019803686c7 0x19fc3448cdd1d0d 0x12dc5be8d1e8d13))) (q (q (w 0x3944cc4b7d8662 0x2c025dac24501d6 0x314c45d4b018b86 0x101420389ee9177) (w 0x22f24f7c4270846 0x105c4ef48bd848a 0x297c6a34bbf822a 0x8741908b3a97a3)) (q (w 0x297c361813b00b6 0x298c71786830d0a 0x40c07f88d91146 0x5c45728295054a) (w 0xe1c50f42a58576 0x297e18084271a86 0x12c41b88a351125 0x139a258cd55096a))))) (q (q (q (q (w 0x12dc23b8467029e 0x119e25b8b2e829f 0xd7a449cd510e19 0x1c243638a131c6a) (w 0x1fa2c3c5870e0e 0x1af450d407f82ea 0x1c1e0b88a6c8d7b 0x9ba21fc43f11a5)) (q (w 0xc7421647099296 0xd8e2e28362863b 0x192a444c2b31111 0x34aa469c59911f2) (w 0x157e38283710abe 0x2cca382c4c917f5 0x350c02e8b1f0b72 0x122c5cd494b8276))) (q (q (w 0x2382536c3d91437 0x13aa470c1cf11f2 0x29fc4a34ae58792 0x284c66e45858b0a) (w 0x13941bf8620963f 0x173451b437f890e 0x9c4581852a946f 0x2c0e2de84010b72)) (q (w 0xeba597c4b31481 0xebe4948d430652 0x252a59dc023001d 0x40c610494b82c6) (w 0x260a5ebc9ef1737 0x2a0c2de803700ba 0x35e42218c6106be 0x2bb2221c1070656)))) (q (q (q (w 0x904144498386ee 0x168c0ea880e8483 0x33dc68041d58b3e 0xef4025480f820e) (w 0xaac1d18c1e8097 0x10141bd88030c6e 0x38447684270b6a 0x22a1d1c48509ca)) (q (w 0x89450b80a50722 0x26ac485408b8392 0xe3c0178378844b 0x127c40b85011896) (w 0x7760ee87488723 0x1d221dec3a50a4d 0xe0448848179832 0x244601d875e9217))) (q (q (w 0xde250bc0ff1651 0x1912446c899111a 0x22a2541c5f70c32 0x26c42d148a98cc6) (w 0x2aec00749b186b6 0x100e201897c95db 0x2aea18ec49d0639 0x28243a4497d8232)) (q (w 0x2aee1228c0c9413 0x2d8c33089751451 0x28a629288fa92eb 0x6d25eec4cf1305) (w 0x236c0fd41b58406 0xb040f985830342 0x2f964a78a6a97c3 0x1eea0fdca6303f5)))))) (q (q (q (q (q (w 0x321a5f3c03b000e 0x8e421a827103e2 0x17e42678bfc97e3 0x7de24e81f697ff) (w 0x2d346458aa9001d 0xdec08180b89553 0x4ec2038405002a 0x289449c813509da)) (q (w 0x59424280d50cf6 0x19ee1d084ec8173 0x25aa26acae709a9 0x2eda512c5ef173a) (w 0x24e2573c0e5022a 0x46c60a4b4d895e 0x30061cc8572973b 0x132437982690955))) (q (q (w 0xd0426483c48957 0xddc1a084aa8de7 0x843a444ab86e6 0x301606d89088043) (w 0x2c1a604c0070f81 0x180408e898d13aa 0x303e2628ba69817 0x1672574cae90e91)) (q (w 0xa740a788e706fe 0x53e24586090562 0x1ff20cbc197169d 0x7c007459d9466) (w 0x2d3e5aa87c69467 0x4da37cc6f90f85 0xa8c3f84b558222 0x30662638a82982b)))) (q (q (q (w 0x13aa610caef1509 0x37544174c35895e 0x1a2e3c0890f0d16 0x2bb2417c2a70d81) (w 0x6cc4524aed94e6 0x77a0d9caed001e 0x3f414441df859a 0x9240748262914b)) (q (w 0x1bf62a886fc84c7 0x1d92576c5e11715 0x8e4137826d0072 0x2e00582c69717) (w 0x1bf4191841d19b1 0x164c5d842c78aa2 0x2d2e5a58b18883b 0x2c62512ca250e91))) (q (q (w 0x24ea5a5cb4b022a 0x266c5384bb18906 0x29c608387529337 0x26ca61bc60d0e15) (w 0x270e18083231386 0x164e2c984d111a1 0x1d5c3ad8bb10ebd 0x290c33f4bb18ea2)) (q (w 0x314664b87289877 0x1352520c57d1481 0x209a26ac165090a 0x31cc2804827928e) (w 0xfc60bd820b07e2 0xd8a280c0db123d 0x315e2e183531c2a 0xed44ce4c618996))))) (q (q (q (q (w 0x260c586864106e6 0x16941be8d30876b 0x5e44fa437d8b42 0x151c3ad499d8cd6) (w 0x24ec24386e093eb 0x15dc30485051a96 0x31962f989888dc3 0x10ba635c5f91305)) (q (w 0x185424d85e70056 0x18ac1b3862898ef 0x16fc206867e86cf 0xc6e18d842a881b) (w 0x14ec2f884c71305 0x296c2658b0c898f 0x222a63cc5c50b86 0x972642c5510aae))) (q (q (w 0x84466141998332 0x322624d8e10990f 0x134431783bb11a1 0x28643a4462f8bf2) (w 0x170c2e984309433 0x17406b81369927 0x2fd61a08bf4992b 0x16ec2dc848d1259)) (q (w 0x29dc2d1448d81b6 0x2b444734a778afe 0x12e42598483164e 0x204e15d881295a3) (w 0x11ba64bc4b515c9 0x1d22237c377099e 0x11dc27342498492 0x15fc53a85a29957)))) (q (q (q (w 0x31be3328c6e9963 0x235a1a8c33106a1 0x235e66288030a4a 0x32ce3fd865d1019) (w 0x277a65ac119108d 0x1d2265fc0bd016e 0x94c128418d831a 0x97612e874884a3)) (q (w 0x1d22130c2610e91 0x96c3a442818502 0x3ce12980f284b7 0x1d2207cc25301f1) (w 0x3a43a440e581ca 0x3ae075874881d3 0x1d22078c0f10e91 0x17bc3a445e98bd2))) (q (q (w 0x17b62f687488bdf 0x1d220c9c1930e91 0x91c3a44245848a 0x66e129819a848f) (w 0x1d22489c9130e91 0x273c3a44205840a 0x276e4ed8748939f 0x1d22557caaf0e91)) (q (w 0x2a543a44ab99572 0xffe1ff8748952b 0x1d2241ac8350e91 0x21f43a4487b90f6) (w 0x2f8e5f1874890fb 0x1d2261ecc3d0e91 0x20743a44c339866 0x30366068748903b)))))))) (q (q (q (q (q (q (q (w 0x1d22410c8210e91 0x2fe43a44c139826 0x207e40f874897f3 0x1d225a8cb510e91) (w 0x289c3a44c8b9916 0x31ee1298c7a944f 0x1d22501ca030e91 0x35243a44cc59a5a)) (q (w 0x22ae455874899a7 0x1d2266ccdd10e91 0x94c70148919122 0x1c3e387874899b7) (w 0x1d2205ac0b50e91 0x201c3a4415182a2 0x221e4438748900f 0x1d22564cac90e91))) (q (q (w 0x23fc3a4441f883e 0x2e165c2874891ff 0x1d2237dc6fb0e91 0xeb43a4426584ca) (w 0x74612981d0875b 0x1bb266ec2531cc9 0x3bc3a446ed84a6 0x27764ee874881df)) (q (w 0x1d2242dc85b0e91 0x21e43a4497392e6 0x28461298a1090f3 0x283a0ffc25303fd) (w 0x22f43a44a0f84a6 0x2c065808748917b 0x1d22502ca050e91 0x240c3a44bb5976a)))) (q (q (q (w 0x2aee55d87489207 0x1d22554caa90e91 0x65c3a4426384c6 0x2b9e5738748832f) (w 0x1a2a4bac9750e91 0x266c3a4425384a6 0x266e4e187488d17 0x38ba0ccc1990e91)) (q (w 0x58c46c874994c6 0xc2c4568c589387 0x10942de892c915b 0x1ee266fc0150026) (w 0x2dda670c7bd0a76 0x3545eb4c7b98f6 0x33de1d5870a97af 0x33ee30486390ffa))) (q (q (w 0x30a67ec05f1291 0x34163138d018a9e 0x182c1428a751aad 0x21244298cd70b42) (w 0xb5a683c6091ac2 0x1d0a16bc66713a6 0x34561aa89d3908a 0x1f1a68cc1e50ea1)) (q (w 0x215268fcce1000e 0x329c1b483270a36 0xdcc26589d70012 0x31e426083bb07ca) (w 0x21560b686510bf2 0x16624ebc5db04bd 0x32a4635489b9136 0x132c27f8b931856))))) (q (q (q (q (w 0x103c2f5831a9727 0x17ae12381ce8637 0x20ba56cc5f915b1 0x20041b4482f852e) (w 0x296a400c00f068e 0x2d146fb4c6b881e 0xc4c157885a98f3 0x29846f04d21881e)) (q (w 0xd5469087e30fd6 0xd141948a5d004a 0x34860fb86011316 0x1f943f68acd04fd) (w 0x264c2e380251a42 0x2dc20788510b86 0x18044c583450652 0x15446834acd83ee))) (q (q (w 0xabc4104d218aee 0x348e2078ad7001e 0x1fe44c985c3172d 0x103c56b8d23001e) (w 0x26246154d2d803a 0x29843f54ce599ca 0x37846728329068a 0x941aa800f0fc6)) (q (w 0x742078ad70c02 0x302a530cd231a5a 0x1d62530ca61159a 0x1d843af84af18f2) (w 0x302c265834514ba 0x1d7a566cccf131a 0xa8c42d4c7994ba 0x1d3463c840f0626)))) (q (q (q (w 0x2a743384c7994c2 0x13e40be80a30b5e 0x19c427d4d2389ee 0xfcc1fa8a9d02fa) (w 0x5240e680971a46 0x1314238801f0046 0x344c1bc85c3085a 0x2e646718b97062e)) (q (w 0x103c300811f15ae 0x3c63c8acd14c2 0x28e4566840f15ae 0x103c300811f18f2) (w 0xc5e6548758839b 0xfd620783490eb1 0xc5e1fa831706f1 0x339405b890d06d1))) (q (q (w 0x17043ac8847068a 0xfb418981f710a2 0x2e020fbc40f062e 0xabc3af43179626) (w 0x103c42d8a5d07eb 0x2dc090442d8626 0xac1bc467192b2 0x17245cb8cdd08b2)) (q (w 0xae216840f0b82 0x16bc05181e104b9 0x329c2e78453008e 0x7861f9888d068e) (w 0x13e4336817d001e 0x12bc21683f3174e 0x103c42d88210bde 0x25b43af45af93ba)))))) (q (q (q (q (q (w 0x1c4423c75b0eae 0x24362bb881290a3 0x21443b0874d0eb6 0x3c1a3845301fa) (w 0x3c4e2874b095e 0x216c4ee82f90b5e 0x734012840f1042 0xac33845af83ee)) (q (w 0x73425785af141e 0x275458384568b5f 0x9da338c88d0242 0x5f213bc34708b2) (w 0x2e9c27c866d03c2 0x103c215842d07e6 0x1d845a2875e83c3 0x2f3431684f98eb6))) (q (q (w 0x13e20a4c1490396 0x804048817d00e2 0x2ebc37985970392 0x52423883791856) (w 0x113c020804703c2 0x10ac079800f04ee 0x17042e485f9172e 0x734012840f0ce2)) (q (w 0x16bc21681f70a42 0x13140158bfc8123 0x277405b845906f2 0x36048842d001a) (w 0x9da015c88d001d 0x338c073800f0232 0x1ba2006c00d085a 0x3421785c1111a)))) (q (q (q (w 0x11c2048c42d081e 0xde42628bfd017e 0x17042e1811f0122 0x103c216800d085e) (w 0x61c14d8bf0801b 0x34c11c8259030a 0x2463ab875f0e5e 0x24405fc2af0f11)) (q (w 0x39e33a825e8123 0x132407e83530122 0x2dc61c80a9160e 0x125c1bc8459022a) (w 0x3424f849d1816 0x125c1bc83490eb2 0x246207800d093a 0x1fb43ee893b0fcd))) (q (q (w 0x329c51940b78fd6 0xc545dc811f86d2 0x10a408f4149881e 0xbe40a48846823f) (w 0x2dc20783530862 0x13241a48149023e 0xde46158b0718d6 0x125c24f8473081e)) (q (w 0x1524048800d093a 0x12642508b06801b 0x2de71587b28123 0x1ef208fc5e904bd) (w 0x6c694414992ea 0x154450e86fd053a 0x1904174864a8397 0x7860ba8b74839b))))) (q (q (q (q (w 0x17e430c84cf0c81 0x344c5ea8d1083ef 0x1d32100c00d16a6 0x1d7c3aa874b003a) (w 0x2d213bc2bd0582 0x19d4130431594e6 0x173c130442d86a6 0x132c5d644318b82)) (q (w 0x77e32981de88e3 0x132c3fd838d106d 0x165e33282f089f3 0x23722d7c5df0159) (w 0x13b20fcc1f503f2 0x92412f46719972 0x1bce50f8d448dd3 0x12a241bc18d059d))) (q (q (w 0xf9c1a14847871a 0x31f4538877c8687 0x214612485dc87cf 0x280c074c0e9001d) (w 0x1ac1a1488d9826 0xd0e5398ab880d7 0x3a661c882101d1 0x53a426c4b71099)) (q (w 0x17041b1414f896e 0x110408382c286c7 0x233425d84090da2 0x11062598caa8587) (w 0x382225dcc2b09ed 0xf644354217842e 0x21ae1ec859e8da3 0x30124acc3cb0b3d)))) (q (q (q (w 0x7144e149758c3e 0x36c5c549c382c6 0x28e636f8aa09467 0x17cc6328899069d) (w 0x32c464e8d6a9133 0x2dec7144a618aee 0x29c62e9845109ee 0x27bc567815307a1)) (q (w 0x2b44473833503b6 0xcd625984b90906 0x1adc2d986df0675 0x35aa19dcac30c72) (w 0x35e254eca7503d6 0x2262566c3a11ab6 0x2e1a44cc53b06ee 0x6c0c5840505f6))) (q (q (w 0x36c6028423084e 0xb040cf88dc95a3 0x237401c8434833f 0x1d9e3b389ee95af) (w 0x16c6213837b0b61 0x28e2589c0c504c1 0x38c4564a398d8e 0x76e0ed8518915b)) (q (w 0xdc228ccd170e45 0x2d625a9c48107a2 0x2ccc0008013067e 0xdc436386a90dbe) (w 0xcfe2dc8b8f080a 0xd861b0839f16b1 0x2b21cfc61f084d 0x2f742ef8b0f1712))))))) (q (q (q (q (q (q (w 0x2b62f9853b0c9a 0x177e24882af144d 0x12ea326c0d51295 0xbe2658651005e) (w 0x12644f7839d06f1 0x225225dc4730942 0x24cc42a46c78942 0x1b7e006802f02da)) (q (w 0x225653f88a906f1 0xdd41f987610996 0x21143fb48a98cce 0x22a436f87609267) (w 0x49c333826706ea 0x1f0401d89329153 0x22a41aa87cf000e 0x2d1c45887ca9267))) (q (q (w 0xec05b47cb8b5a 0x1f2c3a988b183ca 0x8923e5c8a91266 0x896333873702f2) (w 0xec39c889f0721 0xb6c26e81e5044a 0xfcc44a42258cce 0x9d426583750dbe)) (q (w 0x89468a43918cce 0x5e45a387d687e7 0xe4411285ad07e6 0xde2112c35509ba) (w 0x179c1c8cd871912 0x26ac00387c1093e 0x1d1c13a81790f9e 0x199c13387cb044a)))) (q (q (q (w 0x26ac24f8390844b 0xe4668c866702f2 0x7941c885e7016d 0x276401d89d2816f) (w 0x2de1aa80b70e72 0x17544c58a1900e1 0x13cc227844d100e 0xe462f4866709de)) (q (w 0x17242e984ef08a1 0xa3a1f9c6270c56 0x199c26e80b71b92 0x4c607e8130816f) (w 0x16a422b428f89a6 0x105c069828f0262 0xe44269887c8263 0x15403d80710262))) (q (q (w 0x13dc1ca80b706d2 0x26ac0af83ed0942 0x100c3ac40718cce 0x12bc2b3875b044a) (w 0x199c1f684a109ee 0x1c603883290a7a 0x1ee333837506f1 0x15c4098ce4f05dd)) (q (w 0xda42a481c1051f 0xf941a08667064e 0x2c2a2800d00f6 0x99c038807b08b2) (w 0x2dc09382250c62 0x78c1a983f280e3 0x1c433383410992 0x1ec250862a816f))))) (q (q (q (q (w 0x1c63338071016e 0xa3c5c8407b9a32 0x217c13382250c62 0xdcc2a486290c2e) (w 0x1ec24f86670bce 0x30ac26d40b78a8a 0x179c24f86671912 0x1c41128631016e)) (q (w 0xf9c6e2407180f6 0x87c107407b84ce 0x7061f38134816f 0x312c0af82670992) (w 0x114a0f1c667093e 0x1ec689822599ba 0x361c0f184f70762 0x314333849f1896))) (q (q (w 0xf9c0698dc480f7 0x312c03d842f081e 0x199c24f85e704ce 0x78e01d875280f7) (w 0x13dc21783b10449 0x1ce42648d13081e 0x1ec32f87430076 0x199c24f85e71b0e)) (q (w 0x89613a8d1880f7 0x8ac52f428f80f6 0x2a5c4568ad70723 0x1cfc39e82b30602) (w 0x199c2668a2d1496 0x1cdc0388735073a 0x1ec14789d90992 0x30c528839087cb)))) (q (q (q (w 0xe4611c8505115a 0x27bc23e848f10e1 0x1a0c350818b0002 0x8ac43082990556) (w 0xe7411c8be10722 0x1ec39b83e50e8e 0xe4614780710e6a 0xf96180822b1075)) (q (w 0x199c1c8873f0a16 0xa3c39b80710e6a 0x1ec3a8428f80f6 0x17242e98c4280f7) (w 0x1c6402f862919e2 0x132427e83eb0762 0xe442398bd68723 0x199c2f2828f073a))) (q (q (w 0x1c621c8c07b03ca 0xe440af817b1bfa 0xe46147807b01b6 0x61c2898b9b14bd) (w 0x1d5c1808861091a 0x2ab437943e781b6 0xc0424681870a32 0xa3c1c883e687d7)) (q (w 0x1c43a7807b073a 0xa3e2a3875c80f7 0x144a1c8c6670d8d 0x1d5c18083e7891a) (w 0x300c2a783ed8e9e 0x9f403886670c56 0xf9439e427d80f6 0x126430a8b5707cb)))))) (q (q (q (q (q (w 0x199c13e873506f2 0xe443a8807b00e2 0x8043a9427d844a 0x9f6147827d0076) (w 0x199c68883750c0d 0x1d7401d875300f6 0x15ac1f243918cbe 0x1cd433384a10c56)) (q (w 0xfce03883910e6e 0x18ac1b3856d07c9 0xfcc1bc84990c2a 0x1ec33387350e6e) (w 0xfce038839104fa 0x18541b3856d07d9 0x11cc315854f06f2 0x1d5a201c0db084e))) (q (q (w 0x1c4201844d8ad6 0x153c289827d00f6 0x199c21384730c56 0x100e06d84250b72) (w 0xd9e1b3856d0ead 0x18aa201c40307e5 0xde424c861506ce 0xd9e13e807b0cce)) (q (w 0xd9c250844d0c55 0x14241f643678cce 0xfb4288840287db 0xfcc038891506ce) (w 0xb5a1b3c3910ea2 0x199c2f386290c2a 0xd9c639822502f2 0x89620f807b80f6)))) (q (q (q (w 0x1ce21b3c03b0eb9 0x201c06283670382 0x99c0ee815f0cbe 0x199c03d849f044a) (w 0x277401541c18ea2 0x7046888d1318be 0x127c43e85c90ba6 0xae03d86670ea2)) (q (w 0x7063978ded1c6d 0xac16b815f02f6 0x199c1ba8071044a 0xe46124811e85af) (w 0x7021f6c19304b5 0xde410581dd02be 0x199c1ba82d70942 0x1c4112802b00f6))) (q (q (w 0x1ee2ba83c480e3 0x34620e0c1830ba1 0xae015841b00e2 0x7764ca8a431385) (w 0x82e3a988b10c1d 0xc0448a871b07d5 0x89611c850514a2 0x2eda16bcad71abd)) (q (w 0x154c53d43c58216 0x5628b8515002a 0xfae3138a4f0c51 0xfce1608a6711b9) (w 0x1bba201cc150f31 0x244c50c818d14e6 0x264220fc5e9048a 0x12f41d4444d90ea))))) (q (q (q (q (w 0x11321d4cba90b02 0x113612280b51406 0x113e2bb8d6b1015 0x116639b86d10e69) (w 0x16d4212815b0841 0x40c33c448d9b1e 0xd4144449981fe 0x1aac24c894519e2)) (q (w 0x39a201ac0b10d42 0x1d42144c2c1055a 0x1dea250c75f0906 0x8e401a44bd890a) (w 0xb562ca82d4806b 0x2a6226dc17918a5 0x4d4739805d14d6 0xddc25244ef8276))) (q (q (w 0x743be437386e6 0xc03144fd8056 0x29d456a41118222 0x2bec2208371105e) (w 0x30f20b9c60902e6 0x3ac1f644418cae 0x3ac26d87548a17 0x5e4645800e89b7)) (q (w 0x136e3a984db0eaa 0x17e45588a831305 0xc9c5fa83fa8a27 0x1bc1a380090a8a) (w 0x20d41cc8a7880df 0xe541c783688733 0xe662f4839887f7 0x4643aa8179198d)))) (q (q (q (w 0x275a26dc75309b6 0x92413045158b8a 0xb3455c451981ca 0x2bfc27645678236) (w 0x31422b5c15f02ea 0x199443145819262 0xe4607283908b53 0x19c16c808f0115)) (q (w 0x2ff2045c1750012 0x4f41b9837908d2 0x221c6f888350732 0x139a047c5f90dca) (w 0xbb216cc4af191e 0x96c0c681bb059e 0x52a0ddc8bb027e 0x6f412e45d1899e))) (q (q (w 0xd342cc4607848e 0x181c2e2845b0696 0x186c14885d10c96 0xbb442f821f048e) (w 0x176c0cc45d18bf2 0x1442a6845b0bda 0xb9c0c681c30362 0x17e430182cf0c7e)) (q (w 0x3c08c806d0ba2 0x2dcc0dd80eb01ca 0x160427640519552 0x213c49e84528333) (w 0xb9e0af81988377 0x57c075813d0375 0xfb400741bb95ce 0x6ec2e8cbb70232))))))))) (q (q (q (q (q (q (q (q (w 0x5d41738ae70377 0x23c3af848b00a2 0x122c16c405189ba 0x634047c1e11562) (w 0x7860288ac90ebe 0x12bc0848ca50369 0x122c5ba815f09ce 0x159c0f081c30a72)) (q (w 0x144564875f0466 0x33fa084c4db0ea6 0x5341a782c90c36 0x2f8c4f58bff1782) (w 0x1b40078115082e 0x152432d85f90212 0x4263a984db00a2 0x1d7c0848197011d))) (q (q (w 0x136c3a980511592 0xa74158899e80a3 0x1f7420282fb0a52 0x108c2138c750fca) (w 0x279c2ce408f944e 0xac44cb855d0b06 0x1ee42b588e7053a 0x122c04787c10f6e)) (q (w 0xc448b8a1e811f 0x109c3048a871a96 0x1e9c3d4800f0846 0x39404788670f62) (w 0x15040ce825b018a 0x142c11981c30a72 0x1b9424580510a92 0x1d5a018c4db09ba)))) (q (q (q (w 0x122c3a78751144e 0x1b942a48031032a 0x1c82018c4db09ba 0x1d3c27683db0e46) (w 0x1b942a085490eae 0x16a40ba815f09ba 0x2f12047c1830ebe 0x4f42e485d30c2a)) (q (w 0x2ba2084c80710fa 0x97410185d5048e 0x424239808f0386 0x17a433285a905de) (w 0x13743a980310ebe 0xc6119805109b6 0x1c62047c391001d 0x23c3af874f1922))) (q (q (w 0x1f403b806d0a92 0x1d443918756811f 0x23c26d41098e9e 0x46462340318062) (w 0x23e1c883ed001e 0x1b940a6c4850ea1 0x2a6c229419789ba 0x4f4007884f00de)) (q (w 0x2aa42e8817501d6 0x662037c3910dca 0x65c0f0c15f02ea 0x662101c4dd00de) (w 0x60c0844199991e 0x22c40b824704ba 0x17a40cc823105da 0x3ac00784dd0dca))))) (q (q (q (q (w 0x3c08c86fb0722 0x1bc101808f01d6 0x65c26e85e90722 0x65c64784ec80df) (w 0x22e11885810462 0x65c04581e105ed 0x1bc30184dd0cde 0x2b9c0dd8aa880df)) (q (w 0x144018819700de 0x1d72018c4db0ea6 0x1b843d440518a96 0x1eb43d887a70a76) (w 0x1b9430e8bb080df 0x6943f2408b89ba 0xb6c61e808b1192 0x1f82045c4dd0dca))) (q (q (w 0x1bc04587f71276 0x1d4c26d803100a2 0x150c3ae406f8eb6 0x1be018806f0117) (w 0x1bc3af8b350eb9 0x1ef2037c7530062 0x13743728b35090a 0xc43a9806f0942)) (q (w 0xa3c26d84dd0dca 0x394374406f8062 0x42608d89da811f 0x1d720cbcb370c95) (w 0xc43a9806f0882 0x1be0ba8d408063 0x50c022851508ad 0x87c0d541998232)))) (q (q (q (w 0x1eec2508cd88357 0x6ee00387b50f6e 0xb3c0e789d105dd 0x80e347803083c3) (w 0x1c10186e50291 0x6ea0a4c75f0062 0xc40a4861d0dca 0x38ac01841498d66)) (q (w 0x3232101c8ff0377 0x80c124800f00da 0x38aa0a4c14907da 0x2d0a018c0310dca) (w 0xc60a4803102f2 0x6ea08bc245022d 0xbc2018c0310216 0x151c3f941498cae))) (q (q (w 0x80e15780308377 0x28bc05383b7012d 0x1cc0ba81c9045a 0xedc10482ec812f) (w 0x2dba04fc09f014e 0x1d6a104c53b022a 0x14ec3ac8755133a 0xa3e59a875e845b)) (q (w 0xb6610180070ea6 0x189c2b882270261 0x151c2a186290946 0x21dc14786030b5a) (w 0x2d8c2f885c90cc2 0xa3e16c87510ebe 0x1d3a16cc2d90ea1 0x8b440c42e78da6)))))) (q (q (q (q (q (w 0x3b45658753187e 0x2b8a116c2d9051e 0x2ddc00784130a86 0x17840938dc918a6) (w 0x33d422842f185b2 0x1d4c2f98819081e 0xb6411682f1096e 0x152c5a284af0b36)) (q (w 0x27d4029828f0aee 0x17844578760845b 0x1e22116c22d05b2 0x2d84648878515e6) (w 0x213c3bf871d0ef2 0x2f041bc84af180e 0x2ffc40d8bd31702 0xa3e00781190bf2))) (q (q (w 0xb2c17281910385 0xc940a2874b04f2 0x2a6c4278cb70856 0x13c5e98b811782) (w 0x57c0bc806f051e 0x34240078119028a 0x7240cd81aa851f 0x18043a5419b8062)) (q (w 0x26643a541ab851e 0x6ac2e085c71702 0x6ae684800f0232 0x1fc40c182330385) (w 0xabc3d78b6110c2 0x1f620e4c03102be 0xc40e4828f855e 0x2e04257884f02f2)))) (q (q (q (w 0x17042f3804f17a6 0x3140a281ab1a12 0x2c8a0d5c1190286 0xc41fa862d0a36) (w 0x6ae0d5842b17b6 0x12bc3a784ad0e31 0x4640a2815f00de 0x46441841c98356)) (q (w 0xb6457b81c885b3 0x4640a2815f095e 0x6ac4a383f48393 0x6ae01881c9179e) (w 0x152441e84f10eb5 0x1bc3ac819b012a 0x213c22984af0a8a 0x17e43b081191a12))) (q (q (w 0x464684884f1702 0x3c037c97d0356 0xa1456140959a12 0x297463b8b068337) (w 0x32f20d5c347081e 0x4d409d80ff0206 0x72611781e681ff 0x24d46c783ab12ad)) (q (w 0x9dc42b422f8b6e 0xd7c1218b1e850b 0x5c45b08927087a 0x2862080c10107b2) (w 0x1c6216cc2450bd2 0x58c39742e582ce 0xc96614875485e3 0x3c0b380730e31))))) (q (q (q (q (w 0x5045bb81470226 0x19c172407382be 0x42c40e80ab028a 0x1d52033c15f00e6) (w 0x91443a4073984e 0x44e0c689128157 0xc52033c06705e1 0xacc227416785b2)) (q (w 0x29cc45e8281033a 0x180420f82d90ec2 0x59e3af81670eb2 0x1d843aa8d331089) (w 0x1a3c3ae82650cbe 0x19c0b387531a32 0x141c12741678ebe 0x2d44898151031a))) (q (q (w 0x3c08e841713b6 0x1d4c300887505b2 0x1d6c2a3875d0d1e 0x9143af85e902ce) (w 0x59e33186c6816b 0x1ac2127c61314b1 0x4da16cc77d0076 0x1bac4f78a131512)) (q (w 0x2e545b8840705f6 0x4de63a8423084e 0xeac109830116cd 0x130c1498d79163a) (w 0x5c4275829f1842 0x1cba172c00707b2 0x17bc13143158062 0xd1e32a84c684c7)))) (q (q (q (w 0x2f721c8cb4f1a3d 0x17dc2c943b78bf2 0x10f62fc846e8827 0x294a220c53b17b1) (w 0x9145a0446f8c26 0x25e0048096895b 0x10ea263c53b156d 0x2f405d443b8b06)) (q (w 0x2f61ba83f08177 0x31821f8c5c118ad 0x38c62c44db8bf2 0x7be0f78a9c89e3) (w 0x144a28ac57f1481 0x29cc0d94513859e 0xcde19b83a88367 0x29c206cc0d919bd))) (q (q (w 0x36c3b243a98b92 0x159e28286228a37 0x247a26ac0d509a9 0x95e241872304ae) (w 0x36c180839f0185 0x25d4288839e8ad7 0x7d4117439f81b6 0x8be1378273047e)) (q (w 0x2c6c2048d830e19 0x164e6318331118a 0xdfc07d83a70585 0x26d42338c3f11f6) (w 0x3ee30484b710b2 0xaec6c782a7045d 0x1a3c3af422f8c12 0x1dc126800e8587))))))) (q (q (q (q (q (q (w 0x16b63008cea8b3b 0x19e409a81590ed5 0x31122e0cb9b0932 0x1d405345c981aa) (w 0x9822e8c0870452 0xc0c545f18bde 0x1a1c341810f0d42 0x9646ff8293053e)) (q (w 0x9b4519826f0346 0x1b40dc410f8472 0x15e44ac41b980ee 0x24dc291894484db) (w 0xfd2137c5b9020e 0xec39b45238d1e 0xec1c846078e8a 0x26ba0e8c43703a2))) (q (q (w 0x9e413f82b30bb2 0x17fc0d7853101fa 0x14c601d87a08723 0x9e42e68bd316d9) (w 0x1ba307c11b0c02 0x74398462380da 0x19860c98aba8caf 0x50c0a0807d0301)) (q (w 0x19be5b58b808283 0x7341758d9f0385 0x50c0a28b0d0052 0x112c1a0884f088e) (w 0xa620b85d30bf2 0x174c018862d051d 0x36fc14742eb8b8a 0x17e40188449161a)))) (q (q (q (w 0x2a3a223c5d30f26 0xbac253838d1b7e 0xde41fd844708a6 0xa63c98029082a) (w 0xdcc1478dbf0c51 0xc42e985c50052 0xa3c01840298f26 0xbae1668342851f)) (q (w 0x2b821a1c5ef04bd 0x278413584af033a 0x10c037426b8aee 0x188a021c40f0012) (w 0x28ea037c009081e 0x273a1c6c88f157e 0x7d46af43fb863e 0x11260ca8260888f))) (q (q (w 0x19ba1dcc3b91a5d 0x924224444b881e 0x25a1ffc5ef07fe 0x644304097810e) (w 0x146400740198036 0x6fe0368077037e 0x112615e858310a5 0x116a07bc3b101ed)) (q (w 0x63416544a79cba 0x11a41a78cee8b07 0x6bc389837319a2 0x1a741cd827f035a) (w 0xb2c63785690392 0x46c300823305de 0x242462f81c08393 0x15943da8cd101c2))))) (q (q (q (q (w 0x70643484730bca 0x141a127c5e9049d 0x1c6c2b043738ec6 0x30e28280c31b2e) (w 0x19fc35d81f91401 0x13c40c2876b0532 0x384282823910c2 0x7de0fb8378830b)) (q (w 0xe6e177883704b5 0x3c4c683b9199d 0x1b603680770b3a 0xb2a03bc1b70391) (w 0x70c2ea85c71bc6 0x1b403b827f1a3a 0x378408d860106aa 0x233c04a40778466))) (q (q (w 0x129a04ac40f0106 0x104c41341b781ee 0x1c3c58941c98bce 0xa843b4819513de) (w 0x1794419847305b6 0x11a649583ea8773 0x335403c8bb3001d 0xac6dd4079882e)) (q (w 0x743bc44a78f2a 0x743bd44f18056 0x18aa2b0c78f0056 0xdd427b8379071e) (w 0xdd6265841318e6 0x32cc617807908d1 0xf0c317880d0c26 0x132c1a9816d18e6)))) (q (q (q (w 0x1e61e0802f0122 0x24643488a104a5 0x94e1558a2115a1 0x17e426589c517ed) (w 0xd7c21c8592871f 0xcc43198b21058a 0x224c58d42c58a0a 0x2121e1c9e9104a)) (q (w 0x13e41bc401f803e 0x25c2894085876e 0x13e45a5837907f2 0x25e2658cb30ff6) (w 0x2121fcc17b12f1 0x28240e640859966 0x27141dd887b1286 0x17e42078269071e))) (q (q (w 0xeec1c744138996 0x132c20782690c8e 0x144e0bc82f68873 0x21ec2178bc71671) (w 0x107460c83788acb 0x32cc21e8378883b 0x1676680873c8b27 0x244a27cc4f90b25)) (q (w 0x160e11982ef0b06 0x13fc27d84971855 0x226a24bc7750dce 0x264c32383450baa) (w 0x17e426582cd03d2 0x13b4239862c89f7 0x1ce2c0807309ff 0x12c20b84d115a5)))))) (q (q (q (q (q (w 0x2940078049041a 0x1260d682290ba2 0x1241e3816b09fd 0x184c03982290386) (w 0x6443aa874d11c6 0x46c47181b90ada 0x15342f285f90e96 0x2272024c6030cee)) (q (w 0x1ddc3bc8785097a 0x26f422d40738efe 0x172c2d6863f033a 0x17e42ec85d70a06) (w 0x8a40f340a58236 0x180c33b856d0302 0x9c08d88e30322 0x6061508792804f))) (q (q (w 0x15b40c880270a3d 0x180c33b854d0bca 0x1d64052811b11c6 0x9e68c874b0092) (w 0x282a024c0e51121 0x12444888ab01d6 0x6463428dd6814b 0x1d6c5b08b9505c9)) (q (w 0x1cbc3a780db07a2 0x1d34614861d0ea2 0x180c33b87550373 0x17a40894027804e) (w 0x28643b6825e83cf 0x238c169827b035a 0x9c12285e903ce 0x180c33b874b0bf6)))) (q (q (q (w 0xf6470c84ec804f 0xfaa106c74f0eb6 0x1cc1f5c1e702a2 0x86401386130bd2) (w 0x2942f6854c80e7 0x180c3a580a58236 0x19c43e444ff8432 0x1d543a880070906)) (q (w 0x1b34358851f80ce 0x864039875f09fe 0x1d44614820c80e7 0x1cc3aa81b90e9a) (w 0x6e615086cc80e7 0x83630985e907d5 0x12bc5c683f10225 0x9143af848309ce))) (q (q (w 0x327c1b8411380ce 0x834089875087d7 0x5443e841138e9a 0x1e943ea87d91ab2) (w 0x83408987b50fa6 0x44e013874b00e6 0x44c3af851f0d99 0x9c3a58073041a)) (q (w 0x14141498562804f 0x2a4c2bc826d159a 0x2d84276845d12ca 0x8e459283d107b2) (w 0x1d3c3ac875b00e7 0x43c29289288227 0xb8416f8cc311ba 0x1d6411c8b2507b2))))) (q (q (q (q (w 0x10dc089875b0e9e 0x43e3a881270c3a 0x1d32089c1d31ae5 0x1d5458b8027021e) (w 0x6542a6410f8372 0x153c2ad41b98386 0x11cc26183ab0b3e 0xf445b084ed08ba)) (q (w 0xb7e1ec80070c06 0x17a431882e182d6 0x190227fc75b0ebe 0x120c44e451f9602) (w 0x1d443a784ff0eb6 0x43e3aa874d021e 0x13b439f845d05c9 0xf441ec807316c2))) (q (q (w 0xa7c51886ba80e7 0x26544a78805164a 0x1cc3a087e70526 0x285a039c3250472) (w 0x253c40282e5853e 0x1cd459281710526 0x1ca27fc2390f52 0x642039c4ff0546)) (q (w 0x1cc3a841919486 0x2c42e086a080e7 0x1e3c05c87328163 0x604013810f00e6) (w 0x1d7c2f482de80e7 0x43c19280730c62 0x248c39741818eb6 0x2aac180855e89ff)))) (q (q (q (w 0x1c1c1e882a70742 0x5c4240899515f2 0x60424184ff0e82 0x6063a78027021e) (w 0x158c43883a51049 0x15d42cf8d5d070e 0xacc15a82b90c96 0x130a240c45d095e)) (q (w 0x153c194826d0486 0x11b407e862d08a6 0x10dc2fc848115ba 0x12bc23983d90c62) (w 0x184c0b88b6108ba 0x26e431285908487 0x2abc12187b30202 0x9b2080c1710f7e))) (q (q (w 0x19dc43784c30c3e 0x1174080861d090e 0x1eec493817116c2 0x6043d087370f72) (w 0x180c08780270c62 0x1142013c74d00e6 0x191c2e98bdb166e 0x1d52039c5f90c8a)) (q (w 0xdcc2ee4027804e 0xde426784150e1e 0x29fc2f4864f049e 0x1e02080c5f90c26) (w 0x2914061410f8a82 0x606154875e8187 0x1f141e883010185 0xa8408087c70f46)))))))) (q (q (q (q (q (q (q (w 0x1c2cd861d0a82 0x406669874e8187 0x5ac01380c30301 0x10f41278378804f) (w 0x1cf2061c64f14fe 0x9c3a842438a82 0x11a2013c7550e9a 0x194430983c107e2)) (q (w 0x100447543738996 0xfc4419862f08e6 0x1e7426586510982 0xabc01382a10d9a) (w 0x9b430f8c74882b 0x4f4216446996e2 0x11c41dd8953032a 0x1944260816d06e6))) (q (q (w 0x296265875f014a 0x189c39883b90b39 0x17a4106839d0aea 0x194430984c102da) (w 0x167a09ec4cb0e8a 0x38742a781630b62 0xe742ba862708e6 0x5b42f48839041a)) (q (w 0xdce32886130982 0x5443f186490c99 0x12ea1b9c3730f12 0x20e42ba876901aa) (w 0x1d7c1dcc16d0bd2 0x180c052813d06e6 0x8341dc878486e7 0x4f41b98deb0fe2)))) (q (q (q (w 0x2963ac8603014a 0x29409ec20b0ebd 0x2961548415004e 0x8363a581510ead) (w 0x32644f78d2b06f9 0x27ba1b9cb9b08d2 0x124406a8b9b08d2 0x1d3c052874c86fb)) (q (w 0x31cc31540a58ea2 0xee632c8a7f0ad2 0xde40e7828d114d 0x29fc0b383b90b1e) (w 0x1d7c0b6c3c102da 0x7941548027014a 0x7d466040278ea2 0x9e013874c814b))) (q (q (w 0xb342cc82071a39 0x1d7c3a58b31189e 0x29444594207804e 0x16e42038405084e) (w 0x1d6c476848501c2 0x1d3c01882390eaa 0x80c3ac8027040e 0x5945a64207804e)) (q (w 0x1d54397875f1b72 0xee610380270e96 0xee439780b90ea9 0x5442a643b9840e) (w 0x4dc36844158c06 0x1d3c3ad822b0906 0x10543ac872f0eaa 0x10b61dc82070e96))))) (q (q (q (q (w 0x31d45ca84691281 0x1da2238c483120a 0x2fc442e81c703f2 0x11c406780e31466) (w 0xab43a084590536 0xf2454884e481c7 0x38c06d8ad118ea 0x38e2418257055a)) (q (w 0x27bc1b988db08f5 0xa6c5cd8469055a 0x38c3ea873b19b6 0x16e45288b7881c7) (w 0x108c1cf85570032 0x36c340876b084e 0x1e943ad87350906 0x39a071c23901c6))) (q (q (w 0x4bc1af832906a6 0x23dc2578137018a 0x1d6c24183d90da2 0x38c3a787550e5e) (w 0x1d6421b82db0c62 0x9c10383b9085a 0x196c70984bc81c7 0x2eec48f878081cf)) (q (w 0x384c177878901c2 0x8cc073865b0062 0x1dfa073c02701c6 0x1de2097c65b1c26) (w 0x4bc073865b1c26 0x1d5a073c0e3004e 0x2b5c2a08485030a 0x4be32d82ef0566)))) (q (q (q (w 0x57c0978e4919e5 0x612097c65b05ee 0x70463787d108e6 0x2b5c09787d30fb2) (w 0xbdc15982cf02ea 0x8cc01880e705de 0x39e01380e30cb6 0x39e0738203004d)) (q (w 0xf92097c65b08f1 0x4de32d87450a82 0x4de09b82251bd1 0x1d6409b80c30ebd) (w 0x1cf2061c74f025e 0x43a097c73102a2 0x2be42578073059a 0x334c09781650cb6))) (q (q (w 0x95c6f4410f855e 0x9c07180e70186 0x334c05c8242825f 0x39c061810f025e) (w 0x1d543a7802701c6 0x38e32b87448187 0x18c452683c10ebd 0x341425340e7855e)) (q (w 0x184c1e08bbb0bd2 0xb6c20a87890f06 0x27ba087c65d0996 0x4cc2348c751512) (w 0x387402f849102c2 0x1e0c39887850e3a 0x39c1fc810f082a 0x1d7a073c65d010a)))))) (q (q (q (q (q (w 0x14bc64d410f8056 0x9244f986410242 0x97412d85d50bb6 0x6542f684cb0bf2) (w 0x1d0439f8d590e7a 0x39c08782af04ce 0x9c061865d010a 0x2c0c0d08aa6825f)) (q (w 0xac414e897f06fa 0x35421386810706 0x58439341338922 0x3544818e370266) (w 0x43c15783f9025e 0x197426585f901ce 0x3563a780270186 0x5b4073c2af0e89))) (q (q (w 0x15ac6f4410f89f2 0x5b4087875f0eb2 0x43e01380c301aa 0x27cc0da801f0385) (w 0x6341fc82ef0736 0x8cc32e80311502 0x43c3a7401f804e 0x132c06a8ab1003e)) (q (w 0x7e3a880270186 0x330c47c857505e5 0xbb41088227043e 0x4c0088860804f) (w 0x1b5a008c0191446 0x30e23b84870c3e 0x7e3a8801f03c9 0x1e206acbe50269)))) (q (q (q (w 0x107c3a540798ca2 0x27e2087c75f0432 0xaa4087412f8c3a 0x4ce6fb801e821f) (w 0xfa087c10f0e99 0x19419480fd0346 0x37c1b481430d0a 0x23417c80c5019a)) (q (w 0x1a541e38a45172a 0x13b41d084c30d22 0xd542428b3f1c5e 0x8dc0418127000e) (w 0x2194554815f14d2 0x184c31887550bd2 0x86400f875f0eb2 0x366c35f403f821e))) (q (q (w 0x155407f8a1f0196 0x14146cb8a8d0616 0x3fa032c567046e 0x1cba046c13b0026) (w 0x346c00b40cd8172 0x19404680cb0d4e 0x1cbc5348a930ace 0xd5440a8505064a)) (q (w 0x184c432803f003e 0x1d7c08782190bd2 0x37dc15487590eaa 0xc1c640403f803e) (w 0x79401f874c80cb 0x1e420f8854807f 0x166c0c08079803e 0x4cc3a68219007e))))) (q (q (q (q (w 0x2e43c4403f83ca 0xfc3a8408d8fb2 0x37e0b58e7a807f 0x139a07fc4930d79) (w 0x2cec04f410f8942 0x31ec0a38ced0462 0x7a04fc15f191e 0x34c453e41338a8a)) (q (w 0xa641558405095e 0x27c53488ed1272 0xfc00f80830bf2 0xde4239856e813f) (w 0x29441db82cf030a 0x141432986130c86 0xa43e8828f14b6 0xb6c3a58239013e))) (q (q (w 0x20c2fc81330eb6 0x1d4c3ac801f007e 0x2143a94029800e 0xfc014865d000e) (w 0x1d2c3aa80cd0053 0x3f409a80e6810b 0x8ac1da85d313be 0x21542658b9302be)) (q (w 0x197400387530bf2 0xfc00f8029010a 0x313c087828e8053 0x6a40af84af0b32) (w 0x46c5ce8a371782 0x17ec00f85cd1a3a 0x190a042c03f059a 0x17ec32986131662)))) (q (q (q (w 0x13543f1409f859a 0x1d54397809f055e 0xa401f8133010a 0x7a41a084fa810b) (w 0xfc00f80850cba 0x1292014c1e50052 0x194c1cc8835076e 0x16d406280f4810b)) (q (w 0x23d43c086210d16 0xc5404680b90906 0x1d5401f80290eb6 0xfc0148133010a) (w 0x83443f80f4810b 0x23606284a10ebe 0xac40e5857b132d 0x1f4c3ec87d10922))) (q (q (w 0x64c0ce825b011a 0x107c175827b02a2 0x21413382cd048a 0x17e401f80290eb6) (w 0x48465f8a08810b 0x174c5ed84fb13be 0x132c03c83b50956 0x7c2fc80850cba)) (q (w 0x79401f80290062 0x5946be40298ea2 0xa42a4801e807f 0x358c52284c2803f) (w 0x1d3c3ab8b610602 0xa84242891c8053 0x7c3aa853501c2 0x21629a801e80f3))))))) (q (q (q (q (q (q (w 0x7c6fc865106e9 0x37e2046c74d00f2 0x1e404686cd0416 0x78203cc01f0a7a) (w 0x1d7c2fb865303be 0x270428e85d50496 0x7c3a582cd035e 0x69439e408d80f2)) (q (w 0x241204fc7350e82 0x14d404f80db12ba 0x1d2c16681af1a3a 0x1d540468079003e) (w 0xbbc2ba8c86811b 0x319a04fc65316be 0x2c42067c0cf080e 0x33c07ac01107b2))) (q (q (w 0xacc5dd88dd15ae 0x2343af8521013e 0x1d3c3ad801f00f2 0x1b442578026813f) (w 0x120c1ec84ed02be 0x146c3b580f4804f 0x9a067c8dd15ae 0x7c29080cf0566)) (q (w 0x1d6c241843700f2 0x9e3a7809f011a 0x1d52046c301058d 0x79400f853d004e) (w 0x25a013c01f0a72 0x25e32e85390a7a 0x27e4e085d51325 0x18ac487854f07cd)))) (q (q (q (w 0x31cc2378dbb005e 0x132c32e82db099a 0x25c04f8731017e 0x7c03c802703ca) (w 0x1ab445283ae805f 0x320c50f867d0796 0x1f8c2128c59080e 0x2fe3d782390c92)) (q (w 0x2c400d8df3129d 0x1ebc5cd80bf0a12 0x1d140ff88610fe2 0x1cd4046873c8163) (w 0xc8c3ab408d8e82 0x23406d874f0eb6 0xbc01580b10a6a 0x14842fb85390996))) (q (q (w 0x9c0f280970a7a 0x1d7a013c01f00f2 0xbe013874b083e 0x1e63c681a50f29) (w 0xaa43c9408d8552 0x2341548798812f 0xbc00f8535012e 0x7da017c01f0a7a)) (q (w 0x23653f864f049e 0xbe00f8539005d 0x1d3a04bc8bf0f4d 0x25c0c184850e46) (w 0x2c600f853d0a6a 0x2fe1ec83011361 0x8840e7824704b9 0x84405f871f0452))))) (q (q (q (q (w 0x3a05fc5e90386 0x146405f81b10a16 0x184c2fb88650162 0x14d404b85e9037e) (w 0x7c29e80270ebe 0x108458e833e8163 0xc04242816b1ce6 0x5ac01440bf8f56)) (q (w 0x2fc058850300ca 0x10dc2908631012e 0x7c013853d0a6a 0x358c64184c28053) (w 0x291424284e51202 0x1e343ca88f107b2 0x10dc31880290f32 0xa600f853d0a6a))) (q (q (w 0x1964c7815b0e45 0xcf419f81551a85 0x2c6247847d0602 0x2fbc0c486a300c1) (w 0x368c19783a70aaa 0xd841e580131252 0x320c19f40138602 0x19400980b11202)) (q (w 0x1f543d287d10602 0x10dc29080290f26 0xbc29e8535024e 0xb7a009c01f004e) (w 0x1e9c3ef873d02e2 0x1d3c2f482e08053 0x2c745a940618c62 0x1d041808171148a)))) (q (q (q (w 0x18c401480610f56 0x1d543a685e90a6a 0x9c01780130ebe 0x4e00f853d003e) (w 0x121459f867b0679 0x334c4ff402994d2 0x14d429e861d012e 0x1e52017c027003e)) (q (w 0x1e32030c1a50a6a 0xbc3cc80610a7a 0x4e3aa8013003e 0xbe2c5808d0ebd) (w 0x14dc29a81010ead 0x7c0098027005e 0x2702009c1e50eaa 0x2e418a402f848a))) (q (q (w 0x9c009802f0e96 0x31c2009c755003e 0x1d7c26586510bd2 0x4e00f80270026) (w 0x1d5c3a7899b0eb5 0x7c00980850a7a 0x14e40038753004e 0x13aa009c751003e)) (q (w 0x35f419e83cd096a 0x71a00fc16b01be 0xb5432040278226 0xbe2ea8247098e) (w 0x1863bb80310e61 0x1cf2032c11b0501 0x2892042c7950062 0x22e2046c10b0332)))))) (q (w 0x11cc22a804f172e 0xf645b084ed095e 0x1dfc3bb877902d6 0x19dc2f3840f0f0a) (w 0x978c06 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1324114371378864147),(3,712789),(5,100065759912069),(6,123709488275657),(8,4169401049958079438853),(9,17114497145),(10,2292162378722356362563332591394822),(11,1315079681447600149),(12,37936842579973),(14,139103321989303),(15,508960090045816887),(16,9195003956),(18,1031445275377049801),(19,4649088457317460467758),(20,34155733477834273908514848),(21,139103321989175),(22,1013427027972497541),(23,348491517981182987223224984784674103910452),(24,12953264180),(26,30831298131823994318561284),(27,47832446869511),(29,139102516093015),(31,62128917159961),(33,7933059324530891366535),(36,1098978924661202996),(37,126457260597391),(39,1108007568553951367),(40,1646712),(41,2039910),(48,819690320177823768),(50,9076766462650870865972),(51,100609676443681),(53,932355636938809479),(54,8486470657789723353225),(55,968391030826279047),(56,1139534415212847159),(57,77380661330763833568460990),(59,42540427911503652240829943319387906160),(60,564561111289226873199542313024),(61,8191291231262276173935),(63,905329638242435217),(64,594280739471172763566899650624),(66,1026875694917255192),(69,1876088),(70,1108003720128569396),(71,134150687449140),(72,42540427911500629040688549874123587637),(73,4058747614811174461495),(74,9002979499001624666265),(75,2865980635741618942812681492108621194416037942),(79,9408879932815282020535),(80,62871743399174749788635270),(82,4095438422831675006982),(85,118209782014004),(86,631425893781194101271981383892),(90,100613635973172),(91,8781519478279179124878),(92,53332018651161),(93,74357940935341591244218515),(94,9445872500154503274641),(97,309519165776215361479648952364),(101,1824004580007124998),(102,83569393967159),(106,14646962521644095184916),(108,382835107062423557),(110,12885696545),(113,8301904111468586385432),(114,84122639949876),(115,138548666081304),(116,8449577176790337634356),(117,84122639835188),(119,616563056195096252046170423348),(120,117107988668468),(121,684629066775560245),(122,2292164854299797573498757078728710),(123,9445818463005751959728),(124,954845044417790005),(125,314474553042879639991171342361),(127,309513120667443387375297273860),(132,9076766458802043297844),(133,117108257234996),(134,1463717709329129476),(136,5639163528150468754710649362259974),(137,7583957037),(139,1040432129505288244),(143,139100167503924),(145,1315106070330646532),(146,117659959222405),(148,1157557610485874752),(151,100063947268150),(152,9445876986159729868973),(158,15101247612),(160,1008911879916142740),(164,1148554807130701984),(166,14227873885),(167,69827377766487),(168,15369429044),(179,139104395993293),(185,4686035998007196393489),(187,123705327009937),(192,2064449),(198,11611185204),(200,2292073236158125441925010654543876),(201,11074052148),(202,15369281588),(203,5172633493308243056726681073467526),(205,8523726907),(207,571987392802971655),(210,4612194980717128228937),(211,1876080),(213,9335052418626105188551),(217,1040449723704688772),(219,42540285934638239735802494555430191254),(220,614090803521128584700480258100),(221,139654687866992),(223,134150687367220),(226,14942191480071398768646),(228,77380661434351572800413889),(229,37783101282031963457568812),(230,77078245480485829779923105),(232,9334737114967692730421),(234,34156213048132648741224464),(237,6778552365),(238,38386088290167302222250009),(241,139102583955577),(242,1753173),(243,139100503253044),(247,69825900978223),(249,30239925592079),(252,61026586763311),(253,38387453335714109019439118),(254,959377231817392261),(256,1139543211977138389),(258,136901479923764),(260,1121514518138265747),(261,16980386006),(267,62129789476909),(268,1572917),(273,16174760113),(278,16711688345),(279,38388006963242141405863958),(282,9372026958920956649616),(283,508942495712141344),(285,292759266224414726),(288,10847144912741254455302),(290,12282388532),(291,12550823988),(292,12013690932),(294,118209782268051),(296,837769598262722613),(297,3394583758416736854041),(299,4612140935321771122741),(301,11007066164),(302,134152365310004),(303,134152365178932),(304,1098976176620339252),(305,117108995416116),(306,1148557009911996468),(308,1108007568553976006),(309,7932924192898811830375),(310,508966138433626185),(311,3800475183379724541977),(314,1139534415212847257),(315,572025328839942191),(316,104465886920854),(318,9335137992515239993397),(321,9408695262138332397718),(322,4686031508153813434415),(323,30829785363697011162923012),(324,14905541237433698803765),(325,59380405968901),(338,572010483352526873),(347,609136020865038153478327918729),(353,8322490455),(354,2555893128923655251886275522117657),(357,106115691372716),(359,140200686117036),(361,140200551833772),(363,252558508504491642501588156455),(364,1139528365683712054),(370,17115128945972698464917962596919992324),(371,7379269648765816676439),(373,9408807857626910064692),(376,10201079841),(377,9408965508355497582782),(378,69826370822199),(383,38084963779533401053650969),(388,572019282331172911),(391,10810242428942808555524),(392,97926681115942210632744964),(394,12952436760),(395,609131486950461216205479379079),(396,76775866352537745550262422),(397,8449599697538193727694),(398,1013427027905249413),(400,572019281593229374),(402,123155503390753),(410,2576175538527306917812122180821065),(411,572025879065714767),(412,463918594066161671),(413,2576138397605417973879515526840364),(414,34155475169369098644021280),(417,117109934948404),(419,1148554810285105371),(420,1040455223410835663),(424,4685936913317500477465),(427,4990022472863264430258459691393032),(433,9039940546092196282568),(434,139096341798996),(435,139104865656919),(440,224306412503116),(447,563017030140936269),(452,4169419074803425943564),(454,7932775561465785278526),(455,77077507516134644034158792),(456,1040432127760121943),(459,1769943792292634630),(461,9445881489758954356788),(465,4685909895568832258101),(468,633901168695811224612172939479),(470,140754199961652),(475,9445881515601102069975),(478,495452590437032015),(481,311994743623349224523654709292),(482,959377231817392180),(488,436895898267099168),(490,508967237811183693),(491,3800421132488084480022),(497,33853243727977340482420752),(500,9187564039927511089359),(501,34155475169369098644045873),(502,9933201460),(503,2398315445652467793924),(504,77380661398322226495414472),(505,572024226576769071),(506,2064437),(507,1085491220019945617),(508,1153061707440464017),(509,8449577176787116400692),(510,1080987069898621072),(511,959376681726009396),(513,1135039060378517557),(517,51682885181459),(518,119990389043708725337047044),(520,139102919499972),(521,5192928277476399803536073022775348),(524,74357940935342691024519315),(526,9445881510652964077758),(527,1148557007630295092),(536,135800693096500),(537,1787958190802116614),(538,34088551882774),(540,5192928282312287594472423474921662),(541,572013784303329327),(542,1148544363515273416),(543,2535568621801959056138523656634372),(544,77380661420850671200747726),(545,2292164853695851285129792976248857),(546,436896997912944662),(547,4095636583414302564358),(548,572025879065534511),(549,74357424376964631934189702),(550,1040449725718257716),(551,572019281995743270),(553,122060220711062),(559,35737684877334),(563,572025878663061551),(565,116561118470228),(566,19647332212725034982252566),(570,2555823798538430366061444473651232),(573,37782363340203724858834988),(582,4685968437415044980791),(587,9445881507353623863456),(588,1751930493294796804),(592,138552692973661),(598,9076667379610039926836),(600,15053106176229332672544),(606,954863183070994486),(609,4649007398023202455628),(611,631425591586592153365460287678),(617,138003139313814),(620,563003285440143392),(621,77380661398322226696741064),(631,38386973769907787465433108),(632,1139534414206214216),(633,9335178535359395651745),(636,77077507516134643362963609),(638,1139534415145738326),(640,3726656680789191073817),(645,10268745780),(646,4501496501875354517541),(647,4648867767190884286486),(649,1153045212618424473),(650,38388006967750691788636218),(654,134702926586022),(655,633902378211985196391450443828),(657,8120885301),(664,9334953287748799856712),(685,626472622282310627746025013440),(688,1139534415010627648),(689,37480722248663321169739820),(690,73752776990707732131659828),(705,9445831976552473485364),(706,1148557009375387861),(707,20937612838337926415639070233078210578),(708,38085258954455229361668140),(715,1139543209829449888),(723,40133852315665),(724,139104395731104),(725,15053106167432971141196),(726,968374537145335961),(727,140204713124060),(740,46730922041352),(751,68726255427657),(753,139104932864084),(756,16980549684),(757,98417969037364),(758,16443547700),(759,16443416628),(760,959364588171853876),(770,17114833145),(771,5608368711287790272536),(773,68726725271643),(775,8486470657790193361049),(776,14462711280079942893574),(791,9445881522746920943823),(803,1153061708313116862),(804,9298185943824139460677),(815,139104932864213),(816,959367336212602932),(826,122060220711091),(828,213856219611140),(830,216055242866692),(831,218254266122244),(833,213858904293420),(834,222652312633348),(835,3318039),(836,279803768539697356875224891396),(839,16979533911),(841,3350793),(843,3186967),(845,436900845800595473),(847,3350807),(850,3252517),(852,3350821),(853,3186983),(855,3252519),(856,117661972742198),(858,3350823),(859,216057927548972),(860,14646976032994075500562),(861,217707194990636),(862,27203930345656096844718084),(863,222105241501740),(864,224854020571180),(868,222657145061452),(870,117661972824128),(871,38388006882170751916015670),(873,4685981958111478079561),(876,3318085),(878,3187015),(881,3318087),(886,76472860093849492673151029),(888,1040453574143418569),(892,1139533865389334624),(894,563012082607030340),(897,140202699579596),(898,8302003220901925413017),(899,4612122914325856264217),(900,391851654649405462),(901,3542202753600629358668),(904,34155881069802362142638084),(905,69521167687169556727668870),(906,9371972920119111884869),(907,8855337958878606925848),(913,454914145604149284),(932,1819524072808570929),(947,119989282180510362326441990),(948,495452588758982663),(951,50583239565331),(952,1035942826683719814),(953,125358553464919),(1022,69827377741886),(1023,10268852361),(1024,7933036810931673383044),(1025,69825297276990),(1028,391843406298685460),(1029,572024230469492798),(1030,1153061706769506511),(1031,4685972942113311342617),(1032,6166050611981872510118567300399137),(1033,572017630178107414),(1038,84122639843380),(1039,16577101876),(1040,968391031362986036),(1041,4990022472863264961743147158880390),(1042,60480052568134),(1044,68726725288027),(1045,1157494381789249600),(1046,1148541614467752086),(1047,224858517020718),(1050,1148557007965921332),(1055,1121518367436062918),(1056,100063611781174),(1057,29139474259987),(1058,2039880),(1059,1135030266232520913),(1060,69827377872990),(1061,139104933036257),(1062,572017632325853206),(1063,968384434159108228),(1064,75566940623001156504936500),(1065,69827377872958),(1067,572024230469156911),(1068,4686035998007800373303),(1069,990909030104334388),(1072,30240126828564),(1073,140753663172768),(1077,508967238280945737),(1078,1148554808607285441),(1079,77380660758732454326886425),(1080,3320765255823988736044),(1081,140754200461527),(1084,14295392308),(1085,117107988676660),(1086,1153060609606778932),(1088,1121518367771648213),(1089,2361467000100808409132),(1090,69827377897573),(1092,1107986123714617407),(1093,97926681115946059326627910),(1094,1031441424938221620),(1095,572019281996005438),(1096,134152700723252),(1099,100617327526020),(1100,1121520016971981000),(1102,508960090381426753),(1105,69825498669118),(1110,55531041890309),(1111,140204444647617),(1114,9002993009801110864020),(1115,67625804152854),(1118,968374536339898420),(1120,100615582834820),(1121,572010484829126688),(1123,571992890495352870),(1125,34155733477830425617817632),(1126,33854018585810625662386222),(1128,9445881522749001547998),(1129,5172623587974540044265836049186988),(1130,1153054008711422112),(1131,38387195238944507204976679),(1132,571992890495336480),(1133,56628540219439),(1134,34088551882790),(1135,486444291267928132),(1136,631423173033954123608812273836),(1138,53332488618049),(1139,69827377856604),(1140,571992890495377446),(1142,53332018872373),(1143,16712114228),(1145,4685909894469454929945),(1147,508960090381426720),(1149,4685909891719534927897),(1150,83015275585544),(1151,117109934989364),(1155,508960090381090833),(1156,414377898519330836),(1157,68727664648261),(1158,4685981958109330333718),(1159,8412616117598292582454),(1160,117106310848599),(1161,134152700854324),(1164,463926291318824992),(1165,106115624075409),(1167,454914145604149268),(1168,508960089106333764),(1169,37783101264013718066831385),(1170,4685959439013628117054),(1171,4169401060404647960601),(1173,105565935550637),(1174,382835108740366361),(1175,508960089911664672),(1179,391858252256043033),(1180,53332622876704),(1181,572025879736918108),(1183,563003284903239712),(1186,30240126844950),(1187,139103053717710),(1188,29138735996936),(1190,391851654179504153),(1191,247727118711201797),(1192,75566940623001156706558099),(1194,508960089911664705),(1197,8302021239699487768724),(1199,131947905556553),(1200,131954817900625),(1201,508960090515800137),(1203,563012082338439233),(1204,120960574455877),(1205,1098996520874180756),(1206,563012082741321796),(1207,6494001601646006837268),(1208,495452589698629654),(1209,117111142899764),(1211,954846694020915332),(1213,508946894765105169),(1215,68725181661209),(1216,140754200477909),(1218,1121530462735098049),(1219,9445818456958974992544),(1220,1108009218089869510),(1223,454910296507842580),(1226,328793011515498503),(1227,60480052568102),(1229,4612194980716322824244),(1231,38387490413869084560539692),(1232,105007051874326),(1233,91819959591047),(1234,572019281996062758),(1235,8993669139),(1236,25390246441303524520402950),(1238,62871263855890825760309384),(1241,563012082606833700),(1243,1139543209829392544),(1245,463922444504735766),(1247,1153045212618481809),(1248,1148544911525994674),(1250,1148541614467727495),(1251,8855473099851636269140),(1252,8855401035659521876039),(1253,463918595878494230),(1254,508946894630887441),(1255,968391031027605556),(1258,1108009218089869462),(1265,98417364869254),(1266,508966136420106257),(1270,1153060609204256891),(1272,138553499295951),(1274,2039920),(1275,1139534415078768788),(1276,138550679445558),(1277,9408947495606255362220),(1278,138553900974145),(1282,1098978924325543988),(1283,508963389318815791),(1284,16845537332),(1286,1148550411231920335),(1287,83572884037685),(1288,4949472508331970144641943371546677),(1289,1787969185918369801),(1290,98410451886102),(1292,134152365056052),(1293,68725986951193),(1294,563009333827960868),(1297,508960089106317320),(1300,314470321470447071964445335577),(1301,140754200223957),(1305,3173222820734921252885),(1306,1837530776884428881),(1308,252566972018359216770139103300),(1309,572019281995808830),(1310,3173083187703512612868),(1311,37480722248671019093557292),(1313,34088551653395),(1315,69825498669088),(1316,572010485097603104),(1318,106115690905654),(1320,463924641380319239),(1322,9408979014206107541697),(1323,13221855373),(1326,1139528917520589001),(1328,572019281995890735),(1329,69822679752751),(1330,9408979023552426025150),(1333,1787959290313760772),(1334,563012082338439193),(1335,623996742056093833370260603040),(1337,118209782145156),(1339,572019281391910959),(1346,14905541230836763238432),(1347,68726255427661),(1349,2619698896935045136423),(1350,59380540940324),(1352,463924644064911433),(1353,463924644199129120),(1354,139100503048244),(1355,59380540940356),(1356,14610393316862055751712),(1357,139653010940109),(1359,55531578957860),(1360,98531217821736868141146180),(1361,787368252881775604444546121774),(1362,572010485164662857),(1369,572024229395554336),(1370,108312969494662),(1374,74357129229057801099329671),(1376,76775202269755489650253956),(1378,1135030266232520901),(1379,76171329655755785862004884),(1381,9187478466036428349572),(1383,33853944789827131569438764),(1384,247615816287225004888133304345),(1387,34088551882759),(1388,9408839394920943370390),(1389,50583642480708),(1390,35738289020960),(1391,34088820334614),(1393,73752887671172173986431108),(1394,436900846203641888),(1397,74357129229057802105979026),(1398,1121517267924459716),(1399,1824027674583752780),(1400,1783495277937418316),(1402,563012082606932016),(1404,563003286044188704),(1406,68725987065888),(1410,9408911456361728368806),(1412,1139548160517644493),(1413,138551350526005),(1415,633902378470248625024578281678),(1418,126452360945775),(1419,16913006645),(1420,1040453574142902404),(1424,563005485335814217),(1426,463906499438460975),(1427,572025877320769606),(1428,2089231806845254059076751080964100),(1429,56631426162767),(1430,9799082121),(1431,2576175538829759720132764454305838),(1438,9003024534998502457540),(1442,572025879736934494),(1443,140204444647649),(1444,1121513419298078868),(1445,1040453574142926980),(1447,1139537163924217958),(1448,990909030103826484),(1450,688320655740154108318809391110),(1453,609136020865038158979241525385),(1454,1112515566226948150),(1456,508960090515644448),(1457,139104933036225),(1458,968382783818088601),(1460,29017724939481407440912404),(1464,508963389319012425),(1466,140203907358880),(1470,6752080344761731047497),(1471,55313042283370591749333065),(1472,1108003720128938134),(1473,69827377619015),(1474,9445872508950931685428),(1482,52232909922324),(1483,1098999269653364869),(1484,1121517267790217349),(1485,328793011045695495),(1487,29139205824534),(1488,53329870921750),(1489,436884899660742676),(1490,572019282331312175),(1492,69827377635407),(1493,56629546967087),(1498,9076694401206528942132),(1502,3689610048812018343940),(1503,1148541614467260563),(1504,1108003719927685270),(1505,1121518367436087446),(1507,1098995421161300116),(1508,1148544913002610895),(1509,9408960992110882447510),(1512,14942110415278106107910),(1517,138003609215111),(1519,572025879736934462),(1520,572013781216280623),(1521,968358592548855860),(1523,1139542655241158743),(1524,571992890495352854),(1525,571992890495377430),(1526,4685864843627626668057),(1528,255033179546553311831286497284),(1529,8228180212511533465736),(1530,7933032307332046069895),(1532,990910129816936500),(1533,999917328065290393),(1536,1135037413527888044),(1540,139652204838999),(1541,8302003219252859297939),(1542,959364588171894836),(1543,77380144799410672321093833),(1544,999917329071923353),(1547,423386197419933718),(1549,1040435979809603750),(1550,125359158239381),(1551,38386715538020300621275180),(1552,314470925711986937148620578848),(1553,563012082607079492),(1554,4612235519709502054470),(1558,16710942792),(1560,436896996301938708),(1561,9335065929424986906676),(1562,122602056712224),(1563,38387933104204405648506956),(1565,14646994047940528488452),(1567,572025879535558743),(1568,68725986951200),(1572,3763527634444456501268),(1574,6752080350259691896919),(1578,1139534415213011092),(1580,454892702778163205),(1581,9408979023553500029150),(1582,75566940623003356736667826),(1585,463918595274121235),(1588,495452590436966473),(1589,1148536116775346377),(1590,391843405828882440),(1593,139103322218702),(1598,100061396803607),(1599,4649011904371877331020),(1602,802222928558244474498941788230),(1607,9664471073),(1609,138003005079700),(1610,328791911534084101),(1611,436896997912944672),(1614,62127776063527),(1616,307043285955912527111399260236),(1617,84023517582450822507331602),(1622,572017629976780822),(1623,38386900045993434027507756),(1624,572024230469304367),(1626,8523364153085175996551),(1629,1139548706716352662),(1630,2656412220204165152772),(1632,2140065532221906542598),(1633,508967237542551600),(1634,16577232948),(1636,1819489987813892140),(1637,1085491219885859022),(1638,68725987065921),(1641,4612140935321771122740),(1643,572024230469533775),(1644,5460799257900634308660),(1645,8264825944947502260245),(1646,684630166488514613),(1648,116556286443604),(1651,391847256133115929),(1652,10847149437785721086006),(1657,53332018855968),(1659,4095609582160590848076),(1660,28715419661567709145317420),(1661,38388006891177951707627582),(1662,40135731388433),(1665,391843405828792327),(1667,572025879736991852),(1668,968391028141875336),(1669,968374535937269896),(1670,572008833883758630),(1671,391851654649405465),(1672,1139534415213011140),(1673,1139534415213011077),(1676,1753300),(1677,6778798125),(1680,572025879736934501),(1682,4612091385279905538094),(1683,436884902143983641),(1687,1035941177416278183),(1690,4686036006804967137335),(1695,34156176249234388490338350),(1697,454910297112125460),(1702,563005484866117705),(1703,572013783632502857),(1705,1892452),(1710,62129789599789),(1711,3763397025106856566790),(1716,16711024712),(1724,62128782958640),(1726,62128917159968),(1727,508963389520404559),(1733,13490077833),(1735,572024230267854903),(1739,56631627382820),(1742,9076667379610442629270),(1745,62129655373895),(1751,13429788191944442880044),(1756,1148557008100139191),(1763,1974374),(1764,106113677393944),(1765,106115624075313),(1767,2515298598248603998723620597235756),(1772,1157565304919687264),(1774,139104932864215),(1776,917576),(1780,1974372),(1783,15368847432),(1785,46733807853588),(1786,1135007166018011189),(1788,16911966261),(1789,1876040),(1790,328780366661976081),(1796,62129789337645),(1798,680113367083835445),(1806,819738700769837077),(1808,1876070),(1813,1736791),(1815,27112513582),(1817,27112415278),(1821,1892424),(1822,69825095983126),(1823,55528894382085),(1824,959350843269857414),(1825,117108257235078),(1826,391843407708028953),(1832,105565330522165),(1833,609123930057148818479163039817),(1835,6715263401312416636937),(1846,1035911484024823841),(1849,53331481927712),(1859,1837530776884461600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721609 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e4134804f032d 0xe5458440b1881e 0x2fe2f384a30856 0x2c4067c0fd1341) (w 0x17e405f870308aa 0x37e3098013081e 0x180c33b8097011a 0x1152046c0130bf2)) (q (w 0x103c2fc8073019e 0x5ac5b040978026 0x1d5404b84af0eb6 0x1d2c046874d0e9e) (w 0xeec55a851e819f 0x1c0c1bc8269009e 0x2fe4085839307fe 0x10f404680cf139e))) (q (q (w 0x236009840f0bf2 0x297438181ab04d1 0x37d43bb40cf8bf2 0x43e684884e8203) (w 0xde41898b17139d 0x31ac0678677076e 0x2360098603011a 0x8e459282e51745)) (q (w 0x153c13688ca8267 0x13b4239845d0ab6 0x4c2f3860316c2 0x1cfc192813787b2) (w 0x29ac12041558e82 0x332435d86850d5e 0xae432585751aba 0x1afa0b6c2b3056a)))) (q (q (q (w 0x2b743428213050e 0x1740b68a431a4e 0xf6409b835700b2 0x184c009840f0bf2) (w 0x23f456c413782e2 0x1d6a0bac32906b2 0x19dc3a58155026e 0x5563a7808d0c06)) (q (w 0x12bc192896109d5 0x1d343aa808d02aa 0x236046872e82ab 0x191c2ba82dd1985) (w 0x2d8425781910566 0x122c3af418582e2 0xcb4282888a832f 0x332426186d916e2))) (q (q (w 0x15d42cf8d5d070e 0x117431882b30c8e 0x84c7174199895e 0x1645218d270d0a) (w 0x1b6444541a380ba 0x130c6648551074a 0x15d449f82a70b3e 0xacc0cc86470fd6)) (q (w 0xd5c3a581370346 0xf645b0845d095e 0x10dc20d8631124e 0x554009840f0bf2) (w 0x38ba046c08d02e2 0x2343ad415591b6 0x2363a687550e9e 0x216c4b988471001))))) (q (q (q (q (w 0xde4189840f1042 0x4c0678df88333 0x19dc1db81990e9a 0x180c0468c6b019e) (w 0x3044397408d8026 0x234150841e8347 0x2ac43d825e8353 0x4c6fc82450bde)) (q (w 0x2363a6808d0352 0x20c0fe810f08ad 0x37e2087c40f0236 0x6a6009808d0b0a) (w 0x273c5fc843d1589 0x16140d4872f0357 0x6a63a68013011a 0x5c44a782930265))) (q (q (w 0x1d7c2c280128267 0x13422d41b1811a 0x5d41e141b59a5e 0x11dc14b84ed054e) (w 0x24642828a931a4a 0x5c449f80130c62 0x1d642cd874f1bd2 0x1d540d4808d0362)) (q (w 0xeec62d8df882eb 0x6a62fc801304d2 0xbe418f896d0f29 0x10d415982f31926) (w 0x2efc721800f0eee 0x1e5c3ce87330e26 0x3f44e281a90f32 0xe3c1dd8c5b105a)))) (q (q (q (w 0x17e40098269081e 0xc7c131800e8353 0x21ec2f7896b032a 0xf0a0d8c40f138a) (w 0x25b454b8d9703b2 0x7040d887568383 0xa5c4b582f90c62 0x103c4e2887b0bde)) (q (w 0xe3c1ce87590026 0x6c63af8013081e 0x1e520e0ca0514e5 0x1bf45df800f07f6) (w 0xbe40d887990e66 0x21ec217896b08e6 0x316c0d485ef0ebe 0x271413483bb0652))) (q (q (w 0x103c2fc808d071e 0x194c58741a98026 0x9a4037834e8363 0x17e40d88745038f) (w 0x1e24329862e83bf 0x27c44b441e1881e 0x1bc1948e431242 0x1fc43d7874504d2)) (q (w 0x77c0f080df0fb2 0x37e0d480130bf2 0x1cba061c29b0185 0x6a42fc8013038e) (w 0x51c64981cc838f 0x45449087ff05f2 0x115419483bb1c86 0x1de4398826900de)))))) (q (q (q (q (q (w 0x103c2fc87850efe 0x2c42e18ac6839b 0x390c07e84350566 0x103c2fc806f08aa) (w 0x73439783770026 0x4c06f861d038e 0x25c39840b18352 0x6a4058865d09f2)) (q (w 0x234a058c0130346 0x37e113821f059e 0xd3c69780450371 0x6d402081b8808b) (w 0x1ea0d1c04508b6 0x8441188cc307fa 0x13402380410372 0x17e4301834b08b6))) (q (q (w 0xc52020c013081e 0x104a03dc1a90162 0x286417540b18cba 0x117c3a641a9848a) (w 0x4c416807b01fa 0x6542f841b9811a 0x2c0908ae30492 0x17bc0e0840f024e)) (q (w 0x20b44e281b910f6 0x1ec009840f011a 0x2340d8875e811b 0x7c41ec80268243) (w 0xabc09041b1928a 0x116c06082508243 0x141c16483bb0bba 0x179c3298a6511a2)))) (q (q (q (w 0x103c2fc861314aa 0x4c04681210ebe 0x74c06188f68183 0x32141af85a5025a) (w 0x126422d86d50652 0x103c20d85f901fa 0x30e00883d90026 0x1d6406181b10869)) (q (w 0x23403d82db0c62 0x1d6c060874b0eaa 0x25c52640c18e9e 0x18c4060865d00e6) (w 0x36e43af4073811a 0x1ce0468073055e 0x37c02281a31045 0x4c20785f90c06))) (q (q (w 0x3c07883ec808b 0x49c43c80450082 0x23403980b100f6 0x1cc05887550026) (w 0x6a43ad8013011a 0x23403980130bde 0x33c3af40418e9e 0x11615780130082)) (q (w 0x213c30c850710a1 0x17bc410819901d2 0x33c0278451008a 0x17e4020800d18d6) (w 0x2e5a020c013081e 0x103c5a58bc9128e 0x5b40c840458bce 0x441ec8171132a))))) (q (q (q (q (w 0x14842fc874b0e9a 0x4c378874f0c26 0x11439780410eb6 0x1ce3aa80410026) (w 0xacc17c8c93098d 0x4c3a584351242 0x1f6203dc74f0eb6 0x1ec046c7930546)) (q (w 0x115419480ed01fa 0x103c2fc82691696 0x1cc00980410de2 0x25e039810080f7) (w 0x440b889950309 0x237456b80f48163 0x2c43a640c19486 0x2c620186030cee))) (q (q (w 0x2c43d782a30f19 0x4c378872f012e 0x1d54039807b0082 0x1ee32981c880e7) (w 0x368c362881116c1 0x7e42c486b70756 0x154457a829b0b3e 0x1ec3af409787b2)) (q (w 0x102058c0410026 0x18c415680971aa6 0x2c4020852105b6 0x10400986f10e9e) (w 0x1d54039874b0eb6 0x25e151873280e7 0x127459e838b09ed 0x1974322841d0b86)))) (q (q (q (w 0x1d2c21a82b30432 0x10420783490bf2 0x4c039882d01fa 0xa0c1a6889680e7) (w 0x6bc2fc8a7308b6 0x2cb40bf8a6e8163 0x2384113818f0386 0x2c1428e85d90b2a)) (q (w 0x1ec4e080b1049a 0x103c3018219059a 0x1cc6088041035e 0x27c10c40b18026) (w 0x1ce02080730162 0x4c02080450e5d 0x2d2c0c98c0c808b 0x1042fc802f0e5e))) (q (q (w 0x1cc30186770026 0xbe0398315008a 0x1d3c01781370e95 0x4c02086f10eaa) (w 0x249a022c74d0eb6 0x1d543a7875b032e 0x4c01780410de2 0x1d7a022c0450e9a)) (q (w 0x1ec04fc3d91436 0x1bc43a780130082 0xbc3aa80130082 0x1592017c75b008a) (w 0x17bc20789c50692 0x104039844d005e 0x5d43a6402f8026 0xbc2c283f48083))))))) (q (q (q (q (q (q (w 0x14e401740458026 0x1ee535894480e7 0x2d441248419158d 0x1144283884f10f6) (w 0x17e429f8821009e 0x2c62f78585081e 0x4c01780450082 0x16340da81c28083)) (q (w 0x1754007864100d2 0xe6c12e817f01e2 0x27ec0c688d510f2 0x17e402082330cb6) (w 0x2c40d585ef081e 0x4c022802f0b0a 0x2f440e2404180e6 0x144c0058a10808b))) (q (q (w 0x3dc2a08c011256 0x2834320861b0446 0xe3c1f884390b1a 0x20b40068585081e) (w 0x1a632c85f904d2 0x284404380750145 0x3044111854102fa 0x1a416882d3059a)) (q (w 0x10e41f88987105a 0x27143b8804b0cb2 0x103c29c85f904d2 0x21ec504404b801a) (w 0xe3c2c686410096 0x196400689c50a72 0x103c2fc802f0082 0x184c05f402f8026)))) (q (q (q (w 0x4c207875f0026 0xbc26884cf06f2 0x342472081468083 0x1a6154874c8097) (w 0x1f402540738082 0x102025c15f191e 0x57c57e4075855e 0x103c0858bc6810f)) (q (w 0x1d439780a38bde 0xbc26884cf06f2 0x5945b040b18026 0xbc25780b10eb6) (w 0x2c40438b748163 0x1cc0178041095e 0x10601784cb0eaa 0x21ec4278847062d))) (q (q (w 0xc4c5e3897310b6 0x1d3a039c82114ba 0x1d42f780730082 0x132c009840f0bf2) (w 0xbc26884cf06f2 0x1065778b60805f 0x1ce47382ad159d 0x1e7a03ac02f0ec1)) (q (w 0x12143e040878542 0x2fe08d813e8163 0x38448f81231211 0x12e412b80728187) (w 0x406140738966 0x1a9c67984df0ece 0x12e41e886c915e2 0x1d4449c80750966))))) (q (q (q (q (w 0x372c2d140c38e9e 0xb040fc863c819f 0x27417d8a2281bf 0x35742d181d5183e) (w 0x2a8204ec2bf0582 0xa2419a82fb0dc6 0x1ce552807304ae 0x33e1598635019d)) (q (w 0x1a6421380190cf9 0x8e456b8ca31466 0xa7c6af40e98ede 0xafc2bb80c081eb) (w 0x293448d40f785ea 0x5ac0b4879f0e5a 0x2c52080c15f005e 0xbec3ab8ca10a6a))) (q (q (w 0x26dc213891f0eb6 0xfd43a680e1055e 0x1d2c25984b902be 0x4040b584e109c6) (w 0x200a090c74f0186 0x8c21180f91112 0x1f405f80a7018a 0x1d02011c6010236)) (q (w 0x8c401180e7136e 0xf1c0af8c8f01ba 0x121427283d909ca 0x30c08081210e96) (w 0x1c7c1188022814f 0x29c39a878d02d2 0x1d2c24284e5078e 0x5ac080815f0242)))) (q (q (q (w 0x8e06181650186 0x246a053c16b0185 0x5a4074872d0566 0xbc21b80b1010e) (w 0x564061408782be 0x1d7c2cb875a817f 0x57c21b809d00e6 0xacc25984b909c6)) (q (w 0x374074874f0c6a 0x8c0538087017e 0x21c1d184370186 0x30c0b280c30046) (w 0x141c05d40238ea2 0x2f0452e802506f2 0x337450780f30896 0x152c5604025881e))) (q (q (w 0x2e642d780738a86 0x534207888115da 0x65c26e84730eba 0x19a46078898810f) (w 0xea4220409d9996 0xd1c26584f7101a 0x38341c640a78caa 0x14ec05340bb8576)) (q (w 0x13dc1f4809c814f 0x27632a84cb014e 0x1d54053cddd0ebd 0x1d7404382a3017f) (w 0x30e2508754810f 0x17cc0438b630e99 0x2bb45cc807281d3 0x18c4239840f1102)))))) (q (q (q (q (q (w 0x3ce10a85a280e7 0x1ce07480730185 0x18744158a2b0299 0x21b43b040c3810e) (w 0x21c061874d0942 0x1ce3ae875500e6 0x30e5098a6b0271 0x3a6015801d0f0d)) (q (w 0x3e626284c90635 0x40612681af16b5 0x20fc27b83b106c5 0x1eea090c5c50a76) (w 0x12443e08ce1168a 0x152c3af8121095e 0x19ac5b1898110e6 0x1cc3ae809d0be6))) (q (q (w 0x151c043874d08e6 0x32740fd40738eba 0x1aea043c2c103e6 0x64204ec29b055a) (w 0x48615d8beb0206 0x40201ec03d06bd 0x18042078b2d023a 0x48e33689be8203)) (q (w 0xd340a189e30385 0x1c4a096c7ff046a 0x150c39e40438086 0x4fe0d2875e826f) (w 0x1d6c039816511ed 0x1e43c741478e5e 0x51c3a740798f3a 0x5366ee8754828f)))) (q (q (q (w 0x5320b6ccdb123d 0x1f420a6c75d028e 0x1e7a0bac7db1276 0x5d20bec7951276) (w 0x5f20bac5e1130a 0x150c0ba817d8546 0x1d520bac75b0ebe 0x5d40c2c5e1168e)) (q (w 0x1d740398147029a 0x63e49d875682eb 0x63c3e085010fc9 0x4da0c7c75f0a86) (w 0x1cc0c787471276 0x5d43ae814d0ebe 0x5b43e841378eb6 0x14043ca416d8f6a))) (q (q (w 0x136c4c282a30f1e 0x14ec2a1816d0caa 0x136c4c2809682db 0x14ec0b6873b0caa) (w 0x5343af8175026e 0x1d3c0a3875d00e6 0x5140af84e8812f 0x1d2a09bcbc3095e)) (q (w 0x8b4029874d0176 0x342c0af84ec828b 0xf6410487ff028a 0x1d7404b80730ec2) (w 0x46c13541458eb6 0x1e4c3ed80bb0efe 0x14ec0a287d30faa 0x2ee3ae8097045a))))) (q (q (q (q (w 0x3b45a482f912d9 0x1e7409b8119001e 0x150c11687950f2e 0x181429d82090ffe) (w 0x18146fc83d9081e 0xa8c3f140ed8eb6 0x4dc09f8750826f 0x1814116854300f2)) (q (w 0x181404680ed0eb6 0x1d7411680730176 0x5f43ad4079812e 0x212c3af8543045a) (w 0xfc45a3408d8be6 0x1e404684cb0caa 0x25c3ae853b00e6 0x4645e040738e9e))) (q (q (w 0x1440394079801e 0x2f2a039c75d0a8e 0x103c57188b50016 0x2e29d843d0bc2) (w 0x1d6a046c65d092d 0x1d543b0805305ce 0x14e3ae80730ea6 0x25e02986050eb9)) (q (w 0x39a039c0730ea5 0x8b458540bb9c8a 0x39c4b3875e81cf 0x37205dc0bb0eba) (w 0x2ec0b2872f045a 0x1d6c3ae809700e6 0x8b447287768177 0xf642458a6d0e62)))) (q (q (q (w 0x1d7405d87850f12 0x31043a240bb812e 0x52204fc3d9013e 0x5940b58733059a) (w 0x14c3ad809f02be 0x14e04b80bb0eba 0xf6462080970ebd 0x1d74029822d01ba)) (q (w 0x1443aa874f0eb6 0x1c32f856080a3 0x1d74028875f00e6 0x1c2f14053855e) (w 0xa8c039875d0ebe 0xde2028c05300a2 0x230a029c41100d6 0x142035c3d902e2))) (q (q (w 0x28a460b40518a8e 0x1d72039c4b7109a 0x7d4295405180a2 0x27e1608bbc812f) (w 0x284c33f803d04e1 0x30416086bb14d6 0xf611c80f707b2 0x30400880f7013d)) (q (w 0x594277409f8eb6 0x9640eb809e8177 0x44c01e409f8472 0x1d6c06480d707b2) (w 0x1d543b0809f007b 0x1ee6af807a813f 0x182414d83f3013a 0xf601e80ba813b)))))))) (q (q (q (q (q (q (q (w 0x9c0fc81ed1985 0xf43f983d90182 0xf603d86ba804f 0x35e418485530e15) (w 0xa1406f8a6308c6 0x2740eb8299007a 0x2e6c12c8c5903ae 0x34c03dc2391892)) (q (w 0x27c01387d50fb6 0x56c0a984ec804f 0x1067398040813b 0x55c4b1838915dd) (w 0x21a04fc04102b2 0x38ca043c23903f2 0x9c397409f813e 0x236453182d6804f))) (q (q (w 0x3060b882bb11d2 0x1fcc4ca82370079 0x253c14f82930182 0xf4c385403d82e2) (w 0x37c64e84631af2 0xa4c6af828514c6 0xa8c060cad7053e 0x1f6c15d8bed11d2)) (q (w 0x3d201ec03d0faa 0xa4c474808715ae 0x1cec3a383d90576 0x9e013803d0e82) (w 0x3dc2bb8cfd03a9 0xf611c8be107b2 0x1d6a043c0d30175 0x8c3a9403d807a)))) (q (q (q (w 0x7e446d8cc281cf 0xf601e876081db 0x35c064899507dd 0xf40998b2502e2) (w 0x1834206403d8472 0x158c4388c590a0a 0x86c1e583d30b42 0x1aec3b48cfd03aa)) (q (w 0x8e45f086830d86 0x10cc157857705ea 0x1da411c8be10d76 0x3822064c57705ea) (w 0xa8406440f583a6 0x1f543ed857701ea 0x62a01ec027007a 0x4411c8259013e))) (q (q (w 0x357404e86bb0d4a 0x15dc07682f507b2 0xf43a0873b0e8e 0xe443f54011804e) (w 0x1440e884b70f12 0x15f425c8636804f 0x1afc0b28040807b 0x17400d8a228083)) (q (w 0x44c14c8040813b 0x2a8204fc57f07b2 0x62c1c186a10dba 0x144451c40ed947e) (w 0x96404e80ed07aa 0x32c425984b90b6e 0x44c013804114ee 0x9e0cd886b07b2))))) (q (q (q (q (w 0x18244298cb11105 0x44c04f819b004e 0x25ba013c0d307b2 0x1d6a04ec2590306) (w 0x2a82008c011004e 0x308425c86e30702 0x249c0358b61150a 0xd5a013c17107b2)) (q (w 0x1d6a035c69b095e 0x463b08011004e 0x29846ae819b0081 0x1d843ad83d90aee) (w 0x4639787550022 0x78a013c0d31be5 0x1d7c0288013005e 0xbc3a940118022))) (q (q (w 0x4204fc0510083 0x2d3c3f54011855e 0x1c6038875e81db 0x1e2207bc5fd16b9) (w 0x31462a831d14e6 0x132407e8379026a 0x44e4c482691702 0x9340d9802d0385)) (q (w 0x1cac1a481af0462 0xbe468887eb0f12 0x25ec1af835b00aa 0x1c407b81130652) (w 0x2f438e402d881e 0x6ca02ac667003a 0x404050824d0112 0x1cac1a681af02f6)))) (q (q (q (w 0xde402a87eb0f12 0x2e7c07e89d51782 0xf7403880f70226 0x103c1aa802d078e) (w 0x253c0908760805b 0xd344d340898e9a 0x16402e8759147a 0x344c062813b026a)) (q (w 0x3dc089875f18aa 0x1d32016c02d0112 0xbe44e6407180e2 0x1c43af8d1100aa) (w 0xb400882f10e9a 0x1ec01a402d8022 0x15843cf803581b6 0x1efa038c4dd0056))) (q (q (w 0x253c03887f9006a 0x743a5403589ba 0x8c404e407b8022 0x37f4212872b0b7a) (w 0x6bc29a80db0c92 0x1ec3f587890f7e 0x441aa80350e9a 0x9a01ac2a1005a)) (q (w 0x1d7c2b080710032 0x243c01340718022 0x743c18535003a 0x1d343af83550ac2) (w 0xd40b1801100e2 0x1e42016c753005a 0xe945b4403589fa 0xb6157802c80e3)))))) (q (q (q (q (q (w 0x1d7c51e80a90dd9 0x4ec064805900ba 0x3d406982a1173e 0x30dc447407b8aee) (w 0x9dc14283cb07a6 0xd64296408994c2 0xa8402281d51982 0x37f42bb82991c66)) (q (w 0x36c07a813b00b2 0x1374044807b0ea2 0x15dc07a407b8aee 0x4403d8752813b) (w 0x1804012407b805a 0x127c2f38d130eee 0x103c3af89f700aa 0x1562b087be804b))) (q (q (w 0x66c56883cb03a9 0x154013830102b2 0x33f40b180c9004a 0x137404485770a42) (w 0x149c5458528804b 0x1d4c04e80248113 0x4603d802d0022 0x1e2a012c0350f99)) (q (w 0x1d82016c02b003a 0x4604f82af0022 0x4401ac52300a1 0x1ee08683108023) (w 0x1ea04fccfd0e39 0x443ad407b8256 0x21c45d588528023 0x353c59382ad133e)))) (q (q (q (w 0x28614d8331066e 0x2a6071802b0e89 0x302008c0110e5d 0x2f611c88c70576) (w 0x16dc2dd82850111 0xf6c03540898aee 0x371c008406b82de 0x32613e875e8183)) (q (w 0x127c04f83f71ca1 0x38e03a8050813f 0xbc3c540f58ea6 0xbc3e640f78efa) (w 0x33f439541018ff2 0x1d43a9410d8246 0x1e7c01787908227 0x1ae02f806a8243))) (q (q (w 0x27b2043c0870ea9 0xacc16586390ad2 0xaac14c82ef133e 0x179c0b28e73148e) (w 0x8cc3af874b0cca 0x304008835501ce 0x1d54043874d00a2 0x31cc1ce8252810f)) (q (w 0x27c02a809108e6 0x440948355003a 0x24408687888123 0x1d3404380110192) (w 0x21e15082af01ea 0x1d7a048c2d90f11 0x1c050809f86ca 0x16418840a180a2))))) (q (q (q (q (w 0x1a8435386790db2 0x272c01c80a480b3 0x16ec2de8c690a56 0xe6198818b04b2) (w 0x218464a81d717e1 0x32614d8c63020e 0x16ec63480a50a55 0xd7400d8259055a)) (q (w 0xa6c198800100ba 0x164156803880bb 0xa6c06482c500ba 0x27c63180070662) (w 0x28402880070b36 0x102454885868073 0x24dc4dd89711756 0xcc40838ce704de))) (q (q (w 0x25c2c3405998c6 0x25c42dc84090756 0x318c19889bb1396 0x1ec1cb861080bb) (w 0x35c02c805d020a 0xcc42cd80a10072 0x3040088087000e 0x2bbc57286c88023)) (q (w 0x1cba01cce73148e 0x75c43040118022 0x1760b5803880b3 0x1ee3e8801d0fc5) (w 0xf3c438860d1545 0x158c2cf85a10436 0x21e35b86cb0d8a 0x1b0435f8aef1d0d)))) (q (q (q (w 0x25e0b2803f0532 0x27e3ac80111c75 0x22b42dd801516a9 0xc0008c59030e) (w 0x574057867e8003 0x25240b08057173e 0xe141bd85a50436 0x12fc49280d30702)) (q (w 0x1b0437f88711a7e 0xa6435d86b70d8a 0x56019813a8007 0x962050c0d3173e) (w 0x95428b40a58a1a 0x86c2d280a50b76 0x2942d240c187c2 0x19fc04c809b047a))) (q (q (w 0x25240b0805702ba 0x1174232830d0182 0x183431d8b9508c2 0x1aec000800306da) (w 0x1a1c36086f50db6 0xa6435b86c50d7e 0x614c888301a6 0x1f0a001c0150269)) (q (w 0x2bc0ae4015804a 0x2e7c212867f092a 0x58428880570132 0x96410d859f1292) (w 0x16d46bc83a11c7e 0xdac31c863d0b6e 0x1bdc362888306de 0xa6436086b70d76))))))) (q (q (q (q (q (q (w 0x1543da40018002 0x316461d8af080af 0x8e406f82c1033e 0x26e1ef80f28133) (w 0x16dc3498c5900c5 0x296190885706e2 0x28d4349869f0221 0x28405281ed0b46)) (q (w 0x5945d08a470276 0x15fc1ea80990136 0xbc01687da8133 0x1f12016c101002a) (w 0x1d6a04dc7e5005e 0x343aa40a19b8e 0x1f2401787f2801b 0x1094247830e814b))) (q (q (w 0x210c059876f0316 0x4ec01980d9147a 0xc22019c0db026a 0x29840f780991b9e) (w 0x35f4523809d012e 0x4404f80d302ca 0x14408980111bc2 0x1e9204bc0510d1e)) (q (w 0x36006878d09e2 0x56400c876f1651 0x1aec11c80d5004e 0x1645f080db0532) (w 0x3402b80db0472 0x9dc038863c8133 0xcc4cb88251982 0x11f424781d7133e)))) (q (q (q (w 0xa6451e88430ede 0x4ec06c8003173e 0xdec0ea400381b6 0xce2bb809d010e) (w 0x1834595837b147d 0xa1453083090b66 0xce04e803303de 0x428881eb0611)) (q (w 0x2244968033132e 0x5846f08577013a 0x26421b8003004e 0x3402b80db0532) (w 0x1c01d80548003 0x4001c6f9002a 0xb4090400180a2 0xc21b8001001b))) (q (q (w 0x16cc1de400180a2 0xaec6c7833b0c7a 0x25c1508000804f 0x1e8a000c011013e) (w 0x43af40118a62 0x1e8c01787b08003 0xce00987c0805b 0x202bc4870b55)) (q (w 0x11ec3a84001855e 0x242c2ae8a9680e3 0x2260098760810f 0x181a000c0010e5d) (w 0x2ea41ad4097800e 0x4b413c40999706 0x9340bb85ad16ca 0x14401781af0236))))) (q (q (q (q (w 0x166c16d874b0002 0x2763a987590142 0x14f404e80bd0e9d 0x27605087590546) (w 0xabc3a682750ebd 0x38c3a98001013a 0xfd204ec7550ea6 0x1d44028809d0076)) (q (w 0x1d4a04fc09d000e 0x257c2764035806a 0x1d7c2f3842f08e6 0x390c02580a18e9e) (w 0x14e401a840f00de 0x8641578521013e 0x8a057c53d0002 0x2bc68c40b38a7a))) (q (q (w 0x2bc290809f0166 0x5a401c409f80a2 0x2be46b8d0c8073 0xd400085e70129) (w 0x294400c867e812b 0x1dbc2dc84270d76 0x23b407080590532 0x1d7c04a8751090a)) (q (w 0x27c3ac823917c2 0x1c6403e89ac8033 0x4c41e383db14ae 0x11cc119866509da) (w 0x10bc4b5804b0142 0x390c3af874f0bce 0x64011840f00de 0x410c8035005e)))) (q (q (q (w 0xd403a82af00a2 0x4a4431401980a2 0xb6c3ec87f102f2 0x1d7c13a87548097) (w 0x6415780350002 0x1ffa00cc74b0432 0x46c300809f056e 0x16601a80010032)) (q (w 0x1d4438c8485120d 0x1fc64785490eb6 0x408d8601021e 0x1be10c80350032) (w 0x8e03780430045 0xd404f800100a2 0x12a021c2190032 0x342c1748077055e))) (q (q (w 0x27c3ea85490c1e 0x86400c80350002 0x9ac3ea854900da 0x27c21b8043013a) (w 0xd400080190236 0x342c04180588087 0x6401a800102f2 0x8c3ed404b8432)) (q (w 0x27c000804b0086 0x640288035005e 0x14cc19340018432 0x2c6418c8a9b17ea) (w 0x17f40048119196a 0x10c403c4009868a 0x1514085819507fe 0x251c00083fb081e)))))) (q (q (q (q (q (w 0x66000875f17f2 0x22c00c81e30ebd 0xaec0b181dc8033 0x1740aa82e28047) (w 0x204c07e838c806b 0xcf2021c5770576 0xc8445183251ce6 0x1ccc15d87410e76)) (q (w 0xec39c802f0e8e 0x13c2fe873e8097 0x127c43d80f90086 0x103c399804b18aa) (w 0xec39c802f0e8e 0x752025c0010e82 0xbd46ae86bf0072 0xe61ec857714c2))) (q (q (w 0x1cec01c85350e7d 0x1d0402582db0152 0x1cd401787470a82 0x1d7c01d87390a8a) (w 0x2ac446404b8032 0x1ce40258731009f 0x43af803b0032 0xec01181128033)) (q (w 0x12e00c8dfb0ebe 0x65412d80c50175 0xac3a640518002 0x1d7c028875500b3) (w 0x14602580191bf6 0x12bc07e8abd0385 0x2d8409a8231165a 0x3c40b2872d001e)))) (q (q (q (w 0x331412d806b018a 0x484052800d04c6 0x37ec2a0804b00a2 0x640ca875f0076) (w 0x36000802f081e 0x343a58001009d 0x36045875f03c6 0x96a00cc0810f25)) (q (w 0x12e00081950216 0x1cba027c0010629 0xf4597404b8096 0x151430487a51a0e) (w 0x15dc5a282bf0582 0x1ea201ec00d17be 0xf42a280518a6a 0x3201ec1131bde))) (q (q (w 0x69c01e875514da 0x1cc07d403d8096 0x340c344406b820e 0x30c40688139018e) (w 0xfe0838165007e 0x1d540d3804b007a 0x8fc1998446807b 0x2fa438482a704e6)) (q (w 0x18241a882bb1b1e 0x14d44fe406d820e 0x3430e82bb17be 0x89c2f5406f8226) (w 0x57c176825d043e 0x341c2ac86bf008a 0x416082bf0566 0x15dc3b4874d008b))))) (q (q (q (q (w 0x340ca85ed17be 0x3884000806f1bf6 0x2434028406f8226 0x3882028c10700da) (w 0x1514028874f05fe 0x14626e806f001a 0x1bc6fd83511c41 0x2024062825a80db)) (q (w 0x19741fc871f02c2 0x1ce00087b10f1a 0x3094204857918fd 0xf5c4e58093116e) (w 0x1d608383311376 0x1c9c03bc65d07f1 0x169c03a87ed0f2e 0x14403680730a6a))) (q (q (w 0x69c2a2806f020e 0x12c006803d09ba 0x363ae8001032a 0x11dc35a8ce91199) (w 0x139c64b846700ae 0x182425b8c3f06fe 0x18744fc8060807b 0x343a5404b8002)) (q (w 0x12dc5b0803c801b 0x1460008150807b 0x15a006c543001a 0xa541f54057905e) (w 0x13b466184b30912 0xaec0b5863d0642 0x1eec3bd89c707b2 0x5ac014406d8f42)))) (q (q (q (w 0xd2037c7ab0053 0xa415d87e702d6 0xa615d88a300de 0x291c73983d91941) (w 0x1e14552857702d6 0xa425e87830ef2 0xa6006850900da 0xb43f980b11139)) (q (w 0x1eb2014c00d0052 0xa43de87ef12aa 0x150400685450a6a 0x4c3ae40298552) (w 0xa6014800d005b 0x239c42982970a29 0xc43a340358906 0x1e5a037c0010242))) (q (q (w 0x1e343cc85350072 0x401880610a8a 0x1504006801300de 0x1e6a01cc72f0052) (w 0xa401c87430062 0x151403640298002 0x302400680070a6a 0xa42a0800d0026)) (q (w 0x10dc36640138eba 0x1cbc000800d0062 0x1d42009c0130052 0x4c3a580b9001a) (w 0x412e40138a86 0xe600082608053 0x96a030c00104bd 0x4072406d8002))))))))) (q (q (q (q (q (q (q (q (w 0x1d600080ea80df 0x62203cc00101e1 0x4477407d8002 0x20600085e880ff) (w 0x17b2041c0010bdd 0x4122408b8002 0x25600082468127 0x81204ec0011225)) (q (w 0x4010409f8002 0x2860008a088043 0x2a52052c0010d71 0x441a40a98002) (w 0x2ce0008a188163 0x2f8a05ec00110f9 0x441040c18002 0x34e0008bf88193))) (q (q (w 0x331206ac001103d 0x466940d78002 0x36e0008cd881b3 0x2e1206fc0011121) (w 0x413240e18002 0x39600083ac81c7 0x3ba073c00111fd 0x443c40eb8002)) (q (w 0x3c6000887a81df 0x22f2079c0010959 0x45da40f58002 0x3ee000881c81f3) (w 0x42a080c0011865 0x44cd41058002 0x43600081ca8217 0xc2087c0010329)))) (q (q (q (w 0x405a40318002 0x23e000808e816b 0x45a088c001023d 0x40c941178002) (w 0x19e0008066823f 0x632090c0010789 0x408441298002 0x4ae00081be8213)) (q (w 0x122096c0010a15 0x40f340498002 0x4de00083428267 0x160a00bc001002d) (w 0x4055413f8002 0x51600086608157 0x28a042c0010109 0x403240a38002))) (q (q (w 0x19600987548003 0x18ea0a3c5390fd1 0x1d7a0a4c60d08ba 0x3468c405980b2) (w 0x101c1818b28829b 0x25fc21382b10b7a 0x10c3dc41518922 0x15429a800d034e)) (q (w 0x1e3202ac065001a 0x36bc21041538086 0xf4c17d87010b3e 0xcb40d088710d06) (w 0x28ec22785b50c1a 0xbd415d82171016 0x54c02c81558aee 0x1514032802b0a12))))) (q (q (q (q (w 0x15602a81a70ebe 0x1a2032c5350eb2 0x8c438b40698062 0xacc6e482ed019e) (w 0x34d4424873317be 0x4c034873f0aee 0x15140d380650b36 0x10c3ac40138a6a)) (q (w 0x6840aa802680cb 0x34d422782170ea2 0x15dc00685090576 0x1da40224027834e) (w 0x43c045878f0f42 0x69c0068bdf0aee 0x1da40658150808b 0x341c2ac874f0d7e))) (q (q (w 0x2f7c160857705ea 0x10dc0138055008a 0x1d640098545034e 0x1ef2009c14d0a6a) (w 0x3404440278066 0x1d2c2a1875d0026 0x4b4571400d80a2 0x41420780830a92)) (q (w 0x1d4c3ad872f001a 0xa943a540138ea2 0x1d54009874d0067 0x1743a482e28027) (w 0x4ea022c2bb02d6 0x1b0c11d821d00b6 0x1aec341810314d6 0x298c0e9829508da)))) (q (q (q (w 0x2a62028c2bb11b2 0x2ec73980d10186 0x3a02ac0bb018e 0x2ac04180ef0166) (w 0x1763a8805b8126 0x20c03c811f0071 0x1d4c02e801280d3 0x3c064874e8027)) (q (w 0x4140a08119022a 0x34c23980dd11ee 0x1d4401980130e5e 0x16c3a687550ea6) (w 0x1d3a009c7530ea2 0x1d2c2a48033808a 0x33dc6c740458eb6 0x56c6a185b51006))) (q (q (w 0x22e15d848f0292 0x5c65186970d41 0x1c8c2de840703b2 0xc04210842711be) (w 0x35345438cfa802f 0x11602287548177 0xcc318800900c9 0x204096808f001e)) (q (w 0xaec45180350ebe 0x1d2c3978013008a 0x2e43a540098eaa 0x1d3400980090eaa) (w 0xa3409481ce8013 0x3c03780c100da 0x60008109025a 0xce30080ab0e5e)))))) (q (q (q (q (q (w 0xd60338af90169 0x5cc49d80d907c5 0x1d5c241870709b2 0x292401a84b9016a) (w 0x4c019800d00ce 0x1d7a004c7550012 0x243a6401381b2 0x19942b840098ea6)) (q (w 0xce00680bd0c5a 0xcc2148bf3128d 0x134c06a80d70252 0x362c0418b8108a6) (w 0xd606480ef109e 0x135c0e783bf016d 0xcc30a861717b6 0x89c09481c28067))) (q (q (w 0x87c0bf82ec808b 0xa4421481cf00a6 0x2bac33a8bdb01aa 0x114427840f0062) (w 0x3240078035009a 0x3bc24d814b1b16 0x6f410781ce80a7 0x3074088806d012a)) (q (w 0x14c1d983bf06d2 0x213c0418033128e 0xd40268045008e 0x3bc6c580c9001e) (w 0x28540884033801a 0x1d2c0b28135018a 0xd401980fd0566 0xce02d863114ba)))) (q (q (q (w 0xd63a7816500a9 0x16c3af80330e96 0x3672019c009009e 0x2a409980b312ee) (w 0x11e01880930c02 0x1d62019c0330ea1 0x1bc436486bf0876 0x12e4158829d0aba)) (q (w 0x239c3ab84af0966 0x122c0b2803509ce 0x1d4402d874b001a 0x1d54004804f0066) (w 0xcc01880cc8067 0x24ec3af40358012 0x12846f0800d0eae 0x4c3ab404d8836))) (q (q (w 0x1d2a009c04d001a 0x106c0098081008e 0x1d540048033006a 0xc1c2a988de8013) (w 0x2600487528027 0x1f7a019c00d0ead 0x343db87a71246 0x60558000806b)) (q (w 0x2ba023c3670011 0x12dc21b86cd0576 0x11e3af80470012 0x11c026c14f0011) (w 0x11c01d8146808f 0x14e43dc40538012 0x1c3af804700a6 0x2f9c3f740478012))))) (q (q (q (q (w 0x11e004875f008e 0x14e00488590e99 0x15240084047808e 0x2445f3800716fa) (w 0x47c4604011886e 0x17fc07d827f0072 0x440768117035e 0x10dc04b80910126)) (q (w 0x243ae875f0102 0x12dc6664011808e 0x51446081208073 0x10dc5bf86cd0f1a) (w 0x1541c8879680ab 0x12dc01c87330eee 0x4602380090022 0x1d4401d80b50f39))) (q (q (w 0x1d7421b8091000e 0xf8a01cc009008e 0x13ac01e817308ee 0x5c41bf8ab311e6) (w 0x1d343048009096e 0x27d401c8011008e 0x1e6c01d879c8023 0xf604887868073)) (q (w 0x11e00483670ebd 0x11a02ac5db15c5 0xb0c3de406f809a 0x23e0378009000e) (w 0x1ee204ac00d0ee5 0x12dc04a80d90722 0x10dc3588de116fe 0x1bc047804f00d6)))) (q (q (q (w 0x23ea035c0110012 0xd5421b87e71392 0x13c6b4853b0a8e 0x1be004801100d6) (w 0x394c04f81290595 0x1e143f380930bea 0x35a429d85470fbe 0x44035806f001a)) (q (w 0x7c3c740118012 0x240038011008e 0x31341c880ec803f 0x1be21b87f500d7) (w 0x1fa2047c4b71899 0x1bc01d808f0722 0x7c01e8011096e 0x1aa037c009086e))) (q (q (w 0xf403787bd086e 0x12dc21b8007003e 0x14c00fc0110012 0x20a41bf86ce807b) (w 0x154430484b719ae 0x44004803d0066 0x12dc447401f803e 0xf615d80110012)) (q (w 0xf40b58b611859 0xf60088009096e 0xf400cc54b0031 0x14ec008859b0012) (w 0x2d43bc403d803e 0x22029c6d30a96 0x1e0a00cc53b0032 0x64029853b016a))))))) (q (q (q (q (q (q (w 0x4400f803d0b36 0x1b4c42040198012 0x180c29d80e50f06 0x1ae5b087a880a7) (w 0x1874339803d00a5 0x166c00486310032 0x211200cc01f0022 0x152c035401f8da6)) (q (w 0xc425b801f1cda 0x4400480470a76 0x24715804d0032 0x58c02840098eaa) (w 0x3e43828c728023 0x20408480df01c2 0x6630080090cc6 0x1d0200fc2010415))) (q (q (w 0x60400f87c90202 0x22c00b401f8012 0x13742a487510e9e 0x7c3ad80090576) (w 0x643a540178066 0x1e1430080008033 0x263c39a40018032 0x60c00780c51816)) (q (w 0x59c04e80b300c2 0x2404987370102 0x43a087310156 0x1d7c3a980170066) (w 0x177c3a74001803e 0x15240198751002f 0x63ad8001003e 0x400cc0310e99)))) (q (q (q (w 0x157424988e68003 0x6000872e803f 0x6bc62e40118022 0x105c08e824d1976) (w 0x2ac09980b3001e 0x3404080930c02 0x4405a874a807b 0x13602e812e808f)) (q (w 0x353415e809910e1 0x13743a780bb0602 0xa5c54382a70012 0x11c0198549009a) (w 0x2402c80118022 0x15cc27a81b6808f 0x2f1c21783790b9e 0x3f4062895b026e))) (q (q (w 0x1c6402f85a70276 0x261c098815f02f6 0x19b41198083081e 0x24318874d0ea2) (w 0x1d3c133800d0c3a 0x11c00080110a92 0x13400b8032809b 0x1d2a00bc549008e)) (q (w 0x11e00b875100b6 0x57c0bd8e570275 0x49c3c485a91c3a 0x1cac02f85c8809b) (w 0x1d34026801d0246 0x5c00880091bc2 0x3782000c001008e 0x11c01980010bbe))))) (q (q (q (q (w 0x602000c75b0ea6 0x1cba008c0010d1e 0x1d7400880178032 0x8bc2928d0e8023) (w 0x6640982bb101e 0x343c292853901d9 0x41c15d8cad04e6 0x62023c4370122)) (q (w 0x11a00cc001020e 0x16fa023c001016a 0x1aec204840b014a 0x112419b8871195e) (w 0xa5c3ac8505010e 0x182415380190a72 0x6602380330002 0x1374001c0030ebd))) (q (q (w 0x307c56f4047886e 0x1d2c019843b10e2 0x141404383371a36 0x40198e3d0c12) (w 0x1360008c7d1b8e 0x243a6866d027d 0x1d440418019009a 0x240038019008e)) (q (w 0x151c3ae80110002 0xe4074875e8003 0x43ad4011808e 0x15f438588028003) (w 0x12340098adb0842 0x14f43a783010116 0xaec3a880430eb2 0x1d4c3a5872f0202)))) (q (q (q (w 0x400484dd0eae 0x27f2009c00d0ebe 0x1ff4257812d1696 0xaec30e80011a6a) (w 0x4a00cc0130ea6 0xa9c67c40438096 0x1ff42bf857d052e 0x15444738d07003e)) (q (w 0x10c15d80190e7a 0x4e00680010026 0x2fec26984f31345 0x3d403a80f9001e) (w 0x180408d80df0092 0x4c3a980810012 0x6401e87388033 0x192009c1810026))) (q (q (w 0x1d3a00cc0010a7a 0x1d2c00980190046 0x1c200cc0b50027 0x154449d8cd7174a) (w 0x16c14b82a70066 0x6430480130002 0xac3c040138ea6 0x13743f1879500f6)) (q (w 0x4c02c4019801a 0x11200fc74b0012 0x29cc3a680f30042 0x2010c60101ea) (w 0x743f54023934a 0x6740d780230e9a 0x9400c801f0042 0x2009c0130012)))))) (q (q (q (q (q (w 0x4c00cc033110a 0x1d7400c82c30027 0x10dc09e80088033 0x348400040098026) (w 0x14ec01987590012 0xbc3a340018032 0x408940098e72 0x2600080088027)) (q (w 0x34073812d00a9 0x22448880128033 0x11d200ec75d0002 0xf640b8892707a2) (w 0x141400fcb710002 0x34c21e84a88043 0x41400c40238146 0xaa400e40198106))) (q (q (w 0x3c0508950803b 0x43b0400f81e2 0x17ec041800e804b 0xb4c094809c801f) (w 0x1a400781ad04f6 0x3e2fd80930106 0xa2015c60b18fd 0x50a014c0930106)) (q (w 0x8c3a9403d820a 0x152c03f8b470a76 0x272c3a740238c0a 0x3f409280eb0802) (w 0x8c3ac800d086e 0x74012853b0a96 0x1d52011c751007a 0x1d3c3ad8033034a)))) (q (q (q (w 0x2d1c2a386050ebe 0x74012854b00fe 0x211400e40238046 0x1fc0958022807b) (w 0x2a011c72f003a 0x18143af400b801a 0x2b2a021c01d004a 0x49c0058079186a)) (q (w 0x1d6c1ec817106aa 0x7401180250a8e 0x249a005c753007a 0xcc44a681a100ae) (w 0x10c01e8107088a 0x1d6c29d87590046 0x1d2c005801d0a8e 0x1d4400e8025030a))) (q (q (w 0x151c00f87f28017 0x14ec3f687e50a0a 0x7400580070046 0x7e0068001007a) (w 0x1f8a021c9f50039 0x3400387eb0042 0x1c61a80ac800f 0x106c29d804307b2)) (q (w 0x794011817109ba 0x7c2a3803d0016 0x36401a4007803a 0x151c01e83550836) (w 0x2c011801d000e 0x7405f81e4800f 0x7200fc0070016 0x40dd40218a96))))) (q (q (q (q (w 0x151c5a387d48047 0xca011c07f0046 0x8c00f80358216 0xf400e800b000e) (w 0x3c23587be800f 0x141c16d802501c6 0x34003801d0a76 0x40dd801c8017)) (q (w 0xf40038067125e 0x23dc021401f8016 0x106c00f80e30942 0x1c033803d0016) (w 0x151c00e401f803a 0x7405381e48047 0x8c3f9896d0016 0x1f943ed80210e2a))) (q (q (w 0x7c00e853b0fda 0x7e00680010016 0x1d7c01e80350085 0x1c005801f01c6) (w 0x2e3a68007803a 0x2874354801b00f9 0x122c25886fd0562 0x13c019855102ca)) (q (w 0x2c009803b0ebe 0x1d740008de1004e 0x7600380168027 0x14e400fc86f0eb1) (w 0x5c3a5875b0cb6 0x1c01787530016 0x1d7a010c75d004a 0x13b4239848b0162)))) (q (q (q (w 0x26018800902ca 0x24027803f0e95 0x841ec80250016 0x1f72004c75d0026) (w 0x4e006878110de 0x4c00f82c50f05 0xbc3a98539002e 0x40128dd9000e)) (q (w 0x1dc2d387288027 0x1e143ea8741020e 0x2c018875f0026 0xbc3a9803b1bc2) (w 0x40048027004a 0xac408640138eba 0x5c23f80fe802f 0x25b45038a8d0036))) (q (q (w 0x7e2a885051afe 0x1544546818300d9 0x1e54082853d0f2e 0x36a010c00d000e) (w 0x12011c0c502b6 0x18c65e868d0d56 0x31b40b080370516 0x1ccc00f80231012)) (q (w 0xe43c685510042 0x1c3c887770f2a 0x940178013004e 0x1d52002c001001a) (w 0x4400a401f8012 0x2cac2bc859e8023 0x5c23f84930d7a 0x2a5c5468a070036)))))))) (q (q (q (q (w 0x1f1a00ac5510a0a 0x3dc3d180150a7a 0x34000802f0136 0x1cd46e4808c802b) (w 0x8c09a40178062 0x26a200dc08d02be 0x28744d98a9f006e 0x5840c18139026a)) (q (w 0x41c00d871f00e6 0x540198551002e 0x1d2c000800700ee 0x1c002801f0022) (w 0xbc0098009004e 0x10fa002c001004a 0xce41988b21060a 0x14146bf8c63152e))) (q (q (w 0x16ec28740118aa2 0x560008c2303b6 0xaa00bc3cb0885 0xc14388801705fa) (w 0x1ccc0838011002a 0x1e5401c85510032 0x9c00387910eee 0xd54012802f0012)) (q (w 0x340008013000a 0x1dc2d387248023 0x2143c087d1020e 0x1dc38c4015801a) (w 0x5e08385a70eaa 0x854198832b0b11 0x27944bd859f03a6 0xa7403b871d07ba)))) (q (q (w 0x154400e80170efe 0x440018041002a 0x94003802f000a 0x1d7400080130012) (w 0xb4c09480288007 0x1604981af1836 0xc0028507001d 0x40068025004e)) (q (w 0x420d802c8003 0x1fc4574001804a 0x12800b0002 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h20 h28 h30 h44 h58 h59 h64 h79 h92 h108 h116 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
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
  have good : Claims4 f s2721609 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1159 85),Z2064,(R u121 Z3041 121)⟩,⟨(R u84 Z186 84),(R Z1392 u92 92),Z2340,Z3322⟩,⟨Z516,Z1726,(R Z2487 u108 108),Z3810⟩,⟨(R (R Z827 u78 78) u79 79),(R u37 Z1910 37),Z2823,Z4057⟩⟩,⟨⟨(R u65 Z64 65),(R u84 Z1214 84),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z401,(R u30 (R u14 Z1512 14) 30),Z2369,Z3488⟩,⟨(R Z559 u79 79),(R Z1759 u97 97),Z2594,Z3907⟩,⟨Z954,(R u37 Z1960 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4103⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1251 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3258⟩,⟨(R u65 Z446 65),Z1571,(R Z2406 u15 15),Z3525⟩,⟨(R (R Z614 u92 92) u108 108),Z1796,(R u116 (R u84 Z2686 84) 116),Z3936⟩,⟨(R u116 (R u84 Z1034 84) 116),(R u101 Z1999 101),(R u121 Z2930 121),Z4123⟩⟩,⟨⟨(R Z162 u20 20),(R Z1338 u92 92),(R u37 Z2287 37),Z3303⟩,⟨(R u14 Z478 14),(R u30 Z1620 30),Z2439,Z3645⟩,⟨(R u14 Z788 14),(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2777 u53 53),(R (R Z3980 u15 15) u79 79)⟩,⟨(R u85 Z1108 85),Z2033,(R u121 Z2975 121),Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1169 85),(R u57 Z2076 57),(R u57 Z3106 57)⟩,⟨Z286,(R u30 (R u21 Z1456 21) 30),(R u14 Z2344 14),Z3327⟩,⟨Z528,Z1730,Z2541,Z3821⟩,⟨(R (R Z904 u17 17) u20 20),(R Z1931 u166 166),(R Z2832 u53 53),Z4063⟩⟩,⟨⟨(R u65 Z69 65),(R u84 Z1220 84),Z2161,(R Z3207 u94 94)⟩,⟨Z406,(R u30 (R u14 Z1516 14) 30),(R Z2379 u78 78),Z3496⟩,⟨Z566,Z1765,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3914⟩,⟨(R u84 Z967 84),(R u37 Z1971 37),(R u116 Z2896 116),Z4107⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1271 121),Z2209,Z3262⟩,⟨Z462,Z1583,Z2413,Z3560⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1808,(R u116 (R u84 Z2692 84) 116),(R (R Z3964 u15 15) u79 79)⟩,⟨(R u85 Z1060 85),Z2016,(R u121 Z2935 121),Z4129⟩⟩,⟨⟨(R u84 Z173 84),Z1355,(R u101 Z2304 101),Z3307⟩,⟨Z495,Z1642,(R (R Z2459 u64 64) u176 176),Z3663⟩,⟨(R u14 Z792 14),(R Z1866 u108 108),Z2794,Z4039⟩,⟨Z1129,Z2045,(R u121 Z2979 121),Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1182,(R u121 Z2096 121),(R Z3129 u53 53)⟩,⟨Z333,(R Z1496 u94 94),(R u14 Z2348 14),Z3357⟩,⟨(R Z538 u15 15),(R Z1737 u33 33),Z2560,Z3866⟩,⟨(R u84 Z922 84),(R u101 Z1935 101),Z2842,Z4069⟩⟩,⟨⟨Z88,(R u84 Z1225 84),(R Z2167 u108 108),Z3211⟩,⟨(R u1 Z420 1),(R u30 (R u14 Z1520 14) 30),Z2383,Z3503⟩,⟨(R (R Z586 u28 28) u140 140),Z1773,Z2646,Z3924⟩,⟨(R u84 Z972 84),(R u101 Z1985 101),Z2909,Z4113⟩⟩,⟨⟨(R u65 Z130 65),(R Z1282 u81 81),(R Z2217 u108 108),Z3293⟩,⟨(R u14 Z470 14),Z1592,Z2425,Z3612⟩,⟨(R u30 (R u14 Z681 14) 30),(R Z1815 u97 97),Z2764,(R (R Z3970 u15 15) u79 79)⟩,⟨Z1076,Z2022,(R u121 Z2939 121),Z4133⟩⟩,⟨⟨(R u84 Z177 84),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2325,Z3312⟩,⟨Z505,(R (R Z1655 u92 92) u94 94),Z2470,Z3689⟩,⟨Z796,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2802 u117 117),Z4046⟩,⟨(R u21 Z1140 21),Z2052,(R u121 Z3026 121),Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1202,(R u121 Z2109 121),(R u121 Z3143 121)⟩,⟨Z365,(R u30 (R u14 Z1506 14) 30),Z2358,Z3424⟩,⟨Z547,Z1754,(R (R (R Z2567 u52 52) u58 58) u178 178),(R (R Z3897 u15 15) u79 79)⟩,⟨Z927,(R u101 Z1939 101),(R Z2855 u117 117),Z4075⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1239 57),Z2183,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z437 65),Z1558,Z2390,Z3519⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1785,(R u116 (R u84 Z2680 84) 116),Z3930⟩,⟨(R u116 (R u84 Z1025 84) 116),(R u101 Z1995 101),(R u57 Z2926 57),Z4117⟩⟩,⟨⟨Z150,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2221 u108 108),Z3298⟩,⟨Z474,(R Z1605 u79 79),(R Z2433 u79 79),Z3639⟩,⟨(R u30 (R u14 Z687 14) 30),Z1825,Z2768,(R (R Z3974 u15 15) u79 79)⟩,⟨(R u21 Z1083 21),Z2028,(R u121 Z2943 121),Z4139⟩⟩,⟨⟨Z182,(R Z1388 u92 92),(R u14 Z2333 14),Z3317⟩,⟨(R Z510 u78 78),Z1712,(R Z2483 u108 108),Z3752⟩,⟨Z822,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2812,Z4053⟩,⟨(R u21 Z1144 21),Z2060,(R u121 Z3037 121),Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1166 85),(R u57 Z2067 57),Z3052⟩,⟨(R u84 Z187 84),Z1393,Z2341,Z3323⟩,⟨Z520,Z1727,Z2488,Z3816⟩,⟨Z883,(R u37 Z1911 37),Z2824,Z4058⟩⟩,⟨⟨(R u65 Z66 65),(R u84 Z1215 84),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3192⟩,⟨Z402,(R u30 Z1513 30),Z2372,Z3489⟩,⟨(R Z560 u79 79),(R Z1760 u97 97),Z2610,Z3908⟩,⟨Z956,(R u37 Z1961 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4104⟩⟩,⟨⟨(R u65 Z117 65),(R Z1256 u17 17),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3259⟩,⟨Z455,(R Z1574 u15 15),(R Z2408 u15 15),Z3545⟩,⟨(R (R Z615 u92 92) u108 108),Z1798,(R u116 (R u84 Z2688 84) 116),Z3937⟩,⟨(R (R u84 Z1036 84) u92 92),(R u101 Z2000 101),(R u121 Z2931 121),Z4124⟩⟩,⟨⟨(R Z164 u20 20),(R Z1339 u94 94),(R u37 Z2290 37),Z3304⟩,⟨Z479,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2444,Z3649⟩,⟨(R u14 Z789 14),Z1845,(R Z2778 u53 53),Z4034⟩,⟨(R u85 Z1109 85),Z2034,(R u121 Z2976 121),Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1170 85),(R u57 Z2080 57),(R u57 Z3111 57)⟩,⟨(R (R Z298 u69 69) u78 78),(R u21 Z1462 21),(R u14 Z2345 14),Z3328⟩,⟨Z532,Z1732,Z2547,Z3823⟩,⟨(R (R Z906 u17 17) u20 20),(R u101 Z1932 101),Z2837,Z4064⟩⟩,⟨⟨(R u65 Z70 65),(R u84 Z1221 84),(R Z2164 u108 108),(R Z3208 u94 94)⟩,⟨(R u1 Z408 1),(R u30 (R u14 Z1517 14) 30),(R Z2380 u78 78),Z3498⟩,⟨Z567,Z1770,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3916⟩,⟨(R u84 Z968 84),(R u37 Z1972 37),(R u116 Z2897 116),Z4110⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1274 121),Z2211,Z3263⟩,⟨Z463,Z1584,Z2414,Z3608⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1809,(R u116 (R u84 Z2693 84) 116),(R (R Z3965 u15 15) u79 79)⟩,⟨(R u85 Z1062 85),Z2017,(R u121 Z2936 121),Z4130⟩⟩,⟨⟨Z174,Z1358,(R u101 Z2310 101),Z3309⟩,⟨Z499,Z1652,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3665⟩,⟨(R u14 Z793 14),(R u37 Z1873 37),Z2796,Z4040⟩,⟨(R u21 Z1130 21),Z2046,(R u121 Z2980 121),Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1191,(R u121 Z2100 121),(R u121 Z3132 121)⟩,⟨Z336,(R u30 Z1501 30),(R u14 Z2349 14),Z3359⟩,⟨Z541,Z1749,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3868⟩,⟨(R u84 Z923 84),(R u101 Z1936 101),Z2849,Z4070⟩⟩,⟨⟨(R u1 Z90 1),(R u84 Z1226 84),Z2168,Z3225⟩,⟨(R u1 Z421 1),Z1553,Z2385,Z3505⟩,⟨(R (R Z587 u44 44) u140 140),Z1774,(R u116 Z2676 116),Z3925⟩,⟨Z982,(R u101 Z1986 101),(R u57 Z2923 57),Z4114⟩⟩,⟨⟨Z139,Z1288,(R Z2218 u108 108),Z3294⟩,⟨(R u14 Z471 14),Z1597,(R Z2430 u79 79),Z3613⟩,⟨(R u30 (R u14 Z683 14) 30),(R Z1817 u97 97),Z2765,(R (R Z3971 u15 15) u79 79)⟩,⟨(R u30 (R u21 Z1078 21) 30),Z2023,(R u121 Z2940 121),Z4134⟩⟩,⟨⟨Z178,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2329,Z3314⟩,⟨(R Z506 u78 78),(R Z1656 u94 94),Z2471,Z3690⟩,⟨Z797,(R u101 Z1889 101),(R Z2804 u117 117),Z4048⟩,⟨(R u21 Z1141 21),Z2054,(R u121 Z3028 121),Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1203 u20 20),Z2117,(R u121 Z3144 121)⟩,⟨Z366,(R u30 Z1507 30),Z2361,Z3427⟩,⟨Z548,Z1755,(R u116 Z2579 116),Z3901⟩,⟨(R Z934 u81 81),(R u101 Z1940 101),Z2859,Z4076⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1242 57),Z2185,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z440 65),Z1560,Z2394,Z3521⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1787 u33 33),(R u116 (R u84 Z2682 84) 116),Z3931⟩,⟨(R u84 Z1027 84),(R u101 Z1996 101),(R u57 Z2927 57),Z4120⟩⟩,⟨⟨Z152,(R (R Z1335 u92 92) u94 94),Z2222,Z3299⟩,⟨Z475,Z1606,(R Z2434 u79 79),Z3641⟩,⟨(R u30 (R u14 Z690 14) 30),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2769,(R (R Z3977 u15 15) u79 79)⟩,⟨(R u30 (R u21 Z1085 21) 30),Z2029,(R u121 Z2944 121),Z4140⟩⟩,⟨⟨(R u84 Z183 84),(R Z1389 u92 92),Z2335,Z3318⟩,⟨(R Z511 u78 78),Z1723,(R Z2484 u108 108),Z3754⟩,⟨Z823,(R u37 Z1906 37),Z2813,Z4054⟩,⟨(R Z1154 u151 151),Z2061,(R u121 Z3038 121),(R Z1154 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1167 85),(R u57 Z2070 57),(R (R Z3101 u92 92) u108 108)⟩,⟨Z189,(R u30 (R u21 Z1449 21) 30),(R u14 Z2342 14),Z3325⟩,⟨Z521,Z1728,(R u57 Z2490 57),Z3817⟩,⟨Z901,(R u37 Z1912 37),(R Z2829 u53 53),Z4061⟩⟩,⟨⟨(R u65 Z67 65),Z1216,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3205⟩,⟨Z404,(R u30 (R u14 Z1514 14) 30),(R Z2377 u78 78),Z3491⟩,⟨(R Z564 u79 79),(R Z1761 u97 97),Z2613,Z3910⟩,⟨(R (R Z957 u17 17) u20 20),(R u37 Z1969 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4105⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1265 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3260⟩,⟨Z459,(R Z1577 u15 15),Z2409,Z3546⟩,⟨(R (R Z616 u92 92) u108 108),Z1799,(R u116 (R u84 Z2689 84) 116),Z3938⟩,⟨(R u21 Z1044 21),Z2009,(R u121 Z2933 121),Z4125⟩⟩,⟨⟨(R Z167 u20 20),(R (R Z1340 u92 92) u94 94),(R u37 Z2291 37),Z3305⟩,⟨Z488,Z1640,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3651⟩,⟨(R u14 Z790 14),(R u116 Z1850 116),Z2790,Z4035⟩,⟨(R u85 Z1112 85),Z2042,(R u121 Z2977 121),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1171 85),(R u57 Z2083 57),(R u57 Z3117 57)⟩,⟨(R (R Z324 u5 5) u15 15),(R u85 Z1487 85),Z2346,Z3351⟩,⟨(R Z533 u15 15),(R Z1734 u33 33),Z2548,Z3825⟩,⟨(R u84 Z920 84),(R u101 Z1933 101),Z2840,Z4067⟩⟩,⟨⟨(R u65 Z71 65),Z1222,(R Z2165 u108 108),(R Z3209 u94 94)⟩,⟨(R u1 Z414 1),(R u30 Z1518 30),(R Z2381 u78 78),Z3500⟩,⟨Z570,Z1771,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3917⟩,⟨(R u84 Z970 84),(R u37 Z1974 37),Z2901,Z4111⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1277 121),Z2214,Z3291⟩,⟨(R u14 Z466 14),Z1586,Z2416,Z3610⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1811,(R u116 Z2694 116),(R (R Z3966 u15 15) u79 79)⟩,⟨(R u85 Z1066 85),Z2019,(R u121 Z2937 121),Z4131⟩⟩,⟨⟨(R u84 Z175 84),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2313 101),Z3310⟩,⟨Z500,(R (R Z1653 u92 92) u94 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3668⟩,⟨Z794,(R u37 Z1875 37),Z2797,Z4041⟩,⟨(R u21 Z1131 21),Z2048,(R u121 Z2981 121),Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1192,(R u121 Z2102 121),(R u121 Z3137 121)⟩,⟨(R (R Z350 u69 69) u79 79),(R u30 (R u14 Z1503 14) 30),Z2350,Z3388⟩,⟨Z542,Z1752,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3872⟩,⟨(R u84 Z924 84),(R u101 Z1937 101),Z2850,Z4071⟩⟩,⟨⟨(R u1 Z91 1),Z1232,(R Z2169 u108 108),Z3231⟩,⟨(R Z429 u137 137),Z1554,Z2387,Z3506⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1775,(R u116 (R u84 Z2677 84) 116),Z3928⟩,⟨(R Z988 u81 81),(R u101 Z1987 101),(R u57 Z2924 57),Z4115⟩⟩,⟨⟨Z141,(R u30 Z1293 30),(R Z2219 u108 108),Z3296⟩,⟨(R u14 Z472 14),(R Z1600 u79 79),(R Z2431 u79 79),Z3632⟩,⟨(R u14 Z684 14),Z1818,Z2766,(R (R Z3972 u15 15) u79 79)⟩,⟨(R u21 Z1080 21),Z2025,(R u121 Z2941 121),Z4137⟩⟩,⟨⟨(R u84 Z179 84),Z1379,Z2330,Z3315⟩,⟨(R Z507 u78 78),(R Z1657 u92 92),Z2476,Z3696⟩,⟨Z820,(R u101 Z1891 101),Z2806,Z4049⟩,⟨(R u21 Z1142 21),Z2055,(R u121 Z3029 121),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1205 u20 20),Z2124,Z3158⟩,⟨Z370,(R u30 (R u14 Z1510 14) 30),Z2366,Z3428⟩,⟨Z554,Z1756,(R u116 Z2580 116),Z3902⟩,⟨Z936,Z1958,Z2862,Z4077⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1245 57),Z2188,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z441 65),Z1562,Z2399,Z3522⟩,⟨Z592,(R Z1788 u33 33),(R u116 (R u84 Z2683 84) 116),Z3932⟩,⟨(R u116 (R u84 Z1028 84) 116),(R u101 Z1997 101),(R u57 Z2928 57),Z4121⟩⟩,⟨⟨Z156,(R (R Z1336 u92 92) u94 94),(R u37 Z2278 37),Z3300⟩,⟨(R u14 Z476 14),(R u30 Z1608 30),Z2435,Z3642⟩,⟨(R (R u14 Z693 14) u142 142),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2770,(R (R Z3978 u15 15) u79 79)⟩,⟨(R u85 Z1103 85),Z2030,(R u121 Z2945 121),Z4141⟩⟩,⟨⟨(R u84 Z184 84),(R Z1390 u92 92),(R u14 Z2336 14),Z3319⟩,⟨Z512,Z1724,Z2485,Z3756⟩,⟨(R (R Z824 u78 78) u79 79),(R u37 Z1907 37),Z2814,Z4055⟩,⟨(R u85 Z1157 85),Z2062,(R u121 Z3039 121),(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1168 85),(R u57 Z2074 57),Z3105⟩,⟨Z285,(R u30 (R u21 Z1452 21) 30),Z2343,Z3326⟩,⟨Z522,Z1729,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3820⟩,⟨Z903,(R u37 Z1913 37),(R Z2830 u53 53),Z4062⟩⟩,⟨⟨(R u65 Z68 65),(R u84 Z1219 84),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3206 u94 94)⟩,⟨Z405,(R u30 Z1515 30),(R Z2378 u78 78),Z3495⟩,⟨Z565,(R Z1763 u97 97),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3911⟩,⟨(R (R Z959 u17 17) u20 20),(R u37 Z1970 37),(R u116 Z2886 116),Z4106⟩⟩,⟨⟨(R u65 Z125 65),(R u121 Z1268 121),Z2207,Z3261⟩,⟨(R u14 Z460 14),Z1580,Z2411,Z3557⟩,⟨(R (R Z617 u92 92) u108 108),Z1800,(R u116 (R u84 Z2691 84) 116),Z3939⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2011,(R u121 Z2934 121),Z4126⟩⟩,⟨⟨Z172,Z1341,(R Z2299 u173 173),Z3306⟩,⟨Z489,Z1641,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3661⟩,⟨(R u14 Z791 14),Z1851,Z2793,Z4038⟩,⟨(R Z1128 u94 94),Z2044,(R u121 Z2978 121),Z4150⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1180,(R u121 Z2093 121),(R u57 Z3118 57)⟩,⟨Z332,(R u85 Z1488 85),(R u14 Z2347 14),Z3352⟩,⟨(R Z534 u15 15),(R Z1735 u33 33),Z2551,Z3854⟩,⟨(R u84 Z921 84),(R u101 Z1934 101),Z2841,Z4068⟩⟩,⟨⟨Z87,Z1223,(R Z2166 u108 108),(R Z3210 u94 94)⟩,⟨(R u1 Z417 1),(R u30 (R u14 Z1519 14) 30),Z2382,Z3501⟩,⟨Z576,Z1772,(R u116 Z2626 116),(R (R Z3919 u15 15) u79 79)⟩,⟨(R u84 Z971 84),(R Z1983 u167 167),(R u116 Z2903 116),Z4112⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1280 121),Z2215,Z3292⟩,⟨Z469,Z1588,Z2420,Z3611⟩,⟨(R u30 (R u14 Z674 14) 30),(R Z1814 u97 97),Z2753,(R (R Z3969 u15 15) u79 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2021,(R u121 Z2938 121),Z4132⟩⟩,⟨⟨Z176,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2316 101),Z3311⟩,⟨Z501,(R (R Z1654 u92 92) u94 94),Z2465,Z3670⟩,⟨Z795,(R u37 Z1879 37),Z2799,Z4043⟩,⟨(R u21 Z1133 21),Z2051,(R u121 Z2982 121),Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1197,(R u121 Z2106 121),(R u121 Z3138 121)⟩,⟨(R (R Z352 u69 69) u79 79),(R u30 Z1504 30),Z2356,Z3422⟩,⟨Z546,Z1753,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3895⟩,⟨Z926,(R u101 Z1938 101),(R Z2854 u117 117),Z4072⟩⟩,⟨⟨(R u1 Z92 1),Z1235,Z2170,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z434 65),Z1557,Z2388,Z3517⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1782,(R u116 Z2679 116),Z3929⟩,⟨(R u116 (R u84 Z1019 84) 116),(R u101 Z1988 101),(R u57 Z2925 57),Z4116⟩⟩,⟨⟨Z146,(R u30 Z1305 30),(R Z2220 u108 108),Z3297⟩,⟨Z473,(R Z1603 u79 79),(R Z2432 u79 79),Z3635⟩,⟨(R u30 (R u14 Z685 14) 30),Z1822,Z2767,(R (R Z3973 u15 15) u79 79)⟩,⟨(R u30 (R u21 Z1081 21) 30),Z2026,(R u121 Z2942 121),Z4138⟩⟩,⟨⟨(R u84 Z181 84),Z1384,Z2332,Z3316⟩,⟨(R Z508 u78 78),(R (R Z1658 u92 92) u94 94),(R Z2482 u108 108),Z3749⟩,⟨Z821,(R u101 Z1895 101),Z2811,Z4050⟩,⟨(R u21 Z1143 21),Z2057,(R u121 Z3036 121),Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u84 Z1213 84),Z2135,(R u30 Z3178 30)⟩,⟨Z400,(R u30 Z1511 30),Z2367,Z3430⟩,⟨Z558,Z1758,Z2592,Z3906⟩,⟨Z953,(R u37 Z1959 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4078⟩⟩,⟨⟨(R Z113 u131 131),(R u57 Z1248 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3247⟩,⟨(R u65 Z443 65),Z1566,(R Z2404 u15 15),Z3524⟩,⟨(R Z612 u92 92),(R Z1791 u33 33),(R u116 Z2685 116),Z3933⟩,⟨(R u116 (R u84 Z1031 84) 116),(R u101 Z1998 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4122⟩⟩,⟨⟨Z159,(R (R Z1337 u92 92) u94 94),(R u37 Z2284 37),Z3302⟩,⟨(R u14 Z477 14),(R u30 Z1609 30),Z2437,Z3644⟩,⟨Z777,(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2776 u53 53),(R (R Z3979 u15 15) u79 79)⟩,⟨(R u85 Z1106 85),Z2031,(R u121 Z2973 121),Z4144⟩⟩,⟨⟨Z185,(R Z1391 u92 92),(R u14 Z2339 14),Z3321⟩,⟨Z515,Z1725,(R Z2486 u108 108),Z3757⟩,⟨(R (R Z825 u78 78) u79 79),(R u37 Z1908 37),Z2815,Z4056⟩,⟨(R u85 Z1158 85),Z2063,(R u121 Z3040 121),(R u85 Z1158 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
