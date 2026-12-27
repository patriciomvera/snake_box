import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2743073 : Store4 := (node (node (node (node (node (lf 57349) (lf 106115557138605) (lf 2072701) (lf 126455917625396)) (node (lf 1812127763) (lf 118211393151111) (lf 3326251) (lf 15033204832)) (node (lf 122608365609119) (lf 1728709) (lf 3416479) (lf 122608365609119)) (node (lf 12685025453) (lf 193520556802128) (lf 13087522846) (lf 12685025453))) (node (node (lf 1613957) (lf 106115691405495) (lf 17114587327) (lf 131953610063926)) (node (lf 1482909) (lf 1794255) (lf 3522881) (lf 138553901154406)) (node (lf 1859747) (lf 6376087579) (lf 123154966773776) (lf 1859747)) (node (lf 35737416605737) (lf 15503777959) (lf 12215148598) (lf 35737416605737))) (node (node (lf 7305658333200028598407) (lf 175926223028272) (lf 3252619) (lf 13423370312)) (node (lf 100615985504407) (lf 7449747535) (lf 3178833) (lf 100615985504407)) (node (lf 56628540137479) (lf 15101304989) (lf 117657945423896) (lf 56628540137479)) (node (lf 12685058213) (lf 68727060930661) (lf 1925155) (lf 12685058213))) (node (node (lf 110511187370119) (lf 13490495621) (lf 3522841) (lf 123158724870216)) (node (lf 18790686742) (lf 62127843418185) (lf 3457383) (lf 18790686742)) (node (lf 792726454291169416) (lf 123710025195735) (lf 109961632350236) (lf 792726454291169416)) (node (lf 4228341787) (lf 1657386792662171728) (lf 123156577386536) (lf 4228341787)))) (node (node (node (lf 1597573) (lf 9298023808194401632412) (lf 16980353213) (lf 138550545711156)) (node (lf 1728659) (lf 1646665) (lf 3522869) (lf 131956428636256)) (node (lf 123705863954589) (lf 52232641372183) (lf 3441023) (lf 123705863954589)) (node (lf 4228259887) (lf 15101304993) (lf 10604019742) (lf 4228259887))) (node (node (lf 2617434119) (lf 105015911309471) (lf 2089201) (lf 13087801408)) (node (lf 30238247673875) (lf 1053962173398220994) (lf 3293511) (lf 16912449643)) (node (lf 29139809902597) (lf 16846151899) (lf 139647641436176) (lf 29139809902597)) (node (lf 62125695639569) (lf 1892521) (lf 1335363) (lf 62125695639569))) (node (node (lf 40134925950983) (lf 12953575585) (lf 3449251) (lf 15033983072)) (node (lf 118209782161559) (lf 7449862223) (lf 3539287) (lf 118209782161559)) (node (lf 127005875314855) (lf 1826911) (lf 10201423896) (lf 127005875314855)) (node (lf 1396149973036613654) (lf 68727060930605) (lf 16107462768) (lf 1396149973036613654))) (node (node (lf 9887797121270329483268) (lf 47834058006599) (lf 3522847) (lf 15772221512)) (node (lf 87971199107208) (lf 62127843385361) (lf 3309935) (lf 87971199107208)) (node (lf 1417379) (lf 122610245099679) (lf 126454307012636) (lf 1417379)) (node (lf 1548349) (lf 1974481) (lf 15771959336) (lf 1548349)))) (node (node (node (lf 1335443) (lf 35738356211759) (lf 210015244632158) (lf 13087719478)) (node (lf 1253523) (lf 1477224663142137864) (lf 3506487) (lf 876644)) (node (lf 123705863938201) (lf 1540282755446259734) (lf 83572547584016) (lf 123705863938201)) (node (lf 7449468967) (lf 1892455) (lf 131951999451166) (lf 7449468967))) (node (node (lf 11208302727) (lf 140200551833759) (lf 2072801) (lf 12885721152)) (node (lf 30238247673863) (lf 7315628109) (lf 3490121) (lf 138554572243056)) (node (lf 99517413531813) (lf 53332555816989) (lf 10939990040) (lf 99517413531813)) (node (lf 12550840499) (lf 131956832010408) (lf 14362001443) (lf 12550840499))) (node (node (lf 22541666230281) (lf 1614019) (lf 3383707) (lf 15436636262)) (node (lf 100615985488007) (lf 13893165199) (lf 3375457) (lf 100615985488007)) (node (lf 1384489) (lf 69825498701911) (lf 139648178307096) (lf 1384489)) (node (lf 1396149973036613654) (lf 62129856897103) (lf 17046986878) (lf 1396149973036613654))) (node (node (lf 113810124955783) (lf 56630687948871) (lf 3375401) (lf 123159664394326)) (node (lf 1286173) (lf 123709085573265) (lf 3457393) (lf 1286173)) (node (lf 1925295) (lf 9371954918371161194702) (lf 139648446742556) (lf 1925295)) (node (lf 35738221977645) (lf 1728691) (lf 100067638165556) (lf 35738221977645)))) (node (node (node (lf 1122437) (lf 69823350956063) (lf 1720444884026638398) (lf 12214632502)) (node (lf 12147957893) (lf 1695949) (lf 3408193) (lf 17046683748)) (node (lf 319523) (lf 122060220711062) (lf 98965710602256) (lf 319523)) (node (lf 12819226767) (lf 196819494158374) (lf 11275624488) (lf 12819226767))) (node (node (lf 13355835527) (lf 1441187619047702576) (lf 1843393) (lf 131954281152576)) (node (lf 87421443301523) (lf 13758931085) (lf 3244363) (lf 87421443301523)) (node (lf 30239724216359) (lf 15101305051) (lf 105563317338136) (lf 30239724216359)) (node (lf 169328817643556) (lf 1958123) (lf 819235) (lf 169328817643556))) (node (node (lf 84122371432583) (lf 1613893) (lf 3408153) (lf 16913031292)) (node (lf 6715326495144419672198) (lf 53331750412361) (lf 3514795) (lf 6715326495144419672198)) (node (lf 1333091880732508168) (lf 69825364451415) (lf 98966515908636) (lf 1333091880732508168)) (node (lf 100617260679318) (lf 69826438291535) (lf 11274838056) (lf 100617260679318))) (node (node (lf 7674638247921714299016) (lf 118211393167559) (lf 3506473) (lf 15772336214)) (node (lf 14832345229) (lf 1761491) (lf 3449251) (lf 14832345229)) (node (lf 1417261) (lf 1585320401457348688) (lf 98966650126366) (lf 1417261)) (node (lf 68723839311917) (lf 827445) (lf 109963242962996) (lf 68723839311917))))) (node (node (node (node (lf 9518817198302440767492) (lf 139101174472885) (lf 1711436585126035516) (lf 12080472116)) (node (lf 1237139) (lf 127007486173319) (lf 3211569) (lf 126458870415456)) (node (lf 8191210140627843072142) (lf 1810629) (lf 3359103) (lf 8191210140627843072142)) (node (lf 11879686285) (lf 15101321437) (lf 109961766567966) (lf 11879686285))) (node (node (lf 13221798021) (lf 106115691372719) (lf 2089213) (lf 138550679928886)) (node (lf 1482885) (lf 1925327) (lf 3547567) (lf 139653412798566)) (node (lf 1351717) (lf 1558297154291458074) (lf 126453501706256) (lf 1351717)) (node (lf 62126769446957) (lf 1071983720075411622) (lf 12885426211) (lf 62126769446957))) (node (node (lf 1122313) (lf 175926223011888) (lf 3293443) (lf 14362001475)) (node (lf 118208171548823) (lf 6375989319) (lf 3359063) (lf 118208171548823)) (node (lf 88858040197222780681601030) (lf 16980353229) (lf 123155503644696) (lf 88858040197222780681601030)) (node (lf 103366241173668) (lf 62129722662989) (lf 1335403) (lf 103366241173668))) (node (node (lf 110510650499205) (lf 13758931077) (lf 3391773) (lf 13422592072)) (node (lf 153933305790472) (lf 62128917192781) (lf 3506535) (lf 153933305790472)) (node (lf 385069) (lf 123710025162959) (lf 117658213859356) (lf 385069)) (node (lf 12819341499) (lf 1657386792662171696) (lf 11275108392) (lf 12819341499)))) (node (node (node (lf 1204359) (lf 1564735) (lf 1139548160517701820) (lf 139650057355316)) (node (lf 14161207443) (lf 1477224663142154308) (lf 3359031) (lf 138553498501216)) (node (lf 88521357598865) (lf 188022797295686) (lf 3473791) (lf 88521357598865)) (node (lf 7449485359) (lf 1013431976714698912) (lf 126454441230366) (lf 7449485359))) (node (node (lf 4765048839) (lf 140200551866551) (lf 2089185) (lf 109964048269376)) (node (lf 47830433718291) (lf 1679437) (lf 3375433) (lf 16913358972)) (node (lf 55528894308389) (lf 9224371956933029675162) (lf 85772107743256) (lf 55528894308389)) (node (lf 62126769446929) (lf 1974473) (lf 1597603) (lf 62126769446929))) (node (node (lf 22541666164741) (lf 1597507) (lf 3482023) (lf 819267)) (node (lf 100615985488019) (lf 100949364644900102929432590) (lf 3359067) (lf 100615985488019)) (node (lf 127005875364007) (lf 53332690034775) (lf 15771828248) (lf 127005875364007)) (node (lf 170428463505446) (lf 68726792429613) (lf 16912449571) (lf 170428463505446))) (node (node (lf 918828892453707908) (lf 56630151028807) (lf 3211559) (lf 131954818023496)) (node (lf 17044376608787) (lf 62128917192721) (lf 3342703) (lf 17044376608787)) (node (lf 1532077) (lf 140202699579599) (lf 10469859356) (lf 1532077)) (node (lf 35738222026805) (lf 1974449) (lf 131952670539816) (lf 35738222026805)))) (node (node (node (lf 1597587) (lf 35738356211743) (lf 210015244632126) (lf 109963377180726)) (node (lf 1286291) (lf 13490512069) (lf 3522871) (lf 1925220)) (node (lf 8265006124671624773784) (lf 122060220809414) (lf 85771570872336) (lf 8265006124671624773784)) (node (lf 7449600047) (lf 61029808136231) (lf 138549069316126) (lf 7449600047))) (node (node (lf 13355786375) (lf 9371810785588751548590) (lf 2072769) (lf 126456722931776)) (node (lf 47830433718279) (lf 14027432133) (lf 3539273) (lf 139654083887216)) (node (lf 99517145063557) (lf 68725987057741) (lf 92369177608216) (lf 99517145063557)) (node (lf 12550856883) (lf 893035) (lf 14362632278) (lf 12550856883))) (node (node (lf 40133852274697) (lf 1630403) (lf 3293453) (lf 16107044931)) (node (lf 118208171532423) (lf 14966972559) (lf 3440993) (lf 118208171532423)) (node (lf 26940786663433) (lf 53332690001951) (lf 86871887822876) (lf 26940786663433)) (node (lf 105015642742935) (lf 62129856897071) (lf 98967321215016) (lf 105015642742935))) (node (node (lf 927837190414786694) (lf 56630687883271) (lf 3408169) (lf 14362116182)) (node (lf 51131384569883) (lf 114912724066449) (lf 3482023) (lf 51131384569883)) (node (lf 1532067) (lf 9371954918371161129118) (lf 10603487262) (lf 1532067)) (node (lf 35738221977629) (lf 137454121795762) (lf 105565196386356) (lf 35738221977629)))) (node (node (node (lf 1155205) (lf 69823216705591) (lf 17114816735) (lf 126456051843126)) (node (lf 1253509) (lf 1679555) (lf 3440961) (lf 15435915366)) (node (lf 1351843) (lf 999917328870719638) (lf 105562780467216) (lf 1351843)) (node (lf 1450033) (lf 1612349146650951718) (lf 12080021539) (lf 1450033))) (node (node (lf 11208417415) (lf 1441187619047702576) (lf 1144052859925168320) (lf 138551351017536)) (node (lf 100615582834835) (lf 14832738445) (lf 3293515) (lf 100615582834835)) (node (lf 56628003282983) (lf 16980353243) (lf 10201096216) (lf 56628003282983)) (node (lf 103915996995749) (lf 1925347) (lf 1335396) (lf 103915996995749))) (node (node (lf 92918464454791) (lf 55530505183301) (lf 3424537) (lf 17046683715)) (node (lf 7895918115861830975622) (lf 62127843434569) (lf 3539297) (lf 7895918115861830975622)) (node (lf 1333091880732491784) (lf 69825364418639) (lf 100066027552796) (lf 1333091880732491784)) (node (lf 104465886920854) (lf 110620845065368920025317422) (lf 13087604776) (lf 104465886920854))) (node (node (lf 7674638256168252850316) (lf 127008023060679) (lf 3522857) (lf 131955757547606)) (node (lf 1302559) (lf 1794259) (lf 3187075) (lf 1302559)) (node (lf 3288703013) (lf 193520556818524) (lf 100066161770526) (lf 3288703013)) (node (lf 68723839311901) (lf 17114833147) (lf 117659824472116) (lf 68723839311901))))) (node (node (node (node (lf 1106053) (lf 139100905971885) (lf 16980599005) (lf 15772057652)) (node (lf 1269907) (lf 127008023044231) (lf 3391797) (lf 15033262176)) (node (lf 8191210140077751713934) (lf 14765670596) (lf 3383707) (lf 8191210140077751713934)) (node (lf 11611185293) (lf 15101321377) (lf 117658348077086) (lf 11611185293))) (node (node (lf 1105927) (lf 106115691372703) (lf 17114833137) (lf 139650191573046)) (node (lf 810733705035399300) (lf 1794243) (lf 3162439) (lf 16107044971)) (node (lf 29140078370853) (lf 14967087323) (lf 131951059927056) (lf 29140078370853)) (node (lf 35737416572945) (lf 1974503) (lf 12886237248) (lf 35737416572945))) (node (node (lf 22541666164743) (lf 106115691421873) (lf 3326211) (lf 14362894422)) (node (lf 100615582834823) (lf 7449731143) (lf 3424599) (lf 100615582834823)) (node (lf 100617059377319) (lf 16980353181) (lf 10201366552) (lf 100617059377319)) (node (lf 1499191) (lf 62129722662957) (lf 1925283) (lf 1499191))) (node (node (lf 92919001325701) (lf 918844288368394372) (lf 3522845) (lf 126457259802696)) (node (lf 153933305790472) (lf 62128917192777) (lf 3539303) (lf 153933305790472)) (node (lf 10994736881380318609442) (lf 123710025162911) (lf 123155772080156) (lf 10994736881380318609442)) (node (lf 16845873339) (lf 1657386792661942320) (lf 126455112319016) (lf 16845873339)))) (node (node (node (lf 1335431) (lf 35738356244535) (lf 2089087) (lf 105565330604086)) (node (lf 10537345171) (lf 1477220814650114056) (lf 3424567) (lf 139653010145376)) (node (lf 123705863954585) (lf 188022797295638) (lf 3506559) (lf 123705863954585)) (node (lf 4228243495) (lf 1053968771877191842) (lf 10604077086) (lf 4228243495))) (node (node (lf 9597689991) (lf 105015642808479) (lf 2089153) (lf 117660629778496)) (node (lf 30238650343447) (lf 6241787981) (lf 3424585) (lf 17046683755)) (node (lf 55528088969221) (lf 1810525) (lf 86871619387416) (lf 55528088969221)) (node (lf 91882494582086001678942224) (lf 1974441) (lf 13422362659) (lf 91882494582086001678942224))) (node (node (lf 40133852209157) (lf 565315) (lf 3514795) (lf 1597540)) (node (lf 118208171532435) (lf 14966989007) (lf 3293535) (lf 118208171532435)) (node (lf 127005875298439) (lf 69825498701915) (lf 131951596797976) (lf 127005875298439)) (node (lf 170428463505430) (lf 1957999) (lf 16912769148) (lf 170428463505430))) (node (node (lf 9961593105863934074886) (lf 56630687899719) (lf 3309863) (lf 138551887888456)) (node (lf 50029725442067) (lf 101553901283135817486237712) (lf 3375473) (lf 50029725442067)) (node (lf 1433763) (lf 122609976598687) (lf 131951865233436) (lf 1433763)) (node (lf 35738222026781) (lf 1859795) (lf 138549740404776) (lf 35738222026781)))) (node (node (node (lf 873787397950718084) (lf 69823350956087) (lf 210015244501054) (lf 117659958689846)) (node (lf 1482899) (lf 936859236700815496) (lf 3350935) (lf 16107044964)) (node (lf 1335331) (lf 122060220809366) (lf 86871082516496) (lf 1335331)) (node (lf 12819243183) (lf 196819964190790) (lf 139648580960286) (lf 12819243183))) (node (node (lf 10134610055) (lf 9371810785588751483038) (lf 1974497) (lf 12885778496)) (node (lf 47832447000599) (lf 14832771277) (lf 3162443) (lf 139654889193596)) (node (lf 774711505958748292) (lf 53332555702301) (lf 98966247473176) (lf 774711505958748292)) (node (lf 12282388627) (lf 909419) (lf 15033172003) (lf 12282388627))) (node (node (lf 40134926016521) (lf 1728707) (lf 3326223) (lf 16107724912)) (node (lf 118209782210711) (lf 8781650092566125265038) (lf 3473761) (lf 118209782210711)) (node (lf 1333091880732508196) (lf 69825498701903) (lf 10940022812) (lf 1333091880732508196)) (node (lf 104465887019174) (lf 69826572574799) (lf 100066832859176) (lf 104465887019174))) (node (node (lf 6493974569610265067656) (lf 98530627489893313900199942) (lf 3424553) (lf 126458199326806)) (node (lf 1279055281468424204) (lf 132506252353737) (lf 3539313) (lf 1279055281468424204)) (node (lf 1925307) (lf 1843297) (lf 10940039198) (lf 1925307)) (node (lf 68723839311925) (lf 1024101) (lf 12080144436) (lf 68723839311925)))) (node (node (node (lf 11074117765) (lf 69823216672815) (lf 17114816703) (lf 12214689846)) (node (lf 1482905) (lf 1794253) (lf 3473729) (lf 15772467302)) (node (lf 1368227) (lf 6376104027) (lf 109960827043856) (lf 1368227)) (node (lf 35737416622121) (lf 16040911075) (lf 12080930868) (lf 35737416622121))) (node (node (lf 13355901063) (lf 175926223028284) (lf 3195139) (lf 139650862661696)) (node (lf 118207768879251) (lf 5436465223) (lf 3342667) (lf 118207768879251)) (node (lf 56628540153895) (lf 15101305037) (lf 13087473688) (lf 56628540153895)) (node (lf 12685058227) (lf 2056427) (lf 15435874339) (lf 12685058227))) (node (node (lf 110510650499207) (lf 55530236715013) (lf 3473689) (lf 17047249022)) (node (lf 1253401) (lf 62128917192783) (lf 3359079) (lf 1253401)) (node (lf 11342766245) (lf 69825364418591) (lf 105563585773596) (lf 11342766245)) (node (lf 855784546461073558) (lf 1974385) (lf 109962437656616) (lf 855784546461073558))) (node (node (lf 7674638256168252850312) (lf 118210990497927) (lf 3244331) (lf 138552827412566)) (node (lf 10551960982613777399830) (lf 14698602707) (lf 3219847) (lf 10551960982613777399830)) (node (lf 4094042157) (lf 1585320401457348688) (lf 105563719991326) (lf 4094042157)) (node (lf 106115557187765) (lf 16980599003) (lf 123157382692916) (lf 106115557187765))))) (node (node (node (node (lf 1335429) (lf 139100905971869) (lf 16980598973) (lf 131953475846196)) (node (lf 1466515) (lf 8486430125394151096454) (lf 3506485) (lf 15772418144)) (node (lf 88521357631641) (lf 1761367) (lf 3408255) (lf 88521357631641)) (node (lf 3288719399) (lf 15101305041) (lf 123155906297886) (lf 3288719399))) (node (node (lf 2617368583) (lf 140200686117047) (lf 17114833089) (lf 12885450816)) (node (lf 1237015) (lf 1925339) (lf 3227975) (lf 16108052592)) (node (lf 55528357437477) (lf 16846135515) (lf 138548129792016) (lf 55528357437477)) (node (lf 62126769446953) (lf 1892553) (lf 1597475) (lf 62126769446953))) (node (node (lf 40133852209159) (lf 12953575613) (lf 3350935) (lf 15033172035)) (node (lf 118207768879239) (lf 5302181903) (lf 3473751) (lf 118207768879239)) (node (lf 100616656707719) (lf 9298167940976811278492) (lf 126454038577176) (lf 100616656707719)) (node (lf 34638307581975) (lf 68727060930637) (lf 16107044899) (lf 34638307581975))) (node (node (lf 110512261243017) (lf 1630279) (lf 3359007) (lf 13422649416)) (node (lf 18790686728) (lf 53331750363153) (lf 3244399) (lf 18790686728)) (node (lf 1433773) (lf 140202699612375) (lf 10469802012) (lf 1433773)) (node (lf 16845889723) (lf 1657386792527724592) (lf 11275165736) (lf 16845889723)))) (node (node (node (lf 1597575) (lf 69823350956091) (lf 69826438225983) (lf 12214362166)) (node (lf 12147957907) (lf 1477224663142154248) (lf 3473719) (lf 15435874404)) (node (lf 88521223381137) (lf 188022327394326) (lf 3539327) (lf 88521223381137)) (node (lf 3154436111) (lf 59930162274341) (lf 15771877406) (lf 3154436111))) (node (node (lf 10134560903) (lf 140200551833775) (lf 2072817) (lf 123158187999296)) (node (lf 47830836387863) (lf 6241755205) (lf 3457353) (lf 17047576702)) (node (lf 55528894341157) (lf 68725987057755) (lf 10200834072) (lf 55528894341157)) (node (lf 12282405043) (lf 1646761) (lf 13423108168) (lf 12282405043))) (node (node (lf 40134925950981) (lf 581699) (lf 3547567) (lf 15435874371)) (node (lf 118209782145171) (lf 14966972615) (lf 3318163) (lf 118209782145171)) (node (lf 8486285992611741450374) (lf 53332690001999) (lf 138548666662936) (lf 8486285992611741450374)) (node (lf 170427993604118) (lf 69826572574823) (lf 17046683683) (lf 170427993604118))) (node (node (lf 87420906365063) (lf 47833655336967) (lf 3326247) (lf 139651399532616)) (node (lf 981886983818403986) (lf 114912858284177) (lf 3441009) (lf 981886983818403986)) (node (lf 1532079) (lf 140202699579551) (lf 138548935098396) (lf 1532079)) (node (lf 68723839311931) (lf 1859763) (lf 139649252048936) (lf 68723839311931)))) (node (node (node (lf 2483101701) (lf 69823350956079) (lf 1720444884026638398) (lf 123157516910646)) (node (lf 1286297) (lf 12175328519692063703106) (lf 3375425) (lf 16912449636)) (node (lf 303139) (lf 118211594469526) (lf 92368640737296) (lf 303139)) (node (lf 12819226791) (lf 196819964190758) (lf 11274616867) (lf 12819226791))) (node (node (lf 11208351879) (lf 1581121) (lf 1974465) (lf 15772155968)) (node (lf 47832446984211) (lf 14027432077) (lf 3195211) (lf 47832446984211)) (node (lf 1368103) (lf 68725987057693) (lf 100065759117336) (lf 1368103)) (node (lf 1482805) (lf 1941739) (lf 15033720928) (lf 1482805))) (node (node (lf 40134926082057) (lf 1859779) (lf 3375385) (lf 16912449603)) (node (lf 118209782145159) (lf 1712209) (lf 3490145) (lf 118209782145159)) (node (lf 1333088032240467976) (lf 69825498701855) (lf 92369446043676) (lf 1333088032240467976)) (node (lf 104465887019158) (lf 69826572574767) (lf 105564391079976) (lf 104465887019158))) (node (node (lf 7674566190327676371080) (lf 98531217821735768159698950) (lf 3457321) (lf 14362173526)) (node (lf 1279072875734867994) (lf 123709085524113) (lf 3252619) (lf 1279072875734867994)) (node (lf 1053944579064430754) (lf 53332690051153) (lf 92369580261406) (lf 1053944579064430754)) (node (lf 35738221912093) (lf 1024053) (lf 13087703092) (lf 35738221912093)))) (node (node (node (lf 1351813) (lf 69823216672799) (lf 17114718431) (lf 15772074038)) (node (lf 1286277) (lf 1695939) (lf 3506497) (lf 131956831289446)) (node (lf 1466531) (lf 6241869851) (lf 117657408552976) (lf 1466531)) (node (lf 62126769446959) (lf 15504007367) (lf 12214255651) (lf 62126769446959))) (node (node (lf 13356032135) (lf 1441187619047702576) (lf 3227907) (lf 13422362691)) (node (lf 87421443301511) (lf 6376005711) (lf 3359055) (lf 87421443301511)) (node (lf 56628540203047) (lf 16980386013) (lf 109961363914776) (lf 56628540203047)) (node (lf 12148170917) (lf 1941613) (lf 15436374118) (lf 12148170917))) (node (node (lf 92919001325703) (lf 13758963909) (lf 3490073) (lf 117661166649416)) (node (lf 153933305790472) (lf 53331750395977) (lf 3424615) (lf 153933305790472)) (node (lf 11342766217) (lf 105785658223678075989245982) (lf 13087506460) (lf 11342766217)) (node (lf 4094124059) (lf 62129856716849) (lf 117659019165736) (lf 4094124059))) (node (node (lf 7674638256168252833928) (lf 127008023109831) (lf 3309867) (lf 139652339056726)) (node (lf 10551960982613777367054) (lf 14430134419) (lf 3391869) (lf 10551960982613777367054)) (node (lf 11879686309) (lf 193520556818512) (lf 10603749406) (lf 11879686309)) (node (lf 139100906021045) (lf 9372081034554964132026) (lf 12080414772) (lf 139100906021045))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x134a35bc26d0615 0x1aee22d86b989f2 0x105235ec1af03ad 0x130c18846bf843e) (w 0x1b06072845708a2 0xdac18946c386a6 0x1b1e28284c28d8b 0x13841cc46c98956)) (q (w 0xc44225c4c70896 0x1b36282848a8d97 0x1b460e686cf88ae 0xd5c35f46d381c2) (w 0x1b5e28084fe8dab 0x115a36cc3cf0825 0x39418686db8d8e 0x112428484148dbb))) (q (q (w 0x14142814449898a 0x2e405f80148dbf 0x1b86224830c8173 0x1b8e1b182790631) (w 0x1b9621984310c5d 0x1b9434584390c75 0x118e28084628dcb 0x18ea373c5010931)) (q (w 0x18f2374c42d0846 0x1ba637486b50866 0x140c375c50509a1 0x18aa377c37f0ddb) (w 0x131a378c633074e 0x130a379c4e109e6 0x1bd618586eb8dd6 0x127c26bc4d909ad)))) (q (q (q (w 0x121237cc37f0def 0x135c1be46fb8dce 0x9ec18b46fd8a1a 0x1c061b283148dff) (w 0xc12226c44d0a19 0x9f418c470384be 0x1c1e10a84148e0b 0x125a384c505092d)) (q (w 0xefc205470b8d9a 0x141427643bf865a 0x1c3e04e86088e1b 0x181a388c09d0c15) (w 0x13441bf4713813a 0x11fc26784ba8e2b 0x76238bc165052e 0xb1c1854719828e))) (q (q (w 0x1c7613e80148e37 0x12060b284470901 0x1c7e1be86ed0d7d 0x1c861bf86f70481) (w 0x1212391c17f02ed 0x9f418b47258a02 0x8ae11581768e4f 0x904384c7090a05)) (q (w 0x1bee37d82428e53 0x161a38ec2530e39 0x1372088c111020e 0xfc40ec472b8a0a) (w 0x11fe23f81648e5b 0x1b62281c70d0a05 0x130c186470d8e12 0x1cc6268872f88a2))))) (q (q (q (q (w 0x160400a473386fe 0x31c05e85818aea 0x2e42c247358186 0x2e639a85b30c8a) (w 0x47408f81d90b41 0x1cde385823c8e6b 0x19b439cc3f50cc5 0x114424581ce8e77)) (q (w 0x1cfe1fc86628e7b 0x1bec0dc47418bf2 0x19ca37dc12b034e 0xbe418a474387f2) (w 0x72638581c88e8b 0x153c3a3c3f50a89 0x1d2e1fb854e8e93 0x1c1a202c40507e5))) (q (q (w 0x8540e5474d8692 0x85439b81ca8e9f 0x13fe37384fe8e6f 0x11ce242850108e5) (w 0x121623a84f90935 0x14d4280c3f90a89 0x8404180148dcf 0xc9c1948305062a)) (q (w 0x13e4262475185f2 0xc2c3a9c509098b 0x1d5e10c82408eab 0x130e22884c30615) (w 0x134c256c4f90959 0x1d6e1bf828f0eb3 0x1424246c4f90919 0x1d7e20a81cb0ebb)))) (q (q (q (w 0x5da288c0550a21 0x13e423a4761840a 0x7fe0ff87608ec7 0x902185c3510615) (w 0x1bb420a4761842a 0x8641ab837f0ecb 0x111622384448ecf 0xfca223c12b02a9)) (q (w 0xb941bf476987fa 0xdec37b823c8ed7 0x1bd637a837a8edb 0x9023b7c2e50701) (w 0x2bc3614771834e 0x12c626c84b08d87 0xb940ac828f08f2 0x113c2304479834e))) (q (q (w 0x3923b9c0e708c3 0xbac1bf4775814e 0x110421f80028eef 0x19ac10a8770887f) (w 0x11062ee862b0c26 0x13aa3b8c0570519 0x29c07044eb8902 0x1dee0d781c28ef3)) (q (w 0x181223ac6b908e9 0x113c23d46b9835e 0x124e227849288f7 0x15c3bec2e5051d) (w 0x122622784888eff 0x5923c0c2e50515 0x12e414b416588fa 0x7f60fe817688fb)))))) (q (q (q (q (q (w 0x12e617280570bd5 0x1354278c4f309e1 0x1e161c083e70f07 0x1a623c3c7590515) (w 0x1ac23c4c6970846 0x1aca3c5c4230852 0x1e363c586b5085e 0xa2a223c1a7088d)) (q (w 0x113c27a478f8962 0x12ba227c4a107ce 0x1e4622e84af89e6 0x122c3a7479381ce) (w 0xbac28e445188a2 0x126c120474f85ca 0x15c3c9877c8f2b 0x1e5e05681d08efb))) (q (q (w 0x1e5a367c6cf01c9 0x13cc23b4797843e 0x116a3ccc45d08ef 0x1e6e24d845b89f2) (w 0x1e7e120879d81c2 0x13aa3d0c0af0af5 0x10540c983db041e 0x13407344eb8822)) (q (w 0xf7e1ef837e8f47 0x18c23d2c3f90c31 0xfd42f147a787f2 0x1eae268837a8f53) (w 0x1eaa3d6c79b01c9 0xfdc31147ab866e 0x1ec61fb863a8f5f 0x1ece18886eb06fd)))) (q (q (q (w 0x1a5a3c8c79101c9 0x1bec34b47b587f2 0x160c02b85768f6f 0x1eee1ab84148f73) (w 0x1ef62ef83510bdd 0xdec3dfc77309b5 0x1f0e1fa85fe8f83 0x11c23e2c5050955)) (q (w 0x19e2245c48b0a0a 0x6ac11f47c78e8a 0x7f610081fc8f93 0xe2a0e4c1c90481) (w 0xfdc35a420186ca 0x1f2e3ce82428717 0x10523e6c1fb0485 0x39a3e7c35d0432))) (q (q (w 0x15c0ac87d18f32 0x1f5602b81588fa7 0x1e23ebc3cf0821 0x142420842f785ee) (w 0x14223ecc4df09f2 0x113420a47db89f2 0x5ac11a444d88be 0x78c10447dd82ce)) (q (w 0x1f8600f877a8fbf 0x33c3f1c2ff062d 0x1f9e17c83168fcb 0x1fa602b80510a39) (w 0x1fae10186ab03f9 0x5ac0d881350385 0x1e463c8828e82d7 0x1fb601e803f03b1))))) (q (q (q (q (w 0x137c1f184f909dd 0x1fc60cb814e8fdf 0x1fce1f8872d03ae 0xe5a3fac4ed07c9) (w 0x1fde1e087ef8fde 0x7640eb87ed0fe1 0x1fda3f8c0c9062e 0xd7435f47f7879e)) (q (w 0x13e428484188ff3 0x1fee1cb841989be 0x13823edc7db09bd 0x32439a44e189e6) (w 0x99c1d144f38fe2 0xc5c1d081d88fe3 0x1ffe00c80e88ffb 0x752400c14b03a9))) (q (q (w 0x9b43354803844e 0x65439148058cf6 0xfbe1f781c28e47 0x762222c4450005) (w 0x78c11a4807829a 0x8ae117822a9013 0x7620b7c16f0411 0x202e0d786bd032e)) (q (w 0x8fc406c709082d 0x202c404480f879e 0x69c40748098d7a 0xd7410c880e9023) (w 0x69c0d285249027 0x128625184a0902b 0xf9a11fc50f047e 0x9b41cc481785d2)))) (q (q (q (w 0x89e11386bc9033 0xa3240dc08907e5 0x75226ec4dd0f8a 0x10641cd47c58076) (w 0x137a40ec26d079e 0x6a431c44df89f2 0x11a227cc51b0353 0x86439444698946)) (q (w 0x61409a47cf8f9e 0xffa00ec11b003a 0x94c14343ff877a 0xe3612b838c850f) (w 0x53a132c25104c9 0x46c09a414f823a 0x1c8e08d8722826b 0x9d20a1c1190285))) (q (q (w 0x93c13b4275849e 0xf6e1da83da84ef 0x1c6a0b5c17302d5 0xa943a8471b86b6) (w 0x13ce0e284f28ea3 0xa221c4430005 0x12d414b4003887a 0x12d625b8296887b)) (q (w 0xa5a25bc4bb052d 0x12fc1654297897a 0xc8e26583228597 0xb2a233c50508cd) (w 0x141419142cb8a0a 0x117e26c845e8647 0x1292232c4a308c9 0x13ec21e44a389f6))))))) (q (q (q (q (q (q (w 0xe27e8002887b 0x129a252c4fd0969 0x133c22944a789ee 0x12a626784a888a7) (w 0x110a25ac4cf0999 0x133c25b4443899e 0x115624a8454896f 0x52237c49508dd)) (q (w 0x95400a429f853e 0x946128801484ab 0x5224ac5a70029 0x94c00a424b8496) (w 0x95e12b801484a7 0x5214dc29b0029 0x176c00a42a5854a 0x12f632680148977))) (q (q (w 0x5225fc6410029 0x196400a44cb8c52 0x133e32e8014899b 0x5226cc6550029) (w 0x184400a44f78c8a 0x13f6328801489f7 0x52282c53d0029 0x17dc00a453d8c92)) (q (w 0x562af80148b4f 0xaa2009c0130551 0x24154455f8b56 0x3e00782a88013) (w 0xe32154c5c50abd 0x45424a438d8242 0x92e2d4824a892b 0x12ea12bc12104ad)))) (q (q (q (w 0x16ec25e44bb8b32 0x12fe2d784be897b 0x1332265c5a50995 0x174426744cd8b9a) (w 0x13662e484d8899f 0x13ea27bc5b309ed 0x16fc27e44fb8b42 0x1416298850489fb)) (q (w 0x169a29ec5b70a79 0x155400a455f8b3a 0x7cc0fa856e802b 0x169e24981cc8aab) (w 0x26c25d45ab8a1e 0xf0440b45db8122 0xf3c30045f78356 0x84c31246118c0e))) (q (q (w 0x84c30946298432 0x29c18b46418b06 0x19260f482428c8b 0x6c4326c01f0385) (w 0xb94148416b82d6 0x1946054843e8363 0xf3c32ac13d072d 0x554093847e8cb3)) (q (w 0x86e10e81c70436 0xa5a10ec34d0829 0xa5a32ec2dd05c6 0xdfc1f383550786) (w 0x110c10d821d0cba 0x12c02280a9088a 0xf8210dc0e701c2 0xefc1f348178786))))) (q (q (q (q (w 0x71c0ac43bf8702 0x103c1bf41c781ca 0x69c121440f87ca 0xecc1da83e2903f) (w 0x11ec23081c69043 0x136c27a840e838f 0x208e376837a881f 0x75a412c0a90399)) (q (w 0x20a606a8827844a 0xd341bd482b835e 0x20be22d80e6905b 0x15c2418c0a10acd) (w 0xcc441648338142 0x20d61a48414905b 0xe6241bc0a30995 0xd5c20b4839827a))) (q (q (w 0x20d4189483b843e 0x20f613c86c4906b 0x94a41fc3430e05 0xf3c1ca48418146) (w 0x3c00984ca9087 0xe3c1f348458012 0x15c172829102b6 0x2400784ce908f)) (q (w 0x2c432848498d5e 0x158413d85688ca3 0xd243bc831484f7 0x732425c2f906fe) (w 0x34c382484d815a 0x213e36f84148e0b 0xc62393c0d30e4d 0x62c209485186da)))) (q (q (q (w 0x10f426048538312 0x10f6352865305da 0x61e0c58187072d 0xb0e16182c90729) (w 0xb2635a836f0b25 0x104242ac2d908f9 0x83c20a4857876a 0x8c6118859290b3)) (q (w 0x104242dc057051d 0x21761aa837f0582 0x39a42fc20f0479 0x3c25e48618096) (w 0x56a431c0090026 0x1332432c12d0096 0x1e640ad48678146 0x17343f5486981ce))) (q (q (w 0x3540ee47eb8406 0x211631b884483bb 0xa52435c0ad039d 0x4c129405d80ba) (w 0x21be35d80e490db 0x11fa42fc1ef10bd 0x13da438c19d0342 0x19e40098009001e)) (q (w 0xdfc3ac829090e7 0x21d642784968eb3 0x1216120848502b1 0xc5a43bc1390422) (w 0x8f243cc27d01ae 0xbe418d487b8942 0x20bc24d431b84ce 0x8f243ec23d105f)))))) (q (q (q (q (q (w 0xdfa43ac1ed10ea 0x216438b47bf8f7e 0x116c24d823c90b3 0x220636f870690ff) (w 0x902441c6df082d 0x110c438480d901a 0x106620c8654910b 0xa32443c6cd0399)) (q (w 0x1b44072488984ba 0x742368c21f015a 0xb141cc46cf8d9e 0x21aa445c13d0caa) (w 0xc4a435c4e50926 0x1d7436a488d84f2 0x7943f0488f8f2e 0x33c3a8825307fe))) (q (q (w 0xc5418983f301ae 0x6bc17c842f0852 0x22461d2838d0ea3 0x224e02b86690b5e) (w 0xca41ff81e502d5 0x10a41d2838d07e6 0x224c0f2c2f9085e 0x15c3348151035e)) (q (w 0x225605184be9127 0xc54189803d012a 0x54c3cb489785f2 0x54e25084930482) (w 0x225a3cbc8230829 0xab4176482380ae 0x128c425837b0982 0x124413a845f09ae)))) (q (q (q (w 0x21ac0e883991116 0xf741d28665027a 0x1440228057015a 0x184c0a887b90c82) (w 0x2212176c34900ae 0x124c42f8241104a 0x85420a850f0942 0x1244217866c8923)) (q (w 0x1142d686670c7e 0xdbc33780570096 0x184c411834905da 0xbb602b862b1126) (w 0x12460d781e51121 0x5b40b9823503a9 0xeec3a8416d823a 0x6bc0b684918922))) (q (q (w 0x4d2251c1510852 0x902260c77b0fc2 0x5442484751905e 0x124625180d50e6a) (w 0xc54189803d01b1 0x374251c2f9012a 0x96414647b98922 0xc4c06988409097)) (q (w 0x210617c8095062a 0x124624885a10f72 0x7941de83bb07e5 0x13020f2c1af05f2) (w 0x168635e88090fba 0x1f020f2c15103c9 0x9923dcc305065a 0xfd431147c18012))))) (q (q (q (q (w 0x10bc42fc6191013 0x21020f2c49103ca 0x8540e644918ba2 0x714251849110d7) (w 0x39422b86cd01ba 0x10a417c8315014e 0xd541a684b68923 0x21de0ce8876910b)) (q (w 0xd361aa834d08f9 0x12442d288410945 0x7940e282ed01ba 0xd7e18e835e8923) (w 0x212635780131091 0x1ee2441c88309a1 0x9641a487b985f2 0x19041b7866e9117))) (q (q (w 0x12bc133828c8c83 0x39c069845d062e 0x1f04051829b051b 0x1abc2ca836906da) (w 0x25432084290ba2 0x85410982f90f72 0x1dc2448c349038a 0xc5c33782670f26)) (q (w 0x39a3c9c2f90852 0x29c3c9845108ae 0x1b3e44588910d9e 0x3943c9c2670c89) (w 0xdbc2c1488b8ee2 0xdbc2c448938cde 0x226610a82130d32 0xd243dc82591121)))) (q (q (q (w 0x226e1d286a29123 0x213c255489d8852 0xf6c2878416909f 0x29c27380e508c2) (w 0x99c13b8317094e 0x9dc427877084ef 0x39a13bc75905b2 0x22441a4889d089a)) (q (w 0x18f2226c6cf027a 0xa3441b46cf8852 0x1ee412c86d10afa 0xbe404a862b0692) (w 0x794176844d0d9e 0x1bdc1bd41e58922 0xbb606b8894851b 0x184c17c8095062a))) (q (q (w 0x1642248c057089b 0x12bc3bf85c91082 0x99c05380e508ba 0x1b3e17c8313062a) (w 0x12bc20e877f0d65 0xe8422e83f303aa 0x29c07283b1073e 0xc4c18a81af04ce)) (q (w 0x54406e82f90946 0x5643cc80e4873f 0x1af409b80a7083b 0x212a3ccc1af03aa) (w 0xd5c22e87b9095e 0x99c053839f01ca 0x1b3c189831501f6 0x762226c44d05f2)))))))) (q (q (q (q (q (q (q (w 0x126c09b845b0eea 0x82c3bac241090a 0x184c0d381af0f32 0x124422648378cd6) (w 0xd5c3ad444d83ca 0x2104189839f04ce 0x1ff21cfc2f90d9e 0xbe404a83b105da)) (q (w 0x54402b8613035e 0x124641b862a85db 0x20de3dc82590eb1 0x28c26c484185ca) (w 0x6bc1d887fd01ae 0xbe404a88410c42 0xd24176849102a2 0x86a176c1e5089a))) (q (q (w 0x116c3b184f109ae 0x126c24e849f0dbe 0x5444498441092e 0x18fc33385ad038a) (w 0x198c335862b034e 0x2b43cf421b80ae 0x69c411821b0426 0x86e02b862b0cd6)) (q (w 0x224c12080ad0f59 0x1102226c1c50c82 0x69c44b844d105e 0x7140a8862b0cd6) (w 0x3ec36744418436 0xf9a226c0dd0946 0x13c442344918782 0x126c24e8763095a)))) (q (q (q (w 0x86c0e2844c8947 0x19060f282ed0882 0x3f411e80f306f5 0x116c233849b09a6) (w 0x284072856d08ae 0xdbc2c88213015a 0x4f422840f38692 0x39c012845704ee)) (q (w 0xdb43e0826309b2 0x854368859106d2 0x1ee412c80f30d66 0x254353834910ee) (w 0x110410d863905f2 0x3ce32081e505da 0x3cc1728349106d 0xbb410d84410c82))) (q (q (w 0xcdc1bd40f383ca 0x47c08d81c283cb 0x98e21b80f28437 0x17441728057073d) (w 0x3cc21686b30cde 0x10cc39d427784c6 0x86c3f0825085db 0x7541ab82470f72)) (q (w 0x15c22686cf035e 0xec414283a105da 0x54417c80950626 0x110635d837e873f) (w 0x9dc131839f01e5 0xe7e142831684ef 0x113619b80a10ad9 0x134c23084ad1115))))) (q (q (q (q (w 0x1ac4226837b09b6 0x20dc3dc82e504b2 0xd2417c82ed00ae 0x3cc13182770866) (w 0x284051801481e7 0x540698552802b 0x9f443642638142 0xdcc189427784f2)) (q (w 0x1136050855285db 0x20c2320c0a10add 0x20cc211864107ea 0x1b7c13d88348c83) (w 0x9044068497079e 0x156c2b68213034e 0x19041ab80a10aba 0x125a13dc28905f2))) (q (q (w 0x54c06f4641910e 0x1c1a0a9c21f015a 0x221c22b81530a1e 0x18c41fa863a82a7) (w 0x1a541fa878a8d9f 0x1ee61fa868e8da3 0x1e0c1be47c18d42 0xd5c0a9482387ce)) (q (w 0x54e10980ad0d66 0x12f2418c65d07c9 0x20d6266883387ea 0x1d140518837819a) (w 0xdb418948418846 0x1c9c27d484784f2 0x212e17c80a3012a 0x133200ac0950029)))) (q (q (q (w 0x69c0fd84d9085e 0x221c24b8241047a 0x33426584cf042a 0x20d2427c317014e) (w 0x1c9c051886d812a 0x1da4154487785f2 0x1da612b8253023e 0x21dc41f888b812a)) (q (w 0x211c3938015109e 0x221a427c2f90146 0x116c3ca4877842a 0x10661e784188f2b) (w 0x1132443c42310bd 0xe3213dc42904f6 0x4f4447438d8776 0x1c9c1b78840889b))) (q (q (w 0x210617c884b109e 0x21dc425c4970481 0x6a2447c215109f 0x106c1f941a9834a) (w 0x22463f2831304ae 0x28c17c887910d9 0x221e0798423110e 0xa94129829f05d9)) (q (w 0x6bc43c816d012a 0x20320b6c0a305f2 0x69c1e7862906ae 0x188430d857b0c4a) (w 0xdd4443816d0c1a 0x5b607983a70756 0x1cd4176c09504a5 0x210439380d5062e)))))) (q (q (q (q (q (w 0x3cc05182f902da 0x72609e81c882db 0x164c35088878426 0x4f436681d09127) (w 0x90c3478899092e 0x69c44981fb07ea 0xa6a368c4230da2 0x254179825f00ba)) (q (w 0x1b442d2851b108a 0xc4c18b8367014e 0x20f405183a70756 0x9f4436405d85f2) (w 0x108c13d805d10db 0x1760e288410146 0x1a8a0a9c1530b21 0x69c4478595110e))) (q (q (w 0x87c20c415382a6 0x15f431e86f10c72 0xd2405381530de3 0x54e17c8313062e) (w 0x221e13c827d1115 0x17421d883f02a6 0xe9c1d5828906ea 0x71442080a305f2)) (q (w 0xcdc175882280bb 0x18c431d86390782 0xc5c1a480a70da2 0x21b421181a90626) (w 0xbe41d3842304f6 0xeac0e288410146 0x84c09e848482a7 0x1bc444785950d46)))) (q (q (q (w 0xc4c18b8349014e 0x54c21d883f110e 0x210402e80510352 0xbe4051816d038a) (w 0xe9c1d5828906ea 0x9f4176405d81e6 0x11342c841538146 0x3620b6c6b30d3e)) (q (w 0xc4c01e81530022 0x1a620d4c2f90e8a 0x1c34120427b87ea 0x113639384d885db) (w 0xc140b9832707fd 0xa4e17c829302a6 0xdcc1ff8173053d 0xa4c3f283130652))) (q (q (w 0x6bc415887907e6 0xdd442f80a305f2 0x1bb42084327871a 0x12161e783ff86f6) (w 0xe9c2168433064d 0x1ad2193c0f300ba 0x1bb634c86d187ea 0xbe40b680950899)) (q (w 0x87c2d5416d8146 0xd242c580ad0d7e 0xf3c3ec8658889b 0x3740d48349089a) (w 0x47c1f941a9838a 0x54e17c81530526 0x1c9c0a98837062d 0x28c376816d0352))))) (q (q (q (q (w 0x10b4219843705f2 0x17419383a7071a 0xfd433e405d81e6 0x1852079c05d0ce6) (w 0x82c27a8799038e 0x128c1e0824107ce 0x19ec33e82e5034e 0x18b402b84290846)) (q (w 0x54e02e86730cbe 0x1740b6c3f50ce5 0x6a4217867c8353 0x1dcc20741c780ba) (w 0xb940d384a30482 0x54c33f81c70cf6 0x18b4339865f00ae 0x864406415380ba))) (q (q (w 0x137c24d41c786ae 0x4dc12083970527 0x6bc35e81d90416 0x1f840f487ca864f) (w 0x29c06880cb09ee 0xf3c0e38585064e 0xe9c33d8675034e 0x19fc0a9862d0756)) (q (w 0x1854079805d0846 0xa4c120432780ba 0x108c33f82150cb2 0xe9c33d8675034e) (w 0x54c19380f30756 0x1612079c05d0c5a 0x10cc33e4153815a 0x3ce02e80f30352)))) (q (q (q (w 0xdfa0c3c1870481 0xac13a41a98586 0x2b410980fe84eb 0x84409f81ca8527) (w 0xb0415e83948397 0xa2c31f41a98352 0xc4a145c24f049a 0xb9c1bf42bd86ce)) (q (w 0xaec07c806a8583 0x1dc03e81830036 0x3e6398837a8037 0x60e064872d062d) (w 0xc5c18a82cf050d 0x3a2161c2ff0577 0x16408580bf817e 0xf44135839480b3))) (q (q (w 0xc9e1e7841684d7 0x3a2226c21906ae 0x8c09a44a3818e 0x28c04a84ba8047) (w 0x6bc3e286bc8cbf 0x1cc619687968de3 0xc3405580b30889 0x1c6c1654773852e)) (q (w 0xb2e36383d504d2 0x1c6e18886f30729 0x75405381370d95 0x96418246cb83ae) (w 0x1f1617c83048f33 0x1c8e3bd82210e45 0x1f5a255c4ab051d 0x1f6c20947538ea6))))))) (q (q (q (q (q (q (w 0x20ae06b87e69047 0x20de197834b01f1 0xc12420c0b5061d 0xfd4325486d8042) (w 0xd4410a8448910f 0x169e2d384c88893 0xe5241cc24f1071 0x192a445c3cf1046)) (q (w 0x1b6c070464b87f2 0x192e32585f48db7 0xb3e18a82cf062d 0x195a3cbc2130f2d) (w 0x9fc3624893910e 0x22561b583148d8b 0x90244bc6410479 0x1f6c1ca4899834a))) (q (q (w 0x222e127888a913b 0x213244ec89d0fad 0xbe4189484d843e 0xc4c01e8314913f) (w 0x34c1408318807b 0x228617c803c8503 0x224a451c03b062d 0x85444548a58862)) (q (w 0x189c1a887069117 0x229e21484370cb6 0x8f2454c2f9107d 0xd9438248ab83f6) (w 0xe9441c864e915b 0x22be05a886a9073 0xba60d582e907c9 0xa2a125c0910495)))) (q (q (q (w 0x22c61ca84e30962 0x1bfa459c4ad0935 0x222c32746ff85fe 0x196c2198627074e) (w 0x183c44386570846 0x93c1e788b09117 0x22d610a84129163 0x22de0d383a90bb1)) (q (w 0x12cc45b84a10ec1 0xb94458864f0516 0x222c45286470c7e 0x189c211865b0c1e) (w 0xa2e44386570866 0x92a259c6ef082d 0xeac329424b8136 0x10dc329488b8516))) (q (q (w 0x30c3a248b18516 0x229c1a4857f0c86 0x10a432d87070daa 0x176441c84e10a16) (w 0x2294323860f075a 0x22c4313828b0ca6 0x15c26e88388aff 0x194c307824d049e)) (q (w 0x18fc2bf853b0516 0xeb42ec44dd9116 0xa2e145865309ba 0xc4a26ec34906fd) (w 0xbf418a457f850e 0x1b5606487448c1f 0x3a241cc1b503b1 0xfc125488b80c2))))) (q (q (q (q (w 0x229e19f8304914b 0x60e01880330305 0x92a458c29d06e5 0x4dc1cc864f029a) (w 0x192a45bc28b049e 0x22da325c28b035e 0x93c18584c709c2 0xbe44528316898f)) (q (w 0x10c432384c70c86 0x221c32b84230cb6 0x131c32581d8898f 0x31412544c78516) (w 0xdca125c28b098e 0x19c07444c78842 0x192e0fa823c80cf 0x50a031c0630529))) (q (q (w 0xe661ca83990322 0x2400780130a09 0x2d40e648878a96 0x58245bc6cd114b) (w 0xaf245cc01f0032 0xcf438142bd85fa 0x22ee1a8830c8e07 0x172e2e583f50b71)) (q (w 0xc4245ec50f0db1 0x206613688190de6 0x16c402e83af0b2d 0xf3c3ec839680bb) (w 0xeac1d385c70b7a 0x17608c805d06a2 0x9b440e820b0d95 0xea41d685bd0b8e)))) (q (q (q (w 0x1f440ab45c78232 0x4642e3859700ae 0xc3208bc1af022e 0x171e1a881578db6) (w 0x16b208bc351022d 0x125202ec11700ba 0x5140ff87e10106 0x45435e86f103aa)) (q (w 0x16f208bc1af0b82 0xd742d6c5ad1032 0x35c2d883af0752 0x16b22dec0a70232) (w 0xd7408c83af0752 0x125406785b10b5b 0x16f605388b90b7a 0x125202ec05d01e5))) (q (q (w 0x314365c0bb0132 0x10c42da805d0a5e 0x15cc2e785bd0b2e 0x8b40cb8195045e) (w 0x16b40b5422f9016 0x15cc0538237046a 0x125406b85b101a2 0x8bc0ff87e10106)) (q (w 0x5ae20681150b82 0x5ae0b584330b45 0x12541c681e71035 0x4c40a3814902ee) (w 0x5260d785c1022a 0x14bc02e84310b69 0x7640a48597013a 0x1f840e185cf02d6)))))) (q (q (q (q (q (w 0x4542e0822f03fe 0x14ba08ac423035e 0x10c42da805d0d96 0x173c2cb86bd0de2) (w 0x17608a81170846 0x172a08ac87f01c1 0x9b4361405d80ba 0x6943a8411780ae)) (q (w 0x32418b414980a2 0x79e06b871882d7 0x228404a80a30929 0x1d7c1a483510b62) (w 0x16d402e859f0232 0x167c2e782150862 0x10cc21185a300ba 0x1d74209405d8b96))) (q (q (w 0x8be1a487d68233 0x166a11ac3370701 0x1762dc805d07f2 0x1bfa24ac40f0481) (w 0x1f6c3eb452f817a 0x92e125853a8ae7 0xb0a29dc2f91129 0x20c13142c38016)) (q (w 0xb6c1ad82ca84c7 0x165e04187e28597 0x14463f485110a7d 0xc3a2cdc13d039d) (w 0xe522cfc26d0156 0x2d407145a384da 0x16c634988628b5b 0xc322dac3fb07e5)))) (q (q (q (w 0x2f4267430d8156 0x9b418745b9818e 0x41408380ee8b7b 0x2dc0e740ef8206) (w 0x40e1fa8692816f 0x19fa082c3f50d55 0x16521a9c35706a6 0xd4e1a9858506a2)) (q (w 0x170628983370a4d 0x172e17582e70cd5 0x8ea2e7c6ef0fad 0x18a320c2150c82) (w 0xd64208406384c2 0xd641ad87168823 0xab41bd46c380ba 0x17427546cb86fe))) (q (q (w 0xe02e800289d7 0x10fa222c05d0889 0x174221443f80ba 0x11fe02e847e8887) (w 0x592240c05d0901 0x17442c416580ba 0x1bbe02e87168db7 0x194237fc05d10e1)) (q (w 0x1743b9465180ba 0x1c5e10c823c80bb 0x1eea38cc0930975 0x10fc27347518432) (w 0xc2c162826f07b6 0x21ec28742c58d6e 0x1d4610c875109cf 0xf923aec3cf0ff5))))) (q (q (q (q (w 0x3c29e477385ca 0x1eee34380130012 0x1bfa3e8c445052d 0x1f6611e8243041a) (w 0x6415ac2b50529 0x11f23f1c25f10da 0xf6a3fdc34f0696 0x6414a418b8316)) (q (w 0x4dc3f8426184c2 0xf6e07987ba852b 0xee442d82950fa9 0xbe42bf42958776) (w 0xc6c1cd43b99142 0xeee1e486ee8637 0x18121e4c14f03a9 0x6bc1e4457f87f2))) (q (q (w 0xfd42d843c98de2 0x11ec25682948fe3 0xa561f384f509de 0x4dc09586b903a9) (w 0x1cf2277c15902b6 0x3cc30246b9816a 0x40c21986aa9037 0x163c06187c68207)) (q (w 0xec01b80ee8f8f 0x214129481d8016 0x2d444740858042 0xd44224831090b3) (w 0x216e17c886c8893 0x1cb418a4863867e 0x21ee06a81da90e3 0x187a43fc6c70d6d)))) (q (q (q (w 0x86410a858f10f6 0x30c18c487b8416 0x223e01f88a28633 0x1bba01fc03f050d) (w 0xb942e7489587a6 0x105a451c3510b9f 0xd4405a82150b56 0x230636385bc917f)) (q (w 0xe661cc844308d9 0xd4422483930ebd 0x112605a8215117e 0x4123afc3490771) (w 0x21ea461c6930846 0x1b7c1cb8417026e 0xdfc268887b8e56 0xb941e782a30ebe))) (q (q (w 0x40c31b88a30cf2 0x230c35784310d0e 0xebc33483ad0d4e 0x4142f483a90d3a) (w 0x10bc08245e98d26 0x90a353c6a70d26 0xf242bf428d851a 0x22fc406861f0416)) (q (w 0x17a40d3815102e2 0xf3c34981030c6e 0xd441d3869d0d4e 0x15fe1a884848793) (w 0x3040ed881d029d 0x82c10a858f0c3e 0x102c0f488111026 0xf242a5857f065a))))))))) (q (q (q (q (q (q (q (q (w 0x1abc21d837106a2 0x5c41de86791186 0xedc15382a302ea 0x17a40d383dd02a2) (w 0x1a9c081863706ea 0x206a1b8c3a70d3a 0xf26183869307f2 0xdec19686490815)) (q (w 0xef443d849709a2 0xdd41ee843b076e 0x1a7446186af079e 0x17a435381a7074e) (w 0xede081863706e2 0x8cc085807301dd 0xbfc12a87f30ffe 0x163c0618705062a))) (q (q (w 0x152c1db834906ae 0xdc446186af0792 0xa8c0ba81710b8a 0x40c2f48151054e) (w 0xf0414a4073874e 0x19a41ee81510762 0x69c21186ab0d26 0x18dc2f486a705ca)) (q (w 0x3be03986690206 0x82c207847b09dd 0x21641a8861f0e42 0x5c602b82e5034e) (w 0x11dc23d849d0929 0x18140b880f282eb 0xb940ba815b0256 0x1a4c0d3866900ae)))) (q (q (q (w 0x18dc2f480ef0d5e 0x3be35380730206 0x1af409b84470c09 0x187c2c780c103b6) (w 0x18dc10582150432 0x152c35385e90206 0x5c646186af01de 0xd441ab87c70cf1)) (q (w 0x1a4c0b887210692 0x1abc0ba80ef0a96 0x1cc33482e51186 0x18dc35385e9034e) (w 0xf0c37740738206 0x10c408240ef878a 0x1ce34980730d0e 0x90a081c7290e0d))) (q (q (w 0x16ac3834105905e 0x1f5a0b8c215016a 0x1b620bac26d0eaa 0xe41434233847e) (w 0x8061a082008073 0x49e09381a102b5 0xb7c14882af0701 0x11c0018482847f)) (q (w 0x1972001c1ad009a 0x6b61bd837f065e 0xa4605580b30889 0xa5606a83650e89) (w 0xa8e10b820f08fd 0xe5a153c6df0fad 0xde20c6c18d0326 0x2cc071419385ca))))) (q (q (q (q (w 0x9cc18742af808a 0x6e2187c291088a 0x762097c1f1025e 0x7c40dc4371835e) (w 0x1bc0204125824a 0x1be08685528083 0x43608f811d03a9 0x3d21bcc13d0735)) (q (w 0x1cc0bb406980d2 0x5de03981fc81eb 0x7fa0fec0730455 0x1cc00441ff80e6) (w 0x3e039800e8013 0x9da009c0730025 0x1cc391422b80e6 0x17cc213860a80e7))) (q (q (w 0xe6e004855e84ef 0xf9a1dbc0d103b5 0x84423f43bd834e 0x102e09b83968793) (w 0xe6e009800f0735 0x103e00480130975 0x111e0f581f108fd 0x159223dc1fb0aad)) (q (w 0x144a037c11100de 0x1452088c1070216 0x120e0888553021e 0x8a6116822901e9) (w 0x3d2116c00f081d 0x51c1db42218442 0x8861118220876f 0x103e06580d10a79)))) (q (q (q (w 0x62e209818b0475 0xf9211dc6f30b79 0x14343eb44958f06 0x112e225884089df) (w 0x12aa289c0b501c1 0x16f2255c2cb04d2 0x128427a45158dd6 0xb7413887b289eb)) (q (w 0x4fc1cb454b869e 0xf1c1dd413f87a6 0xf1e27a82408777 0x9021e9c79501c9) (w 0x12bc147457f833e 0x163e4608456851f 0x38a2d3c5a70b79 0x9b442140e3808e))) (q (q (w 0xe0437b82428b7b 0x17a641183968b8b 0x1332302c7ed04a5 0x41230fc0cb01a2) (w 0x1f4231bc0530356 0xc9a324c27304e2 0xbac1f246698fb6 0x1a1e27883e68cf3)) (q (w 0xc9a1e4c20d0791 0x6ac40746938432 0x6ac24a87768d3b 0x11d40ad46a785d6) (w 0x1aae278877288eb 0x752357c3d70ddd 0x3c25f46eb8442 0x3a2379c0130012)))))) (q (q (q (q (q (w 0x14443446f78182 0x1c1602b87be80a3 0x15c082470785ca 0x215c2818820820b) (w 0xb2c1ea87f48a07 0x67c22342cb85b6 0x1c8e45b84568e43 0x90a1e8c3d11129)) (q (w 0xc243e547558df2 0xb940d3877d0e0a 0x1d7e27883bc8613 0x1ca084c1090401) (w 0xecc1dd4073848a 0x3be1d980ee8403 0xf42122c24f0c91 0xb6c25543bb876a))) (q (q (w 0xf4642b84ea85b7 0x552255c0570b59 0x1cf422b44eb8ec6 0x19261eb880c8b5b) (w 0x1cf60d1819f0901 0x182a3c1c0d1099d 0x1f1e34c879587f2 0x1a021e8c6df07a1)) (q (w 0xfe434c47d187f2 0xa8c324847e8fdb 0x1fce05581568c93 0x1c840f581f10c91) (w 0x1fd61fc85e283d7 0x69c02b812b10d1 0x203e359866f0d32 0xfe434a87070cc5)))) (q (q (q (w 0xfe434a481386a2 0x7ac151823c9037 0x4bc059804d0886 0x118424480e101ce) (w 0x1fcc1bf84db0942 0x176418385ef0f7a 0x4be21182e50bce 0xe9c4098423101d)) (q (w 0xe9c09785dc901f 0x4be40785e30bd6 0x136c30583fb077d 0x1174230835109e2) (w 0xc24073870503d2 0x69c2fc805705ca 0x4bc30385d3074e 0xc262188680825f))) (q (q (w 0x1c1609783bf87f2 0x1c14407c4310bf9 0x4be37383a5025e 0x1c1619d83430459) (w 0x1a6224ac49506fd 0xdfc1a88427884e 0xb94073846109b6 0x1e9c1fc866300ae)) (q (w 0xd4413b48139036 0x181c02b82e50f7e 0xe9c1d288130bf2 0xefc4074277825e) (w 0x38213bc2771027 0x10cc2eb481d8d76 0x4be373812f04ee 0x12f213bc3f90b75))))) (q (q (q (q (w 0x4740ec46e787f2 0x206c3034821823e 0xc2e127830a905f 0x902420c343110d) (w 0xa8c390c23d0e42 0x225618f865c90f7 0x3d2097c3a9025d 0xb841f04195832a)) (q (w 0xa3e147845c85c3 0x11fa460c1a30545 0x90a23fc1ed03ee 0xb82460c23d1182) (w 0xb8620882970786 0x99245dc6c71175 0x58c22348c38566 0x1020b1c87b1182))) (q (q (w 0x2d4397404180b6 0x6e40bd824280b7 0xd4402d417b83e2 0x7c6289845700b7) (w 0x109a391c72301c1 0x1aec3b7442787f2 0x22ec22b472f81c2 0x23161fc856690f7)) (q (w 0x231e023826f0d81 0x104410e82170589 0xb161a882d900ba 0xdfa463c0b3118d) (w 0x12c426b823f058a 0x1cca162c35110ae 0x115c072473385ca 0x8f410786fe9193)))) (q (q (q (w 0x2d43d046ff8486 0x232e1d485ee8f43 0xe6a220c44101c9 0x21521cdc33b0686) (w 0x2156365837f105a 0x124188802908f1 0xcd4377402984de 0xb940d387548093)) (q (w 0x69c0d5851684df 0x24404d853c88f3 0x23360f985648a7b 0x11ce0ad84730371) (w 0x1342467c09109b1 0x21fc22b48d190fe 0x2322469c0e710ff 0xfe434748b7916e))) (q (q (w 0xa3e14780e69193 0x16542a881170cdd 0x1c8e05a872291ab 0x80c0e148d7842a) (w 0x112a101c11b023e 0x29246cc13d04da 0x2d445b48db8106 0x1c603882d4916f)) (q (w 0xe023ecc47f0fb1 0x237e16f88dd866a 0x844470c19d0481 0x25c2b347d98fb2) (w 0x85c47048e38a8a 0x104620884b691c3 0x23962b880970aa1 0xf2210dc21b0b39))))))) (q (q (q (q (q (q (w 0x239e121823d0346 0x1c4a46ec2e311b9 0x17ca389c69507f2 0x23a631883f9013a) (w 0x13e027825d0361 0x2172475c04b0521 0x684121485d8dbe 0xbbc11648ed83ee)) (q (w 0x6bc2da42ef85e6 0xdec198865c85e7 0x26c46745b586fe 0x11fc108857e919f) (w 0x23be25b857f91ce 0x239a478c47f11cd 0x1b82473c4b7088e 0x1342370c0a70416))) (q (q (w 0x82c08648f3854e 0x1e0e065878291eb 0x1dc247bc45701c1 0x110c23f477184da) (w 0x23ee388855091f3 0x8f2101c2030b39 0x28c28248fd83e6 0x2226026888891ff)) (q (w 0x240605982730621 0xe66136859f0731 0x110a2cfc7db0b45 0x5d431c47a38f46) (w 0x240e1a886330c56 0xec220cc2150831 0x1cac1cc4905885e 0x11c02684d10d8e)))) (q (q (q (w 0xe66136875b06fe 0x2cc02282730d81 0x234e02b88d284e7 0x23ba36dc2d90db5) (w 0x83c3774907893e 0x15423a837e9213 0x11d643d80e480ab 0x3bc07683310645)) (q (w 0xa402783bd087e 0x1b1c25684f102ca 0x13541eb81f703da 0x125413784d109a6) (w 0xb2c1a882e506fe 0xb9c02a4029834e 0x9a41e8404f834a 0xd441bf875b09a2))) (q (q (w 0x3b61e884d080ab 0x3be470847f0479 0xdfc416819d0db5 0x135c0ad812711be) (w 0x126c24f86df0ec6 0xa8c0774127892e 0xb7c076882d096e 0x1561a8805505b2)) (q (w 0x4b416240ed91da 0x127c09386c70dbe 0x3be02b8351092e 0x186430e855b01da) (w 0xa2c02b80ab016a 0xef41c7815a81db 0x49e17281a70362 0x12bc23b86990d66))))) (q (q (q (q (w 0x11dc093415b89e2 0x1562093c4f1095e 0x7cc13742c58052 0x216430942cb8ace) (w 0x3b423a42e78a7e 0xa429540ed80ae 0x14fc2a685450a92 0x1874014855a8647)) (q (w 0x69c17388590c32 0x15c23a40298516 0xa4076866a85cf 0xf4a014c28b0646) (w 0x204a076c215016a 0x69c076438f813a 0x3b62f080570d12 0x103c0a581ff0fc1))) (q (q (w 0x8640eb81d50b0e 0x185c0d787750416 0x4bc2a1805701da 0x1a3434481a7071e) (w 0x24142db86610bc2 0x1412076c423085e 0x197c26784bf05ce 0x52c0ff87e1012a)) (q (w 0x1bc408681d5014e 0x43609781af03ae 0x56c05a845d01c9 0x17520a5c0290c4a) (w 0x52a0adc5ef042a 0xa4337855100ae 0xe44105810d02b6 0x2d423a410d920a)))) (q (q (q (w 0x52e0a585ef0baa 0xa2c29983230aa1 0x175402d871485cf 0x15c25c85ef0f7a) (w 0x16e18382e70296 0x16c2ee80290cdd 0xc3422285b48053 0x125c24f86c709ae)) (q (w 0x1dd4120804b008a 0x19bc3358351034e 0x18fc2ee85610a7e 0x92c19140458cce) (w 0x15b4077805480b7 0x2ac32986a50d2a 0x1dd423a81a70342 0x1dd202ac05b00ae))) (q (q (w 0x1e342a881a700ae 0x67c47c405580aa 0x1b1c120823d061a 0x13426d84d10942) (w 0xb943df837f008e 0x17ac2ab85330f7a 0x11402a85e70bb2 0x43401481af060e)) (q (w 0xe44200812f0142 0x1e22014c423120a 0xfe416540458f2a 0x164467405586a2) (w 0x1d44292859100b7 0x15b409581f3009e 0x13e1a880550d2a 0x17fc30182c50c0d)))))) (q (q (q (q (q (w 0x100404b8045009e 0x11606e824b0846 0x27402287f50ba5 0x1d0421780ed0052) (w 0x10bc0768029013a 0xa421988e88053 0x82c35e860c808b 0x22ec10e80a7016a)) (q (w 0x97436386df00ba 0xb6c3ac84d104b6 0x4bc29c805706fe 0x18e41a882e5008a) (w 0x18ac31386310c6a 0x100421986e90bae 0x18ba022c029120a 0xa41d280450866))) (q (q (w 0x1162188029920a 0x76a027c3f70d51 0xd2420b4055807e 0x1760ed88710416) (w 0x1a5a076c7090825 0x4361fc80ef87ee 0x1a2c095c4350d61 0xc5c1b682868297)) (q (w 0x4841f9424b862a 0xd8c446425b823e 0xb1602b886e84bb 0xb2e1aa83d5082d) (w 0xb6e06b80cf04a1 0x1b0a173c215112d 0xa5a191c1f903de 0x954189432f865e)))) (q (q (q (w 0xb8c40b438f84a6 0xf460f98750877b 0x3821e9c08301b5 0x3cc2ef43d58b1e) (w 0x12e61fb855e88eb 0x20ca25fc3f70b99 0x152600680070022 0x96e1fd82f904b5)) (q (w 0x1c04e83f90abd 0xfee2dd8011001a 0x14c225fc423097d 0x69c25d43fb87f6) (w 0x9b417287b28ab3 0x189e0e684fa8b77 0x137211ac2e50469 0x1f6c16544dd89ae))) (q (q (w 0x142c36c42cb84d6 0x239c10d46c3842a 0xdfc0f482b1063a 0x128426b823d0ede) (w 0xf8436c850f0a1a 0x170c2d486c309e2 0xac617283cf042a 0xac218ec3c70ee5)) (q (w 0xf3c18e819f0596 0xf0434342b1842a 0x66c12084bd093a 0x29c3c8804302c2) (w 0xfec08e811b0e6a 0x46e008800d000e 0x69c3bf88b30481 0x13dc12d85d08597))))) (q (q (q (q (w 0xf8644282a2878f 0x208218ec5590639 0x4415884fb01aa 0x1742158c00d000e) (w 0x1a1e1a885598846 0x340038011078e 0xd5c1588574878f 0x1a1c27b84fd078e)) (q (w 0xac60068011000e 0xea413382cb0975 0x3400380110746 0x4861fd8121023a) (w 0x1c00883a90639 0x48609083cd001a 0x96c27b42b18562 0x13f419385d10d6e))) (q (q (w 0x134436386df0242 0x1c00882b106fe 0x82212dc2e5001a 0x1674104c21b0142) (w 0x136c250864b0437 0x173411b817302d2 0x3400a42b184b6 0x1df408d8598802b)) (q (w 0x1b3417288a504da 0x17341fd864b092e 0x1de43a2411b84b6 0x126c22d811b09ee) (w 0xb941bf83490c96 0x96c2e683fb0562 0x46e0068011000e 0xcdc08d80150b39)))) (q (q (q (w 0x96c2e682b10ede 0x5409085be802b 0x13ec0ee8574802b 0x47c00882150432) (w 0x82c08e800d000e 0x49c22e80e68237 0x12f408fc057023b 0x442df83a90976)) (q (w 0x4861fd800d000e 0x8dc0b981690435 0x174421185cd07ee 0x1742090c1211146) (w 0x48427b811b097e 0x540068011000e 0x5cc0b4820883bb 0x7742ce8423046e))) (q (q (w 0x13dc00a811b0ba2 0x3400880070242 0x46e2a485cc802b 0x542d281218866) (w 0x5a61e781c6802b 0x5ce1cb82750729 0x4b40eec1a710d1 0x16bc1d784bb0096)) (q (w 0x1c00884bd002a 0x80c2d2412d801a 0x15242e68277025a 0x7343858240825b) (w 0x82610a85588407 0x16bc0d383af0b31 0x80e101821b802a 0x5600a83a70b5d)))))))) (q (q (q (q (q (q (q (w 0x16a410e83cf1061 0x13c422285590b86 0x127405480b10dbe 0x8241208203092e) (w 0x13f410d812d0b52 0x484265811b002a 0x4b600680070022 0x13f421186d90ba1)) (q (w 0x125c36f811b002a 0x44265821b0482 0x23d4090800d000e 0x1c008812d09f6) (w 0x46a00ac3fb001a 0x5600a85b70862 0x46e09b83a309f9 0x21aa090c015071d))) (q (q (w 0xc5a096c50f0926 0x80e00a825504a6 0x8f424b86cd0c4d 0x2242104c0a703ea) (w 0x27406c421b835e 0x86c189831706de 0x86e00a825504a6 0x1412104c209062d)) (q (w 0x82405380c9022a 0x86c2af81f5062e 0x108c266825504a6 0xdbc1c74115802a) (w 0x45400a82130b02 0xbcc3f884cc822b 0x95412b811509f6 0x54152829b053e)))) (q (q (q (w 0x108c26641158972 0xdcc1c74115822a 0x5414f82a506ea 0x10c441a4209822a) (w 0xa9410487bb0437 0x82600a829b053e 0x82412dc0d5062d 0x82600a825504a6)) (q (w 0x114419383cd0235 0x541298257101a 0x85412084970dbe 0x9d61a4838e8237) (w 0x133c00a81a70236 0x46e10484fb022a 0x9d213bc48d0399 0xea427e42b1802a))) (q (q (w 0x29c13b42cb864e 0xac41658509062e 0x13ec10a811b0976 0x5412a82530412) (w 0xc9a08ac115099e 0x87c27d411b8b56 0x80c18380c90172 0x12ec21c83da8173)) (q (w 0x1b9c2af83070752 0x45442280b90a0a 0x54152829f0536 0x80e25381728173) (w 0x1b7c05c822f09f9 0x1daa104c015071e 0xebc379422f89a2 0x1eec0908349045e))))) (q (q (q (q (w 0xa7c08a88450872 0x82400a829b054a 0x124c28787d68243 0x8be32281ce8413) (w 0x8bc1c783490411 0x13ec09084bb027a 0x2e427e825504a6 0x96c1b940b9802a)) (q (w 0x10e412a8253071e 0xa6c14f8115108a 0x4862068015054a 0x16ac20a40b98172) (w 0x9541298317014e 0x5409084fb0172 0x133a05cc01504ea 0x45442280b9085a))) (q (q (w 0x5414d82a5053e 0x4560d784048173 0xdec1a88423099d 0x13ec289846109b6) (w 0xcb428287bb022a 0x1334182809d114e 0x95412882571066 0xa7c15280b910e6)) (q (w 0x1b9c2af80150536 0x4561b1803c8173 0x200a090c3610079 0xee0d782270076) (w 0x2ee05d80c509ed 0x100a0c3c18d030d 0x207a0c6c4990dae 0x89e0fd840309fe)))) (q (q (q (w 0x23c2117c3530b75 0x95e07080a90f46 0x1284230872b030e 0x144a0c3c4db09a2) (w 0x19fc12dc0b50b1e 0x61c1bf83491142 0xb94012865b0d5a 0x1e0c117867e830f)) (q (w 0x18940ec81e7014e 0x1ba4218868d030e 0x1acc33783f50d6a 0x1a8c1d683af02ba) (w 0x6fc2b884cf0752 0x1a6409980a1012a 0x61e1fa86e882bb 0x1c442a8815d0c15))) (q (q (w 0xa601486ec82bb 0xe02117c78303b1 0x15c22042758666 0xa9646c866e8537) (w 0x69c0aa86b908e1 0x166c44d4155827a 0x1acc07084570d9a 0x5540c342b1816a)) (q (w 0xa20aac2b10d32 0x17bc0aa86a3074e 0x4dc275402986ea 0x1f74120822f0936) (w 0x13040c38237034e 0x1f840d785ef0d32 0x1e20aac20b0c4a 0x8bc2948031006e)))))) (q (q (q (q (q (w 0x18f446a801d0292 0x226c1f483eb0756 0x82c0aa86b3086e 0x6bc3f084cf0de2) (w 0x48c07980290c4a 0x70404a85ef0aa2 0xa6305871102ba 0xa434684310dd9)) (q (w 0x5561b4860e8053 0x5761a782d90f65 0x11c0a085ad01c9 0xa63f680288383) (w 0x1a2a117c3610c1d 0x1ad2158c4230856 0x10c43da42cb8862 0xd1a179c4310e1e))) (q (q (w 0x22150c2990542 0x1252115c22b04f2 0x208c32a431d834e 0x17dc27a8898868f) (w 0x31c05e855e86c3 0xdce3b2837c86c7 0xf3c1c7c215068d 0xf6e2118608878f)) (q (w 0x18221f4c0c30af1 0x80c0b243eb8866 0x86407682408407 0x18c28c40ed834e) (w 0xc74353826705ae 0x17ec05c83510e36 0x29c06a80d10196 0x8ac18b431d8bf2)))) (q (q (q (w 0xbe4454874506d2 0x220424b440381aa 0x4f410481ce880b 0xa8c16e8410839f) (w 0xf0c1e283e50a16 0xe5c3f784ed09c2 0xf3c1a882a70eba 0x76c18e85788413)) (q (w 0xc761e7820b0432 0x4dc18e8729064d 0x10642f885ff0412 0x174c30185f5034e) (w 0x17cc2fc83a70c02 0xf6c305835107d6 0x82630484310bfa 0x167420181c70af1))) (q (q (w 0x17c218ec5d3034e 0x8242fd831d071e 0x17cc21786070c22 0xe9c2fe860107d6) (w 0x182c30485d30862 0x17e41d785f907b6 0x228c1d686068413 0x182c10483a90c02)) (q (w 0x824144804507b6 0xcb4397431d8c12 0x29c066825310da 0xf43a283130af2) (w 0x1674259834906ae 0x17ec17c83db0c16 0xf0e10482e5063a 0xd241ab83e90e89))))) (q (q (q (q (w 0xc5c4368362878b 0x210c1be8267065a 0x142428684df09ae 0xf0c29a83c5064e) (w 0xf6c305861105f2 0xeb430382e50722 0xf0e18e85fb0412 0x15e406a83b70495)) (q (w 0x82c10a82190be2 0xbe421985f30786 0xa241ed860b0c12 0xe4418e85fb0412) (w 0x92c1d486008497 0x29c13387908497 0xede17c87450626 0xd2414d87930eb5))) (q (q (w 0x181c17283b7876e 0x174c17c820900ae 0xf0e18e85fb0496 0xf0a1f2c0050149) (w 0x1cc21e1c609085e 0x3242bc886d0c52 0x10cc2f980c306c6 0x14d41e282f90c12)) (q (w 0x182c18e85fb0786 0x4f439b436387b6 0x157c1428904878b 0xb3c1cd886d0122) (w 0xa2417c8363062e 0xf0c29a824b0412 0x203c18e85fb0c12 0x92e3e182098c12)))) (q (q (q (w 0x2de12286cd016d 0x21c18a832907e5 0x20741c040878106 0x134023843e848b) (w 0xca6061860e863b 0x22c21b1c6df0db1 0x33c0ec42998532 0x16ac45a439b836a)) (q (w 0x20c12943c3842a 0xf6e44f88a10e8a 0x34c1f4c29904c9 0xf9600583e487d7) (w 0x21618280850655 0xf6a195c34d10a9 0x210a1a6c2f910da 0x652208c6930fb6))) (q (q (w 0x5840c0c1e30302 0x78e05c84d8832b 0x201a00ac0150b91 0x1eb43ab40c5818a) (w 0x106640a84f8882b 0xa7a220c51102b2 0x23fa14fc0910136 0xabc21f4445812a)) (q (w 0x32405d445190c2 0xca61b483288177 0x482222c09d0889 0x9a40ae412185fa) (w 0x1460d2805082bb 0x78a0d2c0b10381 0x59c0b741c18012 0x9540b584fa82df))))))) (q (q (q (q (q (q (w 0xfdc350416b84a6 0x9561fa861884a7 0x1dba134c31d02c9 0x1ed430442c5858a) (w 0x11c61b2834c85fb 0x213433e83650b25 0xc9c2878493115e 0x1ac410a83a90d42)) (q (w 0x164a246c349086a 0x1c042c94495904e 0xa441ad82e0893b 0x13b4285888902ea) (w 0x138c39584e10962 0x153c35a85bd079e 0x195c35482f30562 0x19b4136869706ea))) (q (q (w 0x129e179854e85c3 0xeb435082e10d61 0x19f42f683af0752 0x19f411d85a285c3) (w 0x1a8415886b5079e 0x8542d3423b8752 0x138428588b48973 0x8ec1d7866c897f)) (q (w 0x17b41ba84350d62 0x12fc1ca423b85c2 0xf3c246831304ce 0x10d4358842b0d6a) (w 0x1c3447e42e185f2 0x21b430483410ade 0x164c10c82f90146 0x1b9421586b5052a)))) (q (q (q (w 0xb6c18b439586ea 0xe0c208830504ce 0x164c1ca83db0692 0xbe41708623052a) (w 0x1ac421586b50b9a 0x1a841ba86e5086a 0x129c2f6823b0752 0xa560d587608477)) (q (w 0x8ec10a8057116d 0x127216dc2f30a9e 0xbcc2a780a7015a 0x1a841e7834685c3) (w 0x8ec21a83a70d62 0xd1e21586b5042a 0x4ac17081a7109d 0x19b416d867d05f2))) (q (q (w 0x10ac35a8215068e 0xe241a642db8476 0x122c0e842e1870a 0xb6c37243478faa) (w 0x10542c942db86ea 0x133440380a701a2 0x6bc04a80a30762 0x10ac35a83f90412)) (q (w 0x15c0a883dd034e 0xbcc2a7823b0cda 0xb6c31186e50d2e 0x52e1ba814b06ea) (w 0xe2605380af0929 0x125c0ec872b0815 0xe563e58243014e 0x14401882f70a4d))))) (q (q (q (q (w 0x6140bf81d9006e 0x130430f84cd0246 0xe540f487e10ef6 0x69c0d78151012a) (w 0x1a841e780ed0b26 0x10ac35a812b074e 0xbcc2a7823b0412 0x188c0a587b50dca)) (q (w 0x2172028c37505b6 0x48e22b846109b6 0x4ae05a8351039d 0x52e35088a30cd9) (w 0x222a0bfc7eb0ef5 0x23ac07341cf818e 0x634121420981c2 0x6360d081f90796))) (q (q (w 0xd2c14b865d04e9 0x225a0d6c1ad069e 0x135c42e423b83de 0x171213ac497093e) (w 0x10ea179c1fb066e 0x85411e42f7874a 0xf2e16c837e872b 0xe2071c0b101c5)) (q (w 0xaa4115403985a2 0x1ae15b806a8553 0x92a15bc1770495 0xfe412542d187ee) (w 0x105604a88668817 0x19b41d5875d0d61 0x82c35083511032 0xec378814d0d6a)))) (q (q (q (w 0x6bc1c48137082a 0x2742a780510d16 0x149c17584b28077 0x9243588075079e) (w 0x82c028868b086e 0x122e028868b06a2 0xe9c33680570db9 0xd4017848b0d42)) (q (w 0xd440bf8415003a 0x76435a816700e6 0xec40186eb03aa 0x173402883890d16) (w 0x6bc04e854f0bda 0x35c20a401d8c46 0x223c20a403b8cfa 0x19f417c803b03b2))) (q (q (w 0x7631181af003a 0xee0908115001d 0x4561a882e50535 0x8dc21b86e90d62) (w 0x19b416d868b016a 0x2742a7801d0bda 0x1ac409586b482cf 0xe9c1d5842d0d42)) (q (w 0x2742a785ed02ce 0x3cc00e82db0d16 0x153c00e82db0d16 0x78a00ec09d0bda) (w 0x31c1cf4167873e 0xa6e1fa863082ff 0x1ac2030c061017d 0xfd434a40bf87ee)))))) (q (q (q (q (q (w 0x78a1c4c6b105b7 0x10dc1c4448b811e 0x24c0f143898866 0xfdc336448d813e) (w 0x23c0e781e2892b 0x28c125449d8132 0x14bc17f84f2894f 0x19c3ff81e3036a)) (q (w 0x78a033c0c9039e 0x1c0a0e7c0d7019e 0xbc0ed44d985f2 0x8bc11540318062) (w 0x3a271c0cf0fca 0x92a090c1210dc6 0x2742a744eb8142 0x13d6014877a89e7))) (q (q (w 0x111e47084470dfd 0xfdc27cc0510d15 0x13f6230877889f7 0x13fe04f80930171) (w 0x92a282c30d08a1 0x26c0b5451187a2 0x2f600a80c7017a 0xe7c04d809102d5)) (q (w 0x2f600a80bd05f2 0x2f430a80451011 0x5ae1d383a90c32 0x183228cc0d3073d) (w 0x9543118433023a 0x175402b86210c32 0x184c0b585370752 0x217a08ec617074e)))) (q (q (q (w 0x2e208ec11d0862 0x26404780bb100e 0x7e4240408f835e 0x5ae1fb84ea8177) (w 0x1302293c4390535 0x201c06887dd0fbe 0x2e2260c1af0de2 0x25421584c10146)) (q (w 0xea429382370802 0x4120b5c11d02d6 0x5ac1684105834e 0x14be218805082d7) (w 0x28c0f1416b82d6 0x25421584c10a6b 0x20bc21884390142 0x5ae08e83a902d6))) (q (q (w 0x6bc06280990915 0xfd435840998a9a 0x152611188008983 0x2642f580f30d11) (w 0x15661d380448133 0x26634a80990982 0x21b40b3c1cf02cd 0x1ff2260c3450126)) (q (w 0x157e0e78167036a 0xea434a80990815 0x6b204cc16b023a 0xbe426041ad8412) (w 0x15e61fa85ec8983 0x15c1db45818bc6 0x92c1e88576876f 0x1024167877b01aa))))) (q (q (q (q (w 0x17bc00f886d0e0a 0x175c21185570abe 0x160421982f90982 0xfc41d08316803f) (w 0xea400f43f183b6 0x534396401f823a 0x131a0a6c1670172 0xe8443681db064a)) (q (w 0x1d1418b82cf0abe 0x5ac08e816785f2 0x14442a843a181f6 0x108c22285390a56) (w 0x1d1c2a784330982 0x4741d080c901ae 0x35440384448743 0xc1c04781af0a5a))) (q (q (w 0x21b416788408813 0x92c1fb854f05f2 0x3540aa80990812 0xe8405e852d023a) (w 0x20a411283f08813 0xbfc2af422581aa 0x264204814d829a 0x4741d0852d01aa)) (q (w 0x8940b340bd817a 0x22112c16b023a 0xbe443682cf0686 0xdbc21d414d829a) (w 0x3cc12543a18e8a 0x5540a683a087e3 0x2640b5811d02ce 0xbe41db414d844a)))) (q (q (q (w 0x59e1e8856082ab 0x125421184c10cde 0x552112c62b0b06 0x92c112815585ca) (w 0x73c05e80990146 0xe9c08e814d01aa 0x15240bb4225803e 0x19b21d0c1af0fc2)) (q (w 0xe9c21983f702aa 0x92c04c801f017a 0x5340e782250742 0x19f200fc015023a) (w 0x11407740bd87ee 0x7c1d483f90ce6 0x1142bc40ef874e 0x5362ef85e3074e))) (q (q (w 0xd4437886e1100d 0x5dc04a84f50172 0x5560d783a10a92 0x1cec38383510dd9) (w 0x14e20bbc3a7008a 0xdfc0aa84d50ebe 0x154417283c106a2 0x5dc29f854509e6)) (q (w 0x5561d38045002a 0x31424583a105ed 0x1140aa81af002a 0x1502062c3a7029a) (w 0x53406280f3011e 0xb94179408f8496 0x18c43318567034e 0x55619b8226818b)))))))))) (q (q (q (w 0x284062c3f50189 0x5de0a6842d074e 0x18ec1d3811f0cd9 0x5340bb869709e6) (w 0x92c0478423085a 0x4741d4801f01de 0x1a0200fc09902d6 0x1564345408f87ea)) (q (w 0x157a04cc671011e 0x102c04c82f90146 0x5ac1d4811d0d02 0x7cc37d401f803e) (w 0x7e1d2801e8133 0x1aca077c3f50acd 0xe9c33780570362 0x784377411d8d1a))) (q (q (w 0x6741c082bf0642 0xcdc0f280f7047a 0xf743c681fb0f9a 0x136c47688df023a) (w 0x118423184af093e 0x39c22c845d08be 0x28447d857100ae 0x1ab40e2828b036e)) (w 0x18f434683a70cde 0x96446587c7003e 0x23b 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,152458630924802334858062705820768063848457),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,1966243),(13,8154397717272777048200),(14,1135013221117526140),(15,1892406),(17,108313439436965),(20,17047003262),(24,104465886683271),(28,126457260597391),(29,1013428127752880263),(30,122060220809351),(31,1035941177416278183),(32,59848063818106017361830023),(34,139101644062807),(36,17614238568165740544017971682778382365),(39,16912310325),(40,16913277052),(42,69520835587228885514117270),(44,87421443252359),(45,1080951332012171376),(46,115460348697398782632910958),(48,905311496703254663),(49,936859236700397701),(51,8855405539813670256793),(52,5760867886269935744369493029289988),(53,941346890590560388),(55,725163659088871452),(56,71939277558301698171330695),(57,869299743725363377),(66,619037123143232545581432062086),(67,1017933926739099795),(71,15033409632),(76,4169419059958408093725),(91,68623545472857121149529425114755809284),(92,80273342496881),(93,123617277219031559224901678),(94,138552827101237),(95,138554572144693),(98,60453375233086032133759017),(113,1261048031529345031),(118,4685981961957620916255),(119,10470006812),(121,815204864639705113),(122,102266259734690),(124,436900847076171798),(129,4685896368825488039984),(130,4169292959169311481881),(132,1013428127618293917),(134,2064437),(136,725166961448943632),(138,314470925711950906700723331094),(139,31133418915280303409061913),(140,170982581846078),(141,38387564200847577482453014),(142,9371986444116899135614),(144,8302003219252859027591),(145,154489907322959),(146,1387144422915153961),(147,1052283189273656539128162230280),(149,314470925933356879279032705049),(150,1724948480633790486),(151,1139537711398584407),(154,94569275629700),(159,1612350795918270511),(161,10846928735012546469894),(164,292768063391211537),(165,623991300413729154540505931863),(167,1035923583082487942),(169,7895918079571503816727),(170,37783101313559910500605981),(171,51682885181462),(173,9371765736939972976680),(174,436896997912944662),(177,122113314269304002955452469),(178,1783483730447679532),(179,495223168507026963970325389343),(180,38387564200849226951163935),(182,14362320982),(183,1135012671898640540),(184,4685896380920317272089),(185,108210888628097959395442760),(186,4685981958111276752969),(189,1441321209911746605),(191,1040449725516685447),(192,105016045478050),(193,968374535467376775),(195,8456544320),(197,63478060952964682112478174792340979772),(198,4612140932571649646633),(201,12987016787982040137801),(202,57733181517058012800630920),(210,463910897484767239),(212,1612482187558133839),(214,58491711198744486762382038505126961177),(224,8855419053362740609158),(227,4685968444011913281567),(228,31132238211059700178690070),(229,1396172513696210991),(231,1080982120351064196),(238,4169256917176542240776),(241,131951194325124),(243,968374537145360519),(245,1000293939306801620495058313269),(248,572010484828921881),(254,1148522920622260386),(255,1139514621721690274),(256,309519165997544756919495245870),(257,59485184138905808337738996160338968620),(260,15090697708023262289945),(269,123704857116804),(270,1720444883154198590),(272,869299743725289634),(275,37783101313557161721536541),(276,860288145685758111),(277,8043748802220925706402),(278,981897982156013608),(279,123709756727446),(280,9408974489713611079710),(281,38387564200831634563891248),(282,12987070839973862776861),(285,4611978786491987320854),(287,12987985061900783788040),(290,436899746758729750),(293,1474612),(296,887298196832829572),(297,138553900974133),(298,12214837302),(299,3568500366793346710363913095028888925565558790),(301,463918595274367001),(302,1013428127752904905),(304,114362699792517),(305,968373435820654620),(306,112163609419908),(308,2150116177182228783602249391816713),(309,1612350795918467145),(311,34155733495842075348271145),(313,3800452665380647936007),(314,176480139878479),(315,231451358846998),(317,17046683773),(320,999917328669073543),(323,1035941177416278150),(325,1491011),(326,3579091739246523285552),(327,360328107061878792),(328,15089828501747556081668),(329,86441664383096057816621070),(330,11806488226453558583313),(331,15053020595190753755202),(332,1144037465621373086),(333,12885925952),(335,113810326364294),(336,1135030266232430748),(337,14905541226988472623148),(338,628933990896997336276363714585),(339,1860056472676524126),(340,8043748803320638677191),(343,1261055727171215367),(344,17113776224),(346,8154384229017440518280),(347,869298643609600052),(349,8486470663288422318214),(350,140202431144134),(352,1585320401457192977),(353,1035946125218201747),(354,34155733486834874482630678),(356,9298163434072474353694),(357,139653077254268),(359,118211594543254),(360,1474685),(365,16107151472),(368,123709487857825),(371,571992890830938134),(372,13577312605486161862673),(374,4685981958109330391088),(375,8043721778971679006760),(382,16912908412),(388,16979361888),(389,1540300898059345987),(390,1540282755445891091),(391,1012738319093439244299231444996),(396,999917328065093785),(397,108207052178234428816678950),(398,14647043593583743614985),(401,21104029996757999467943174895263260718),(403,14093884491596093440062),(404,120410952949913),(405,8032705751221024314995693410861085),(407,1010196854899879905402200621122),(419,180757986115227590320183255062),(422,122060556394658),(425,1144031963700273247),(431,105785658223679725256687646),(432,309519165702320283399382966289),(433,1860056472676524094),(440,100617462005910),(441,4685909895569302224958),(444,13208364209364596613161),(452,1581168),(453,139654889193525),(454,1884387),(455,4685968447310448222249),(458,1441221704109490231),(460,17115778072221370549703599503903621145),(461,118209782268051),(463,1040449725516660871),(476,1035949974515990728),(477,279808000370424893023302664236),(478,13577312605488041173069),(479,16979329077),(481,572017630178107414),(482,4685936901222000156713),(483,4685981958109330333737),(484,14905446628856175190060),(485,1585320401457242185),(488,4685909879623765975069),(489,963857191877664902),(490,463918595274121238),(493,122060220416132),(495,12987016795678822875185),(496,2576128492272046993798201755557932),(498,98966516727943),(500,76775054691286655761105028),(501,5152286703870671582341265735344260),(503,124807187701924),(504,436896446344929305),(509,1335320),(511,572017632325910620),(513,9335020885730118615199),(514,1445725305683058743),(517,1474661),(519,8264965591174996852832),(520,38387564200847578019405855),(522,138550612902012),(524,1080969473349263401),(526,1771072099553237975048),(531,139101173956661),(542,594245072100710509292062048272),(543,1787965337157812228),(544,732933046185684404675587416102),(545,1823994134176776196),(546,12147802136),(547,122113314269300151913193513),(548,38387195238940657437827097),(549,3800421130838347137049),(550,115457101755155197662339103),(551,1445717610041311280),(552,119996218165282677155110930),(553,3318029),(554,3350799),(557,3449113),(559,3514649),(560,3547417),(562,3547421),(563,3383583),(564,3547423),(567,3350823),(568,1013430876867149983),(569,2213848006016427655176),(570,7896021707445729148953),(571,3481897),(572,756683909819277361),(573,6198808639032118452264),(574,14610298737421724516418),(575,14905446628856040898589),(576,1842030525603495980),(577,725163654659670032),(578,4685981958111478136924),(580,3547445),(582,16107413638),(584,13577366650332836921392),(585,3547447),(586,138551887462453),(590,8855405539813536039065),(592,3547457),(593,968361891083649159),(594,14499618272979467206722),(595,1089588),(596,3318087),(597,10330568534580795875353),(598,3449161),(599,3481929),(600,3514697),(601,4685968444013859700798),(602,3318111),(603,14942340130748496445506),(604,38387195193896964582727702),(605,756685010740740136),(606,80273342496868),(607,1616862092596879415),(609,227055460081734),(610,3449175),(613,864771401797632064),(614,1134987379439861884),(615,1143994578694602878),(619,3514721),(620,123709488210121),(622,235860210229328),(623,3449191),(624,3481959),(625,68010010372119423368839315),(627,210560839303228),(629,1286196),(631,1927610467087081566),(632,3481969),(633,138550612819992),(635,963850593599782998),(636,16912449632),(637,16912220213),(638,29059375129),(639,10537189489),(640,10200981528),(641,572019282264440880),(642,983027764680769056539849072665),(649,153937466810393),(650,1589827299149684758),(652,1040449725516734599),(659,15100518464),(663,1843324),(666,131953543233670),(669,140202162643094),(670,123155571064928),(677,4169428084752130891798),(682,1134992872366907445),(684,139103724437591),(697,1616862092798517342),(703,122113314206249757130022941),(704,16912810024),(715,14430027923),(719,1724939137335353417),(720,76773873919511505948360854),(728,119860593524836),(730,1010265461698437987236542169117),(732,9371914347487110922366),(734,13208440776058034905161),(736,9297861653862831333392),(739,572010484828676118),(741,1080973868241920017),(743,4685981958111478136905),(749,92369245487144),(756,572017632728301606),(770,7342628397935618048132),(775,122060489285782),(795,4169292959169311350801),(800,4685765761687045406742),(804,8194407950801318875095517500932140),(806,103366241173637),(808,14647012062339038109700),(812,13208440776058034642985),(814,123314603042287727034376258),(815,99517077700648),(820,13245334264205454065726),(828,13577312605487772336145),(841,115457101755155197461012511),(846,314470925933343356385992605713),(851,4169459609949992132625),(853,15680241429890661425200),(855,21103786620225480697445307646606786604),(860,1860034478551121945),(861,2892057),(862,104465887043734),(863,1720444882952577055),(864,3468379737509561810952),(866,1148544913002610895),(867,3383639),(868,2810185),(869,193520556818509),(871,16913006656),(872,139654889193573),(873,34088551653398),(874,122060220588185),(876,1720444884228038718),(879,3383679),(881,1013428127551529110),(882,8322285632),(883,80273342496821),(884,8456732736),(885,7121267469051774681250),(886,17047715966),(887,262470492037476332793191841836),(888,104465887043719),(890,436900847076171846),(891,824246703410585736),(892,176478126587984),(893,4169419059958877954089),(894,1724931989905834064),(898,1139532215585407016),(902,1445725306958438462),(905,16107380848),(906,226505905651792),(907,1441221704109490207),(908,756691058054692904),(909,4058747618660606066710),(910,7933005284632488460420),(911,38386973864503723826798623),(912,122113314206249757130080309),(913,47832917008409),(914,3416373),(915,968389382095757447),(917,3383655),(921,4169401061505099178006),(924,13422796872),(925,16913072200),(926,15089945617330784911409),(927,13422362677),(929,14362001461),(930,14899929238),(931,10201571352),(932,16912678936),(933,138548666081304),(934,1720497661725384759),(935,900799097895395409),(937,1544804498760589406),(938,3579091732649453518896),(939,1441221704109391903),(941,3579091732649990471688),(942,4685981958111276548134),(944,1441221704109449264),(946,194072325898302),(947,572010484359241759),(948,626461136084909589234153734276),(950,3579091739246523301948),(951,1585329197751697481),(952,99135717629532080812924953),(953,13577312605487772540976),(955,1585329197751713809),(957,103366375415972),(958,4169401049959085973529),(960,12101573072442572193860),(962,4169450602750603296816),(963,1589814653826416708),(965,17113776240),(967,1932088225506574404),(971,38386973864503722820165663),(972,14765670469),(973,2629913),(974,21542150166),(975,292768063860973590),(976,819741999438700567),(977,122414069741461539647537158),(978,12214255669),(979,12885426229),(980,11275313192),(981,1855551772463710237),(983,138550679355445),(984,138551350526005),(986,16912449589),(987,76166901937194414023024681),(988,15436062822),(990,9371909852130196578344),(991,436900846270357512),(992,16913317990),(994,14765711556),(995,17047126142),(996,11806425149670295044113),(997,292766964349345814),(998,1441220604597764125),(999,572004985794330655),(1000,15033172021),(1001,328789163828887577),(1003,1720444884228038750),(1004,122113314174702019078856733),(1005,3137895),(1006,1144019871287582878),(1008,103366375415941),(1009,945868635180155013),(1011,14430027926),(1012,900799093062967305),(1014,17046683701),(1017,51682885181459),(1019,38388006967746293204910118),(1020,1720444882482815007),(1021,119687567288493311217205314),(1023,87971199107205),(1026,8855401035659521876039),(1029,100617462079638),(1030,4685968442362645954608),(1032,314470925933343356385992605737),(1036,3800452665382795526166),(1037,16107044917),(1038,23689633814),(1039,1441214007528095785),(1042,1396149973036507155),(1043,869295345343127702),(1045,118210789040263),(1046,1585336894333083677),(1049,80273342496893),(1051,563003285842878486),(1052,100616455241875),(1053,14093884489946423025695),(1054,1148536116574019785),(1055,139102315454665),(1057,1612358493171146822),(1058,981897982156210240),(1059,968389382498754719),(1060,1144034165945630846),(1061,226503757905968),(1062,1396185707164459033),(1064,968387732626989206),(1065,210015244132399),(1066,8032705751221024315005589015511069),(1067,210015244607582),(1068,4685864843627626627097),(1069,14765711493),(1071,16912924726),(1072,153934379556869),(1073,139103322169477),(1074,10920927381589449711621),(1078,14765670533),(1082,4685896368825488072733),(1083,1860056469454905366),(1084,968389382095954055),(1086,292768064666279944),(1087,1265568126448885833),(1089,1589840494832894014),(1090,122408425186410819356295234),(1091,981897982155882520),(1095,118211594215559),(1097,2064451),(1098,1010193228122421061514877747227),(1100,1441187619047546897),(1102,4685981961960171487302),(1103,14899929286),(1104,14899929223),(1105,4685981958111478079561),(1108,139102650998985),(1109,1441220604597878813),(1110,1013428127148531847),(1111,11437553330685716389913),(1114,1720444884026400823),(1116,96768366002309),(1118,1945624865596563518),(1119,38387453493357689371549721),(1120,122113314269304002955452476),(1121,114912388489348),(1122,10469416988),(1123,423386198627786759),(1124,15435874357),(1126,8264843959344669630517),(1128,1589827299619561545),(1129,3800452665382795550745),(1131,572004985794387993),(1132,3800421132487614603289),(1133,810733705035440260),(1134,1585329197751574557),(1135,1585320400316342301),(1136,1441221704109383721),(1137,6711115800),(1138,139646432673816),(1142,1441187617906696221),(1143,53171412006152339592386521244270780445),(1145,1589840495034294366),(1147,27649056790),(1148,2150098845719558013830938960642052),(1149,139646432870424),(1152,12618036868861837647879),(1153,594280739471172763566899650624),(1155,71115989949248703876587916558055432221),(1156,21103644591356310488466182758950354988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743073,get4 s2743073 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743073 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127c02287cd0d69 0x69c00f84ab08be 0x17bc1d3866f0d66 0x8e407588f8823f) (w 0x11dc24f80fd10ca 0x117422f813908ce 0x1a6406f834708ae 0xd242ca80a70426)) (q (w 0x19fc1a68471073e 0x15c402b8025023e 0x8405088fb099e 0x2542f781a70602) (w 0x71414581b70752 0x19bc35685d1003e 0xe94359863d074e 0xfdc1654021823a))) (q (q (w 0x86010824b023a 0x8601084330dd9 0x82012c0f30815 0x11436840218606) (w 0x133a075c69902a2 0x24404d85b9073e 0x20741bd411d85f2 0xcb417c839f014e)) (q (w 0x1f141c1868d0692 0x476010811d0aa2 0xb3c42483430715 0x133c04a80830496) (w 0x17441ed8325023a 0x8601087c505f2 0x8601080a30f8d 0x19fc1d480eb0bdd)))) (q (q (q (w 0x8ea010c3a70042 0x6ac3aa40eb841a 0x1b7c3a68744823b 0x4b420b411f814e) (w 0xc4c18b8349014e 0x10c43a4412d842a 0xfd427c41398a86 0x92a0b5c681029b)) (q (w 0x6761fc8177813a 0x13ea0d8c1390d02 0x4e40bb81b10862 0xd2438f857c8273) (w 0x2440bf82508363 0x5fe17c87c510da 0xfec0bf85590c59 0x6c20f2c63b0752))) (q (q (w 0x9fc16783130186 0x114422862d05f2 0xea400f833b0686 0xe9c31582e5065a) (w 0x1ba40f286390272 0x6c61d2829b0c76 0x21420f2c32502fd 0x27416842258186)) (q (w 0x27604e82fc8473 0x27211dc4330472 0x27611c81b10866 0xdca0d8c36d113d) (w 0x21b41f442bf865a 0x87c15f87c5069a 0xdd400f840d06ae 0x14b417c85310272))))) (q (q (q (q (w 0x14e4219854e857f 0x2742a283f5013a 0xb2e11c8746813b 0x1a5a168c0950495) (w 0xbde16582f38846 0x21dc05382f9059d 0x8942c48757092e 0x69c022867304fe)) (q (w 0x1a5c2f183a50d2a 0x84165801f0752 0xbf62a2809d05ee 0x114339834302fd) (w 0xfec1d486970b62 0xe9c17e85450596 0x29c0f2860e82ff 0x16243ab849710ee))) (q (q (w 0x8400f83fb0652 0x1a540d3817f05ee 0x178c04e8545074a 0x1564339417f8752) (w 0xb2c1d4869702fe 0x69c081417f833a 0xd341a48103842a 0x14cc00f809d07f6)) (q (w 0x1141d2854d0a82 0x5fc165854f0752 0x6c415f409d8042 0xcec1a1888704fe) (w 0xb942a08021013a 0xea402283a50a9a 0x14fc09c82cb0a9e 0x5fc2a7842302fe)))) (q (q (q (w 0xf7a04ec3a70596 0x2d40a941398eca 0x5fe1e0822682a7 0x15aa0cec47b0bd9) (w 0xecc35486a502aa 0x28c1d281e28363 0x1140a641e5812a 0x18ea113c6710d02)) (q (w 0xafe2eb8639018a 0x3163d480c505b5 0x19b422e8057024d 0x31407086970d62) (w 0xafc2c080f3016a 0x3140228474818b 0x99420f8298818b 0x223c28c87c50746))) (q (q (w 0x49e00282f9113e 0x1ea439c811505b5 0x8423a8115816a 0x314219842d003a) (w 0xe941d4809d003e 0x284062c3a9044e 0xd82093c1e5024e 0xac431785210426)) (q (w 0x198434086890b0e 0x3cc2c042278bc2 0x108c0898077044e 0xbc01a8299085a) (w 0xc1c44f83170a32 0x27406e801f018a 0xacc05083a50752 0xfb418282650572)))))) (q (q (q (q (q (w 0x49e0f28005024e 0x312113c4770881 0x2840f28127050a 0x128445580ee818b) (w 0x89a077c2150a1e 0x74416a848f05e2 0xf341d18137006e 0x3bc0b884130692)) (q (w 0x2d414180dd042a 0x1902093c29b006f 0x1e740c541d1834e 0xed425b84e903a2) (w 0x5c4209835906b6 0x714145821501de 0xaac0c5c29b016a 0x1ea40b68127001e))) (q (q (w 0xaac19141278722 0x3c2b6856b07ae 0x5c401b81fb0826 0xa2c14d821501de) (w 0x6742eb41d1838a 0x18b40fd8562833b 0x6740e8c1d103cb 0xfb417d82f9024e)) (q (w 0x15b42b586ae824f 0x7bc209835906b6 0x854077817103f6 0x8c0bc81e50536) (w 0xa2c0f481d107de 0x62c0b64023838a 0x15f2011c3910046 0x115c36f88770d7e)))) (q (q (q (w 0xd403b87e901be 0xb841a480a7005e 0x8c1ed8519073e 0x10e40508127002a) (w 0x10ac1ba84f90042 0x2741d483a50862 0xaac15c88c3003e 0xc143d48265053a)) (q (w 0x28c0f180a1024e 0x10ac27c80210872 0x3141ba83a50862 0xea404e801f012a) (w 0x154a011c3a70496 0x7ec3fc839d00e2 0xa6c14180ef006e 0xf6c0f181e5001e))) (q (q (w 0x5404e801f0146 0xcf419c837509f2 0x1ea404a8383070e 0xdd427c842b0042) (w 0xea41d2833f0682 0x2d4173829a806b 0x841c188a102da 0xcfc1ba84f90856)) (q (w 0x14d401a801f013a 0x70201ac3a5012a 0x10e401a4037801e 0x1c623a8670806b) (w 0x23c00f81150139 0xe9421983a9003a 0x7203bc42d0042 0x1a0421983a907ea))))) (q (q (q (q (w 0x3cc3d440a3806a 0x10cc00e80770146 0x7601a83a9013a 0x8fc3ec8837096d) (w 0x127c26d86b10ada 0x118416281b1095e 0xafc0ae845d08be 0xa2c07980b501ca)) (q (w 0x13e203bc057038a 0x1a042b2862f02fe 0x1cec00f80770d12 0x1e7a03bc581013a) (w 0x175c2f5815b08f2 0x37c43b84568147 0x28c07987e90c5e 0x44c06c802f0036))) (q (q (w 0x8416682d306da 0xb3c362889f014e 0x1c401b82f904fe 0x1dc022833b0686) (w 0xd419680dd012a 0x7141d4809d003a 0xe9c01183a5003e 0x6e12580a10496)) (q (w 0x149200ec013006d 0xcc407c40238b96 0xd5447740358696 0x134446e837f105a) (w 0xde0e2828b092e 0x6a022c88306f5 0xd0c00e407187f2 0x124c42640778676)))) (q (q (q (w 0x47c36940958a1e 0x27400f8215006e 0x29c369403785ca 0xdc2b384ff073e) (w 0xbe41d286950d22 0x6c0db812f0ce6 0x85404e830901ba 0x108c010801f0c62)) (q (w 0xe9c331401f8866 0x6a00fc071003e 0x1c434b401b87ee 0x19ca00dc01f0036) (w 0xeea00fc58906ca 0x861f183e7055a 0x1c5a01bc3f500a1 0xc52028c2190e1a))) (q (q (w 0x132a038c2ff019a 0x21204ec0cd01a6 0x112042c3fd0676 0x77c24084b3112a) (w 0x1284234871701fa 0x71c287819f0346 0xf3c10c8357089a 0x3541e185d4808b)) (q (w 0x179c2ec80450aee 0x178421985d7014e 0x10bc2f583cf0862 0x108c2f7801b0bca) (w 0x28643684ba808b 0x17b204ac0951075 0x92a051c7a90866 0x9e411240c58c9a))))))) (q (q (q (q (q (q (w 0x3be04f871881bf 0xbe43f185970975 0x18c19282ee81e7 0xbc15a406390da) (w 0x1f9c12f80f3060a 0xaf417c883d045a 0x86423c880c81e7 0x3540e7857700c6)) (q (w 0xd243f382f90bae 0xf3c1ee80a3113e 0x6c2f280f30bde 0x17540ad811a80c7) (w 0x29c07985ef00c6 0x227c2f287e70692 0x28c2eb82670036 0x3ce1d5843a80c7))) (q (q (w 0x1e1a07cc6bd0495 0xdb4116411585ca 0x47e3f0824a8237 0x92a093c1310495) (w 0x6dc052412f8386 0x4c6099824a814b 0x92a099c1af0495 0x6fc125415b8376)) (q (w 0x5c60de824a82bb 0x92a0bfc2070495 0x1dec125418b840a 0x68e0ff824a833b) (w 0x92a0d7c80b0495 0x1bc412541bb8cbe 0x6fe2d0824a837b 0x92a0e0c2630495)))) (q (q (q (w 0xdc4125407380e6 0x71e0db88da8387 0xf920e8c4450495 0x13cc12541b7836e) (w 0x79624e824a83bf 0x5ca0ffc4150495 0x32c27b4173879e 0x7bc05d420581a2)) (q (w 0x1b1c22d85048177 0xa8a0f7c4970936 0x11f40f7823d11da 0xcd41988351096e) (w 0xabc3f9843e83df 0x2384430820f02ca 0x9d4091823d11da 0x138a0f7c35103de))) (q (q (w 0x86a103c01109b2 0x81c17c887910b6 0x8bc1548316840f 0x36612e803b01b2) (w 0x86e26c820705f2 0x20c371822f0025 0xfd40ff408389b2 0x13642538769097a)) (q (w 0x227c17c825d115a 0x21b405241ff86ca 0xbe4041821b03fe 0x94406381208107) (w 0x26c04883fb060a 0x48626c82f901ba 0x3640f182f50211 0x20c04f80930076))))) (q (q (q (q (w 0x136410382f90242 0x20e1c486388077 0xce417c825d0039 0xee21a803b067a) (w 0x3661ab821f0eb9 0x8f447088ed1211 0x4863a181768213 0x1852024c3310091)) (q (w 0x8220a9c7a102a6 0x9c426141ff88b6 0xda408d4207869e 0x7404283128237) (w 0x20fc42387270236 0x86e17c8599085e 0x34c06687050141 0xbe444f831706da))) (q (q (w 0x145c0cd80788143 0x1cac27682e90ee6 0x28c2eb83cf1086 0x17aa03cc01b0bca) (w 0xae41598079085e 0x1c1414383050066 0xdb408d85e10bde 0x177417c836506de)) (q (w 0x6c050803904ce 0x11418a40398436 0x155a01cc2f90072 0x175c07781bb07a2) (w 0x1bf434940458146 0xe4022857680f3 0x12ec0e382c2808b 0x218c07781bb0bb6)))) (q (q (q (w 0x10941d840a18036 0x2842f080450bde 0xd5c20840458036 0x178403184230bde) (w 0x114217803b0bd6 0x28c2eb801b0bca 0x1042022c0390aee 0x108c2f585ef00c6)) (q (w 0x175c00d85e5085e 0xd2401c85770146 0xe617c8045007a 0x10bc01c801b0761) (w 0x139c36c40398b02 0x1163d4852e807b 0x1922031c4230b01 0x7dc0f6847f033e))) (q (q (w 0xdfc16e84b71182 0xcc4153849709a2 0x10bc2f58485066a 0x6c2f285d90bce) (w 0x1ef405185d70b02 0x17bc02285e10072 0xfe4275403980c6 0xe601c85570bc6)) (q (w 0x12e2022c35d0821 0x15cc4214063816a 0x218422184468143 0x3360ca81d48147) (w 0x19c4012c0250ce5 0x3be09085410862 0x237c02686510655 0x117c26b80e701c2)))))) (q (q (q (q (q (w 0x6561d680388237 0x9401c40ef81de 0x11720ddc1210a82 0x1f4c07383930d56) (w 0x86e0d380570efa 0x6ee0dd84310ce1 0x9609080250a81 0x161407c811f0409)) (q (w 0x82c10a82190c2a 0x78c06583d2843f 0x5ca112c1bd01f2 0x1294254831f0ede) (w 0xb1c0a1846b08da 0x29c07e80ff031e 0x13c426b81d9077a 0x4dc015846909be))) (q (q (w 0x143c284850b0a1a 0xd4c22684110eba 0x49c11282290b0a 0x4cc0ce811f0ce6) (w 0x16cc32186770c2a 0x19d433d83cf02a2 0x19fc10f81210036 0xf3c08c81cc8057)) (q (w 0x87c00d86750cf6 0x10c4338802b0cfe 0x18b407781bb0846 0xb440f140fd8866) (w 0x4dc13388b90082 0xe5c421819b0a3e 0x128426f8761052a 0x19ec1e7850f0a12)))) (q (q (q (w 0x19d410f83cf0826 0x29c0a9867b0036 0x150401581c501fa 0x108c33f80ef0242) (w 0x19c4219862d0376 0x85401e402b8862 0x1f40358074807b 0x1a7406d851f005e)) (q (w 0x22c10581810332 0xfcc0ea83530226 0x18540a281af040a 0x16cc0ad838d007a) (w 0x18b433f801b0cea 0x4c40f486710242 0x8a401783d28083 0x51411281af019a))) (q (q (w 0xf433a406b82e2 0x18b401581e90036 0x19ec211867f0866 0x64066407581de) (w 0x1d430a814500d6 0x68c0bf804102e2 0x10c401584070316 0x19ec09085b30866)) (q (w 0x1d0c21181bb01de 0xce01987e68057 0xe2011c74f0045 0x1f6c1bc404180be) (w 0x8aa02fc3cf0fae 0x9f417c88a9010a 0x68c0a280cc80d7 0x4c409980c50032))))) (q (q (q (q (w 0x1d61ae81748033 0xfc203ec4310b25 0x73c1614085860e 0x79c00c80b9075e) (w 0x4cc00d80850072 0x1f42c383dd0aea 0x29c47b40198b26 0x160c1d781bf054e)) (q (w 0x16542c388a306a6 0x6c21184310b16 0x164c11b80190b0a 0x6421785908033) (w 0xdac00e40198b26 0xebc01c401d86ce 0x133421781e280fb 0x22e1b68280810b))) (q (q (w 0x1baa05cc01b0771 0x22404340cd8266 0x226175811c810f 0xe206dc3cf01d9) (w 0x19401c40ed824e 0x3be098803880cb 0xe207ec15f0071 0x51c01c4113828a)) (q (w 0xe60b080388233 0x4d208ec151029d 0x5441d8412782a2 0x21641980848263) (w 0x18ca09ac3570f2d 0x51600d85470476 0x10407e88390109 0x9c03640fd80ca)))) (q (q (q (w 0x3c0048084804f 0xb403d40098026 0x234042400f80fe 0x27c04980848027) (w 0x1f9c1678054805b 0x60c009405585f2 0x4e3ff80c901d2 0xf6a036c42103b5)) (q (w 0x32402a407b813e 0x2361fa82b080ff 0xd2418b826700bd 0x17e17c88a101a6) (w 0xc6a0a3c4370261 0x1f5c02e8349026e 0x1761e7872b0dbe 0x53e10c88990a41))) (q (q (w 0x11202cc0590a79 0x20ac042404584da 0x19a442141518c0a 0x1f9c3a282670692) (w 0x174105884a82a7 0x7220adc0d501f2 0x27c042415f834e 0x5c617c82ba82c3)) (q (w 0x472019c02f0065 0x33c1cd81d7032e 0x8e415840cf836a 0x1643e4852082e7) (w 0x11445e85870942 0x7cc10581730d1a 0x25c08c856503b6 0x8ec317853d02ee)))))))) (q (q (q (q (q (q (q (w 0x654344801b0d06 0x114046868c80b3 0x1a2402c80c10b0e 0x6c3418681032a) (w 0x12fa022c23b0c5e 0x23434685bd079e 0x11430b823b0c5e 0x11600d86830cc2)) (q (w 0x1a0402281950d11 0x16608980f4808b 0x1bea022c07d0089 0x18bc0bb8097119a) (w 0xeac34086890476 0x10bc098408d808a 0x23411c868b01eb 0x3e2022c01b008a))) (q (q (w 0x3bc076840f0452 0x6bc0d1408d8b6e 0x16dc046840f033a 0x5d41ae8587094e) (w 0x6c34184230d1a 0x1f433081950d12 0x4a4239408d8fa2 0xa8c11940ef8096)) (q (w 0x12640514113834e 0x494243872508be 0x69c07784430226 0x10403286e68147) (w 0x19607e80e88083 0x70a077c0ed0339 0x3ba07ec11901ae 0x11433840ef8316)))) (q (q (q (w 0x49639e82968227 0x44003800d0109 0x360d58678800f 0x460e981810071) (w 0x188a089c1130a85 0x5dc2a241738462 0x74035889e82ff 0xa00ac0151152)) (q (w 0xcec004400380a6 0x14e04d8084803b 0x1ae05682130da5 0x1620c0c0d50a59) (w 0x75c0ed81790366 0x5e6064818080b3 0x60603e84230cdd 0x60e250848902f5))) (q (q (w 0xd5416c83d90965 0x136c27281a88317 0x99c2568780832f 0x34c1bf831709a6) (w 0x108c337829905ca 0x99412c834906ea 0xbe41a6886d0f8a 0xa240c04199800e)) (q (w 0x76c29b41818332 0x34c0a9820b042a 0x103417c888f0532 0xdd4132801b0a8e) (w 0xb9408a837e8333 0x4540508664822b 0xa64069831704ce 0xd2417c801b06ea))))) (q (q (q (q (w 0x1f9a0d4c40d04b2 0xdfc13384db09fa 0x99208ac2e5022a 0x206c0c0807d0352) (w 0xd343e2886d005a 0x1c196819505f2 0x114c04080688303 0x60c0b180e10f46)) (q (w 0x134250846108ca 0xdfc3df84db008e 0x11e17281f30c6e 0x82c10a807f0ab5) (w 0x1f437380c702a6 0x1a600d85690122 0x21e004838d010d 0x2940b882cf1152))) (q (q (w 0x6a617c81c7036e 0x1a62b880690ad9 0x6ae0f984050729 0x1fc03487ed0f4a) (w 0x31c14c80e90202 0x1f402086e704ca 0x108c0ca81a90122 0xd343e2886d0692)) (q (w 0xcb40c0801b05f2 0x1b2034c00706ea 0x1a4086406d839e 0x82c02c82a280d3) (w 0x1c9c3734059800e 0xbe42ad857b0126 0x15a404b854680ff 0x40600d88c881d3)))) (q (q (q (w 0x198a0c0c4230fd9 0x6ce1fc88e30436 0x5a40d9887900fd 0x206c17c81a7078e) (w 0x3c417c886d091a 0x1fe19687b50302 0x1fc35885550f6d 0x6ce00d81308303)) (q (w 0x1b9c06387e704fa 0xcb417c886d0122 0x6c17c886d0352 0x1a403f8181065a) (w 0x4a034c10107ee 0x10bc34b40138192 0xfe41fb806900ff 0xbe443681a880d3))) (q (q (w 0xfe403f40c78036 0x1a41df407f87ee 0x1f5a034c06909f6 0x125c0a741818a0e) (w 0x4c02e806f021e 0x3c41e386170192 0x6c00580ce8027 0xb3c12f80868017)) (q (w 0x6dc0e380a502e2 0x6c17c87c510da 0xe1402084a280df 0xd344368091010a) (w 0x13ba020c00705f2 0x2743f382670f1e 0xa2417282650532 0x18bc12c8349081a)))))) (q (q (q (q (q (w 0x183404a857c810f 0x21c31588790e4e 0x14e431c8633079e 0x1f141a6801b0c5e) (w 0x1c19682f910da 0xcb4063802d0866 0x4c2043c07f00d2 0xbe4246801b10f2)) (q (w 0xfe402f8588813b 0x23241e7885f012a 0x123400d809d017e 0x21c3a5832d00de) (w 0x17e04384fb00fe 0x13bc25887810929 0x27408a8664813b 0x20e3a5801b0106))) (q (q (w 0x20c34180a10d11 0xa6406987e704ce 0x123402f807d04ca 0x21b4037834904b2) (w 0xcb417c834d0f8a 0x21c206801b00d2 0x18f202fc00700fe 0x1fe03484270846)) (q (w 0x1ec4041c42d0dd9 0x10e402f806900fe 0x1fe003834c80bf 0x17e034805f0f4d) (w 0x17c043c23b0f4d 0x4fc101405f80d2 0x276479837c80d3 0x1c82052c2e30ddd)))) (q (q (q (w 0x2a402684430792 0x9140c180e701c6 0x136c23084a105ca 0x20413440a98ede) (w 0x914073818903c2 0x8f40bd80f70486 0x237c1f0408183e6 0x136c0bd823d06f6)) (q (w 0x117c2308725093e 0x582063c1f308b2 0x24e17c809310f2 0x7f2067c007056d) (w 0x1c0d140f7800e 0x4560038220821f 0xf6a0a7c0070451 0x1c14f4161800e))) (q (q (w 0x33600380cc82f7 0x1c720c1c0070805 0x1c03d4189800e 0x546003815080f7) (w 0xf2003c0070021 0x13b4006401183e6 0x1e2006c3cf00ba 0x1194040403d86ae)) (q (w 0x214c0ac40798912 0x6c12940818276 0xd243eb80828277 0x134405386df0e8a) (w 0xb94219876f048a 0x10cc09d8433017e 0x20e219874b00be 0x99c03b87990f01))))) (q (q (q (q (w 0x29c25687e7059e 0xb943b7824509a6 0x4ee40d805f05f2 0x20c09d83750875) (w 0x27c0cc83048277 0x1534016834500f6 0x5e4167407b85f2 0x1bc00880770a6e)) (q (w 0x151c17c807b0a56 0x14e401e801b0a9a 0x15342a882e50106 0x17c00d813b0a8e) (w 0x108c03dc13b0e96 0xa2c05487ae8107 0x2a6216807a813f 0x27c01f800500d9))) (q (q (w 0x1f9c29d874502e2 0xb9400d8245014e 0x17c05486cf009e 0x20c05f808300f6) (w 0x14041874a800b 0xb40698152800b 0x85400885830ac2 0x6c33283cf012a)) (q (w 0x46219862b0cd6 0x6c0a9820b00a9 0x13fc0b38582807f 0x199401f80d701aa) (w 0xfe219862b0036 0x19ac01f80110c25 0x19bc39d80050a7e 0x108c24a4011800a)))) (q (q (q (w 0x210a002c0050022 0xbe40968267097e 0x141df4011879e 0x20ea002c00509f6) (w 0x210c2be84e10a16 0x227c3a282670186 0x27201fc3cf0476 0x183401f804f8692)) (q (w 0x13c3a2403f8476 0xf4008857a809f 0x13c06180c9007e 0x4043f6881b05ca) (w 0x463e8800500be 0x4401fc4230219 0x22840bd80b88023 0x1400880410706))) (q (q (w 0xfdc16440058e7e 0x1061e387ec8023 0xe52002c1b30009 0xf442c8404f83e6) (w 0x1dc03740558ada 0xbe4393884709fe 0x1b603e800480bf 0xfe434b84330c61)) (q (w 0x227203bc3f700df 0xc5c18a82670692 0xec346407b879e 0x206c1e388c88107) (w 0x15ea04ac01b0fda 0x69c311816900be 0x6c310861b07ee 0x162402f8696813b))))))) (q (q (q (q (q (q (w 0x17c27f8552813f 0x2a4049856e8153 0x27c04c82f910f2 0x4040d3816907ee) (w 0x15204fc095013a 0xbe443c8183005a 0x27404f80bf000a 0x1dc002806d012a)) (q (w 0x264049857080ab 0x15435986250d32 0x140368077012a 0x1a0c06d858680ab) (w 0x15400d803b00be 0x13ec002806d00ee 0xec344405f80aa 0x20c02a800500be))) (q (q (w 0x43202ac00500aa 0x1560028055002a 0x17e28d84190cf1 0x188a036c3570205) (w 0x1de02082551152 0x30c2b8800d0221 0x60c0084083820e 0x90c24b805d0daa)) (q (w 0x1dc033808303e6 0x30c06f83290012 0x1f408081a701f6 0x5a42bd4009810e) (w 0x1743f640118c4a 0x1760d38243092e 0x3240b4800d0905 0x19c02e81f30fda)))) (q (q (q (w 0x69c00480110192 0x21c03e81010082 0x10401d86168013 0x2403e80870202) (w 0x1592006c00500aa 0x13e4218868d0026 0x32402e81f503e6 0x21c03e8009001a)) (q (w 0x206c00280550202 0x16086842f007e 0x262c583d10ad1 0xa443fd88d10b69) (w 0x2ac147804d063a 0x9b417283d5066a 0x81c16e8714801b 0x4e22782428023))) (q (q (w 0x39c18e88d110a9 0xf54055835110fe 0xfe37c804e8077 0x14a020c3510355) (w 0xcdc37a404d8122 0x15c44518560809f 0x1472029c56d0ad2 0x148c29485211146)) (q (w 0x14fa02ac51f0a4a 0x186a02ec54d1146 0x6ac30e86130076 0x14da033c3510516) (w 0x19e48180670082 0x1a8c337825b0c49 0x19e02980670aa2 0x1a0c031c0630c2d))))) (q (q (q (q (w 0x44c330868d0c5e 0x6c002802b00ce 0x17602e854680cf 0x31c3b687a300b1) (w 0x1a7c1378047066a 0x7cc00d864f0d36 0x194c352803a808f 0x2ac05380471146)) (q (w 0xee1a881570166 0x39c2da8017061d 0x1c9422b84d10372 0x7cc0c08753054e) (w 0x19ac1a881570156 0xec31f86670cca 0x6c481805d0036 0x12842308078802f))) (q (q (w 0xb94006838109b6 0x1ab4359866f0c7a 0x5c2a886a30cb6 0x7cc082808c801b) (w 0x3403340178c5e 0xac00d80530866 0x5c033400d800a 0x1a2433085650866)) (q (w 0x14015800d0226 0xfdc0a586b0801b 0xe2c00280bd0036 0x152006c00d09f6) (w 0x228c004810b0112 0x8ec48181f306a2 0x484022801b00a6 0xb0200bc00d000a)))) (q (q (q (w 0x1644085805511a2 0xf441a880170d3e 0x114029823b1206 0x6c002800d0242) (w 0x42c3538054802f 0x19943358583079e 0xd4448183d1002e 0x6c02280530476)) (q (w 0x1fb4002800d0242 0x3041378064802f 0xb94004803f0c36 0x4841a8801b1146) (w 0x1d6a004c1f3000a 0x1bdc02d80430046 0x20142c880410c42 0x240c1e880090d3e))) (q (q (w 0x48411d801b06a2 0x6c02987ed000a 0x18f2004c0050242 0x10409040239206) (w 0x82c408403b800a 0x1bdc02680650062 0x160c01d86130182 0x19ac337835107a2)) (q (w 0x8c0f980090cca 0x1409080530476 0x3409080450036 0x4342118005002e) (w 0x3600287428013 0x115c26882090b69 0xd443eb868e802f 0x207c24b86df0d32)))))) (q (q (q (q (q (w 0x1f40f9801b07f2 0xbca011c06f1036 0x34004802307f2 0x4a40ee400987ee) (w 0x28c0f584430096 0xd442e387f30166 0x1f4400488c4801b 0x19f2004c3f70a5e)) (q (w 0xc343d140238056 0x128423086c702c6 0x231c1bf84db09a2 0x1a8a018c2e506a2) (w 0x1a6c32780310846 0x1f433240318036 0x1a84074801b0062 0xc6078801b0d06))) (q (q (w 0x18a01dc8a30e7d 0xc401d8661011a 0x14011806f0fda 0x1f43da84230012) (w 0x3c421188e48077 0x2404b853e807f 0x228c01f40418076 0xfc03e8040807f)) (q (w 0x44c00480230062 0xc603780050076 0xec01880970a9d 0x1d4c18540318012) (w 0x69c1a88503001a 0x8c08084230fda 0x1ed40378031000a 0x25c28040058fa2)))) (q (q (q (w 0x14bc40d80050012 0x260688084800b 0x1a8a002c3f70009 0x8ec296400d854a) (w 0x10bc27c40318afa 0xc2c36487708077 0x167c42b403f849a 0x10bc0024041876a)) (q (w 0x1f429f4005821a 0x714145811a8087 0x22141e584b6808f 0x7202ac8df105a) (w 0xccc197401d8686 0x15423f810880b3 0x176002817680b7 0x19aa031c00509d5))) (q (q (w 0x237c02d4065832a 0x136c0cb8081105a 0x118436f8477093e 0x16e22b845d08be) (w 0x91422f8335120d 0x18e2033c0b50a26 0x39c053805b104e 0x4cc27580530d82)) (q (w 0xfc02086210b22 0x5d413688d9022e 0x15c00d8289081a 0x1efa01fc00506a2) (w 0xd4401f869f05ca 0x18ba01fc0570036 0x7ec1e240419206 0x16e00282d080a7))))) (q (q (q (q (w 0x82037c5150469 0x13b440f837b03f2 0x4f435c849709a2 0x57c1088201034e) (w 0x4a010c0b50a96 0x4e1bb80590176 0x129a02cc005025d 0x140994077800a)) (q (w 0x206002815c80f3 0x3e2041c0050339 0x1408f4087800a 0x24600280ce8113) (w 0x6ba049c005021d 0x141f84095800a 0x26600281bc812f 0x70204ec0050189))) (q (q (w 0x14039409f800a 0x28e00288fa80e7 0x332054c00503a1 0x140ef40ab800a) (w 0x2ee00281e48167 0x6205ec0050449 0x140764019800a 0x30600280ee817f)) (q (w 0x3f2061c00502b5 0x140bf40c5800a 0x136030804c800b 0x472030c20b0131) (w 0x11c24f40c782de 0x39400086508193 0x11fc00181650f46 0x124c230882510a6)))) (q (q (q (w 0x8f40f6876102fa 0x214c23f4001842a 0x1d8400084db00aa 0x1432000c215047a) (w 0x212000c001008e 0x212001c05b013a 0x314023c05b00ee 0x67c0a08256813b)) (q (w 0xbb42f4849708ae 0x31610a83cf06c6 0x15fc12b86bb00a9 0x134c0588276819b) (w 0x15fc0cf8055019a 0x15610a80c90ec2 0x2c633983f50045 0x764066c119008d))) (q (q (w 0x10340ca843a819f 0x11a4149858281ab 0x143c0698355058e 0x210c45a804700d2) (w 0xb9c25f81f703da 0x8541e78153014e 0x199c03286650ac2 0x1f400d853f0c26)) (q (w 0x196015806300ba 0x1f1403f83eb0151 0x14b2034c2f910da 0x7401e80470116) (w 0x54c1728069065a 0x6c20685470a9a 0xf603e805d032a 0x1a942b680c90001))))))))) (q (q (q (q (q (q (q (w 0x99414c80d302a6 0x21b43e2807f008e 0x85403e82f9081a 0x163402a85908003) (w 0x11c04582cf013e 0x654196801d026a 0x1542b4401d85f2 0x74000869b0d3e)) (q (w 0x65400d8215007a 0x2284023400180c6 0x18842e7861a803b 0x65400d80650002) (w 0xac00e83490516 0x18ac2e786388003 0x741a480010c66 0x65400d809d00fa))) (q (q (w 0x185a000c0d50056 0x1a14323809d018a 0x1f4330801b0d06 0x15942a181950d12) (w 0x4317805d00c6 0x2e2000c0d50056 0x1ea015c07f0542 0x11c132829901a6)) (q (w 0xbe4206886d0f8a 0x23cc0c9403d8056 0xac1a4803d065a 0x1f400d873b0f82) (w 0x5ac03180010712 0x605880010866 0x14da015c40d01e5 0x2cc2a3852b00a6)))) (q (q (q (w 0x153201ec0970a72 0xac02e842f012e 0x14fa029c3890002 0x4029809700ba) (w 0x15603b815080a7 0x6c02e803d00f2 0x18c07a805b0002 0x14c14480010036)) (q (w 0x6c0298289028e 0x1f74093403d8002 0x196053809480a7 0x2e03c800b00a9) (w 0x1a041fa842f0d15 0x151a01ec03d0d12 0x14da02ac539078e 0x42c02f40698016))) (q (q (w 0x364395857d09da 0xf3c09e838f0cb2 0x26c0c4405f87ba 0x162c1a4831900e2) (w 0x17c0a2806d0206 0x6c02a81310176 0x174034406d87ba 0x25c000803d00da)) (q (w 0xfd405940698002 0x1a404b80050866 0x30c2c340058002 0x69c1e3861701b6) (w 0x14341803d0002 0x10cc0a6403d8036 0x14340803d0c5e 0x19c40128000800b))))) (q (q (q (q (w 0x1c4c2a64001800a 0x11243504005832a 0x112431c40258c76 0x14012842f0d3e) (w 0x3fa012c01b0002 0xa5c2348455004e 0x172c16f81910992 0x206438d8311006a)) (q (w 0x29c1cc818b0b22 0x7540ec820b029e 0x3042b6866b100a 0x18c03c807d019a) (w 0x1a9434f86b10c42 0x6c1a881950ca6 0x41838025000a 0x1420080d4800b))) (q (q (w 0x198c136804e800b 0x961fa868f0ace 0x9e365845108f9 0x6840fb81ef0519) (w 0x874013403d86a2 0x9d436f845b09ae 0x238424b849b093e 0xd443f9887502ca)) (q (w 0x10bc2a64027807a 0x10f2027c0b300ba 0x136c3df821d0d96 0x1184091804b0dbe) (w 0x524228843f08ae 0x1dc05e820b004e 0x112413987f30c42 0x1a9434f80630ada)))) (q (q (q (w 0xc1c14483ab0ca6 0x1a606e801b06a2 0xd4435088d30cd9 0xfc335406d8036) (w 0x13c034806d085e 0x18ea002c0050002 0x160028639085e 0x92015c4010055)) (q (w 0x4015806306a2 0x161c480050036 0x9606680c10155 0xd4442c8139117d) (w 0xae10a80050002 0x50c28484c51201 0xc201fc75d064e 0x4f402f80d9009a))) (q (q (w 0xc608186330082 0x228c021c05d0085 0x151a026c0050002 0x6c026804f80ba) (w 0x10603e8040809b 0xf74000804d0056 0x152026c01b000a 0xf7400083510062)) (q (w 0xc6026801b000a 0xc4015812b0c65 0x6c0028001009a 0x10c451804e8057) (w 0x34402940318036 0x4dc0f481d90106 0x2f4105875d1022 0x151c03c8077008e)))))) (q (q (q (q (q (w 0x103402e85390a6e 0xc400d8351060e 0x63c07f403187ba 0x11bc287803f08d2) (w 0x16d43ae83270032 0x1344105814f014e 0x30415381d503b2 0x199c2b08079019a)) (q (w 0x228c031807d0c26 0xfe1a880a1049e 0x10600d80410001 0xb940a787670031) (w 0x334060866503aa 0x6c30d807d00f2 0x103421d8041007e 0x14015803107ba))) (q (q (w 0x1241ff40198002 0x11a01ec351007a 0xf42ad803f8132 0x20341058217041e) (w 0x18c1a881a70a06 0x15741538016807b 0x284127803d0c6a 0x18c1a883cf0022)) (q (w 0x9043cd84508023 0x1dc05e820b004e 0x193c2b481a70fe6 0x44319861b0d36) (w 0x37400d8351060e 0x6401883dd00c6 0x4600280010056 0xf7400884010875)))) (q (q (q (w 0x2ca008c40d000a 0x1f433640178866 0x9e21988a30033 0x9c03e87330cc9) (w 0x5c00d8351016a 0x1f40128612804f 0x9430d40198032 0x9c00c88a30d42)) (q (w 0x4400280010036 0x440f880168033 0x61400740178002 0x91c08a82490106) (w 0x16c042809900e6 0xdec2e082d704c2 0x99c268877706fe 0x28403182a70262))) (q (q (w 0xf741a886a10c46 0x6400b84330036 0x3e00880050002 0x18c15387ab0acd) (w 0x6c1fa83510d1e 0x160028001001e 0x418388d70225 0x1401d400f800a)) (q (w 0xbb2008c0050d12 0x11403b80bd0416 0x185c04681a707ba 0x1a2c00d8683001e) (w 0x140088001060e 0x33a000c0050dca 0xfd4000400f80f2 0x1a52000c0050d02))))) (q (q (q (q (w 0xda002c001086a 0x1600080050862 0x2640ea80c70005 0x2001c0790036) (w 0x38c12b40118872 0x662978000802f 0x159c34781fb00a1 0x6c03183f5000a)) (q (w 0x29c17340258032 0x7c2b3874503f6 0xfd400080630c32 0x27200fc0250032) (w 0x8c005c01f0016 0x149c005867307ea 0x1512005c0190002 0x143c249805d115e))) (q (q (w 0x6c10a868f0db2 0x7e00580050c32 0x7a012c4310001 0xdd401284f907ea) (w 0xa6c00c401f8002 0x60008439003e 0x1a3c33180750b11 0xfd400d800b000a)) (q (w 0x2200fc01900fa 0x403b800f00b6 0xb40b74009803e 0x162406580850112) (w 0x75409b811d0fee 0xbb410580870132 0x8dc200801b00f2 0x2400281a70f9e)))) (q (q (q (w 0x1ee400080190016 0xa6a000c0190036 0x600c80010022 0x136c3b7835f06fd) (w 0x4fc135825708c2 0x42bf84b505ca 0x11840e58016800b 0x69400284e50926)) (q (w 0x23bc1718066800b 0x2fc00380828013 0x7640ea802f01ee 0x2e03c80470232) (w 0x1f2a008c0b51039 0xb74240812503ee 0x834008837f0b6a 0x2d401a87230422))) (q (q (w 0xd3c0334017866a 0x2d401a801706ee 0x2140178006802f 0x1e03c805b00b2) (w 0x1d2200cc0010145 0x6400fc05d0846 0x7426e849e804b 0x1ab4145867f000a)) (q (w 0x18c2b8806b05ca 0x10c4346801b0d46 0x1600080250c4a 0x7605a80170489) (w 0x65435982e5000a 0x1a342b8807d0cde 0xa2c35a843100c6 0x43568625004a))))))) (q (q (q (q (q (w 0x16000869907ea 0x1403e84230cd9 0x58403582c8804f 0xae000862300ee) (w 0x8c031801d0add 0xa2c31186a90056 0x108c012878b05ca 0x141588027000a)) (q (w 0x7403e8738803b 0x2b424885888047 0x13c401c80e10336 0x136c26a808108c2) (w 0xdbc20d837f07e6 0x58444780330692 0xe3417c804700ee 0x7416d82e50036))) (q (q (w 0x8c0128005032a 0x9c0b6801c804f 0xae1fa801c804f 0xac347806f0acd) (w 0x2d4011801d0036 0xb6c0138063004a 0x7412a801d032a 0x8c215808e8047)) (q (w 0xfa002c01d000a 0xa40078077000e 0x140058001000a 0xfd400086e9000b) (w 0x1ad2002c0050c62 0xfd400080050866 0x12003c0010d32 0x1aca002c007085a)))) (q (q (q (w 0x1e000866f0756 0x10a4335400b8f16 0x3c1d582da801f 0x32003c0070016) (w 0xa2400c80970036 0x1400086250d1a 0x11c030887c8017 0x154402b808303d2)) (q (w 0x36002800100ba 0x24402382230131 0x2c006863d0106 0x10a400080070052) (w 0x1c14481b28017 0x10d4003c0050016 0x2c21586b28017 0x126a003c001000e))) (q (q (w 0xe04004865d03fe 0x15c400b80350022 0x1a8c2a586ad00c6 0x1404b80b50036) (w 0x1a3431280190002 0x2e000828b000e 0x237405b400d803e 0xd40048011092e)) (q (w 0xa2c35480630ade 0x25c05a854b027a 0x10740258423000a 0x2d40d3813d0896) (w 0x1a82004c005012e 0x2600d80090846 0x4c0c680a50f09 0x55403181b10ace))))) (q (q (q (q (w 0x72401082110402 0xa2c0d383dd0a96 0x2d441b80eb0802 0x15a2007c005012e) (w 0x1a3c1e0815500c6 0x2c004801b001e 0x26002800d000e 0x7a404980650f95)) (q (w 0xa400580830876 0x1c0d3823707ba 0x2e0028001004a 0x198433880150d15) (w 0x188a006c005012e 0x1e7a007c68b0012 0xc1058173015e 0x8dc00781c500c6))) (q (q (w 0xf74005800d034e 0x108c0028025000e 0x2412a400b8016 0x26005808f0016) (w 0x116c26b88930359 0x82c120849b093e 0x25c03181b10006 0x940d3823707ba)) (q (w 0x24003800b0802 0xe005808f000a 0x10ac13d40098a5e 0xe00080090006) (w 0xc14483dd0365 0x18c2001c005000e 0x160008003030e 0xfd400080030dd1)))) (w 0x12000c0010d32 0x1085a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h58 h59 h64 h74 h92 h106 h108 h114 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u128 := (R u124 (R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123) 124)
  have u116 := (R u124 (R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s2743073 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1537,Z3158,Z4043⟩,⟨(R u1 Z417 1),Z1809,Z3525,(R Z4133 u114 114)⟩,⟨Z760,(R u106 (R u74 Z2152 74) 106),Z3875,Z760⟩,⟨(R u85 Z1104 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3968,(R u85 Z1104 85)⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1580,(R u128 Z3247 128),Z4061⟩,⟨(R u106 (R u74 Z504 74) 106),(R u101 Z1895 101),Z3619,Z4152⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z2291 37),Z3909,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1193,(R u116 Z2630 116),Z3986,Z1193⟩⟩,⟨⟨Z139,(R (R (R Z1631 u16 16) u28 28) u64 64),Z3322,Z4080⟩,⟨Z544,(R u37 Z1961 37),Z3689,Z544⟩,⟨Z956,(R u106 Z2368 106),Z3930,Z956⟩,⟨(R u74 Z1331 74),Z2764,Z4006,(R u74 Z1331 74)⟩⟩,⟨⟨Z176,(R u106 Z1753 106),Z3439,Z4105⟩,⟨(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44),Z2023,Z3789,(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44)⟩,⟨(R Z1036 u92 92),Z2409,Z3949,(R Z1036 u92 92)⟩,⟨(R u21 Z1461 21),(R (R Z2880 u52 52) u64 64),Z4025,(R u21 Z1461 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1550,(R u128 Z3200 128),Z4048⟩,⟨(R u74 (R u65 Z441 65) 74),Z1818,Z3570,Z4137⟩,⟨Z807,Z2188,Z3883,Z807⟩,⟨(R u21 Z1131 21),(R u128 Z2477 128),(R Z3973 u114 114),(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1591,(R u128 (R u124 Z3295 124) 128),Z4066⟩,⟨Z515,(R u101 (R Z1904 u69 69) 101),Z3649,Z4158⟩,⟨Z897,(R u101 Z2316 101),Z3917,Z897⟩,⟨Z1201,(R u124 (R u116 Z2682 116) 124),Z3991,Z1201⟩⟩,⟨⟨Z151,(R u128 Z1642 128),Z3333,Z4086⟩,⟨Z548,(R u37 Z1972 37),Z3724,Z548⟩,⟨Z971,Z2382,Z3934,Z971⟩,⟨(R (R Z1362 u25 25) u28 28),Z2768,Z4010,(R (R Z1362 u25 25) u28 28)⟩⟩,⟨⟨(R Z270 u5 5),Z1770,Z3467,Z4109⟩,⟨(R (R Z616 u92 92) u108 108),Z2030,Z3824,(R (R Z616 u92 92) u108 108)⟩,⟨(R u85 Z1061 85),Z2421,Z3954,(R u85 Z1061 85)⟩,⟨Z1500,(R u128 (R u116 Z2902 116) 128),Z4029,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1558,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4052⟩,⟨(R u106 (R u74 Z489 74) 106),(R (R Z1844 u44 44) u52 52),Z3578,(R Z4142 u114 114)⟩,⟨Z816,(R (R Z2195 u44 44) u59 59),Z3895,Z816⟩,⟨(R u21 Z1142 21),Z2594,Z3977,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1598,(R u128 (R u124 Z3302 124) 128),(R Z4071 u114 114)⟩,⟨Z520,(R u37 Z1913 37),Z3658,Z4163⟩,⟨Z920,Z2333,Z3921,Z920⟩,⟨(R u121 Z1268 121),(R u116 (R Z2696 u114 114) 116),Z3997,(R u121 Z1268 121)⟩⟩,⟨⟨Z158,(R u101 (R u65 Z1692 65) 101),Z3341,Z4090⟩,⟨Z555,(R u101 Z1997 101),Z3758,Z555⟩,⟨Z989,Z2388,Z3939,Z989⟩,⟨(R (R Z1366 u28 28) u59 59),Z2812,Z4016,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨Z344,Z1782,Z3508,Z4124⟩,⟨Z671,Z2046,Z3829,Z671⟩,⟨(R u85 Z1068 85),Z2429,Z3960,(R u85 Z1068 85)⟩,⟨Z1511,(R u121 Z2944 121),Z4034,Z1511⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z1563,(R (R Z3237 u59 59) u61 61),(R Z4057 u114 114)⟩,⟨(R u74 Z499 74),(R u101 Z1889 101),Z3615,(R Z4147 u114 114)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2221 u108 108) u123 123),Z3901,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1169 85),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3982,(R u85 Z1169 85)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1627 u16 16) u28 28),(R u128 (R u124 Z3309 124) 128),Z4075⟩,⟨Z539,(R u101 Z1938 101),Z3665,Z539⟩,⟨Z941,(R u106 Z2356 106),Z3925,Z941⟩,⟨(R (R (R Z1309 u10 10) u25 25) u28 28),(R u101 (R u85 Z2742 85) 101),(R Z4001 u114 114),(R (R (R Z1309 u10 10) u25 25) u28 28)⟩⟩,⟨⟨Z172,Z1712,Z3433,Z4100⟩,⟨Z559,Z2016,Z3763,Z559⟩,⟨(R (R Z1014 u28 28) u52 52),Z2394,Z3944,(R (R Z1014 u28 28) u52 52)⟩,⟨(R (R Z1391 u92 92) u123 123),Z2823,Z4020,(R (R Z1391 u92 92) u123 123)⟩⟩,⟨⟨Z402,Z1796,Z3514,Z4128⟩,⟨(R u74 Z715 74),(R u121 (R u106 Z2093 106) 121),Z3861,(R u74 Z715 74)⟩,⟨Z1076,(R (R Z2456 u44 44) u64 64),Z3964,Z1076⟩,⟨Z1515,(R u58 (R u57 Z2955 57) 58),Z4038,Z1515⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1539,(R (R Z3182 u61 61) u64 64),Z4044⟩,⟨(R u74 (R u65 Z434 65) 74),Z1810,Z3546,Z4134⟩,⟨Z775,(R u106 (R u74 Z2161 74) 106),Z3880,Z775⟩,⟨(R u85 Z1105 85),(R u128 Z2464 128),Z3969,(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1584,(R u128 (R u124 Z3291 124) 128),Z4063⟩,⟨(R u106 (R u74 Z505 74) 106),(R u101 Z1896 101),Z3620,Z4153⟩,⟨Z883,(R (R Z2299 u41 41) u61 61),Z3911,Z883⟩,⟨Z1197,(R Z2646 u123 123),Z3987,Z1197⟩⟩,⟨⟨Z141,(R (R (R Z1632 u16 16) u28 28) u64 64),Z3325,Z4083⟩,⟨Z545,(R u37 Z1969 37),Z3716,Z545⟩,⟨Z957,(R u106 Z2372 106),Z3931,Z957⟩,⟨(R (R Z1336 u92 92) u122 122),Z2765,Z4007,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z180,(R u106 Z1756 106),Z3452,(R Z4106 u114 114)⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z2025,Z3791,(R (R (R Z589 u10 10) u28 28) u44 44)⟩,⟨(R u21 Z1044 21),Z2413,Z3951,(R u21 Z1044 21)⟩,⟨(R u85 Z1475 85),(R (R Z2881 u52 52) u64 64),(R Z4026 u114 114),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1553,(R Z3209 u122 122),Z4049⟩,⟨(R u65 Z447 65),(R (R Z1839 u44 44) u52 52),Z3572,Z4139⟩,⟨Z808,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3884,Z808⟩,⟨(R u21 Z1133 21),(R Z2483 u108 108),Z3974,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1592,(R u128 (R u124 Z3296 124) 128),Z4067⟩,⟨Z516,Z1905,Z3652,Z4159⟩,⟨Z898,Z2325,Z3918,Z898⟩,⟨Z1202,(R u124 (R u116 Z2690 116) 124),Z3992,Z1202⟩⟩,⟨⟨Z155,Z1659,Z3335,(R Z4087 u114 114)⟩,⟨Z550,Z1983,Z3733,Z550⟩,⟨Z980,Z2383,Z3935,Z980⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z2771,Z4013,(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R Z298 u69 69),Z1771,Z3500,Z4110⟩,⟨Z619,Z2031,Z3825,Z619⟩,⟨(R u85 Z1062 85),Z2425,Z3955,(R u85 Z1062 85)⟩,⟨Z1501,(R u128 (R u116 Z2903 116) 128),Z4030,Z1501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1559,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4053⟩,⟨(R u106 (R u74 Z492 74) 106),(R u116 Z1847 116),Z3579,(R Z4143 u114 114)⟩,⟨Z826,(R (R Z2217 u108 108) u123 123),Z3896,Z826⟩,⟨(R u21 Z1144 21),Z2613,Z3979,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1601,(R u128 (R u124 Z3303 124) 128),Z4072⟩,⟨Z521,(R u101 Z1932 101),Z3660,Z4164⟩,⟨Z923,Z2343,Z3922,Z923⟩,⟨(R u121 Z1274 121),(R u37 (R u21 Z2710 21) 37),Z3998,(R u121 Z1274 121)⟩⟩,⟨⟨Z159,(R u101 (R u65 Z1698 65) 101),Z3378,Z4095⟩,⟨Z556,(R u101 Z1999 101),Z3760,Z556⟩,⟨Z995,Z2389,Z3940,Z995⟩,⟨Z1384,Z2813,Z4017,Z1384⟩⟩,⟨⟨(R Z349 u69 69),Z1785,Z3509,(R Z4125 u114 114)⟩,⟨Z681,Z2050,Z3830,Z681⟩,⟨(R u85 Z1069 85),Z2432,Z3961,(R u85 Z1069 85)⟩,⟨Z1512,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4035,Z1512⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z1566,(R u128 Z3240 128),Z4058⟩,⟨(R u106 (R u74 Z500 74) 106),(R u101 Z1890 101),Z3616,Z4148⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2222 u123 123),Z3903,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1182,(R (R Z2619 u52 52) u59 59),Z3983,Z1182⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1628 u28 28) u64 64),(R u128 Z3314 128),Z4077⟩,⟨Z541,(R u101 Z1940 101),Z3668,Z541⟩,⟨Z943,(R u106 Z2361 106),Z3926,Z943⟩,⟨Z1319,(R u101 (R u85 Z2745 85) 101),(R Z4002 u114 114),Z1319⟩⟩,⟨⟨Z173,Z1724,Z3434,Z4101⟩,⟨Z560,Z2017,Z3764,Z560⟩,⟨(R (R Z1015 u28 28) u52 52),Z2399,Z3945,(R (R Z1015 u28 28) u52 52)⟩,⟨(R (R Z1392 u92 92) u123 123),Z2829,Z4021,(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨Z403,Z1799,Z3515,Z4129⟩,⟨Z724,(R u121 (R u106 Z2096 106) 121),Z3866,Z724⟩,⟨(R u21 Z1077 21),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3965,(R u21 Z1077 21)⟩,⟨Z1516,(R u121 Z3132 121),Z4040,Z1516⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1544,(R u128 Z3187 128),Z4045⟩,⟨(R u74 (R u65 Z437 65) 74),Z1811,Z3564,Z4135⟩,⟨Z776,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3881,Z776⟩,⟨(R u85 Z1108 85),(R u128 Z2471 128),Z3971,(R u85 Z1108 85)⟩⟩,⟨⟨Z88,Z1585,(R u128 Z3292 128),Z4064⟩,⟨(R u74 Z506 74),(R u101 Z1898 101),Z3642,Z4154⟩,⟨Z894,(R u101 Z2304 101),Z3914,Z894⟩,⟨Z1199,(R u124 (R u116 Z2678 116) 124),Z3988,Z1199⟩⟩,⟨⟨Z149,Z1634,Z3327,Z4084⟩,⟨Z546,(R u37 Z1970 37),Z3719,Z546⟩,⟨Z967,(R u106 Z2374 106),(R Z3932 u114 114),Z967⟩,⟨Z1341,Z2766,Z4008,Z1341⟩⟩,⟨⟨Z181,(R Z1761 u114 114),Z3458,Z4107⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z2028,Z3792,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2415,Z3952,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u85 Z1482 85),(R (R Z2884 u52 52) u64 64),Z4027,(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1554,Z3211,Z4050⟩,⟨(R u74 Z486 74),(R (R Z1842 u44 44) u52 52),Z3575,Z4140⟩,⟨Z810,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3885,Z810⟩,⟨(R u21 Z1140 21),(R Z2537 u114 114),Z3975,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z115 65),Z1596,(R u128 (R u124 Z3297 124) 128),Z4069⟩,⟨Z518,(R u37 Z1907 37),Z3654,Z4160⟩,⟨Z899,Z2329,Z3919,Z899⟩,⟨Z1205,(R u124 (R u116 Z2691 116) 124),Z3993,Z1205⟩⟩,⟨⟨Z156,(R u37 (R u1 Z1666 1) 37),Z3337,(R Z4088 u114 114)⟩,⟨Z551,(R u101 Z1986 101),Z3755,Z551⟩,⟨Z982,Z2385,Z3936,Z982⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z2806,Z4014,(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R Z323 u5 5),Z1773,Z3505,Z4112⟩,⟨Z625,Z2034,Z3826,Z625⟩,⟨(R u85 Z1065 85),Z2426,Z3957,(R u85 Z1065 85)⟩,⟨Z1503,(R u121 Z2942 121),Z4032,Z1503⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1560,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4055⟩,⟨(R u106 (R u74 Z495 74) 106),(R Z1866 u108 108),Z3613,(R Z4144 u114 114)⟩,⟨Z830,(R (R Z2219 u108 108) u123 123),Z3897,Z830⟩,⟨(R u85 Z1157 85),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3980,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1603,(R u128 (R u124 Z3307 124) 128),Z4073⟩,⟨Z522,(R u101 Z1933 101),Z3661,Z4167⟩,⟨(R Z932 u114 114),Z2344,Z3923,(R Z932 u114 114)⟩,⟨(R u121 Z1277 121),(R u37 (R u21 Z2716 21) 37),Z3999,(R u121 Z1277 121)⟩⟩,⟨⟨Z160,(R u101 (R u65 Z1703 65) 101),Z3390,Z4096⟩,⟨Z557,Z2009,Z3761,Z557⟩,⟨(R (R Z1011 u28 28) u52 52),Z2390,Z3942,(R (R Z1011 u28 28) u52 52)⟩,⟨(R (R Z1389 u92 92) u123 123),Z2814,Z4018,(R (R Z1389 u92 92) u123 123)⟩⟩,⟨⟨Z400,Z1787,Z3510,Z4126⟩,⟨(R (R Z692 u10 10) u16 16),Z2054,Z3832,(R (R Z692 u10 10) u16 16)⟩,⟨(R u85 Z1073 85),Z2435,Z3962,(R u85 Z1073 85)⟩,⟨Z1513,(R u58 (R u57 Z2951 57) 58),Z4036,Z1513⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1571,(R u128 Z3241 128),Z4059⟩,⟨(R u106 (R u74 Z501 74) 106),(R u101 Z1891 101),Z3617,Z4149⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z2278 37),Z3906,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1187,(R u116 Z2621 116),Z3984,Z1187⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1629 u16 16) u28 28) u64 64),Z3319,Z4078⟩,⟨Z542,(R u37 Z1959 37),Z3670,Z542⟩,⟨Z945,(R u106 Z2366 106),Z3927,Z945⟩,⟨(R u74 Z1320 74),(R u101 (R u85 Z2746 85) 101),Z4003,(R u74 Z1320 74)⟩⟩,⟨⟨Z174,Z1728,Z3436,Z4102⟩,⟨Z565,Z2019,Z3784,Z565⟩,⟨(R u116 Z1019 116),Z2401,Z3946,(R u116 Z1019 116)⟩,⟨(R Z1393 u123 123),Z2859,Z4022,(R Z1393 u123 123)⟩⟩,⟨⟨Z404,Z1800,Z3521,Z4131⟩,⟨(R Z747 u16 16),(R u121 Z2102 121),Z3868,(R Z747 u16 16)⟩,⟨(R u21 Z1078 21),(R (R Z2459 u16 16) u64 64),Z3966,(R u21 Z1078 21)⟩,⟨Z1527,(R u121 Z3137 121),Z4041,Z1527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1545,(R u128 Z3188 128),Z4046⟩,⟨(R u74 (R u65 Z440 65) 74),Z1814,Z3569,Z4136⟩,⟨Z804,Z2170,Z3882,Z804⟩,⟨(R u21 Z1130 21),(R u128 Z2475 128),Z3972,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z100 1),Z1586,(R u128 Z3294 128),Z4065⟩,⟨Z512,(R u101 Z1901 101),Z3645,Z4155⟩,⟨Z896,(R u101 Z2310 101),Z3916,Z896⟩,⟨Z1200,(R u124 (R u116 Z2681 116) 124),Z3990,Z1200⟩⟩,⟨⟨Z150,(R u128 Z1636 128),Z3328,Z4085⟩,⟨Z547,(R u37 Z1971 37),Z3721,Z547⟩,⟨Z970,Z2379,Z3933,Z970⟩,⟨Z1358,Z2767,Z4009,Z1358⟩⟩,⟨⟨Z187,Z1765,Z3460,Z4108⟩,⟨(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44),Z2029,Z3821,(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1060 85),Z2420,(R Z3953 u114 114),(R u85 Z1060 85)⟩,⟨(R u85 Z1488 85),(R (R Z2885 u52 52) u64 64),Z4028,(R u85 Z1488 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1557,Z3231,Z4051⟩,⟨(R u74 Z488 74),(R (R Z1843 u44 44) u52 52),Z3577,(R Z4141 u114 114)⟩,⟨Z814,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3886,Z814⟩,⟨(R u21 Z1141 21),Z2560,Z3976,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1597,(R u128 (R u124 Z3301 124) 128),Z4070⟩,⟨Z519,(R u37 Z1910 37),Z3656,Z4161⟩,⟨Z901,Z2332,Z3920,Z901⟩,⟨(R u121 Z1265 121),(R u124 (R u116 Z2693 116) 124),Z3994,(R u121 Z1265 121)⟩⟩,⟨⟨Z157,(R u37 (R u1 Z1672 1) 37),Z3339,Z4089⟩,⟨Z554,(R u101 Z1995 101),Z3756,Z554⟩,⟨Z985,Z2387,Z3938,Z985⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z2811,Z4015,(R (R (R Z1365 u25 25) u28 28) u59 59)⟩⟩,⟨⟨Z331,Z1774,Z3506,Z4113⟩,⟨(R Z669 u69 69),Z2044,Z3828,(R Z669 u69 69)⟩,⟨(R u85 Z1066 85),Z2427,Z3959,(R u85 Z1066 85)⟩,⟨Z1504,(R u121 Z2943 121),Z4033,Z1504⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1562,(R (R Z3236 u59 59) u64 64),Z4056⟩,⟨(R u106 (R u74 Z498 74) 106),(R u37 (R Z1888 u5 5) 37),Z3614,(R Z4146 u114 114)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2220 u108 108) u123 123),Z3900,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1166 85),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3981,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1606,(R u128 (R u124 Z3308 124) 128),Z4074⟩,⟨Z528,(R u101 Z1935 101),Z3663,Z528⟩,⟨Z936,Z2345,Z3924,Z936⟩,⟨Z1288,(R u101 (R u85 Z2736 85) 101),Z4000,Z1288⟩⟩,⟨⟨Z161,(R u101 (R u65 Z1704 65) 101),Z3432,Z4099⟩,⟨Z558,Z2011,Z3762,Z558⟩,⟨(R (R Z1013 u28 28) u52 52),Z2392,Z3943,(R (R Z1013 u28 28) u52 52)⟩,⟨(R (R Z1390 u92 92) u123 123),Z2815,Z4019,(R (R Z1390 u92 92) u123 123)⟩⟩,⟨⟨Z401,Z1791,Z3512,Z4127⟩,⟨(R (R Z694 u10 10) u16 16),Z2055,Z3854,(R (R Z694 u10 10) u16 16)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2437,Z3963,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1514,(R u58 (R u57 Z2953 57) 58),Z4037,Z1514⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z1572,(R u128 Z3245 128),Z4060⟩,⟨(R u106 (R u74 Z503 74) 106),(R u101 Z1894 101),Z3618,Z4150⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z2285 37),Z3908,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1191,(R u116 Z2623 116),Z3985,Z1191⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1630 u16 16) u64 64),Z3321,Z4079⟩,⟨Z543,(R u37 Z1960 37),Z3680,Z543⟩,⟨Z954,(R u106 Z2367 106),Z3928,Z954⟩,⟨(R u74 Z1322 74),Z2753,Z4004,(R u74 Z1322 74)⟩⟩,⟨⟨Z175,(R u106 Z1749 106),Z3437,Z4104⟩,⟨(R (R (R Z586 u10 10) u16 16) u28 28),Z2022,Z3787,(R (R (R Z586 u10 10) u16 16) u28 28)⟩,⟨(R u116 Z1025 116),Z2408,Z3948,(R u116 Z1025 116)⟩,⟨(R u21 Z1455 21),Z2869,Z4024,(R u21 Z1455 21)⟩⟩,⟨⟨Z405,Z1808,Z3524,Z4132⟩,⟨(R Z749 u16 16),(R u121 Z2106 121),Z3874,(R Z749 u16 16)⟩,⟨(R u85 Z1103 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3967,(R u85 Z1103 85)⟩,⟨Z1533,Z3155,(R Z4042 u114 114),Z1533⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
