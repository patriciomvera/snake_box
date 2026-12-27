import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2693899 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 57349) (lf 57349)) (lf 125905692565637) (lf 1468229558850871302) (lf 55531981545509)) (node (node (lf 11342520453) (lf 3227987) (lf 11342520453) (lf 11342520453)) (lf 15906349229) (lf 4058707078566841466894) (lf 132507057823949)) (node (node (lf 10182981059645083369476) (lf 105565196386356) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 12550840499) (lf 9003002018649834406084) (lf 2023651)) (node (lf 846764701211852940) (lf 11658900734477227950124) (lf 123709890978005) (lf 9335178535360133824700))) (node (node (node (lf 10000343173) (lf 3326251) (lf 10000343173) (lf 10000343173)) (lf 95668787273862) (lf 14564335813) (lf 61029808365639)) (node (node (lf 1216014783430647814) (lf 3178861) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 16040468655) (lf 53331750395921) (lf 7449927759)) (node (node (lf 117110136283269) (lf 2064508) (lf 117110136283269) (lf 117110136283269)) (lf 6936804533563976614036) (lf 9076798002144061571222) (lf 16980549813)) (node (lf 999903581619568790) (lf 16980091053) (lf 9298167940976811344076) (lf 141303956250849))) (node (node (node (lf 4764917767) (lf 3326269) (lf 4764917767) (lf 4764917767)) (lf 101716168319113) (lf 1695949) (lf 15638257893)) (node (node (lf 6493974569610265067656) (lf 98965710602256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26941055115281) (lf 15101206673) (lf 62129789829168)) (node (node (lf 18143619768341) (lf 123159664394326) (lf 18143619768341) (lf 18143619768341)) (lf 864792845361676440) (lf 16711885013) (lf 2056315)) (node (lf 15100813465) (lf 35738289143840) (lf 14967038159) (lf 3318163))) (node (node (node (lf 22541666164743) (lf 3227975) (lf 22541666164743) (lf 22541666164743)) (lf 12483674284) (lf 15906513101) (lf 16175145129)) (node (node (lf 10403094675) (lf 123155503644696) (lf 10403094675) (lf 10403094675)) (lf 106114751766697) (lf 14698569875) (lf 9445818464107209818288)) (node (node (lf 7969822186296669536392) (lf 136355548954736) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16845873339) (lf 14967070875) (lf 68727664902204)) (node (lf 29139809902597) (lf 1459212463857246212) (lf 141302345474257) (lf 3277077)))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 1106053) (lf 1106053)) (lf 1026919682631049348) (lf 15503909063) (lf 55531914428452)) (node (node (lf 11342651529) (lf 3244381) (lf 11342651529) (lf 11342651529)) (lf 3288719399) (lf 14027448463) (lf 139104127590605)) (node (node (lf 12147925139) (lf 126455917625396) (lf 12147925139) (lf 12147925139)) (lf 1482805) (lf 9003002017000365523092) (lf 2056403)) (node (lf 990895282450497676) (lf 139101174472891) (lf 14832853205) (lf 8255168575))) (node (node (node (lf 13221601413) (lf 3309873) (lf 13221601413) (lf 13221601413)) (lf 22542605918217) (lf 15637979273) (lf 60480052543558)) (node (node (lf 11745239183) (lf 3342701) (lf 11745239183) (lf 11745239183)) (lf 12819226767) (lf 12396716465226540220432) (lf 132507192058031)) (node (node (lf 47830433718279) (lf 125357211287616) (lf 47830433718279) (lf 47830433718279)) (lf 9002857884217955877012) (lf 123709622509781) (lf 16712130791)) (node (lf 35736342700049) (lf 4362592303) (lf 53332690001999) (lf 1157563659344281824))) (node (node (node (lf 10134560903) (lf 3277119) (lf 10134560903) (lf 10134560903)) (lf 8560118009301034123428) (lf 1679437) (lf 132506789404841)) (node (node (lf 7674638256168252850312) (lf 117657408552976) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416572945) (lf 1728595) (lf 62129655382064)) (node (node (lf 144128933447761928) (lf 136353804124246) (lf 144128933447761928) (lf 144128933447761928)) (lf 1116998273120665752) (lf 15101272217) (lf 1007707)) (node (lf 10805780625) (lf 141300197744825) (lf 53332690051105) (lf 3211529))) (node (node (node (lf 9739988966106397196292) (lf 3195211) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7315267629) (lf 15906611405) (lf 68727060930661)) (node (node (lf 14161240211) (lf 136349643374616) (lf 14161240211) (lf 14161240211)) (lf 132504104607917) (lf 46734814781461) (lf 1007699)) (node (lf 155035032051730) (lf 9224227824150620029082) (lf 53332555817045) (lf 68726725247036)) (node (lf 55528894341157) (lf 13758931077) (lf 9445746397716005191840) (lf 3227927)))) (node (node (node (node (lf 1409359877) (lf 3260711) (lf 1409359877) (lf 1409359877)) (lf 56627600613383) (lf 118211393151111) (lf 130307497435301)) (node (node (lf 1207006484530044932) (lf 3211615) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 4228243495) (lf 16040845519) (lf 1135039063399170220)) (node (node (lf 12147957909) (lf 1572928) (lf 12147957909) (lf 12147957909)) (lf 33538661720085) (lf 52232641372183) (lf 1728691)) (node (lf 14966595739) (lf 12953559221) (lf 15101305045) (lf 8188051518))) (node (node (node (lf 7231862348606289805445) (lf 3277107) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 22542538801160) (lf 1044949476048404616) (lf 9076870068535266394310)) (node (node (lf 927837190414786694) (lf 3285391) (lf 927837190414786694) (lf 927837190414786694)) (lf 1450033) (lf 132506252353743) (lf 131957436039342)) (node (node (lf 118207768879251) (lf 138551351017536) (lf 118207768879251) (lf 118207768879251)) (lf 136902151184565) (lf 136904298930391) (lf 141303956185273)) (node (lf 1297089471455625232) (lf 105565935583406) (lf 6376054863) (lf 1157561459784024256))) (node (node (node (lf 11208351879) (lf 3178821) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034107016) (lf 6241755205) (lf 136905372803301)) (node (node (lf 1812111379) (lf 131951059927056) (lf 1812111379) (lf 1812111379)) (lf 91880723694654925561987088) (lf 6107619411) (lf 141303419347177)) (node (node (lf 17593863929864) (lf 131956428636256) (lf 17593863929864) (lf 17593863929864)) (lf 8254890043) (lf 1794139) (lf 16846119099)) (node (lf 15100813457) (lf 9445602264933595545776) (lf 436900847076114464) (lf 3195149))) (node (node (node (lf 9731907719) (lf 3342667) (lf 9731907719) (lf 9731907719)) (lf 3984766962290204639244) (lf 5436465223) (lf 68727060930605)) (node (node (lf 46730922074131) (lf 105564391079976) (lf 46730922074131) (lf 46730922074131)) (lf 132503030800529) (lf 46734747664404) (lf 679987)) (node (lf 1532059) (lf 68723570860085) (lf 68725987057749) (lf 139105067180221)) (node (lf 10773348927599370608644) (lf 125908377247941) (lf 1859683) (lf 3162395)))) (node (node (node (node (lf 2483200005) (lf 3195179) (lf 2483200005) (lf 2483200005)) (lf 96218610196615) (lf 15637995717) (lf 9003056068993060733092)) (node (node (lf 11610988677) (lf 3162467) (lf 11610988677) (lf 11610988677)) (lf 4058562945784431820814) (lf 62128917192783) (lf 62129856897103)) (node (node (lf 117110136316053) (lf 1867876) (lf 117110136316053) (lf 117110136316053)) (lf 32988905898004) (lf 51682885550102) (lf 16712114389)) (node (lf 14966841499) (lf 16980123837) (lf 139103053717709) (lf 141304224751809))) (node (node (node (lf 2617319431) (lf 3195197) (lf 2617319431) (lf 2617319431)) (lf 101716705222823) (lf 647245) (lf 9076870068535266164902)) (node (node (lf 1771031555610981269512) (lf 3187075) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 35737416622097) (lf 14027432081) (lf 62129856946225)) (node (node (lf 14429642899) (lf 126458065109076) (lf 14429642899) (lf 14429642899)) (lf 106115288604825) (lf 136903762043033) (lf 9445854497302812229816)) (node (lf 1581217) (lf 35738356162593) (lf 123710025162959) (lf 3227907))) (node (node (node (lf 13356032135) (lf 3293509) (lf 13356032135) (lf 13356032135)) (lf 163831125229612) (lf 6241755149) (lf 136904835899561)) (node (node (lf 3422740499) (lf 1245208) (lf 3422740499) (lf 3422740499)) (lf 132503030849705) (lf 14698586323) (lf 141303419314353)) (node (node (lf 119309428007061) (lf 131956697071716) (lf 119309428007061) (lf 119309428007061)) (lf 3959840795) (lf 6376087635) (lf 68727732019261)) (node (lf 123708011454617) (lf 9445602263833815416992) (lf 141302345490653) (lf 3162383))) (node (node (node (lf 84122371432581) (lf 3260753) (lf 84122371432581) (lf 84122371432581)) (lf 12684992677) (lf 7449731143) (lf 13429734148748914294828)) (node (node (lf 46732801155093) (lf 126455112319016) (lf 46732801155093) (lf 46732801155093)) (lf 3959857203) (lf 117112149942421) (lf 2007267)) (node (lf 14698111123) (lf 68723570810925) (lf 12839492374438441861204) (lf 9445872513900345131228)) (node (lf 125906229469349) (lf 56630687948871) (lf 15436906723) (lf 3326235))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 155653) (lf 155653)) (lf 125906229436549) (lf 14430101703) (lf 59930162274341)) (node (node (lf 92919001391241) (lf 3277139) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 14027448519) (lf 132507057823917)) (node (node (lf 10268876947) (lf 116560312827956) (lf 10268876947) (lf 10268876947)) (lf 12148170899) (lf 8117540287063797563540) (lf 2023635)) (node (lf 990879889287708812) (lf 11658900736126696718380) (lf 139103322218715) (lf 9445872510601273245884))) (node (node (node (lf 11074084997) (lf 3178801) (lf 11074084997) (lf 11074084997)) (lf 126455515504774) (lf 14027366537) (lf 61029808365607)) (node (node (lf 9731956871) (lf 3195245) (lf 9731956871) (lf 9731956871)) (lf 12819226791) (lf 62127843418129) (lf 7449927727)) (node (node (lf 7822230218758660702340) (lf 116561118134336) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 9002857885867424759972) (lf 9076770979996205891734) (lf 16443547861)) (node (lf 999903581619568782) (lf 9298023808194401697964) (lf 1826911) (lf 141303956250817))) (node (node (node (lf 4765048839) (lf 3162431) (lf 4765048839) (lf 4765048839)) (lf 128105521160357) (lf 1794253) (lf 128108608659625)) (node (node (lf 7674566190327676371080) (lf 1179664) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695672361) (lf 16174948497) (lf 508967238280806448)) (node (node (lf 13745439023113) (lf 125358687682646) (lf 13745439023113) (lf 13745439023113)) (lf 1116998273120764072) (lf 14564368537) (lf 1024123)) (node (lf 12953329809) (lf 35738289045536) (lf 1008928926708973774) (lf 3326211))) (node (node (node (lf 13745036271621) (lf 3293511) (lf 13745036271621) (lf 13745036271621)) (lf 1417261) (lf 14832738501) (lf 16712016041)) (node (node (lf 12013707411) (lf 125354526933016) (lf 12013707411) (lf 12013707411)) (lf 97318390276241) (lf 981902380739747986) (lf 9445818464106941382832)) (node (node (lf 7969822190145161576584) (lf 138554572243056) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819325083) (lf 14698569883) (lf 68727664771132)) (node (lf 55528894308389) (lf 1459221259950268420) (lf 141302345441441) (lf 3293461)))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 14430036103) (lf 59380406452260)) (node (node (lf 1155085) (lf 3277149) (lf 1155085) (lf 1155085)) (lf 4228259887) (lf 14966972615) (lf 139104127590573)) (node (node (lf 14295408787) (lf 131953475846196) (lf 14295408787) (lf 14295408787)) (lf 33538661834789) (lf 9003002018649834291348) (lf 2056371)) (node (lf 990895282853150860) (lf 12685107381) (lf 16980353243) (lf 7449862207))) (node (node (node (lf 11074183301) (lf 3326257) (lf 11074183301) (lf 11074183301)) (lf 26940786663433) (lf 14564335753) (lf 60480052543526)) (node (node (lf 13892722831) (lf 3162479) (lf 13892722831) (lf 13892722831)) (lf 16040583343) (lf 15101206735) (lf 132507191861423)) (node (node (lf 1252013892092182534) (lf 126456722931776) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 9002857885867424645268) (lf 14564384981) (lf 16712130775)) (node (lf 53328528744465) (lf 1432179870104240174) (lf 6510338135) (lf 1157563659344281792))) (node (node (node (lf 11208302727) (lf 3309887) (lf 11208302727) (lf 11208302727)) (lf 8560081976655523119240) (lf 5436448837) (lf 16712016103)) (node (node (lf 7674638256168252833928) (lf 123154966773776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446953) (lf 5839167571) (lf 141303419363565)) (node (node (lf 17593863946260) (lf 138552827412566) (lf 17593863946260) (lf 17593863946260)) (lf 4228358203) (lf 136904298930329) (lf 1007675)) (node (lf 12953329817) (lf 141300197695665) (lf 53332689952801) (lf 3227913))) (node (node (node (lf 9740061023700435124228) (lf 3244363) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4094009381) (lf 15906480269) (lf 62129722662989)) (node (node (lf 7748434236364146507923) (lf 138548666662936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833297) (lf 51132995510293) (lf 1007667)) (node (lf 155037179535378) (lf 1548349) (lf 68725987057755) (lf 141304224768237)) (node (lf 55528894275589) (lf 15369674949) (lf 9445746397716005126304) (lf 3277079)))) (node (node (node (node (lf 2483101701) (lf 3309863) (lf 2483101701) (lf 2483101701)) (lf 1324083581899038726) (lf 127008023044231) (lf 9003074085041039229124)) (node (node (lf 9731940485) (lf 3293535) (lf 9731940485) (lf 9731940485)) (lf 7449468967) (lf 16040714383) (lf 1135037413527748780)) (node (node (lf 14295441557) (lf 1736788) (lf 14295441557) (lf 14295441557)) (lf 32988906012708) (lf 51682885648454) (lf 9224480056518695862450)) (node (lf 14966595735) (lf 139101174472885) (lf 139103322218701) (lf 7382745150))) (node (node (node (lf 1105927) (lf 3309875) (lf 1105927) (lf 1105927)) (lf 26391030841352) (lf 1044953874094915720) (lf 9076870068535266394278)) (node (node (lf 1187857) (lf 3309935) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 132505178595473) (lf 131407076245678)) (node (node (lf 10268893319) (lf 117661971955796) (lf 10268893319) (lf 10268893319)) (lf 101716973658265) (lf 123709622509721) (lf 141303956054201)) (node (lf 1297089473536073744) (lf 1581121) (lf 12913153249393756520526) (lf 3162371))) (node (node (node (lf 13355835527) (lf 3195205) (lf 13355835527) (lf 13355835527)) (lf 385069) (lf 7315497029) (lf 16175145189)) (node (node (lf 3422724115) (lf 138548129792016) (lf 3422724115) (lf 3422724115)) (lf 91882494649641645491191824) (lf 5839151123) (lf 141303419347153)) (node (node (lf 101715094462601) (lf 136354475212896) (lf 101715094462601) (lf 101715094462601)) (lf 4228341811) (lf 6376104027) (lf 138555311210682)) (node (lf 15101075617) (lf 9445602264933595545760) (lf 53332622934048) (lf 3260685))) (node (node (node (lf 92919001325703) (lf 3178833) (lf 92919001325703) (lf 92919001325703)) (lf 11879686309) (lf 6376005711) (lf 62129722466349)) (node (node (lf 46732801122323) (lf 117659019165736) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607889) (lf 50583239688212) (lf 67076786634802)) (node (lf 1794203) (lf 35738221977645) (lf 68725987057741) (lf 141304224653533)) (node (lf 99517413531813) (lf 125908377182341) (lf 6913040483) (lf 3195163)))) (node (node (node (node (lf 4630683653) (lf 3244331) (lf 4630683653) (lf 4630683653)) (lf 127005338443943) (lf 13356277897) (lf 9003074083391570215076)) (node (node (lf 13758472325) (lf 3228003) (lf 13758472325) (lf 13758472325)) (lf 11879702695) (lf 53331750412305) (lf 62129856897071)) (node (node (lf 12147925125) (lf 1884262) (lf 12147925125) (lf 12147925125)) (lf 103916265447589) (lf 423386199232135190) (lf 16712114357)) (node (lf 14966841487) (lf 12685058221) (lf 14832804045) (lf 141304224686305))) (node (node (node (lf 4764803079) (lf 3244349) (lf 4764803079) (lf 4764803079)) (lf 101716168335497) (lf 745549) (lf 9076870067985174806694)) (node (node (lf 2951623176328392572936) (lf 3219847) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 62126769446959) (lf 132506252353741) (lf 62129856716849)) (node (node (lf 14429642887) (lf 131955623329876) (lf 14429642887) (lf 14429642887)) (lf 136902151184553) (lf 15101272277) (lf 9187586568371679461560)) (node (lf 1843361) (lf 35738221944865) (lf 15101321431) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 3342661) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433773) (lf 3984911095072614285324) (lf 15638241449)) (node (node (lf 5570224147) (lf 105563317338136) (lf 5570224147) (lf 5570224147)) (lf 106114751783057) (lf 14295916691) (lf 9445818464107210014928)) (node (node (lf 6789122479188201341064) (lf 138553766936676) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4501284810151336230938) (lf 8255168603) (lf 68727731888189)) (node (lf 1351717) (lf 1613893) (lf 141302345490641) (lf 3211535))) (node (node (node (lf 9731907717) (lf 3293521) (lf 9731907717) (lf 9731907717)) (lf 11611185293) (lf 5302181903) (lf 13429788193594314162220)) (node (node (lf 46732801122309) (lf 131952670539816) (lf 46732801122309) (lf 46732801122309)) (lf 3557187603) (lf 121510599237829) (lf 2007251)) (node (lf 10403094669) (lf 11658630518499585720364) (lf 12839492374438441861196) (lf 9445872513900345131196)) (node (lf 125905424130181) (lf 56630687883271) (lf 1876069) (lf 3244321))))) (node (node (node (node (node (lf 155655) (lf 3260709) (lf 155655) (lf 155655)) (lf 810742502202318980) (lf 15503843527) (lf 59380406698052)) (node (node (lf 10268844169) (lf 3178845) (lf 10268844169) (lf 10268844169)) (lf 8707709976289488437388) (lf 14966989007) (lf 139104396091597)) (node (node (lf 99516071190675) (lf 123157382692916) (lf 99516071190675) (lf 99516071190675)) (lf 12550824083) (lf 9003002018649834406036) (lf 2023603)) (node (lf 990895282853200020) (lf 106115557187765) (lf 15101305051) (lf 8255299679))) (node (node (node (lf 13221568645) (lf 3211569) (lf 13221568645) (lf 13221568645)) (lf 1384489) (lf 15638143173) (lf 56631493189671)) (node (node (lf 96216999387271) (lf 3260781) (lf 96216999387271) (lf 96216999387271)) (lf 11745419407) (lf 62128917192721) (lf 13503521126143398363182)) (node (node (lf 1237015) (lf 117660629778496) (lf 1237015) (lf 1237015)) (lf 9002857885867424759956) (lf 9076798002144061472918) (lf 16443547829)) (node (lf 999903581619536014) (lf 1564735) (lf 53332690034775) (lf 141303956119745))) (node (node (node (lf 2582715319200744800263) (lf 3211583) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 101716705222793) (lf 1794255) (lf 136905372803303)) (node (node (lf 7674638247921714299016) (lf 105562780467216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416605713) (lf 132506252353681) (lf 508967238280806448)) (node (node (lf 18143619768329) (lf 126458199326806) (lf 18143619768329) (lf 18143619768329)) (lf 1116998273120764056) (lf 136903762026649) (lf 8389615707)) (node (lf 15100813457) (lf 35738154827808) (lf 1843297) (lf 3350935))) (node (node (node (lf 22541666164741) (lf 3342663) (lf 22541666164741) (lf 22541666164741)) (lf 3288703013) (lf 15906480325) (lf 9150666052579048063144)) (node (node (lf 10403111059) (lf 126454038577176) (lf 10403111059) (lf 10403111059)) (lf 132503030833321) (lf 1744981) (lf 9445818463007429755056)) (node (lf 7969822190145161560200) (lf 12550824091) (lf 9224371956933029675162) (lf 563017030879117372)) (node (lf 55528088969221) (lf 14295867589) (lf 9445746397716005191888) (lf 3326229)))) (node (node (node (node (lf 9798992004) (lf 3211559) (lf 9798992004) (lf 9798992004)) (lf 25841275035655) (lf 15503777927) (lf 130307766132933)) (node (node (lf 1206988890464952324) (lf 3293533) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 3288719375) (lf 16040714439) (lf 139104127393965)) (node (node (lf 117110136283283) (lf 136351522422836) (lf 117110136283283) (lf 117110136283283)) (lf 33538661834773) (lf 1761367) (lf 1859795)) (node (lf 10805797015) (lf 16980091067) (lf 123709890928845) (lf 8188182622))) (node (node (node (lf 13221666949) (lf 3162419) (lf 13221666949) (lf 13221666949)) (lf 26940786647049) (lf 1044953874766020804) (lf 56631426072614)) (node (node (lf 11745222791) (lf 3211631) (lf 11745222791) (lf 11745222791)) (lf 16040452239) (lf 16174948559) (lf 131407143362735)) (node (node (lf 1252047976952643590) (lf 131954281152576) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 106115288703145) (lf 136903762043093) (lf 16577781975)) (node (lf 53330676293657) (lf 12953575611) (lf 6510338127) (lf 1157563659344150720))) (node (node (node (lf 13355786375) (lf 3326271) (lf 13355786375) (lf 13355786375)) (lf 8560118005452542083208) (lf 6241787981) (lf 136904835915945)) (node (node (lf 1204243) (lf 125353990062096) (lf 1204243) (lf 1204243)) (lf 62125695639569) (lf 6107603027) (lf 132507192107217)) (node (node (lf 13745371906056) (lf 125359358771296) (lf 13745371906056) (lf 13745371906056)) (lf 4094124083) (lf 16711884953) (lf 16980599003)) (node (lf 15100813465) (lf 141300197695649) (lf 53332555735073) (lf 3293449))) (node (node (node (lf 84122371432583) (lf 3260747) (lf 84122371432583) (lf 84122371432583)) (lf 7315234853) (lf 8707854109071898083468) (lf 62129722662957)) (node (node (lf 1220629) (lf 98967321215016) (lf 1220629) (lf 1220629)) (lf 106114751733905) (lf 50583239802948) (lf 811091)) (node (lf 155037179789339) (lf 35738222026805) (lf 68725718605909) (lf 141304224768221)) (node (lf 10773132750418941878276) (lf 14295801989) (lf 9445746397715736690848) (lf 3293463)))) (node (node (node (node (lf 4630585349) (lf 3326247) (lf 4630585349) (lf 4630585349)) (lf 1324114368627277863) (lf 1035945575865442438) (lf 9003074085041039229092)) (node (node (lf 11611021453) (lf 3318163) (lf 11611021453) (lf 11611021453)) (lf 4228243471) (lf 8781650092566125265038) (lf 1957999)) (node (node (lf 99516071190661) (lf 1753174) (lf 99516071190661) (lf 99516071190661)) (lf 32988906012692) (lf 51682885648406) (lf 16980582645)) (node (lf 14966546583) (lf 12953559213) (lf 15101305037) (lf 141304224751857))) (node (node (node (lf 1006706695) (lf 3326259) (lf 1006706695) (lf 1006706695)) (lf 26391030824968) (lf 1044953874766020744) (lf 8781695141208057757862)) (node (node (lf 26940249612297) (lf 3342703) (lf 26940249612297) (lf 26940249612297)) (lf 26941189333009) (lf 15101206733) (lf 1974385)) (node (node (lf 14429659287) (lf 123159530176596) (lf 14429659287) (lf 14429659287)) (lf 136901614280873) (lf 16711885015) (lf 9445854497302812360920)) (node (lf 1319065) (lf 35738356260913) (lf 123710025195735) (lf 3187075))) (node (node (node (lf 11208417415) (lf 3227973) (lf 11208417415) (lf 11208417415)) (lf 483373) (lf 5167947789) (lf 132506789388457)) (node (node (lf 5570207763) (lf 92369177608216) (lf 5570207763) (lf 5570207763)) (lf 106114751783081) (lf 12470404365078758055954) (lf 141303419347121)) (node (node (lf 119309428007063) (lf 138553498501216) (lf 119309428007063) (lf 119309428007063)) (lf 4228341787) (lf 6241869907) (lf 2072701)) (node (lf 106113677861009) (lf 9445602264933595480224) (lf 53332622835744) (lf 3293453))) (node (node (node (lf 10268778631) (lf 3211601) (lf 10268778631) (lf 10268778631)) (lf 12685025453) (lf 7449747535) (lf 68726792429645)) (node (node (lf 29138736029701) (lf 123156577386536) (lf 29138736029701) (lf 29138736029701)) (lf 8855234388183685070992) (lf 121510599237843) (lf 2023669)) (node (lf 14698111123) (lf 68723839311925) (lf 68725718556749) (lf 141304224653501)) (node (lf 125905692598437) (lf 1026937276964839556) (lf 194620404039779) (lf 3244315)))) (node (node (node (node (lf 4630814725) (lf 3260715) (lf 4630814725) (lf 4630814725)) (lf 127004935774343) (lf 14564335815) (lf 9003074085041038983332)) (node (node (lf 918828891648401540) (lf 3309923) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819243183) (lf 62127843434513) (lf 7584211023)) (node (node (lf 14295408773) (lf 1966192) (lf 14295408773) (lf 14295408773)) (lf 101716973625493) (lf 9076798002144061571270) (lf 16980549861)) (node (lf 855771900466610318) (lf 139100905971885) (lf 16980353237) (lf 141304224686273))) (node (node (node (lf 1543626759) (lf 3277117) (lf 1543626759) (lf 1543626759)) (lf 101716705222821) (lf 745551) (lf 132506789404901)) (node (node (lf 2951695233922430500872) (lf 83572547584016) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 62125695688721) (lf 132505178579089) (lf 62129722499121)) (node (node (lf 963853893275631750) (lf 136353669906516) (lf 963853893275631750) (lf 963853893275631750)) (lf 136902151184537) (lf 136904298930389) (lf 9445854497302006923448)) (node (lf 10805780625) (lf 292768064666468384) (lf 15101321423) (lf 3260675))) (node (node (node (lf 1122313) (lf 3162439) (lf 1122313) (lf 1122313)) (lf 1532077) (lf 14027432133) (lf 16712081641)) (node (node (lf 3025491222364862709779) (lf 116558433779736) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132504104607919) (lf 14698602707) (lf 9445818464107210014896)) (node (node (lf 7969714099905612644488) (lf 131956831289446) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819341499) (lf 4501428942933745877018) (lf 68726792364093)) (node (lf 29140078370853) (lf 55531042086981) (lf 141302345490593) (lf 3178773))) (node (node (node (lf 92919001325701) (lf 3342673) (lf 92919001325701) (lf 92919001325701)) (lf 15906218149) (lf 7449862223) (lf 13429788191944442740780)) (node (node (lf 10182836929063844724740) (lf 138549740404776) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 3959840787) (lf 121510599237781) (lf 2007219)) (node (lf 12684845205) (lf 11658900736126696767540) (lf 12839492372788973043788) (lf 9445872513900345000124)) (node (lf 99517413499013) (lf 1468229559387799623) (lf 59930162520133) (lf 3326241))))) (node (node (node (node (node (lf 141838207991812) (lf 3309861) (lf 141838207991812) (lf 141838207991812)) (lf 1026915284316102788) (lf 13893165191) (lf 59380406698020)) (node (node (lf 11342585993) (lf 3195229) (lf 11342585993) (lf 11342585993)) (lf 1433647) (lf 16040730831) (lf 139104396091565)) (node (node (lf 117108257235091) (lf 125356405981236) (lf 117108257235091) (lf 117108257235091)) (lf 102266662445202) (lf 9002984002601856041108) (lf 2056419)) (node (lf 990895282853200012) (lf 12953559227) (lf 139103053766869) (lf 8255299647))) (node (node (node (lf 11074117765) (lf 3260721) (lf 11074117765) (lf 11074117765)) (lf 26940786663461) (lf 14564237449) (lf 61029808136231)) (node (node (lf 113809185431687) (lf 3309933) (lf 113809185431687) (lf 113809185431687)) (lf 16040452263) (lf 12396644407632502292496) (lf 132507192058063)) (node (node (lf 47830433718291) (lf 123158187999296) (lf 47830433718291) (lf 47830433718291)) (lf 9002839869819446395028) (lf 9076798001593970114710) (lf 16443416757)) (node (lf 1318945) (lf 4362592315) (lf 6510338139) (lf 141303419248833))) (node (node (node (lf 9597689991) (lf 3244351) (lf 9597689991) (lf 9597689991)) (lf 6789194545579406164104) (lf 14631420108) (lf 16175145191)) (node (node (lf 7674638256168252850316) (lf 116557896908816) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446957) (lf 8855446076609906966672) (lf 62129789599792)) (node (node (lf 18143619751945) (lf 131955757547606) (lf 18143619751945) (lf 18143619751945)) (lf 1116994424494424216) (lf 16711950553) (lf 8389615675)) (node (lf 15101075617) (lf 106115691389105) (lf 53332690051153) (lf 3178761))) (node (node (node (lf 22541666230281) (lf 3162443) (lf 22541666230281) (lf 22541666230281)) (lf 4094042157) (lf 13758931085) (lf 1941613)) (node (node (lf 12013756563) (lf 131951596797976) (lf 12013756563) (lf 12013756563)) (lf 106114751766673) (lf 51132995624981) (lf 1007715)) (node (lf 1269787) (lf 16845856923) (lf 1810525) (lf 563017030879117372)) (node (lf 29140078338053) (lf 15369609413) (lf 8302034753247350751392) (lf 3211543)))) (node (node (node (node (lf 1089541) (lf 3227943) (lf 1089541) (lf 1089541)) (lf 56628003282983) (lf 127008023109831) (lf 130307766132901)) (node (node (lf 1207006482650996740) (lf 3342685) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 7449485359) (lf 13893165199) (lf 1080994217999302828)) (node (node (lf 10268876933) (lf 138550545711156) (lf 10268876933) (lf 10268876933)) (lf 29140480991253) (lf 52232641470535) (lf 1859763)) (node (lf 10805797007) (lf 106115557138605) (lf 139103322218709) (lf 8188182590))) (node (node (node (lf 13221798021) (lf 3227955) (lf 13221798021) (lf 13221798021)) (lf 26391030841380) (lf 972891882010476680) (lf 60480052314150)) (node (node (lf 13892968591) (lf 3244399) (lf 13892968591) (lf 13892968591)) (lf 8781505959783715618958) (lf 14027448465) (lf 131957436235982)) (node (node (lf 10268893331) (lf 136352327729216) (lf 10268893331) (lf 10268893331)) (lf 106115288703129) (lf 15101272279) (lf 2039929)) (node (lf 53330676293649) (lf 12953575599) (lf 6376087639) (lf 1157563658807279808))) (node (node (node (lf 10134610055) (lf 3350935) (lf 10134610055) (lf 10134610055)) (lf 8560118009301034123400) (lf 7315529805) (lf 15638257833)) (node (node (lf 1543675923) (lf 126453501706256) (lf 1543675923) (lf 1543675923)) (lf 62126769446929) (lf 5704933395) (lf 141303419363537)) (node (node (lf 17593863946248) (lf 126458870415456) (lf 17593863946248) (lf 17593863946248)) (lf 4094124059) (lf 9150593986187843240088) (lf 16980598971)) (node (lf 12953329809) (lf 7121298999747529801888) (lf 53332622934096) (lf 3326217))) (node (node (node (lf 92918464454791) (lf 3293515) (lf 92918464454791) (lf 92918464454791)) (lf 7315365933) (lf 1695823) (lf 68727060930637)) (node (node (lf 29138736029715) (lf 1376296) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607913) (lf 50583239802900) (lf 811059)) (node (lf 1269907) (lf 68723839311931) (lf 53332555767885) (lf 141304224768189)) (node (lf 10773348923201055662084) (lf 15369543813) (lf 9445746396616225063072) (lf 3326231)))) (node (node (node (node (lf 2483134469) (lf 3162411) (lf 2483134469) (lf 2483134469)) (lf 1324114368627269638) (lf 14564253893) (lf 8707908163813707907236)) (node (node (lf 13758505101) (lf 3342687) (lf 13758505101) (lf 13758505101)) (lf 7449600047) (lf 1712209) (lf 7584211047)) (node (node (lf 117108257235077) (lf 1835104) (lf 117108257235077) (lf 117108257235077)) (lf 29140413874196) (lf 47834259308566) (lf 16712114405)) (node (lf 12819062927) (lf 139101174472877) (lf 16980386013) (lf 141304224751841))) (node (node (node (lf 1543577607) (lf 3178813) (lf 1543577607) (lf 1543577607)) (lf 101716168335525) (lf 1044953874766004360) (lf 9076843046387410583718)) (node (node (lf 44532435656713) (lf 3252619) (lf 44532435656713) (lf 44532435656713)) (lf 62125695688745) (lf 16174948557) (lf 62129856946257)) (node (node (lf 118207768879239) (lf 125358553464916) (lf 118207768879239) (lf 118207768879239)) (lf 136901614280857) (lf 14564384921) (lf 9445854497302812360888)) (node (lf 1319057) (lf 35738356260897) (lf 15101321435) (lf 3195139))) (node (node (node (lf 13355901063) (lf 3260741) (lf 13355901063) (lf 13355901063)) (lf 483375) (lf 7315628109) (lf 16712016101)) (node (node (lf 1812127763) (lf 98966247473176) (lf 1812127763) (lf 1812127763)) (lf 97318524493969) (lf 14430150867) (lf 132507057660081)) (node (node (lf 101715094446217) (lf 126459138850916) (lf 101715094446217) (lf 101715094446217)) (lf 8254906427) (lf 8255152219) (lf 68727732019293)) (node (lf 123705863905425) (lf 9445602264933327044768) (lf 53332488618016) (lf 3326221))) (node (node (node (lf 11342520455) (lf 3244369) (lf 11342520455) (lf 11342520455)) (lf 15906250925) (lf 6375989319) (lf 68726792429613)) (node (node (lf 46730922074117) (lf 125355600674856) (lf 46730922074117) (lf 46730922074117)) (lf 1466419) (lf 121510330785941) (lf 2056437)) (node (lf 12550627475) (lf 68723839311917) (lf 12839366271999406669900) (lf 139104127525053)) (node (lf 99517145063557) (lf 1630279) (lf 15504023779) (lf 3277083)))) (node (node (node (node (lf 9463472261) (lf 3309867) (lf 9463472261) (lf 9463472261)) (lf 127005338427527) (lf 15638077639) (lf 1892455)) (node (node (lf 1216014783430656015) (lf 3342691) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 11879702671) (lf 62128917192781) (lf 7584210991)) (node (node (lf 14295670933) (lf 2031736) (lf 14295670933) (lf 14295670933)) (lf 103915996881045) (lf 8191327264458147414166) (lf 16980549845)) (node (lf 999887088542466190) (lf 16980091061) (lf 16980353229) (lf 141304224555201))) (node (node (node (lf 2617434119) (lf 3309885) (lf 2617434119) (lf 2617434119)) (lf 97318121808009) (lf 181425459019852) (lf 136904835916005)) (node (node (lf 2951695242168969052168) (lf 92368640737296) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 35737416605737) (lf 16175079633) (lf 62129789829200)) (node (node (lf 1253401) (lf 138552693194836) (lf 1253401) (lf 1253401)) (lf 136901614182553) (lf 123709622493337) (lf 9445854496202495295672)) (node (lf 12953329817) (lf 35738289143856) (lf 14967070935) (lf 3293443))) (node (node (node (lf 13745036271623) (lf 3211591) (lf 13745036271623) (lf 13745036271623)) (lf 1532079) (lf 14832771277) (lf 136905372803241)) (node (node (lf 10134659219) (lf 117657945423896) (lf 10134659219) (lf 10134659219)) (lf 132503030849681) (lf 14430134419) (lf 8892402629997261095088)) (node (node (lf 7969822190145161576596) (lf 138553901154406) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12685107355) (lf 14967087323) (lf 68727664902236)) (node (lf 55528357437477) (lf 55531042021381) (lf 141302345474265) (lf 3227925))) (node (node (node (lf 10268778629) (lf 3162451) (lf 10268778629) (lf 10268778629)) (lf 12684992653) (lf 7449731087) (lf 139104396091621)) (node (node (lf 10182981044251920580612) (lf 1474612) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1378133375302656018) (lf 119311307415701) (lf 2056439)) (node (lf 14832279693) (lf 11658900736126696767532) (lf 12839492374438441812044) (lf 9445872513899808129212)) (node (lf 125906229502117) (lf 1468220762757849094) (lf 59930162520101) (lf 3178789))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25961fc85a90a25 0xcaa4b3c59d0f01 0xe6c190c3210dfa 0xc824b4c11b03fa) (w 0x1e424b5c11b03ee 0x132c28a496d8e86 0x1d7c37484ec92df 0x25ce374879092e3)) (q (w 0x324bac64f0861 0x2724bbc07500fe 0x1bdc3bf497988ce 0x3e418a477f8f06) (w 0x25ee19783248f07 0x1be430e497d8722 0x1a5c3c746178c2e 0x25fe37885148c3b))) (q (q (w 0xb44c0c10b0019 0x140a4c1c5010a0a 0x1412281c50b0df6 0x1c7c3bc850b8e12) (w 0x261e26584ee930b 0x4bc4c4c1330019 0x14924c6c0931317 0x100c28fc51f0e06)) (q (w 0xfb428345258b72 0x20424c8c121131f 0x1e5c49348119162 0x1e9449849938f32) (w 0x58a4cac99312aa 0xcbc47849978382 0xebc13049998666 0x6fc0b1499b875a)))) (q (q (q (w 0x267e2f98628933b 0x243648685411205 0x26862a685431279 0x2684474854111b9) (w 0x15342a489529343 0x23a42a388e09347 0x150c48149a39346 0x269e08c8504934b)) (q (w 0x1cf639f86f50e79 0x229239fc8bb10d1 0xce44ce48a59162 0x26ae38a87349353) (w 0x20624d6c7190e69 0x26a449349af9176 0x26a60b181c111ea 0x1cf24d8c40b00b5))) (q (q (w 0x196c49449b38cc6 0x19fc30949b591e2 0x196c30949b787d6 0x26ee19c88ee9373) (w 0x26fe46c89bd9222 0x148a4e0c4090c6d 0x1d0c3c649c38812 0x271e38a8738938b)) (q (w 0x1e324e4c5bb0a41 0x273628989cb8dd2 0x266446a832d11b5 0x27461f28500939f) (w 0x249a4e9c4cb09e1 0x1d0c3c749d58a92 0x269e39389a693af 0x244a4ecc40b0a3d))))) (q (q (q (q (w 0x22ec3f949db8a86 0x277632e873c8fe7 0x9824efc7050649 0xf9428149e185c2) (w 0x279617783d893c7 0x17ba4f3c1b5033d 0x1bac3c649e9897e 0x27b633f877e93d7)) (q (w 0x1dea3e0c7c10fd9 0x24f23f6c6fd0e16 0x23b24f7c7150e3e 0x26664cc89010672) (w 0x21ba4f8c6970d8d 0x96421f881f112a 0x27d6181832493e7 0x11fc4e649f7821a))) (q (q (w 0x198c39d447b88f6 0x2736205800c88ff 0x27e646f85ab0ba9 0x20824fdc3930ef9) (w 0x1822410c2590f8a 0x1c843be49fd8dde 0xfdc28949ff873e 0x280e3a782609403)) (q (w 0x1fa2502c1b502b9 0x44c48147e9916e 0x1a5c3c94a078222 0x167438f85049413) (w 0x28362cd84469417 0xccc4774a0f8b12 0x117421a4a1191fe 0x1f143f74a138866)))) (q (q (q (w 0x285613982608fdf 0x1df250bc33f123d 0x1a143bf4a198df6 0x102c2914a1b8b3e) (w 0x287e0b7800c943b 0xfac19487110a11 0x1cda510c72703f2 0x7644804a23866a)) (q (w 0xbbc1284a25920a 0x28a6333877e944f 0x1e42515c5bb0a3d 0x1bac3c84a2d8e92) (w 0x28c6081800c945f 0x13c2519c58b088d 0x207c12c4a358de2 0x193c10e824e903f))) (q (q (w 0x28e62cb89fe946f 0x1b6a51dc48d0d65 0x5d42b24a3d88ca 0xb94372417589c2) (w 0x4440b244e18d0e 0x9f436e4a3f8396 0x93a520c66104a2 0xf62521c66105de)) (q (w 0x260a522c1cb0732 0x78c18c4983941e 0xf9408e8502948f 0x136c223800d0b36) (w 0x278a4c1c98309b2 0x41c0064a498b36 0x43c5184a4b822e 0x2936042815c9463)))))) (q (q (q (q (q (w 0x1d82527c7430ec5 0xcdc47f4a518e86 0x59252ac8d914a7 0x11943484a57821e) (w 0x122c2b085c294b3 0x1862245c1a5033a 0x16ac289456187d6 0x2976378831494b7)) (q (w 0x16420285411305 0x1cfc45649838e32 0x1ee252fc6a5087e 0x1c40d8a61916e) (w 0x186413e869094c7 0x9f41284a658c26 0x21aa533c69104ee 0x298621f800714c2))) (q (q (w 0x181a534c8b710d5 0x162c2b24a6b8dce 0x29be0b9856494db 0x184a536c17314d9) (w 0xe841304a718d12 0x167c5194a73871a 0x29d60f186089467 0x6940cf83630761)) (q (w 0xec63e287c286c7 0x186413b86d514b1 0xcd40fc861504a2 0x13b437686048dab) (w 0x1f1608489f48f87 0x27d61d287410f21 0x5a252cc1e3045d 0x1d7a068c4ef01a2)))) (q (q (q (w 0x1d343894a778e86 0x29ee0f1860a94f3 0x247253ec6f109d9 0x1b6a53fc9190cd2) (w 0x1cd2540c6e304ee 0x1a4a541c7190a5a 0x882540c6db1502 0x1d8211cc29b0472)) (q (w 0xe544cd4a858ce2 0x6e4543c3d907ae 0x2a2e25285d49513 0x23fa546c71b11fd) (w 0x1c6c5114a8f866a 0x2a4637484ee9447 0x1ee63dd87b9000d 0x13ba3ddc7170c25))) (q (q (w 0x2a5618b8a938de2 0x2a5e151829b07a9 0x1b7437184610d25 0x2a6e2d589149533) (w 0x81254ec067029d 0xdd43b14a9f805e 0x2a8e41088b49543 0x13ca552c4530ebd)) (q (w 0x86c1304aa781da 0x2aae0b881869553 0x62a531ca6304b1 0x1bac18a4aad88d2) (w 0x2a841ba80f9155f 0x206e40d82589543 0x2ac627786e90ebd 0x10fa559c6e70c09))))) (q (q (q (q (w 0xe14130486b90d6 0xe6c1c58260956b 0x13b43748762956f 0x2aee38583289573) (w 0x28d418b4abd93fe 0x2b0613c8324957f 0x1c4a561c0f9062d 0xc1a562c3230ede)) (q (w 0x24c0c540e781ce 0x2b2617b8328958f 0x1a565c68b0c29 0x296a3d9c7b50f66) (w 0x132c52d47b587ee 0x15c407c8986959b 0x245426587b4959f 0x1e644884ad18812))) (q (q (w 0x2b5642283aa95a7 0x2b5e21f88691176 0xa5c35283a71545 0x1dfa56cc78d0f22) (w 0x150439a4adb8b3a 0x2b7e2a0873a95bb 0x244a570c3f30c31 0x3d40a84ad195a2)) (q (w 0x2b960b7818495c7 0x230a4c1c98315a1 0x2540634ad1836e 0x2ba6375876295cf) (w 0x22e43f84aeb862a 0x6140498a1e8fe3 0x13ee27f84fb0316 0x23ca27fc3f30a05)))) (q (q (q (w 0x1c6456e4aed8b56 0x1d963a1876495df 0x153439d4af18cce 0x151438c873a95e7) (w 0x2a7e54f861295eb 0x1cd257bc59d0a09 0x6d40af4af98a9a 0x2bf653f875e95f7)) (q (w 0x69257fc6690ebd 0x2a8c3524b01836a 0x2c0e19f8af49547 0xd9e1b383650e25) (w 0x2c1633883790ec1 0x1cfe21f873f1121 0x5921afc35f0745 0x153419f88918112))) (q (q (w 0x2c2616483c4960f 0x2c2e19b871b0e75 0x98255ac38f1569 0x1e321c3c387072a) (w 0x16ec2f343958d3e 0x2c3e1ed8502961b 0x2c1a588c6670d81 0x1bbc3034b13836a)) (q (w 0x2b7a58bc317162b 0x1bb43144adf8e32 0xb6c55a4b198a2e 0xc8a58dc3d707a6) (w 0x9dc3bd870b04e6 0x2c7e05480c8963b 0x2032590c6970f19 0x26be10b8259135e))))))) (q (q (q (q (q (q (w 0x2c8e38c853d0e71 0x1ca431f85f70c6d 0x2c9e2dc851c964b 0x2ca626e85b50a39) (w 0x1d7a595c4df0a45 0x2cbe3028b2d8dce 0x18aa598c6970c5d 0x22ec4294b338be6)) (q (w 0x195c39d485390ea 0x81c1914b358a8e 0x1ac259bc25d0602 0x1a8c4f94b39891a) (w 0x192c39d4b3b8d42 0x2cca59fc547167b 0x1a5c3144b418d2e 0x2d1634b86c09687))) (q (q (w 0x164c5a3c4b50bdd 0x2d2e18f861a9693 0xf4c1ec82e91335 0x2d3e2dd85ec969b) (w 0x295a5a8c5950bdd 0x19a43b04b5380fe 0x18fc38b873a96ab 0xa6c1eb4b578e52)) (q (w 0x2d661c78ab51336 0xf4c1ec82e71335 0xb6c05482ae96b7 0xe3c55a8b591336) (w 0x165c3be42af96b6 0x2d760b8836896b3 0xc825afc3db0c11 0x6125b0c0210046)))) (q (q (q (w 0x19fc3bd4b6382e2 0x2d9e3cf8a3896cb 0x18da50ac29d1429 0xc0450a4b69809a) (w 0xcae1ec83250656 0xc8a50ac1190a0d 0xc9a5b5c6f90e1e 0x17ba5b6c6f90e1e)) (q (w 0xec40034b6f88c2 0x2dc605180c88763 0xc9a5b9c40d0869 0xb244684ac19582) (w 0x9c0c54b758596 0x2de62f9862c96ef 0x2dee33387410f01 0x12525bec27d0efd))) (q (q (w 0x1440604b7f8156 0xb344664b818096 0x266c1eb4b8392b2 0x163c2824b85838e) (w 0xe5c1c48260970f 0x2314166892c9713 0x2e362a389dc9717 0xf8c21f8a6910a9)) (q (w 0xe3c17483d894d3 0x1de4383861a971f 0xe4c19583d29723 0x9c13d82068657) (w 0x25e601489789727 0x2a0a292c52f0a49 0xd940734a838e56 0xd963d08b8c81cf))))) (q (q (q (q (w 0x28fa4bec11112f9 0x1dc51b4a3f865e 0x15863918560946f 0x2b82565c71d1595) (w 0x1ca459f4ae18e46 0x28563938a14967f 0x2c725c6c71d1721 0xb94520439d873a)) (q (w 0x2c760e18b5a9483 0x2b1223dc5b108f5 0x70c1574ac58e42 0x1b5638d86d4855f) (w 0x1a3dfc7bf000d 0x1ef400347b78f6e 0x1ef640b8258800f 0x96240bc81904b1))) (q (q (w 0x20bc17f4259903a 0x207641882fe9033 0xbfa417c83305fd 0x20d417f482d905a) (w 0x20c6433843e85ff 0x10fa419c869087d 0x21bc21f483590da 0x10fe438843e90cf)) (q (w 0x1352434c88109a9 0x21fc26a486d9106 0x21be44d85f489ab 0x17d2438c89f0be9) (w 0x22642fa487f913a 0x210e45c88428beb 0x202a3ecc8b90fb1 0x22e442e480b9172)))) (q (q (q (w 0x220645c88aa90bb 0x20b23dec8b90f79 0x22e4418482d9172 0x135645c84d49063) (w 0x1f422fac8b90be9 0x22ec40047d19176 0x20e645d88389003 0x228a441c8bb110d)) (q (w 0x22ec3db48879176 0x205e45d88168f6f 0x1f2a419c8bb1065 0x22dc3ef47cb916e) (w 0x200e45b88028fbf 0x2152407c8b7101d 0x22dc4304855916e 0x206645b881890c3))) (q (q (w 0x21ba434c8b710d1 0x22c4402486f916e 0x215e4588856900b 0x209a3e9c8b10fa5) (w 0x22c443c48279162 0x1e458800690f3 0x20d212cc8b104b1 0x22543e648359162)) (q (w 0x1f5644a87d48f9b 0x21623f1c8950fc5 0x22544314859912a 0x21ee44a887a90c7) (w 0x224a446c8951119 0x22543df4893912a 0x219e44a88668f7f 0x2022426c84f1099)))))) (q (q (q (q (q (w 0x213c3fc4809909e 0x205642788148ff3 0x1f923e7c84f0f9d 0x213c42047e5909e) (w 0x1f5e42787d69083 0x20aa3fec84f0ff9 0x213c17f482b909e 0xe76390839c85ff)) (q (w 0x13ea36ac6590da9 0x78c58b44fb836e 0x78c4fe8312909f 0x136c1f6800c912b) (w 0x163c28285031133 0xbe4531489b8e3e 0xc540f0889d85f6 0x8c103489f8632))) (q (q (w 0xc4a451c3271582 0xa043be48ab962a 0x119438488b18d1e 0x261438f85050a06) (w 0x9cc10448b78b1e 0x8743278a37049a 0x7e418183269173 0x12fc33084349177)) (q (w 0x27f622989f2930b 0x2c5e303860904d2 0x2d6e48586971211 0x1de25c8c2cf0785) (w 0x19c11a48b19162 0x2e5e0f18312972b 0x2e5a5ccc3db0a11 0x1e3a5cdcb550dd6)))) (q (q (q (w 0xaa40604b9d8d2a 0xac1914b9f853a 0x2cde59b83011743 0xf4c1ce829d04c2) (w 0xf825d1c32b07b2 0x20c40f28ba590a2 0xf125d3c6070c0a 0x2e4c0c54ba98596)) (q (w 0x181a5d6c3211757 0x13345304b2d965a 0x127c2eb4baf899e 0x2ece13e868e9763) (w 0x1dec3be832308d2 0xc525dac6ff0e0a 0x9dc5014bb7946a 0x298a501c77f0efa))) (q (q (w 0x2e8a5dcc20f0422 0x81a5d1c3930e42 0xc8c192802b04fa 0x2eee3bf877d0e16) (w 0x2cde1808b370649 0x2ef617382db04c1 0x2e4c11a805d0195 0xf3a5dfc22503b6)) (q (w 0x1c40604bc1874a 0x28b62d38a2c9787 0x2f1624c849f087d 0x325e3c66b087d) (w 0x1d243c64bc98212 0x1e025e6cbc51797 0x25c194868f0e16 0x1c840c58b93012a))))) (q (q (q (q (w 0x2f4633586be979f 0x2f0a5e9c7090a45 0x28c09d819d02f6 0x2f2e2d38bca9787) (w 0x1d3c5eac30116b9 0x2f661ea8bbd17af 0x1e442b387410ef9 0x1e2c2ea4bdb8b9e)) (q (w 0x20dc1c04bdd8d8e 0x2ebc2774bdf8f7a 0x173424c849f17c3 0x1d24068855c97c7) (w 0x20843fb8bc5099a 0x51c5f140d184b2 0x29b25f1c06500c2 0x29b63a685bf09ba))) (q (q (w 0x2f9625784b9088d 0x2f9e26f813901d5 0x2fa6084816f0606 0x46c5d780330019) (w 0x1c3c2f883290de6 0x246c39684090c76 0xd4c3c686950d2e 0x82c14880d10e96)) (q (w 0x8d411981df03ca 0x126424f8be3177e 0x69c24b85cd0b96 0x2fa40d588c31232) (w 0x18ec0bd8b8097d7 0x28c09d8413033a 0x2f3c383811b001a 0x173c39685670f02)))) (q (q (q (w 0x1a5434b878b1236 0x2fac36486c70cce 0x8941e588c317d2 0x69c1d287210d6a) (w 0x2ef44614beb8356 0x2fac59b83cf17db 0x1c8411281a70356 0x1c3f54beb874a)) (q (w 0x3c401f8bef825a 0x53c11980f717e3 0x28c0064bf382a2 0x32c064809317eb) (w 0x2fa45f9805d17ef 0x2fb25fccbdd092e 0x2fee11283cb166e 0x2f742528bf91185))) (q (q (w 0x2ff60e788c297f3 0x2f742528bfb17f2 0x2fae4898beb0e42 0x2fe643388a70cf9) (w 0x194030814717c1 0x15bc2d6843e97c3 0x2fee5e285d70baa 0x34407b81df07c5)) (q (w 0x13bc276869f10aa 0x1e4c43582350e96 0x127c5f1879112e6 0x28b42e685cb0932) (w 0x172453e835a81a3 0x1d2c002879102d6 0x210441082170706 0x180c21f87f9102a)))))))) (q (q (q (q (q (q (q (w 0x8cc1368a2d0cd6 0x1e442e48be1046a 0x19b421f88210e96 0x1a7434f89190cd6) (w 0x34436486c70d2e 0xecc3aa8309145a 0xdf40ef827081a3 0x1d2c34f86b71042)) (q (w 0x171c1f187910f26 0x23c5d784ef09e2 0x126424f886b10aa 0x1f5c4208a2d094a) (w 0x1bca047c3b101e2 0x1b1c3c282718bfa 0x13c448c85d50d92 0x52c06c808f01b6))) (q (q (w 0x19403083b101e2 0xc245168bfb17e6 0x23e06883b30eaa 0x34648a891317d6) (w 0x2fb21bec56909d9 0x69c0d583d517ae 0x15a42d385d28faf 0x2f5e10b822e94fb)) (q (w 0x1bcc34b8be18c02 0x199c3a086c1072a 0x171c1f1877f0efa 0x13bc27880d90ace) (w 0x2ebc3dc80f10296 0x2fcc42a806500c2 0x12645fd886b102a 0x2f745f1ca7d093e)))) (q (q (q (w 0x23c39083a50fae 0x28a2047c91301a2 0x175c36480d18ace 0x2fae0d6891097bb) (w 0x1ec45f58be317b9 0x244c39086b50b8a 0x17411a408f811e 0x2f8e3a7877c97bb)) (q (w 0x2ec25f6c0a30349 0xa0c4bc4bb18ade 0x1e040c58509179e 0x1c2c390859d023e) (w 0x62c5c9832892f3 0x25e4390859d023e 0x2fee00387e092f3 0x47c5ffc52b0a09))) (q (q (w 0x135c390859d1803 0x301609d800c9807 0x301e38283030a42 0x2efc604c273040d) (w 0x174c2d18c070652 0x1414283856707da 0x2efe29584d7044a 0x181430381e507c1)) (q (w 0x25e626b8978980f 0x302e41888850af9 0x300c0474c0d8aa6 0x303e0db88c4811f) (w 0x2452608c26f17bd 0x101c217408f811e 0x305608f85049827 0x274260bc7210b3a))))) (q (q (q (q (w 0x16fc2234c198b32 0x2d0a60ec5c11837 0x180c3644b438be6 0x23e1cf808e983f) (w 0x1afc5bdcb7b0f19 0x24c03d80ca9843 0x2dc60388b709847 0x1c4612c0a31361)) (q (w 0x30a63a583aa984f 0x2f0c0064c2b909a 0x32a5e1cbe90236 0x1ec2238c2d895e) (w 0x4ec5f64c2f8126 0x173c2d18c2f001a 0x2f0c5e785670b3e 0x2fb65f48a6d1186))) (q (q (w 0x46c617859f179d 0x30c635a8bec985f 0x28c2058b8100b5 0x25400680710276) (w 0xeb44618261185e 0x30ce5f48a6d075e 0x30d605180950181 0x1ad46188c331221)) (q (w 0x30de5b8800c9863 0x30c424b88c3185e 0x8945f48a6d0d6a 0x30c616582cd0562) (w 0x303a61cc2cd17f9 0x30c461c82cb059a 0x23e1cf8915011e 0x30c626b852b0a41)))) (q (q (q (w 0x276261cc6970d7d 0x15c453b49d98276 0x248461eca7f1877 0x310635a8c3f9226) (w 0x2d52621c5710bad 0x20dc1bd4c458e86 0xd44624c7bd188f 0xd444108bc49897)) (q (w 0x1da43af85d70e8a 0x19a42b88b2c989b 0x31060478c40989f 0x1d141a88831188d) (w 0x1da43af8499093e 0x313c33481df0d92 0x11f42ea43518ae2 0x31465e2843f0d8e))) (q (q (w 0x2e9e3738745174d 0x3132629c34b12d9 0x77c36083c3052e 0x15c4627866906a2) (w 0x1da4625875e989b 0x135c3938c009897 0x207c1a5878e98ab 0x4ec50e4c5790ce)) (q (w 0xfb462cc00d143b 0x316e08f8be90a0e 0x8d4305806507c1 0x314e629882098bb) (w 0x95c14b83c306f5 0x214462e81df18a6 0x171c62888311082 0x2d543af856b0b9a)))))) (q (q (q (q (q (w 0x1b0424c849f174e 0x147a5d3c6690d92 0x102c2238c518b82 0x317e0068c538276) (w 0x141c2c4859b07da 0x2fa426b852b0a0a 0x1d8a630c727023e 0x31846204c638e8e)) (q (w 0x109c05280c89883 0x1424130800d0842 0x1c4418083030a0a 0x2e4c04980950652) (w 0x47c1c881cf0316 0x159c2b889330e4e 0xb0c46489251896 0xac416682cb056e))) (q (q (w 0x250c33482250612 0x31340d68350814b 0x250c4a580a5174e 0x23e04783091882) (w 0x2fa4052cc23186d 0x2646393899086a3 0xc825d3c66914ed 0x76c0768c378692)) (q (w 0x301609c8c049883 0x308a600c4d71801 0x2474461800d0986 0x1e3a625cbe90276) (w 0x1f5a626c28b051e 0xd6c48e83a50f3a 0x13b407886f102d6 0x20cc1c183dd09e6)))) (q (q (q (w 0x20943f98839102e 0x9a41848c4d05a6 0x2fb21c1c1ab035a 0x1d043bd879d1866) (w 0xe7c0d581a70e42 0x16b42d383828fe7 0xac411285cf0fe6 0x1e4a1c1c39f0cce)) (q (w 0xb4c3f9c28b051e 0x172c33d88a91056 0x6b41348383089e 0x2545c043838356) (w 0x130c1a848399362 0x2fb649688c506a3 0x6b40d382b10706 0x1d045ce43838356))) (q (q (w 0x8c401f87b2973b 0x3dc0788603029e 0x12a427784ed00ce 0x229c418887b099a) (w 0x113c239867b1142 0x258a619c5d70ba6 0x6ac1c188d306a2 0xac41348c33034e)) (q (w 0x1c405188388707 0x308c5ec800d1336 0x2474461879d0986 0x20e65f4839f1896) (w 0x2f660d280951335 0x28c09d89b11702 0x2344617800d00e2 0x2e065368be9073e))))) (q (q (q (q (w 0x1b84617c6871335 0x20e2619c4c30f3a 0x69c5f681ab034e 0x1b8241cc1ab035a) (w 0x2fb6343878f0d2a 0x12a44398a7d1061 0x9843a58bec9897 0xebc1d6843f1042)) (q (w 0x24743ce83d5074a 0xad453e839f0372 0xf741588c4b0582 0x21d25f6c473092e) (w 0xb244884c4b9066 0x8c2630cc4b0952 0x3196030814f007e 0x12a4033812d029d))) (q (q (w 0x1c1d887eb10fa 0x3c461b81db18ca 0x318426684ef01da 0x89409f839f17da) (w 0xe0c3e183df07ba 0x20e42eb85d308e6 0x234a1c1c08f0562 0x20e60d381ab06a2)) (q (w 0x19ea1c1c3831241 0x30ca5f6c8311142 0x1dec46383a5173a 0x2e043ce8c0307aa) (w 0x6ac0d383930e42 0x1a1c4cd83d49867 0xe4c5c0879d18c3 0x2e060d581a71866)))) (q (q (q (w 0x30ce0d68c031245 0x2b9a4bcc9791275 0xf54463899b0336 0xe4c4bc879d1806) (w 0x2e042d185cf092e 0x66e0d581a71866 0x66e0cd883912c5 0x1e324bcc26917d9)) (q (w 0x1ef44114b818d4a 0x182a601c2d317db 0x8940cd4c338036 0x66e1c182b1011e) (w 0x1a1c3bd8b9d0dc1 0x1e741ea83a51336 0x312c2544b9d923a 0x1cb4204851c98cf))) (q (q (w 0x31ae134867a98d3 0x161c636c403088d 0x14ac60c85050a3e 0x31be390891309ae) (w 0x6c1f083b110b5 0x3b40928c6e98e3 0x19c637c151029e 0x182c1168c6e98e7)) (q (w 0x31cc633844b089e 0x31be23985a30b4e 0x31ba639c01b02a1 0x174c2eb8383011e) (w 0x2ff45ce419b8336 0x2b221c1c3930e42 0x206440d4ac983b6 0x1a943c74b9d86a6))))))) (q (q (q (q (q (q (w 0x66e0cd892098df 0x19d4169882b087d 0x16b43af8c4d04ce 0x6ac3a18a4f0b4e) (w 0x11cc633482b835a 0x1d7c33a85a70bae 0x18b43524c758e86 0xfc0208c570bfe)) (q (w 0x53c078812d18ca 0x313463a806702a2 0x20d43f58a4f04ce 0x19d42d388671166) (w 0x175c23987430ebe 0x4b4000810098af 0x20c441a87dd0fd6 0x19c0a8814f019e))) (q (q (w 0x175c239830918ea 0x1d0c3af86750b4e 0x1da262bc08f18ae 0x1f0a63ac67704ce) (w 0x12a263bc67507ba 0xdbc6314c7990f6 0x19d42258b2e98f7 0x214e42984a8965f)) (q (w 0x315a5fdcbfb0201 0x20ae0cd808f1056 0x25b43f9834b1805 0x76c61b4c57949e) (w 0x6b40d58c5698fb 0x66c63a882b0ba6 0x104316419b811e 0xa3c1448b329057)))) (q (q (q (w 0x19407b815098af 0x31fe2f9860698eb 0x13bc27983dd175d 0x320e23e86289903) (w 0x1946394c8588ee 0x20ae01f882a98e7 0x31aa643c44b07c1 0x17cc3024c89889e)) (q (w 0x30ce0f28c329917 0x323621e843b0951 0x323e488879d1239 0x115c3054c919242) (w 0x3c42be4c9388a2 0x21ac41a87b91116 0x155406a84d4992b 0x135c5ff44e789ce))) (q (q (w 0x32661cf8c36992f 0x181264dc08f1921 0x1f5a603cc0709d6 0x1c841c98bdb074a) (w 0x173464d89211222 0x1dfa3ebc19b0b92 0x24741c98bfd18c2 0x159c15889211222)) (q (w 0x2fbc0ed8c6497b7 0x199c3858c330652 0x1dfc3be80ed019e 0x1c841c9814f02a2) (w 0x2f6c490891100ce 0xe4c55e4bdb8ace 0x23c5ed4c338e42 0x1f5e3eb8c9b0336))))) (q (q (q (q (w 0x4025edc45712f1 0x27cc12c856f0fc2 0x30dc1b583c1074e 0x53c0a880ed019e) (w 0x4fc0ed822d03ca 0x6b41d982250612 0x16b42a982bf0566 0xe9c4568c6e98c3)) (q (w 0x31fc37389f31066 0x3184637cc930c0e 0x23c2a985ad17b6 0x1f5c15f82b30336) (w 0x31ac41088a898c3 0x32762b481009937 0x11d460386e70f19 0x1f8442d8c9d13e6))) (q (q (w 0xe9c64d82591042 0x33c61b836b0782 0x7940a7815101da 0xc2409f81db045a) (w 0xafc15983b3044a 0x301e0d685d5089a 0x326c5ed83a71459 0x31fc3738ad897b7)) (q (w 0x181a5edcbdb0c0e 0x1e341d386e71936 0x11345ed84750f26 0x23c63085d5180e) (w 0xafc15981ad0336 0x1c9c64b47d78fae 0xe9c3a5879097b7 0x315662a8922980f)))) (q (q (q (w 0x2af2630c4570c09 0x1c9c49f4abd8e42 0x32762048630992f 0x1de264fc5f31055) (w 0x36c0a64ca18cce 0x17fc37984d509ce 0x300c1a9834b0ec2 0x1724169896d1046)) (q (w 0x31342b585710356 0x2e02273c2650e86 0xb4c05d85c70936 0x22043e988270122) (w 0xf464f87dd0fc2 0x5440678bfb0202 0x8b40f284e7029e 0x31342b9857104ca))) (q (q (w 0x2f0c5ed44e78e86 0x25b41d288c31226 0xac40d381ab0b92 0x4b23e9c5710ace) (w 0x17cc10b88130f82 0x33c5fd8c730c12 0x3134118814f02a2 0x1e32440cc650e86)) (q (w 0x2e062d685d508ea 0x2f0e33b82670ec1 0x208c16980671101 0x139c3e98b811062) (w 0x15ac2b985710612 0xb4e3a18bc3189a 0x33c08088310fb9 0x8b40f2814f02a2)))))) (q (q (q (q (q (w 0x139e1d383c08203 0x40463789f30eba 0xc2416981ad1702 0x31342b585730ae2) (w 0x1bca080c7431786 0x1f4e3ab82d38bfe 0x2fea440cab30ec1 0xbc0064ab3819e)) (q (w 0x31ce2f986f298df 0x2f0a5edcbdb1225 0x1f5a5e1c67714d6 0x406047819b0202) (w 0x24620cdc687040d 0x36c27741018202 0x2e044f947d781e2 0xf141e1834b1947))) (q (q (w 0xf141bb83c30752 0xf142b9856b0eb6 0xf141a58bde8eb7 0x205442d4ca58786) (w 0x319463f8c5d042e 0x77c137822f1926 0x8d262ec3c5194a 0x270a652c1e500ca)) (q (w 0xf0a653c4d70a56 0x1d6c62e8ca98752 0x2e04419475b8612 0x1b9c6328217101a) (w 0x9bc1178c7f0c0e 0x15c41a58bdf03be 0xea418485690ade 0x4043ad83c50786)))) (q (q (q (w 0x54401f8ab28eb7 0x2f6a559c233029e 0x159c5edc913023e 0x31963908c9698bb) (w 0x2fd264bc1db0469 0x310411a4cab97d2 0xaa41304c4182a2 0x1d3c34380c907aa)) (q (w 0x27fc3bf84c305e6 0x324449088c317fa 0x19c656c391123a 0x2af44904caf80ba) (w 0x3b464b83911922 0x159c6578c9782a2 0x1d6c080808f1222 0x62a3adcc5d0ae2))) (q (q (w 0x1e746198b930372 0x23440e78bce995f 0xb741304caf995e 0x308c65580c89963) (w 0x24ec46384c305e6 0x32ca65acc011967 0x32ce02e8cb50e4e 0x10c25d5cbab186d)) (q (w 0x25c50183f50db2 0x26c406180c90536 0x4ec038840b0986 0x2eac08d800d0146) (w 0x24c45f48721073e 0x69c09f892d118a 0x20e236cc1ab035a 0x6ac4b188d305e6))))) (q (q (q (q (w 0xf541d287909073 0x1d043a78cb10722 0x1e743bf89ff0d0e 0x1746564cb58722) (w 0x2344613800c995b 0x5341058125196a 0x46c0848cad0466 0xe441128caf01da)) (q (w 0x6ac41c81ad034e 0x317427285710db2 0x8942b3875b0b92 0x231a36cc101011e) (w 0x19c0db875b9802 0x20e61848ca51566 0x52c0928cab0349 0x2eac3ad80ed0236))) (q (q (w 0x20e42d183a5027e 0x174c1b58ab300ce 0x31541e283c3194a 0x1b6408082250612) (w 0x20e66528ab28eb7 0x309e112813f1881 0x21d4620c3a9102d 0x174c59784730952)) (q (w 0x20e403383c30bae 0x248c1e2837706de 0xc243ad872718ca 0x1d6e36c8101011e) (w 0x19c46381cf1965 0x20e61848ca51566 0x169c4194c019802 0x31760ed860a98ab)))) (q (q (q (w 0x1d6c080808f1801 0x300439388389803 0x1d6e080808f0eb6 0x12a407887b910ed) (w 0x20e603080671902 0x3006613836b149d 0x11cc63a8c771072 0x112c22787c29957)) (q (w 0xf141cf89308f87 0x31d441c8c2706d6 0x174c2398cab0f86 0x1b64080808f0bae) (w 0x180c3af4cab8eb6 0x2ebc43584ed0ab6 0x8cc3eb803f0f72 0x31d441c814f046a))) (q (q (w 0x31d441c4caf88e6 0x175c2e987c308e6 0x32cc1d98c969967 0x175c2e987c3195e) (w 0x1d6c36c8101011e 0xbcc461475b9956 0x16b43c84c97923a 0x20ec1bd834b1957)) (q (w 0x1d7c3b187b904de 0x320427786e9099e 0x6b41848061028e 0x4ec6124caf994a) (w 0x308c612c00d00e2 0x230c17984c317d2 0x32ce0d581a7123a 0x230c049816f1849))))))))) (q (q (q (q (q (q (q (q (w 0x13cc076818b030a 0xe443a1875f0c06 0x32bc11a82330416 0x32b2612c1ab034e) (w 0x32ca656c1ab035a 0x309465682330416 0x23c3ad8bdb17d6 0x31023adc6d90202)) (q (w 0xf141e18c7b06ee 0x47c1b58bbe97b7 0x23143938a4f036e 0x125c0808bdb1246) (w 0x11cc59784a910ea 0x23c36c85d70ba6 0x1b640808c0100ce 0x321c2258852977f))) (q (q (w 0x182c1488c1090a7 0x2f7a5edc34b045e 0xd2c5ed81df0752 0xdac613806710a6) (w 0x329418483c50786 0x214e2eb85d308e6 0x26442018c050a3d 0x16642c3852b088e)) (q (w 0x214c491893109ae 0x40404785d30b46 0x1d6e5df86d90eb6 0x19c2548c5510e9) (w 0x175c59785d308e6 0x2ace1848ab290a7 0xe0a429cca510a6 0x248448e88c305e6)))) (q (q (q (w 0x1e3a1c1c067092e 0x32945594bbf8e96 0x1d6c2eb88530706 0xe0e36c8101011e) (w 0x1f0c239883917e5 0x23c63a85d70ba6 0x4061c186d90202 0xbcc1a8438397d6)) (q (w 0x6ac4614351834e 0x1b641a8891c8db3 0x246404781010706 0x112c2278970811f) (w 0x219c45386788203 0xa121c1c44f06a3 0x298a3adc0950d0e 0x168c2e9483986ee))) (q (q (w 0x30bc37248538a3a 0xdbc273497187aa 0xacc15f881e89cf 0x23e04789149567) (w 0x27ca052c1b70149 0x1d3c3c04bdb980e 0x304645986a49803 0xf52612c74d088d)) (q (w 0x70c4b84c278386 0x25c63ce82f30986 0x310629584d718d1 0x98262ac6950f19) (w 0x1d3c31b8631054e 0x1dfc3be86870e0e 0x32b6204843498d3 0x12dc2234caf8c8e))))) (q (q (q (q (w 0xd8459b4cb3895a 0x32d63a7877a86c3 0x27fa65bc4730ba5 0x1aa431c4cb98ace) (w 0x16b42d388669977 0x16b42d3886a997b 0xdf6266837c997f 0x1412660c39f1579)) (q (w 0x1afa661c4d70a5a 0xaac55a4cc58cda 0x70c58e82af1636 0x2ad62b885d2855f) (w 0x12862b784a10bad 0x2482174c2e91961 0x112c3024b1b8ae2 0x331e26b89909963))) (q (q (w 0x1472664c7450ebd 0x316a665c4030b82 0xc041944c5b89ae 0xb7c6378261156e) (w 0x46c611843705d6 0x3336261800d00f6 0x333e20580710869 0x10d2666c4c3199a)) (q (w 0x167c2238403095e 0xe7c03d811b179e 0x284c1fa8432979f 0x34205807119a3) (w 0x33343d78a6d179e 0x230c62d81b717d2 0x1cac38d82250b8a 0x1cc604787310a6a)))) (q (q (q (w 0x325e7c1390019 0x287429a8be9198e 0x3336395853509ae 0x18dc31882a70441) (w 0x1c4261843499a7 0x10d450984c699ab 0x335e2428434898f 0x9421644c7898e)) (q (w 0xfd42164cd9886a 0x244c1648bf299b7 0x333439880671222 0x4342834731811e) (w 0x2e865d0832497e7 0x247266ec711073e 0x1cc439d8cdf8cba 0x23c29a872b0e36))) (q (q (w 0x107c2368c6c99c3 0x1d343b58b930832 0x1c4c56285230eda 0x287400683030272) (w 0x167c13e87808833 0x111c1cf8323040e 0x102c09d851f0b82 0x1c4426f84dd001a)) (q (w 0x1e0220cc4190e12 0x10bc385846108be 0xe7c1f48b611742 0x332c28e85bf088e) (w 0x106431483f719ba 0x17e448d86970be6 0x17143d7864b044a 0x1c6c398873b0cba)))))) (q (q (q (q (q (w 0x338404785350e56 0x29fc36044199232 0x246c49082cb0d2e 0x1872398c911123a) (w 0x1974398476d8e86 0x1cac20c87350c96 0x1cc604785350e36 0x16b465f886107fd)) (q (w 0x1c2465c85d2958b 0x2d0c1fb851d19bb 0xe7c08d818499c3 0x4e400688530ace) (w 0x28742918193032a 0x8445628ce119ba 0x2ec45a18b3307ee 0x246c34b8c5b1226))) (q (q (w 0x192c32e8919123a 0x1c6c39584190e6a 0x64e398808f0a6a 0x181c59982270d81) (w 0x106626f800c832b 0x1e643d18c5b187d 0x1c6c0c983310e72 0x64e04785350e56)) (q (w 0x168425c8bbd1845 0x24c0c5818102e6 0x302398c3910236 0x1c45c9820704e6) (w 0x1c4400683230146 0x2cdc5f4873118b2 0x8942e288c30722 0x1e6466681ab034e)))) (q (q (q (w 0x64c5f583310e72 0x23c38d872b0a6a 0x47c55b8324811f 0x23e04789148327) (w 0xc8a398c3030651 0x1c143bd8ba10336 0x1a5c0ca419b8dfe 0x121c35841958be6)) (q (w 0x2b1664285d490a7 0x229a5f5c04307fd 0x19e461fc3e310b2 0x321665b85d698b7) (w 0x2b1423a84710c51 0x32de16283c4958b 0x13ca666c26d03d9 0x1d8266ec3df01ee))) (q (q (w 0xa841ea4ce186ea 0x1cac29c873899c7 0x1ef4450867899cb 0x33a61f5820699cf) (w 0x4aa675c3930649 0x2772676c0070fd6 0x44419249dd8a82 0x33c625585ec99df)) (q (w 0xaa40584cf38b7a 0x2712058c1a1033e 0x1e5c4e34cf58d2e 0x33de0428164938f) (w 0x1b020bfc17f0185 0x1d40064cf98cd2 0x57c0b1810519f7 0x1fc08a816499fb))))) (q (q (q (q (w 0x1e7c390832a99ff 0x34063cd87788657 0x1de2681c58f0a05 0x4d44e44d058cfe) (w 0x12c5b449c98a66 0x341e012800c96d3 0x342638a87990e71 0x58a685c3030019)) (q (w 0x1b40de8d0d8266 0x3446097800c9a1f 0x2ed2689c5a313b1 0x1240b2419b8336) (w 0x4d40af4d1582be 0x33a61f68ce89a2f 0xf8a68ccb6d0c31 0x34763d98d1b90a2))) (q (q (w 0x1cda68fc4d90a11 0x260c3194d218e52 0x17dc30a4d238c62 0x43c03c815a9a4b) (w 0x18fc2fb87ba9a4f 0x34ae26b85229a53 0x348a674cce90a05 0x34b6394863f0bee)) (q (w 0x1202697c69d0f19 0x1024216448188f6 0x135c2804d318a6a 0x195c29a873a9a67) (w 0x2cf629a8b3c9a6b 0x34de0e18bbd079d 0x14ec69cc3eb0a01 0x33a629d8ce89a77)))) (q (q (q (w 0x1b9269ec58f0efd 0x46c5e44d3f897e 0x350e2d285d29a83 0x14bc6a2c4bf0bd9) (w 0x154c2ac84ee9a8f 0x279619689e49a93 0x2e6a6a5c5bb1a8d 0xb42824d4d86ea)) (q (w 0x295a6a7c7190a02 0xc0c6374a5780fa 0x1df2637c321064a 0x31bc2844d518732) (w 0x269e29f89a698df 0x354e25f852f0bc9 0x355608e83ed0a05 0x13163cd84c50bd5))) (q (q (w 0x179a6abc4050c61 0x1cb464e4d59892e 0x35763a186f29ab7 0x57245dc7251175) (w 0xfac2834d5f80fe 0x9f41024d618e46 0x35961cc877e9ac7 0x57a6b3c2ef1489)) (q (w 0x1cb44e14d69837e 0x7e419683209387 0x35b630885089ad7 0x336a4b3c71f12cd) (w 0x200c0f74cdb99b2 0x35c61f586169adf 0x11fa5c3c71f170d 0x7c0ae4d73867e))))))) (q (q (q (q (q (q (w 0x28e200fc10f0316 0x14b42904a398f2e 0x6f45264d758e56 0x293619b8324837b) (w 0x192c6bbc7290e69 0x35ee19e8d689af3 0x1cd2526c71b1499 0x35da6bec7290c8a)) (q (w 0x15c2904d7f8c7e 0x11943474d818a3a 0x135c2968d809b07 0x13742234d858e56) (w 0x284c291851f090a 0x1543958535086a 0x4ec2934d878096 0x14c43d087349b13))) (q (q (w 0x19fc30a4d8b8e56 0x361e6c386369b1b 0x28e26c7c1bb0bd1 0x168c2f24d918dfe) (w 0x4cc0d24d93892e 0xbc43714d95839a 0x35ce2a68d729b2f 0x14ac60cc71f1831)) (q (w 0x6ac5454d9989ae 0x367620885269b37 0x367e38f811315ed 0x10da6d0c99b079d) (w 0x36961fa8da3895a 0x276250cc7091431 0x1c746824da78b82 0x2dbe5b7877e9a0b)))) (q (q (q (w 0x36a63cf81d90bd1 0x36ae2dd852f13b1 0x17aa6d6c4b50bcd 0xe440c24daf897e) (w 0xbbc3724db183a6 0x36d61f585029b67 0x7342f74db78232 0x36ee26d85049b73)) (q (w 0x1a4265ac67f1969 0x136c6b04dbd8506 0x37062fb86189b7f 0x27ea6e1c5bd0bcd) (w 0x1c745b249fb8f3e 0x1404384877896cb 0x371638f845d08c2 0x371e39684090c71))) (q (q (w 0x2a126e4c1d90bd9 0x6ec2f34a8586ee 0x1a426e6c5951b97 0x16142b24dcf8502) (w 0x374e326873a9ba3 0x1ce639585350e71 0x270a6eac2cb0d8d 0x361c6694dd789be)) (q (w 0x361e32584090e56 0x361a6ecc2410865 0x2244514ddb8bee 0x12f404b80ca9147) (w 0x1c6c1988736897b 0x377e1cf89ec9bbb 0x378637284870db9 0x185a6f1c5a30ba9))))) (q (q (q (q (w 0x1aac36e4de583b6 0x36de2a18db69bcf 0x34ca6f4c57109d9 0x13742904d3387d6) (w 0x37b615086b29bd7 0x1c3430c8d630c25 0x12fc21b4def8df6 0x41e0838dbe9be3)) (q (w 0x27b26f9c1af0789 0x1e5439b4df58f36 0x1c7c2804df78e2a 0x1c9c1934df98b1e) (w 0x1c5c59a4dfb8232 0x37f62b38780966b 0x15246ffc08902c5 0x58645181609c03))) (q (q (w 0x26da451c27b0409 0x5dc1b449b78bee 0x1484209841882ef 0x1ac21b4c72d0a3e) (w 0xc0419144198542 0xb544f04e0383f2 0x1aa416c86dc93c3 0x1cea702c77f14e6)) (q (w 0x381e394854d0e2a 0x10fa704c4cb0a2d 0x329a705c4570aa6 0x14f44d64ca78e5a) (w 0x18b41498212935b 0x12bc5bf4e0d8c52 0x383e0a285d496ff 0x30061308a731801)))) (q (q (q (w 0x384607980fb0761 0x384e0f183750cf9 0x385625584b5088d 0x1bec3848b4b0f01) (w 0xd741304b4b8e1a 0x227644e83149c2f 0x2812699c7231a65 0xde43b14a058266)) (q (w 0xbec00e8cec9c33 0x386e27583150632 0x1be438383990ef5 0x1f4c1368ce69c3b) (w 0x387e3b1876108ae 0xe8e12d825f0745 0x1412710c4710801 0x19a43034e238a82))) (q (q (w 0x331e2958cc69c4b 0x1752075c6fb01d5 0x2d7c2844e278356 0x38a6333860696bf) (w 0x22ca715c9cb0a29 0x2e0435284a910f6 0x17542e9844d0f1a 0x542716c5ab035a)) (q (w 0x1a3c3bd4e2f80ce 0x151c39e4e318b26 0x38d62a6873c9c67 0x14ac6b04e378cc6) (w 0x1f3c0344e3989ae 0x38f61b587809c77 0x21b264ec5f71939 0xcdc6724e3f906a)))))) (q (q (q (q (q (w 0x16ac5904ce58e36 0x1c146fd4e418e86 0x16ac3c64dfb95ea 0x19e43b04e438e86) (w 0x391e2b889869c8b 0x299a65dc21b1975 0x299e30a861908ca 0x380a724c1bf1b41)) (q (w 0x392e1968725070a 0x1422726c1410a31 0x18da727c72307d6 0x184a728c21d081a) (w 0x213421f4e5388c2 0x395e2a387349cab 0x73472cc54913d1 0x28a61b58a289cb7))) (q (q (w 0x397623582830d1d 0x56a448c5491121 0x215c41e4e5f8112 0x173a41ec37f07c6) (w 0x16743be48578b56 0x398e38485089cc3 0x2c7a587c0ed161d 0x2240ae4b1f85ae)) (q (w 0x1c242a18d9e9ccb 0x39a624285ee9ccf 0x174a735c44d0af9 0x39be2d58e6d835a) (w 0x39c625f853b0bdd 0x2e0423886e914b5 0x115c22686c89ce7 0x39de24b85d49ceb)))) (q (q (q (w 0x10ca57bc0ed15ed 0x15c45754e7987ee 0x375e0988dd69cf7 0x1b7437284870d65) (w 0x1a1425d86e49cfb 0x3a0629b89c29cff 0x2ffe26b871f17fd 0x164c5b74e838b3a)) (q (w 0x3a161cc8a1a96df 0x39c0b987530e25 0x1c7c57b436786ce 0x2bde2358dbc8ea7) (w 0x330a35ec6bd1911 0x135c6ba4c898e32 0x34ce2958d329987 0x375a083c543020d))) (q (q (w 0x1e747424d758a6e 0x348e3948d229b7b 0x34ea59ec7291679 0x117c6e24d3b8e46) (w 0x32d638e8cb49b8b 0x381a4fdc72113f5 0x1c947014dd78c96 0x37ee19b8dfa9c07)) (q (w 0x226a65dc6491975 0x15d463b489b8a76 0x22e600488b898ef 0x64a5dac6f51769) (w 0x1bd40cd41938e4e 0x2eee3908bba8337 0x384a637c72718dd 0x9945e14e0784d6))))) (q (q (q (q (w 0x2fde0db8bf69787 0x18e2702c6491c09 0x22e231ac6350e02 0x11343e1463980ee) (w 0x22e62268b2e8f87 0x3342080c5750201 0x32597c433005a 0x37c5954e1380ee)) (q (w 0x15a42b7843e9657 0x29d62f98a749d0b 0x35b26efc5971bbd 0x1df43bf8abd0e12) (w 0x35b608f839f0b3a 0x108437186ab088d 0x81c3478243047a 0xc94130802f08ca))) (q (q (w 0x1d3413e85050a12 0x1dfc384870b0e9e 0x47c1cf89ff157a 0x62a11ec71f0b3a) (w 0x10863bf82439cba 0x8c2743c1eb062d 0x13ba744c21100c2 0x3a363bc8e8b8ace)) (q (w 0x3a3e5c981bb0315 0x3a463a6858b13fd 0x1dfa749c65f1bed 0x13042f74e9588ca) (w 0x33be1998cee9d2f 0x5440a780cf18e1 0x3a6e09385149d33 0x49c530c3f914c1)))) (q (q (q (w 0x181274ec96f0a26 0x15b42764e9f8cd6 0x3a861d88d1d087e 0x3a8e2ba8aa509d9) (w 0x13b43b1801b1071 0x1f7407e483989de 0xccc72f4ea58f66 0x3aa613281f09d4f)) (q (w 0x17a2535ca6b16a9 0x15642e74e699cd2 0xa4c3634eab8aaa 0x1ba46974ead8512) (w 0x3abe07c884e9a5f 0x1afc363826917f1 0x32de0d48cb69d63 0x614154827f1c2d))) (q (q (w 0x9fe0d089e70306 0xaa602a80590a3d 0x385e024804d0a3d 0x2c2dd813906d1) (w 0x114c33689f28017 0x2ca2759c6090c0e 0x1e3275ac72d0812 0x100275bc7490b5e)) (q (w 0x3a2c2f34eb990ca 0x16bc2d889f29d17 0x1e0e17c87829d77 0x3af637c870d0a11) (w 0x3afe2ea844d0ba5 0x26ae39587951355 0x1cec760c7291235 0x1a74350895c9d87)))))))) (q (q (q (q (q (q (q (w 0x3b1e09285149d8b 0x3b2673588351115 0x27ca64ec6411939 0x2462765cc67058a) (w 0x2241284ecd83c6 0x9cc36f4ecf8cc6 0x1ecc3e34ed184fa 0x201a76ac06b1da7)) (q (w 0x84a76bc1ef0f7e 0x1e4a76cc81b101e 0x14c44e34edb8b62 0x3b7e2d585d29dbb) (w 0x3b862d285690ba5 0x23aa771c67f0dc9 0x3b962b385710f02 0x6460c481910315))) (q (q (w 0xc5a74ac4631d29 0x8c1244ee783c6 0xa040c54ee9849e 0x385c4d84eeb8506) (w 0x15da154c1370552 0x3b5a4d8c831110a 0x385e18983150032 0x3b5e140827707a9)) (q (w 0x1afa776c32f19fd 0x3bbe34e878d08e6 0x1cb410e84130c6d 0x3bce0678ea49de3) (w 0x3bd62d485a510d5 0x140a77bc28f0d49 0xfb408b8ef98a86 0x3bf6325873c9df7)))) (q (q (q (w 0x17a277fc5ab12d9 0x1c4450a4f018b22 0x21ac4308400942b 0x3c1634b8cf89e07) (w 0x129a783c6530c25 0x1c5c69a4c4b9896 0x19c44f94d358e56 0x38ce32b8e328ce3)) (q (w 0x8ca5fdc4d317f5 0xec475c4f0980ce 0x2a7e54f86149d73 0x882785c4d30de5) (w 0x14c1b14f0d80aa 0x3840064f0f80ae 0x28c40ae4f11805a 0x33b428b4f138392))) (q (q (w 0x9ac13786069e2b 0xdb41b988209e2f 0xbe417d8bb89e33 0x3c762b88aa09e37) (w 0x27ca78fc7b9197d 0x3c8e1b78f2186ee 0xf0a769ced300d1 0x200c40d4f25835a)) (q (w 0x1d142b6875e9e4f 0x1bd438283229e53 0x3cb60798cec9e57 0x3a72797c0590445) (w 0x1efc4094f3187be 0x3cd62b58b3a9e67 0x18aa79bc1db0631 0x19ac4f94f39844e))))) (q (q (q (q (w 0x78c7124f3b8cda 0xac1024e258be6 0x3cfe06d86f29e7b 0x33363048ccd0c09) (w 0x1e327a0c2f90625 0x179a7a1c5ad0d42 0x14a62c885bb0a52 0x8d27a2c6270461)) (q (w 0x5327a3c1df057e 0x18227a4c12701e2 0x2de27a5c1e507be 0x10fa7a6c21107f6) (w 0x643044f4f8b62 0x3d4e07c8bb69ea3 0x1b227aac3a7177d 0x2c327abc66b0f86))) (q (q (w 0x34bc2894b0d8a5e 0x1cb464e4f5988e2 0x10fc3fe81b2993b 0x3d761a589d69eb7) (w 0x1b1a7afc067094d 0x3d8e2398f618d3a 0x8ca7b2c4c10bcd 0xe643c04f678522)) (q (w 0x1d142a9875e9ed3 0x17542b58bc49ed7 0x4a41d84f6d8ba6 0xdc43b04f6f824e) (w 0x3dce4f98f718e8e 0x27ca7bac44f0cf9 0x2f142ea4f7784ce 0x20d4445857a9ef3)))) (q (q (q (w 0x179a7bec5b11ef7 0x11447bd4f7f8a76 0x3e0e26085ea9f03 0x1d7c7c2c44d0d7d) (w 0xe9c40f4f878cde 0x132c7514f898752 0x3e2e2a4815e9d47 0x35927c6c479087d)) (q (w 0x13fa7c7c79f0b2e 0x205410944ff823a 0x3e4e0888ea69f23 0x2c847cac6e70c55) (w 0x20dc1bf4f978d2e 0xa5c3154f998f7a 0x125c2174f9b8522 0x3e7e29b8e649f3b))) (q (q (w 0x10047d0c4790d8d 0x4a43db885f1c42 0x132c4b78513024e 0x184094814c9f47) (w 0x3e9e02182329f4b 0x145c7d4c4010076 0x20cc21f885f1ede 0x3eb66a48f631f57)) (q (w 0x3bca7d7c1a91721 0x25bc2898fb18082 0x3eb47d14fb38996 0x132c27784f108a2) (w 0x1bcc34f8be09f5b 0x205406c87491d6e 0x217c43287b71066 0x3e825f0c0411f52)))))) (q (q (q (q (q (w 0x3e862898be11eb2 0x8d27dacf030a2d 0x11dc28b4fb7803a 0x3e227ddc96f1f73) (w 0x16bc7d54fbd8f7e 0x32947d18f571ec6 0x23bc46c89190596 0x3d5e48e861f0996)) (q (w 0xd2c7d1c26b103d 0x8cc11a87bf0522 0x50c09483c3078a 0x9ac1e24fbf8282) (w 0x8cc117814703e2 0x382c68e84ec9f83 0x189c36386c1089e 0x1efc1d888071f82))) (q (q (w 0x25bc28b8f6307f6 0x3c407b84cb1f7e 0xfec28b4fc38596 0x38227e2cf6f0762) (w 0x8441fd8233006e 0x21647c48eda9c13 0xefa7e3c3e314d2 0x3f264178353069a)) (q (w 0xf742768e0b0c09 0x145c23b855b10d6 0x3dc2658fbf12de 0x1ee47e486f301e2) (w 0x3dc2658fc50f7e 0x3f2e2f98e0901e2 0x3f363cd839f16b1 0x13b21acc3590ab9)))) (q (q (q (w 0x301a630c3dd18c2 0x1a8440f843f0b5e 0x31ac63f82271666 0xafc7e287bf1152) (w 0x2cca635cf4d0566 0x21ac74e822708fa 0x31ec275856d0c12 0xacc15f84cb103e)) (q (w 0x3dc3dc87bf0be6 0x165c660422781e2 0x5047dd4cc18f36 0x15b41a9886b0782) (w 0x1d1c63d836f0de6 0x132c3df87b9103e 0x1bca7ddc0f101ee 0x3f242bd8fcf8aae))) (q (q (w 0x3f467e287bf111e 0x145c6a484771ef5 0xc247e8812712de 0x13c41ef84ef08a2) (w 0x3f467a685f30996 0x10fc74e83f91905 0x31fa641c4cb1f8a 0x83c11489f30cee)) (q (w 0x8bc0ef8b3a8453 0xbf41148fd39666 0x11dc2f987430de6 0x49c7a4896f0a2e) (w 0x17cc265856d1906 0x11447e882299e9a 0x132c27883df09de 0x3f562de84469fa3))))) (q (q (q (q (w 0xe7c7488daf1436 0x27127ebc1bb0f36 0x16c42898fd988f2 0x3f762b68fab1fb7) (w 0x159c2658fd712be 0x3f7e0d4806a9faf 0x352423b897918fd 0x3d244b78517045a)) (q (w 0x13bc2288c6b024e 0x25e626584f107be 0x2c5c3ab82fd0de5 0x145c116847718fe) (w 0x320c0938f4912de 0x17cc7a689790ada 0x13c41ef84ef08a2 0x3f5a4bcc2b30996))) (q (q (w 0x132c27784f108a2 0x3f5c7d6895c9faf 0x13c41ef8fd1129e 0x25e448d4fd18996) (w 0x15ea7e8cfd10596 0x3dbc6a48fd7911e 0x13c422885170a26 0x153a7f0c4cb09de)) (q (w 0x3f8e2198431097e 0x3ea47f2c43d0af5 0x3eaa7f3c865111e 0x3dbc4b78d4908ee) (w 0x13c42288fe11fce 0x3f627f3c4cb09de 0x3f747f34fe988ee 0x13c41ef84ef08a2)))) (q (q (q (w 0x10027eec61f0996 0x2194447857b087a 0x1740a681291ede 0x4fc28683f71fc6) (w 0x13943978fe11fcf 0xf7c277845107b6 0x191c30f84cb09e2 0x8c430187609fd7)) (q (w 0x203440f82170e8e 0x4a41dd87b70f7e 0xf7c7a4814d02a2 0x1bca7f6c2b3057e) (w 0x1d841e085fd06a6 0x1efc40f874706de 0xfdc28b8127028a 0x3fb402e80611fc6))) (q (q (w 0x139439786471fd6 0xf7c1ed813f0a1a 0xafc30f84cb09e2 0x3f447ee8f570566) (w 0x38b27abc5fb027e 0x94c78b86e70be6 0x3c941e2834b0702 0x38842894e2d835a)) (q (w 0x25e477a85d51fa3 0x13bc2b884511c5a 0x21943dc815100ce 0x49c3df883f1ede) (w 0xf7c0d6814b0252 0x3a12716c4cb09e2 0x38b41658fad12ca 0x13bc0d6814b1ede))))))) (q (q (q (q (q (q (w 0x38b626584f107be 0x3eaa7d6c4771061 0x3eb4442857b0452 0x13c41ef84ef08a2) (w 0x11dc6a48e2d0996 0x8a44bc8f028453 0x13c427784510d6a 0x18423b8d490996)) (q (w 0xc247168f5692f3 0x3d5e7b78f4e9c5b 0x31aa716ce2d11dd 0xb2c15f82b31f76) (w 0x17cc7a68c611f96 0x3c407b83090996 0x1847d34c6b9c5a 0x3eae7b783b10a2e))) (q (q (w 0x95c14883810779 0x50c7a38233042e 0x11dc7d443818282 0x3efc265896f0a2e) (w 0x3dc2658fab10ca 0x301c40d43bd81e2 0x3f7677b8bbe9f97 0x206c7f1cf890b62)) (q (w 0x1ee43df88b51f96 0x1ad407880f70762 0x206a7e5c2b3057e 0x1e3a7eec8af1fba) (w 0x10fc77b8c610dce 0x31844194feb916a 0x1a941ad88ad0dde 0x20840b58bbf0e96)))) (q (q (q (w 0x16bc3fccfeb0ff2 0x53c23b83b90776 0x4a4030896f0a2e 0x1ad407884cb1f96) (w 0x3f2e1de82b3057e 0x1b9c2ff836f0ec1 0x85c7dd881b0462 0x4a43dc87b7101a)) (q (w 0xafc07880f70286 0x15b463d4fbb8566 0x1d8a7f5c86b1036 0x2aca7f6c56d0e8a) (w 0x4a43df8fbf180e 0x3c407b896f1fdf 0x2acc1658fe29fe3 0x20ec40683811fc7))) (q (q (w 0x1ee43db87bf116a 0x50c0948f6f1e8e 0x8c41cf8c7c8703 0xb2c030804312c6) (w 0x145c23b83bd1d72 0x4fc265872f0702 0x3c407b80ed0766 0x38b46358fcb1fe2)) (q (w 0x3eec7df43818612 0x20ee63b80f101ee 0xee41dd8fed0ff1 0x3fac3dc8061029e) (w 0xef416582bf0566 0x31dc41d851708ee 0x3c407b84cb0702 0xe067168c6b1fe2))))) (q (q (q (q (w 0x174c238856910d5 0x132c2ea85131d7e 0x31ae3e185d68ff3 0x1fe42d48ef51d0a) (w 0x6b40948f6f0f72 0xe7c2cb8baa8ff3 0x38b633b876098fb 0x3ae21c0c38111dd)) (q (w 0x3eee07880f708ee 0x28ba7e5c6650861 0x155c379882f06a6 0x25bc093830909de) (w 0x1bca7f5c4cb0be6 0x13ac2ab86091592 0xd644174ac981da 0x1d2437943598dd6))) (q (q (w 0x1c841cf8ac906b2 0x1bca564c4cb0612 0x24842b6874506b2 0x1efc6418feb1592) (w 0x132c2f98f4b18c2 0x25bc09481270612 0x5143f98f6686b3 0x1e4c2ea874b0756)) (q (w 0x1d163aa857b0f1a 0x1d123f9c353105d 0x223c27784510702 0x10f43db88451ede) (w 0xf7c75c847908e2 0x25bc093812909e2 0x2b26265851306b2 0x2b247f5c9c51241)))) (q (q (q (w 0x13c41ef8eb908f2 0x4a409384cb0a26 0x85a564c35912de 0x3fc611882350512) (w 0x11c43a2c4790e89 0x144c742856f0ad2 0x3fce447896f0996 0x245c7f98e210ba1)) (q (w 0xca461b870b16ce 0x4fc3978721073e 0x50407685130702 0x132c4228f6f10ca) (w 0x1edc4068ff103b6 0x2b240a1812701ee 0x3fce4b7812906b2 0x16147fac595088d))) (q (q (w 0x24847ec8eb89fef 0xd6456480f71fe6 0x25bc28981270252 0x1e9c7e543598996) (w 0x3d6a564c4c10bd6 0x52c03384770b92 0x320c0938f490a2e 0xd641c084ef1a92)) (q (w 0x17cc6308f4b1e9a 0x16bc6414f498996 0x3d2c6308f4901e2 0xd6426585f31e9a) (w 0x3f847d688849e93 0x13c42288d490af6 0x3a127adc4cb09de 0x1840a64fad9ede)))))) (q (q (q (q (q (w 0x10027e5cf6f0762 0x3f2c42f8517000a 0x3f8621f88331ede 0x13bc2288d490b62) (w 0x3fce26584f107be 0x145c7fcc0430461 0x3fc27fdc12900c2 0x1edc28b880d0286)) (q (w 0x3dc2658ffb1f76 0x20b46234ffd81e2 0x18043b386f3069a 0x154c2ad84ed0c06) (w 0x311e3018a76905b 0x1f4c3b04fff89d6 0x1a945df87f30696 0x6cc62682cd103e))) (q (q (w 0x13b4800c1df0e86 0x22b4116814f1ffe 0x219c3fe8f6f1f56 0x31dc07b843f1066) (w 0x3c47fe81df105a 0x16c426583091fe6 0x1cbc64c89310b56 0x3ff40ed80ed027e)) (q (w 0xd647a483811fe6 0x3ffe2d58916905b 0xe7c194870b16ce 0x40040a750038e42) (w 0x2214456822d0af6 0x219c3fe8f6f1f56 0x16c421f88311066 0x3c407b84cb0b5e)))) (q (q (q (w 0x311c27650019ffa 0x31dc7fe84cb2002 0x76c8018921188f 0xc247f98ffd01da) (w 0xd647a4882d0b56 0x1e7c5dd43598702 0xd6447743818726 0x165c6d7842086b3)) (q (w 0x15ea416c1d30f3e 0x3adc7bd4f49910a 0x1c45fb4ff38eaa 0x30ac3c94bf7801a) (w 0x3472615ce850f1a 0x40060948ffd824e 0x1d043c6500588a2 0x3b8a804c781200f))) (q (q (w 0x1e4a771c6530f36 0x8c411a86270772 0x347400a801d18ea 0x203c15f881aa017) (w 0x8c47f882350512 0x301c8028015003a 0x1d1c722500d8252 0x20c44f988a11c8b)) (q (w 0x1144805500f8ada 0x40463a38760a017 0x100440b843d0af6 0x220c44388630cf2) (w 0x203440982cb057e 0x8d40d683bb0512 0x7463a82311fe2 0x24448059005002a))))) (q (q (q (q (w 0x144c27784f108a2 0x25bc09481270996 0x24b47c28ff2a017 0x3a1480486670cfe) (w 0x5bc5fb4f858ace 0x303c2cb84c1030a 0x174405d8927118a 0x13b468e844b08aa)) (q (w 0xfe415880a11f0a 0x3fc411a820f0c4e 0xe7c0ed82030462 0x20343ed872f1932) (w 0x1c9426585130f6e 0x114c53b40a19252 0x2fde2ba84ed08ab 0x144c1fc8c0f9d42))) (q (q (w 0x94c10b4c998996 0x3fc475481f10466 0x28464c89309f0b 0x20343df88071f0a) (w 0x3fba050c3090f6e 0x3dbc0508c99824e 0x3b407b81410286 0x49c1ac813f2016)) (q (w 0x2c82050c96f0252 0x19fc5b3891d0e82 0x30ac7f7c919122e 0x1c842b383b32012) (w 0x83c3138c2b8726 0x347400a801d0462 0x25bc094812707f2 0x13bc27884510a26)))) (q (q (q (w 0x10f43a24ff38996 0x218c42384011c42 0x2034409880f1106 0x401400a801d1fe2) (w 0x144c4b781291fe6 0x13bc27884510766 0x20547f847458996 0x3fac3138479087e)) (q (w 0x7411889210ada 0x11443a29005002a 0x25bc09484ef09e2 0x174a3a2c4cb0a26) (w 0x1c2c5b389171d0a 0xe4c39081db0652 0x3fbc7c789169107 0x13b468e844b0ba2))) (q (q (w 0x8d414486271856 0x3e141fc88830462 0x1edc40687bf100e 0x174626585130612) (w 0xfe42e88c0f1241 0x1efc40688071f0a 0x5040a18f6f0f6e 0x2843a280ed01ee)) (q (w 0x25bc28981270252 0x2861ac83090996 0x17242e8c7551ef9 0x220e31186f28e8b) (w 0xd2c5b3c34d177e 0xb34160900f1d76 0x1d0c21f87fd0366 0x172426589310b62)))))))))) (q (q (q (w 0x3d223a2c7450512 0x16c4607c831201e 0x1d141dd82cb057e 0x8d411882890b92) (w 0x3ff463a8015003a 0x13c46a48fa508a2 0x28426584ef06b2 0x20342d888328e8b)) (q (w 0x5400e87451fe2 0x3e9427784511ffa 0x13c41ac80a11a92 0x220c4eb47458996) (w 0x27cc607834b069a 0x6cc16682c10e86 0x10fc40a87fd1fe2 0x8c414485c90996))) (q (q (w 0x174449085b1046a 0x31d43a283b30b92 0xd647fe8015003a 0x11447d280a11a92) (w 0x174626584ef09e2 0x53423b806514d1 0x352422885d10a2e 0xd6426584ef09e2)) (q (w 0xdbc72245d18142 0x1d2c5b383c08e8b 0x3aa45598231074e 0x132c0a089111f7e) (w 0x20343df88071f0a 0x3dc0a180f10f6e 0xc241ac81290ba2 0x1107)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(5,1040455223477985427),(15,66498889919009148279898245),(71,8412530502476195242009),(80,448185073570266925975965343769),(82,114361021644945),(88,67102983767830900373586054),(104,1153060605445120093),(115,12081062043),(117,9039706321523815121043),(128,68725181653069),(131,125908376821907),(176,4949472509237705193106983221379220),(186,1126021967399051411),(187,9224227824150620029075),(191,66800826099900788803485832),(200,1004423675800354956),(201,959367887847833774),(202,508966138433806377),(205,633901773785923822537653264552),(222,972861642219094161),(275,1393936788026603599885788560500985222347792390),(276,137489862583289191900399524744240646266900),(284,101716705206406),(286,1153060608130326709),(289,72544293960510362747142292),(300,220455974060076),(312,4501496501875354673202),(319,67103500276664964442407060),(340,8191327264454321750151),(343,1153027619828441233),(361,4501496501875354517541),(372,132504104681649),(383,1842004136921817106),(400,846777897163456660),(405,76472859994754359898669204),(424,33853944789827131569438764),(428,54710091988561822652997657),(431,9298023808193998979227),(432,75869098218849482701185192),(433,8191219155523746316430),(434,136905372737720),(435,76171403532808471092560027),(436,8523395679932774531204),(446,53332421550148),(448,626466576952146184164456439976),(449,33853944789827131770781740),(451,12953559214),(458,67077793366063),(462,9445872477612233072813),(465,1135012671898681519),(472,224851335888900),(478,252566065287033447161404792853),(524,131957436039345),(528,633901773527669423098173849748),(543,224306412503116),(554,68725651382341),(573,5839118351),(575,9187586568370605457577),(576,4058707082415199346758),(581,67707742001203571661652110),(592,436895898266763281),(606,8892253978219376681096),(610,76473450434700800018350225),(611,594281344819665946943039864968),(618,14351972260597132320786),(624,77380587593332631719485609),(627,68723839295520),(637,8006846303025088307334),(639,1031445275444158597),(641,990910679573102740),(645,9261364524272049627284),(655,999917878962077846),(658,123709488226454),(660,1013428127954239648),(688,1044961022799683748),(744,448185073570235399676109201428),(762,213861857525859),(779,1062977070777794724),(782,67077793439806),(794,1071984270166769830),(796,8523422683936004055175),(824,309519165997544756920166334510),(862,1639378441399312433),(874,636377351706831180215142916232),(876,79171347030041),(920,9002857884217016221843),(924,1153058410180829368),(926,1153058409375531192),(927,192970331111500),(930,901258131664140871547753029676),(937,1139529467276443669),(941,76473450268042321884119185),(946,68726725247036),(950,68727060881470),(959,1153060608667254972),(961,382838957635182617),(985,213856219611140),(986,109407917236306),(987,216055242866692),(988,218254266122244),(989,9187541525778134745284),(990,213858904293420),(991,222652312633348),(992,3318039),(993,55531042119757),(994,1098981675520925843),(997,3252489),(998,3318025),(999,3350793),(1000,3219725),(1001,37782953708079925550268453),(1002,3318029),(1003,414377896640176147),(1004,3186959),(1007,3252501),(1009,3318037),(1010,3350805),(1012,3252503),(1014,1153060608666992819),(1015,3350807),(1016,3186971),(1017,1819488887564034066),(1020,2048763556633712892450439201701892),(1022,3350817),(1024,3219749),(1025,3252517),(1026,3285285),(1028,3350821),(1029,3186983),(1031,3252519),(1032,3285287),(1034,3350823),(1035,216057927548972),(1036,1787960941393371154),(1037,217707194990636),(1038,1801471740275482642),(1039,222105241501740),(1040,224854020571180),(1043,3285297),(1045,56631425687559),(1046,76472970819354881758298260),(1047,1819486138784964626),(1048,213861052039244),(1049,216060075294796),(1050,220458121805900),(1052,20771662115917615945649282286008549382),(1053,20771256490009068192967910698753646613),(1054,2515266401832800720248480370884612),(1056,3350845),(1057,3187007),(1062,3350847),(1063,486444288650321940),(1065,131957436063918),(1066,3252549),(1067,53332488675408),(1068,3318085),(1070,3187015),(1072,3252551),(1073,3318087),(1075,222657145061452),(1076,14647120165776485146642),(1077,217709342736460),(1078,14757800630218742456338),(1079,218259904036963),(1080,224307217989731),(1084,3285329),(1085,3318097),(1087,222108194734179),(1088,563009333827764284),(1089,3894670828974690956797548356116503),(1091,3219821),(1094,3318109),(1096,8301863588420205617300),(1097,3318111),(1098,454900949786730537),(1100,117112149942406),(1101,1139534415078260870),(1102,18135842856281024290144260),(1103,18135842856281025699545094),(1105,810740302977540228),(1106,3285357),(1109,486444289120182308),(1112,633901773896676373164203933900),(1115,633901773527669425848832401556),(1116,68726255394893),(1117,8449437547607555735699),(1158,977380083239649332),(1202,463924093772251215),(1203,1139548160517644476),(1204,101167217877125),(1205,846777897163497605),(1206,8389378110),(1207,51682885672982),(1208,9335137996363531780241),(1209,6308913214),(1210,8523332619641111781512),(1211,10268852361),(1212,2687377286285523377746954451378867952752427017),(1213,73751596286481079238598804),(1214,1098984424098644121),(1215,51682885394454),(1216,117107988676740),(1217,1121523314164293729),(1218,8892344072204706979976),(1219,50583374045204),(1220,84122774159492),(1221,10268893316),(1222,84122774151309),(1223,9002984002601855647877),(1224,972894631594729605),(1225,1157564209166024768),(1226,1157562001754161216),(1227,8302007711854148894856),(1228,833250047998459944),(1229,12953575596),(1230,7969862735735947444360),(1231,60480052568134),(1232,119305065365528),(1233,119305065463832),(1234,977380085454241844),(1235,8302025742199402438809),(1236,534845713204365852970920181800),(1237,9335174030110970544343),(1238,9445854497302006997205),(1239,3763397025106856566790),(1240,3542193746401240399948),(1241,1153058408301527209),(1242,1049444273005002792),(1243,76473561187228334610489557),(1244,9003074083391570215081),(1245,106115288473640),(1246,101715093749800),(1247,101709120864280),(1248,9076843046387410722982),(1249,1040450275608510614),(1250,8389509214),(1251,9335174032859279851704),(1252,1108009217821393049),(1253,7382745171),(1254,118210855846020),(1255,833265441161150488),(1256,9003002018649834406093),(1257,47834460618772),(1258,977386682524106816),(1259,8389509182),(1260,122060287959175),(1261,14563876948),(1262,1153058409979486392),(1263,9113790554088039424148),(1264,106115355779241),(1265,990910679573176468),(1266,77380144655277889508679840),(1267,999883789940473998),(1268,9445818456959310561440),(1269,7382745139),(1270,9445872508951536042172),(1271,139104663568468),(1272,62129319837744),(1273,3320765255823988736044),(1274,16845889630),(1275,9002970478057333629075),(1276,7895891064022731325464),(1277,9335178524913699397813),(1278,32946549349750620708782124),(1279,1153060609606779061),(1280,109407715909714),(1281,77380587606836832189685934),(1282,972861642084778119),(1283,84122639433780),(1284,62129319952446),(1285,1139529467276443796),(1286,121510666346702),(1287,14832804046),(1288,101715093651496),(1289,1044953874564694152),(1290,7969952814327443906713),(1291,101716168220792),(1292,1153060607593439420),(1293,1153060609002676412),(1294,1108004270019068039),(1295,10402971780),(1296,69219120699700039325655188),(1297,9445854497302006636713),(1298,6641553030194527731764),(1299,72846340790327503502999688),(1300,1153060607592603709),(1301,1013428677844189334),(1302,6510305342),(1303,6308741171),(1304,10268876934),(1305,16980353230),(1306,46733808001044),(1307,1040432680804884615),(1308,1139548161390158005),(1309,131407076188334),(1310,77380144857964063808397509),(1311,972883634532065416),(1312,77380144857937673180225672),(1313,8892199939422498898056),(1314,9445872482560236716185),(1315,454896551270359060),(1316,118761551667348),(1317,117108257235078),(1318,9187325324955051303060),(1319,8389361724),(1320,8389492796),(1321,136901614051380),(1322,136901613223960),(1323,7969822195093433688197),(1324,454892702644117542),(1325,53332153090118),(1326,45633759518740),(1327,33854018585810625662386222),(1328,255042852133805447216663412740),(1329,2140029502323630850052),(1330,623995533130310267332200071364),(1331,41875631369449486008200246413030097032),(1332,3689754181594427990020),(1333,4612194984565687156772),(1334,16980336855),(1335,1126021967399051474),(1336,76473561146694288360972484),(1337,16980091054),(1338,463926291520200745),(1339,8389492828),(1340,76473634987712128990462130),(1341,486444289657053225),(1342,53332421550112),(1343,131956697178221),(1344,633901471333153050184327495884),(1345,1153058409375523029),(1346,563017031214440493),(1347,1153027619828400288),(1348,140750441873584),(1349,508960090515308561),(1350,16712114228),(1351,136901614182452),(1352,67626139820052),(1353,50583239548948),(1354,414377898519330836),(1355,9445602263833211363488),(1356,633901471333153050184327233708),(1357,14362091615),(1358,184665178586136593),(1359,604186074354943536044875022504),(1360,4612100396326712680473),(1361,33854018585804027250196524),(1362,563017029805252677),(1363,81919790981188),(1364,1040433780048076967),(1365,990895284665188492),(1366,8744680032226770059404),(1367,67623992074260),(1368,563009333223923732),(1369,1819489987478298665),(1370,563003286044188704),(1371,12685058222),(1372,563000536661000252),(1373,9261364506677514371220),(1374,77380587498732848476881044),(1375,382843355278901268),(1376,9002839869819446468756),(1377,382835108740366361),(1378,463924644199129120),(1379,8117414157133011886213),(1380,22655840274701733926335406429243268242964625891464),(1381,9335097462319832473764),(1382,53332153114694),(1383,4612122915425703338009),(1384,1318928),(1385,141304224751680),(1386,1765446242529656878),(1387,27203708975713415401521198),(1388,36876370028337545041420332),(1389,1153060608667197628),(1390,9445854497302812360917),(1391,1121531562716471480),(1392,8560320698775009263749),(1393,238708374114467845),(1394,990895282853150867),(1395,7674638263316085088398),(1396,68725651243059),(1397,563000534983155732),(1398,963862685744357416),(1399,1153058410315186389),(1400,130300517253180),(1401,9187586568371679199385),(1402,9187586561773334364313),(1403,138554573168781),(1404,9445854497302812360857),(1405,972878684850667668),(1406,1080989263284093020),(1407,563017031214735452),(1408,999903581149773966),(1409,9187586561773334241433),(1410,563017031214342189),(1411,1121489226686472340),(1412,292766963879641105),(1413,9187586561773535666329),(1414,1013430876867526816),(1415,990910679572062229),(1416,130299712094256),(1417,136900540309652),(1418,59380406312996),(1419,250093509938992619872183500836),(1420,495452589698629654),(1421,138544975421525),(1422,1153027620096901265),(1423,7674633757517434462344),(1424,67077793439838),(1425,9445854497301537136824),(1426,1121523316177813670),(1427,74357239914028594649227462),(1428,9076811514592278274246),(1429,9076770979995400183955),(1430,563009333827960868),(1431,70126110225840184721842312),(1432,62129319755814),(1433,60480052568102),(1434,1121531562515243192),(1435,73752887558569537844977832),(1436,131957435981998),(1437,4095641104608263618604),(1438,1121530463137751224),(1439,1121530463137833144),(1440,62129320009766),(1441,62129320009798),(1442,62129655570480),(1443,9445746396616225038496),(1444,9445872500154570481824),(1445,626468994951359375908892221589),(1446,9445818439364976771232),(1447,9445746394417134698656),(1448,9445746394416664912032),(1449,972878685320454277),(1450,563017031214735420),(1451,1121523316177961144),(1452,9445872513900345041084),(1453,1080990366486618164),(1454,1126004373065261234),(1455,604181237950603191448037507108),(1456,846777897163235461),(1457,990895284665188500),(1458,9445872513900143747260),(1460,9076843046387410083975),(1461,1022420481855627428),(1462,1022418282630906004),(1463,77380587521266241387331744),(1464,936845490254913671),(1465,8560329700476370092167),(1466,1080943079768596521),(1467,8117414159882596286597),(1468,56631627399206),(1469,76473561092628545058742366),(1470,9445872497403912102053),(1471,1071978770998018193),(1472,67076719501344),(1473,8855464055267173736489),(1474,9445746381770670342316),(1475,9335065929974743187604),(1476,139101174472878),(1477,8855301925678172479529),(1478,77380587570812985120686244),(1479,77380144655275690485457056),(1480,508942496181780497),(1481,125355601207437),(1482,216195324518277137),(1483,454896551270432809),(1484,9003002017000365129797),(1485,4612194980714644938793),(1486,2324523968508660645906),(1487,7047444454062500708488),(1488,9002857885867424759941),(1489,633901773084789919550507647136),(1490,1747442840008957956),(1491,68727060865116),(1492,508942496047636512),(1493,41210692803473677302574517615045312660),(1494,564567155771016743521914978452),(1495,3136320334185749331972),(1496,508960089911697440),(1497,1080994217999302821),(1498,633901773785977887723682726069),(1499,382843355748802580),(1500,31131979875570177766735876),(1501,633901773084911518939671339176),(1502,106115355779217),(1503,7382483003),(1504,7121289990348714803263),(1505,68726255132717),(1506,1837530776884428881),(1507,15053052130835049431118),(1508,99515802632324),(1509,7382769755),(1510,15053052131384536842321),(1511,118207634522244),(1512,508967237811044429),(1513,9261373529272213880982),(1514,1126004373065261237),(1515,88859811093664354722414598),(1516,67102504152482784566427789),(1517,28413077526199610064093228),(1518,75319768064036),(1519,4575067281746565644332),(1520,10322992789143160175457771769787639394716998623236),(1521,9445872510600199241915),(1522,14631444625),(1523,968371786755506323),(1524,14429888659),(1525,1468220762757849127),(1526,167679415926828),(1527,387322213545590788),(1528,25995041243861188786429956),(1529,73752444949314404689027219),(1530,80274080784516),(1531,68725181661261),(1532,37480722248671019093557292),(1533,26297236003449925537939460),(1534,12953329680),(1535,1139531666433941652),(1536,9335151509363248971948),(1537,33852284393686771224117264),(1538,14429642884),(1539,6308765755),(1540,1026918033095172228),(1541,4575211414528975290444),(1542,4575220423377497473100),(1543,152463117677869349081837802291996481929260),(1544,14905473675745324285998),(1545,7969930302377627287687),(1546,9003002018649834406069),(1547,1139529467276443829),(1548,1139529467276443853),(1549,122609976590540),(1550,14967038156),(1551,4169419068205819101221),(1552,626471412470813042770552012880),(1553,936845490254913669),(1554,139105066926284),(1555,9445602264933595480209),(1556,1432212305764409390),(1558,7637744768020833730696),(1559,1139543212782264511),(1560,1108007568553975958),(1561,77380587498735597255950484),(1562,6494033124651959386247),(1563,614076294861681134167680811156),(1564,62129655570512),(1565,68726725288021),(1566,1080989263283888213),(1567,1643868844672458756),(1568,127008492937429),(1569,563003285440167968),(1570,68727060865084),(1571,1393935426897318482580493641685239739929796629),(1572,2361457992901419450412),(1573,3542180230654153293840),(1574,8187682863),(1575,4612194980717128228900),(1576,972895730905170070),(1577,981903480452644999),(1578,16040018014),(1579,56631627227183),(1580,9076770979996205465732),(1581,33853944789819434383802372),(1582,90716957876292),(1583,8043753311868067922052),(1584,454917444139106381),(1585,68725651243067),(1586,134702322122836),(1587,4132476041012858945552),(1588,42540427923887284501318277863484997820),(1589,3726679202636424126496),(1590,119861197504711),(1591,544758000333941088814342766726),(1592,3099395315889445421062),(1593,549495786166698034),(1594,382828510462550021),(1595,68726255427661),(1596,14942367147398458343440),(1597,68725651284027),(1598,42041865968848337170699733651499974804),(1599,59380540940324),(1600,30528771529027799841030148),(1601,17115798344727454071571910245534973956),(1602,53332488609824),(1603,1459212464192790532),(1604,1121517267924459668),(1605,59380540940356),(1606,1513271053555212304),(1607,141304223629376),(1608,141295566585920),(1609,55531578957860),(1610,2515249074903823188992562502352900),(1611,106114751266832),(1612,232759023920489500777988136964),(1613,307042983687456031321362907180),(1614,130857387729111),(1615,56631627014151),(1616,9445872513900345000045),(1617,302086689357514680561196957728),(1618,454889953395154949),(1619,127008023158934),(1620,35737349513248),(1621,67076719501374),(1622,8560329700476840444040),(1623,8892371093803612373128),(1624,486444291670548557),(1625,16175022289),(1626,9445872508951535780027),(1627,292766964148019217),(1628,1153060609606459485),(1629,9076883578782177681577),(1630,222657614962764),(1631,217709812637772),(1632,9335137992514435580052),(1633,1121518367436087446),(1634,508967237811044397),(1635,118211795656837),(1636,68726725247067),(1637,1108004270019068111),(1638,88255311515560969450618884),(1639,8560262145932203794567),(1640,70126110225840184721735812),(1641,74357498236005667501834374),(1642,8892375597402098376839),(1643,8560293671679284527240),(1644,1044953874766020741),(1645,70126110225840185393381574),(1646,454914145603756037),(1647,16712015984),(1648,563017030878896181),(1649,77380070868302694651912352),(1650,1153058408234393753),(1651,33853944789819433645621292),(1652,68010194880076613185478804),(1653,76473560971029160861778068),(1654,108099036648620036),(1655,9002857884217955917977),(1656,9445746397715736682656),(1657,1153045214162182304),(1658,68727060881502),(1659,7969822190145161560209),(1660,563012083211083824),(1661,84122438541444),(1662,65288783476248604302295172),(1663,7969822201690503454853),(1664,76473782561672966145056988),(1665,9335065929974743072916),(1666,9445872513900143747292),(1667,108311694352518),(1668,9335174032858675683512),(1669,99517815898244),(1670,7969822190145161461895),(1671,972878684850626695),(1672,84122774061188),(1673,118761685311583),(1674,7969822190145161560199),(1675,7969961814928219381908),(1676,604184865318294815096062640276),(1677,1747451636101980164),(1678,3689691126247949647876),(1679,9003002020299101733012),(1680,9445854496202495418552),(1681,9187550532977523703905),(1682,9003074085041173471396),(1683,6789122479188201316485),(1684,1121526065091354820),(1685,9076770979996407218326),(1686,1121527164602982497),(1687,62128715882575),(1688,9187523510828929777860),(1689,125908847091925),(1690,136904567349432),(1691,7121298999747664085137),(1692,9003042553245705347282),(1693,1031448024491663570),(1694,9445872506202488479932),(1695,9445818463007429894320),(1696,12147925126),(1697,436899747497435168),(1698,9445818456959444779168),(1699,9445818456959444770976),(1700,52232909922324),(1701,1153054010859249824),(1702,4612194980714980483113),(1703,9187469459386929922181),(1704,9445872513900345000129),(1705,9445818456959444811991),(1706,120960776315013),(1707,9076870068535266394319),(1708,8302034753247350358097),(1709,1071984270166999255),(1710,68726054076466),(1711,7969714099905612644485),(1712,1031443076219551892),(1713,1067452079008948356),(1714,1153060608667254977),(1715,77380587593311189632098457),(1716,7969862735735947444372),(1717,8449478083853298245780),(1718,9445872510600803426485),(1719,14647165178680061501444),(1720,1062977070777933988),(1721,1121531563521417369),(1722,127008022667411),(1723,9445854496202495418584),(1724,1153058410180960472),(1725,9187451432340009697428),(1726,9445854496203099398360),(1727,9445854496202428293336),(1728,9076798002144061571207),(1729,1080994217999245484),(1730,1121518367436087431),(1731,1121523315976626344),(1732,9076798001593970114695),(1733,9187577559523157352663),(1734,76473561187228334476247204),(1735,1153045214564942040),(1736,1139547611500126389),(1737,9445746396616224137297),(1738,8302034736750447935623),(1739,77380144857964063808102545),(1740,139102651064525),(1741,508960090515251217),(1742,74357129229057803783684231),(1743,1139529467276443801),(1744,7121289990348714901664),(1745,8892375597402702774408),(1746,4888635187575022654969480385462404),(1747,118761685901447),(1748,76472860125378542650794137),(1749,15101255815),(1750,8302034753247350726816),(1751,9445818456959444811936),(1752,8302025731202339782804),(1753,77380144848956864553558185),(1754,1031445275444158612),(1755,1031445275242569881),(1756,9445746396616225063065),(1757,9003002018649833898131),(1758,139104395829441),(1759,1031443076219043987),(1760,9003056070092773687460),(1761,8302025743848535875744),(1762,9445872495206566863053),(1763,1071984270166909094),(1764,77379554490087314971697305),(1765,1013431976714764496),(1766,1013431976446263501),(1767,1135039063399170237),(1768,9224385468831423414426),(1769,75264709168100248393285801),(1770,508967236401635369),(1771,1139547610426048665),(1772,70125667422908825434661029),(1773,1121523316177952936),(1774,9445854497302006735029),(1775,9445872508951536083125),(1776,9445818463007429746864),(1777,122602056712224),(1778,1062977070777794597),(1779,77380144848956864486310063),(1780,563003285440184388),(1781,9076798003793396162710),(1782,131407076245681),(1783,70126147096801536703266948),(1784,8892375602351109079176),(1785,436884902009765905),(1786,9335137994716412084412),(1787,9335174032860353724600),(1788,9335065929974743187652),(1789,9187523500931043066009),(1790,9335178535360133562461),(1791,7969822195093433688214),(1792,8301863588420205617302),(1793,8449455565305607004329),(1794,77380587593334832286630057),(1795,901253294632539205489865859109),(1796,3800421139084214607879),(1797,1837528577726980174),(1798,10847149439983603220486),(1799,3579091732646768861193),(1800,1842018980395655174),(1801,92918531563652),(1802,15101280465),(1803,247606143699950350403966746630),(1804,563017029805056045),(1805,230282539526668469289428901894),(1806,1153060608667312321),(1807,2535603291678992921266053890555941),(1808,1468229559052197894),(1809,9187577547977010069652),(1810,4612194981816908029993),(1811,436900846270357521),(1812,130298906689572),(1813,60479448473622),(1814,563017030409093165),(1815,184665178586120209),(1816,42540427933790804778689814218281549996),(1817,1153058409174278328),(1818,1153058409375269017),(1819,1153058406153920665),(1820,125908511531156),(1821,15089544747482167164932),(1822,9335178535360133824573),(1823,27204004159657838140555282),(1824,563012082741289047),(1825,68726859505751),(1827,563003285574426644),(1828,7121289990348714901657),(1829,1031430430090764457),(1830,3468379737510098706453),(1831,1031445275242807444),(1832,9076843046387410346119),(1833,73753035317191154398240964),(1834,175378145067084),(1835,9445854497302812360929),(1836,9445818456959310102681),(1837,1153054010859290777),(1838,131957302001805),(1839,6789163015433339715732),(1840,9445872513900344942780),(1841,9261364524271848161428),(1842,7969754636150751019156),(1843,139105066983577),(1844,9445746396616225054880),(1845,12839492372788973043793),(1846,436900847075991577),(1847,436899747228819481),(1848,9445818456959310536864),(1849,436896998047211552),(1850,62128648724528),(1851,114905475432480),(1852,1044953873960206407),(1853,4612122914324513988628),(1854,77380144848956866029813934),(1855,77380587593332632860598448),(1856,1040449725516685462),(1857,139102651064468),(1858,1837521980522930254),(1859,454892702778163205),(1860,463893304023654407),(1861,557140121031340012155456602132),(1862,633901773896676370955582980116),(1863,68917073743762315646640276),(1864,140754468692149),(1865,9335174032860353331369),(1866,1153060606586691772),(1867,9445746396616224669841),(1868,25390246427772384673071110),(1869,423386199231766547),(1870,17115717215089039464917264092310323204),(1871,508962289807368260),(1872,2535548814157015163209898149330948),(1873,563017029469773901),(1874,1918569481602930360324),(1875,6678482550991082406036),(1876,10773348927599706152964),(1877,53332421533776),(1878,62127776063527),(1879,3984951630216428855321),(1880,307043285955912527111399260236),(1881,279804977871408416812245041188),(1882,1040455223679320279),(1883,7382720599),(1884,3763487110841554223108),(1885,3505273228957730586668),(1886,1022438075987951764),(1887,53332622811168),(1888,16712130662),(1889,9187577554574280949862),(1890,131956831281231),(1891,83019436843090),(1892,37480131907821365780660300),(1893,2271852729299684337512623165022254),(1894,125347882672165),(1895,9187307307807158861977),(1896,8892402627796626940069),(1897,885524789128048197636),(1898,1475820599486753849348),(1899,9445800424966601416864),(1900,2140029502325107515398),(1901,60478978646078),(1902,9335174032859279843512),(1903,53332488675360),(1904,436899197473169440),(1905,9335137994716411986096),(1906,5071206586985648889196275609280536),(1907,454892702778335252),(1908,8560118009301034123397),(1909,1067474069577007252),(1910,7969862734087149789317),(1911,67077793480783),(1912,8560329705974398263431),(1913,1918569482702643314692),(1914,1783478785128718412),(1915,13503521126143398363185),(1916,990909029164458132),(1917,120960574496901),(1918,1153058409308422328),(1919,68725987008574),(1920,9445746397715736731808),(1921,3763541157889266212870),(1922,563012082741321776),(1923,9003096605238199337156),(1924,216195324652494865),(1925,549493036447842323),(1926,95668787273879),(1927,8191250690617682165895),(1928,108312298430598),(1929,7969682573058617966726),(1930,26297162157911442179801092),(1931,55531914371117),(1932,1842007985816510510),(1933,31131795439656287464644612),(1934,4612122914324849532953),(1935,3579096234046903074820),(1936,309512213530320782689804173358),(1937,37782252628212986168188974),(1938,436884902143983641),(1939,161082346160172),(1940,68726725238869),(1941,1112492474403037348),(1942,25691629129781720024924164),(1943,126457193283751),(1944,140213118581642789757407029574218696302598),(1945,162179173105668),(1946,309518561313305554164793163820),(1947,90713736257556),(1948,4058747620857078947877),(1949,34156176249234388490338350),(1950,810742502202318997),(1951,549493033964593171),(1952,32989308690468),(1953,67077122302031),(1954,4095641094160554164232),(1955,454899299512557576),(1957,454917444138770437),(1958,463926292795170823),(1959,1837520880809992268),(1960,454917442997755909),(1961,382843355748802585),(1962,7382507579),(1963,28715309021635661319561220),(1964,508958440778506319),(1965,307038147467718293178493861892),(1966,68726859210811),(1967,831924723608170158328480210953),(1968,62127776325680),(1969,62128782958640),(1970,8302034753247350358161),(1971,283753167957860360),(1972,9335178535360133824705),(1973,68726725271643),(1974,15053106176229332729888),(1975,1842020078028251140),(1976,68726724976693),(1977,309517654139239919536151314476),(1978,13429788191944442781740),(1979,27203708975711765798461486),(1980,15053052124237509902368),(1981,4575224926977527496780),(1982,37480242610808754581200972),(1983,8302034753247149424800),(1984,4575224926977527496773),(1985,9445746397716004733073),(1986,5963751411287831749918539980521476),(1987,563017031214809165),(1988,222105711403052),(1989,8301863583471933505684),(1990,1837529676902924359),(1991,139104060448961),(1992,1841997539046645766),(1993,815244452025278614),(1994,67627347927078),(1995,62129319952422),(1996,4575080794195117850668),(1997,56631426015279),(1998,972886384317628497),(1999,7932861148003331915924),(2000,1260130955706094159103519910849021463878623236),(2001,1819487788455018533),(2002,391835709247488007),(2003,319781964573900807),(2004,12027736546106338050089),(2005,1012661249297499906464179961860),(2006,240188478356786131135161884676),(2007,508942496181723153),(2008,2619671858843062804484),(2009,28412966877247168307175428),(2010,252566972055261712116812529670),(2011,310774765319159813),(2012,427889798859579414),(2013,30831113664392051436986374),(2014,2398360480549229871108),(2015,1764730582231425007311378505154564),(2016,48518850248057717441857877894756474884),(2017,18777434776265417956711869554173878293),(2018,123616465476733266517180420),(2019,2231312671613581839798668552929284),(2020,14905261974123822055442),(2021,123615874973725988535549956),(2022,9335178535360469409973),(2023,441403896880578610),(2024,98531217857769513719308294),(2025,255046176790489844744339136550),(2026,123710025187532),(2027,15053101663283588055116),(2028,68725785616455),(2029,68725315878991),(2030,980482364800457493232830758956),(2031,653651987263137681299793297412),(2032,16949482578548358722854334613755691012),(2033,8194999682815145423031869446127657),(2034,12839492374438441771084),(2035,1520415935343133169355480569012331820331414418265812926468),(2036,8389255239),(2038,68725584339004),(2040,10847144905045612494854),(2042,123709890969806),(2043,15101305038),(2044,319778115947659271),(2045,3210102786537310855175),(2046,247614304797868534487954014212),(2047,15033163863),(2048,30226355566146061338861572),(2049,76471679349079449627517015),(2050,30226576976614541754556420),(2051,16845226078),(2052,76473561164703736517214302),(2054,16949685419978880667567719489680384023),(2056,68726724984891)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693899,get4 s2693899 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693899 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13b25b3c5531e9d 0x4a42658b671ffa 0x266c15883d496cf 0x7fc0dc879f046a) (w 0x400c48c891703b6 0x132c5fb83911242 0xec44418b670b56 0x3dc07680a106b2)) (q (w 0x17440a1812901e2 0xec47548ffa9107 0x1e3a5b3c8091f56 0xee4118874b0c4e) (w 0x2fde4038ea91566 0x1bcc1358789077d 0x8d47e4862503e2 0x3ae44038bf70466))) (q (q (w 0x3f725fbc4770f7e 0x3aa41dc82cb1006 0x3fec7d482650566 0x11dc0a78bf707f6) (w 0x2fde5b388650a2e 0xf04310834d0de5 0x2acc7c4874b177e 0x18943794c2b857e)) (q (w 0xf0c7e08fc90f12 0x1efc75c88071856 0x24445fb8061028e 0xc241ac80f701e2) (w 0x132c441851708ee 0x17aa615c5d10142 0x3a440dc8e459c2a 0x15d448b89210f3e)))) (q (q (q (w 0xc245b385a3087e 0x11dc2a985670996 0x3dc07884cb0a2e 0x6e42cb8e449e93) (w 0x248448b879f1d22 0xf8c2298a770b46 0x13b41848b6710b6 0x3dc0788f490996)) (q (w 0x8c475482329e93 0x30ac2d58f489f83 0xd6405085d11106 0xd662288d1c8143) (w 0x3472050c0a111dd 0x5453445d1802a 0x220e28b814d08ee 0x220a615c1710339))) (q (q (w 0x13c4228896f1a92 0xdfa7a4c4cb09de 0x78c18c82f91e2e 0x189c52c4fc99202) (w 0x2acc4178eb71fd7 0x17cc3798fc9180e 0x15ec21e85571d72 0xc627e4c7bf107e)) (q (w 0x3abc0f18fef8eba 0x400e7ec843e9fe7 0x4a47e4900b8ada 0x223c27784f108a2) (w 0x49c26585131f96 0x13c44b7900512de 0x3e627e4c4cb09de 0x2b0c18c82f904ce))))) (q (q (q (q (w 0x1e4a809c901201f 0x144c1dc900d0c4e 0x13c4277896f2026 0x25b2806c2890996) (w 0x8d480689110772 0x5400e8c750462 0x132c2788fc907be 0x4036165890a9f93)) (q (w 0x3e407b8c991201 0x3266050896f1f92 0xc6413782f906fd 0x23fc75781e31586) (w 0x49c3df883f0766 0x25bc802896f0252 0x3f2626584ef09e2 0x3f242b684512005))) (q (q (w 0x25bc7b784ef09e2 0xeaa7e4c4cb0a26 0x25b41a59003852e 0x23fa802ca4f138a) (w 0x23fa7e4cfc901f2 0x3fc2807c3b3201e 0x20544e290138c4e 0x132c289900ba016)) (q (w 0x11e44f950158462 0xfe44f95017938a 0xa2480a900ea033 0x114400e8231046a) (w 0x3dc03284ef09e2 0x25bc0948c991f92 0x3d3a64cc0a10996 0x78c56182fb1f96)))) (q (q (q (w 0x3e947fe88829f93 0x8a44bc900c9f97 0x24047ab8517029a 0x13c42288d491fe6) (w 0x32647ad84cb09de 0x35247e542298142 0x132c27784f108a2 0x69c7c188c092f3)) (q (w 0x3d5c0a6814b00ce 0x168c482890f0f3e 0x13c422885671a92 0x35247e484cb09de) (w 0x132c27784f108a2 0x187c5644f8392f2 0x1740338fe11182 0x145c0a683f708ee))) (q (q (w 0x3fcc48281d31eae 0x25e42fd82291f06 0x35242b383db08a2 0x28426584ef09e2) (w 0x8a664c85a30e5e 0xacc16585f31fb9 0x3e247ab8fbf18c2 0x1ee47a385af0b62)) (q (w 0x132c09481430f7e 0xafc7f1497981e2 0x219c7e28fab115a 0x16bc456c43f1066) (w 0x242c0d384c49593 0xb24165814f1182 0x17cc7dd83bd00c2 0x145c23b8ac918c2)))))) (q (q (q (q (q (w 0x132c487859712f2 0x3e448280f10b46 0x20ec1138fbe877b 0x89e63b80f10252) (w 0x3fec417c7bf105d 0x31ec2fe86030de6 0x154c2ad8f6b09da 0x145c23b88ad0996)) (q (w 0x132c1de8c77044e 0x20b2113c0f901e2 0x16bc7a743bd8732 0x3f14623482d9ede) (w 0x145c23b85af087e 0xef44878c77105a 0x132c2fd82271202 0x241407880ed0b46))) (q (q (w 0x1314485422781f2 0xb2416588c1077b 0x243c2cb81bb1f7e 0x3f0c1de44c5920a) (w 0x18403384011182 0x2d9c43281bb17ee 0x24144878597044e 0x168c262851708ee)) (q (w 0xef626580f901e2 0x16c43a18ea3087d 0x24041de84c58b5e 0x3e464c822716ce) (w 0x132c11480f10142 0x1d342558446877b 0x1c743be85eb0d12 0x1e7c2cb8f8f0732)))) (q (q (q (w 0x1314487482d83a6 0x241c5b383bd105a 0x3e40788905044e 0x168c05084cb0452) (w 0x28447f42279932 0x20343148ff08453 0xa244f9881708fa 0x99c1dec231046a)) (q (w 0x2b0c18c86ef05f2 0x7428882350452 0x13c46a4814d08a2 0x407b806509de) (w 0x89e2658c99044e 0x10fc75888152025 0x383c7f842298462 0x3a144068e9d08e2))) (q (q (w 0xf7c0f18f6f0f6e 0x144c4b78129024e 0x13bc2b7856909e2 0x3e6241dc4cb01f2) (w 0x8d417c82670512 0x7456183190462 0x17440a881ad2002 0x13c42b785711076)) (q (w 0x4a447f80f909de 0x16ac265896f024e 0xc62050c0a1044e 0x20ee1b9822783d2) (w 0x1e443c985571f19 0x25e63df88ad9f12 0x3e41ef883b1ede 0x2b26094812708a2))))) (q (q (q (q (w 0x27144b68297202d 0x2fde2b6837916cf 0x3f7a623c0a111dd 0x145c0a6814b0076) (w 0x3d6a64cc7cf1ede 0x100417d85f31aba 0x145c0a6803b0762 0x10fc4358f6f10c2)) (q (w 0x352427784510b62 0x132c07c84f107be 0x383e42683aa9abb 0x2b5e23c829715ad) (w 0x1d45c987310019 0xe7c00f815d0316 0x27540e681110e42 0x1a9200fc9271262))) (q (q (w 0x218c4598ab31f42 0x36437985f30802 0x1e4475b83a919da 0x10f42898041180e) (w 0x1cc400f89008e63 0x132c2ab856d11b2 0x159c4b78125188e 0x7e1ef85fb08a2)) (q (w 0x1e3447387411f99 0x2acc23c83f91f42 0x15ec442888d1062 0x1c84470851308a2) (w 0xf7c4b784ef11d6 0x1cc660384cb09e2 0x2d9c4eac3771c59 0x236c60387310e86)))) (q (q (q (w 0x13c4228851311ae 0x8ba398c4cb09de 0x22b4559821703be 0x3962456cc071026) (w 0xb2c7d04e2d8f36 0x2484716891c9d63 0xfe475889170382 0x11442b389111ef6)) (q (w 0xf7c4b784cb0a26 0x36463984009d63 0x10fc43583b110c2 0x1044e2874308f2) (w 0x7c3988eb118e7 0x144c2778451188e 0x132c27883df12de 0x15247768cfc803f))) (q (q (w 0x49448b832f03b2 0x1a5c5f0473192de 0x144c4b786c708f2 0x230416683df0996) (w 0x242c2f784970982 0x28942a48e2d0f3e 0x23643988905121e 0x2eb2398c3b3188e)) (q (w 0x2f8619781110722 0x7c398856d18e5 0x11442b3851312de 0x132c27883df09de) (w 0x100431086f2803f 0x1cc621e85571d6e 0x21744448c738af6 0xf8c06c885110aa))))))) (q (q (q (q (q (q (w 0x144c02084511a3a 0x3b8a758c96f0996 0xb2c45e88e70982 0x7411a82b10592) (w 0x23844758eb1002a 0x189c10b4ee391c6 0x10fc1368815045e 0xafc1bb84790ec2)) (q (w 0x2d9c4e2874304a6 0x11446038ee30ada 0x25bc26585130082 0x3b8e26584ef09e2) (w 0x1a5431d81c7152d 0x984590878d11ca 0x1dfc4f6868b11ce 0x1bfc38387410e9e))) (q (q (w 0xfdc1c989fb0f3e 0x3c0a31dc4cb0a26 0x29a400a801d1e8a 0x2a5e2b689c508f2) (w 0x11442b3863b11d6 0x25bc26585130082 0x3b8c46d88e311ae 0x132c27784f111c2)) (q (w 0x85c39890188c77 0x205c406881b1032 0x301c15f8ab310c6 0x8d411882891222) (w 0x3ac40018015003a 0x132c289804108a2 0x1042288a9712de 0x2a5e4b784cb0a26)))) (q (q (q (w 0x1004379886310fd 0x8ba758c43d0aae 0xdbc6074ee383e2 0x205a607c56d13e6) (w 0x20343a2c8870e8a 0xb2c60783f91fe2 0x8d41188289057e 0x3d3e2288015003a)) (q (w 0x132c2778a9709e1 0x18947e04a97803e 0x155c42d86f31012 0x347453483e301b2) (w 0x24827abc04108a2 0x258a7adc3d90726 0x7647ad879f0f4e 0x1e744f64963865e))) (q (q (w 0x25344aa89510726 0xb34253496392c6 0x242a114c2350452 0x24144878a251c5a) (w 0x21cc114896392c6 0xac43138eb71062 0x3d5c00e82350462 0x25bc02084510ace)) (q (w 0x132c28983f90766 0x1bcc3108eb68453 0x174453480d90aae 0x11441fc8229002a) (w 0x25bc26585130082 0x202c4048f848453 0x21ce1f1885110b6 0x258c161867d0d7d))))) (q (q (q (q (w 0x218c2008e2108f2 0xac44068813110e 0x21cc00e82351fe2 0x10422885670766) (w 0x24844fd8916910f 0x17d4379874111fe 0x17441f180d910a2 0x159c1148887002a)) (q (w 0x132c289804108a2 0x1e7c1ec422992de 0x3d1420048878726 0x21ac5348861003a) (w 0x144c02089c508f2 0x15b4228896f0996 0x3f6453449638452 0x8a42b68963002a))) (q (q (w 0x1144623863b152e 0x132c28984ef09e2 0xec44bc401f803e 0x1b4c368842c8453) (w 0x159c77289ff0f62 0x23ac1cf87210b8a 0xee476d463b8ae2 0x27cc23884790baa)) (q (w 0x27ca368cc070566 0x26ba4b1c3f9041e 0x3c0c23c8edb0752 0x3d1c368823312c6) (w 0x144c0208911180e 0x25e62b4896f0996 0x1a2368c2bf0da1 0x258c3e78f171be6)))) (q (q (q (w 0x17cc1fc8fd31d0a 0x1f3445649af8ad2 0x6bc1d480690f9e 0x11c423c85d51db6) (w 0x301c36889af1e06 0x132c28980411222 0x11444bc856912de 0x4aa456cc4707be)) (q (w 0x3a1453487ef0006 0x1d043c6847912f3 0xfdc22883db0c76 0x25e231dc5690082) (w 0x216a4bcc56908a2 0x21ce1f188731c76 0x6bc43980151f6d 0x25e44b284710baa))) (q (q (w 0x11442b480410da2 0x24444b784cb0a26 0x2c5a368cc47115a 0x1a8c59d8fd303be) (w 0xeaa456c5f30c4e 0x22b45998793041e 0x17cc06c86f30e96 0x3a14781884d0762)) (q (w 0x22b62b480410996 0x11c42ea81a717c1 0x159c2658513115a 0x236447f85fb0766) (w 0x2f82456c96f188e 0xf7c45649798396 0xbd2456c6d108a2 0xeac3ce8277050e)))))) (q (q (q (q (q (w 0xd5c80483d3079e 0x2cc39081a7074a 0x24842ea8edb0f1a 0x11c423c884310e6) (w 0xf8c534885112ca 0x2ce28983b30082 0x3c0a421c1cb079d 0xe943c984790c4e)) (q (w 0x8d411882b11086 0xcbc0598015003a 0x144c02088d90722 0x311c36888ad11fe) (w 0x11442b384cb12de 0x13c400f85710ad2 0xf4a00fc4cb09de 0x3172059c77d13ea))) (q (q (w 0x1b463bf8abd0cce 0x210e00880190469 0x210c55987c10255 0x21ce7798041019e) (w 0x7c6238911180e 0x25bc26585130082 0x1e7c1978a44915b 0x402a4d7c91711b2)) (q (w 0x8c402089210aea 0x7c7d980110032 0x25bc26585130612 0x210c15889af188e) (w 0x22b400f8c471f66 0x11e435f48ad8612 0x76419549af88e2 0x27d646c8917065e)))) (q (q (q (w 0x3ec215ac2b51035 0x25bc27685130036 0x7c6238a458996 0xc62456c8ad0612) (w 0x28ba54bc1dd06e6 0xc5c18c8235076a 0x3cb258bc015003a 0x2c5c1144be181f6)) (q (w 0x2c5e2788a9708a2 0x21ca62ecc4711b1 0x7c4808c070082 0x132c28988ad188e) (w 0x99c18c487392de 0x1d2421f4df383ba 0x1e4c3c884791c77 0x144c0208cec9dcb))) (q (q (w 0x18627a2c96f0996 0x1c741ed85f70c82 0x1a5c75b8a689eaf 0x3d5c4954f5b87f2) (w 0x24a46fa892d1eb6 0x1d2423c8f7a9eaf 0xf8a7c1c7910f26 0x3e167c18f8910b2)) (q (w 0x78c0ee836b1eae 0xbec18b831503b6 0x159c3aa85131e8a 0x132c27784f108a2) (w 0xc5c0f18f849eaf 0x249c54b8b1705f6 0x25bc28980411eae 0x13bc27884510eaa))))) (q (q (q (q (w 0x2c847f84f578996 0x37d440d892d101e 0xbe41b582670512 0x8c449389290dd6) (w 0x2c5c18b8319046a 0xc0f083df002a 0x13bc27885671eae 0x25bc26585130082)) (q (w 0x144c0208f2c9eaf 0x3cb607d896f0996 0x311c4398be11ead 0x25bc26585130082) (w 0x22b645688fe90e7 0x213c18c826f0cf5 0x37d448e4f5783c6 0xd2c40d4f8d9232))) (q (q (w 0x1bcc1ca879110de 0x246438e877d0e82 0x7741b58f8d1eb6 0xbec18b831503c6) (w 0x159c3cf85131e8a 0x132c27784f108a2 0x20345908216872b 0x99c14488171f1a)) (q (w 0x8c437582f906d6 0x5418b8319046a 0x1041ca81e107be 0x159c278896f0a26) (w 0x1e4a1cac4cb09de 0x3cb41ca4f5b8d3e 0xe564568873188e 0xf7c18b82fb1e89)))) (q (q (q (w 0x21ce26584f103c6 0x24c21cac395122d 0x13c422885131f0a 0x2d9a796c4cb09de) (w 0x3cb45b3c56d06e2 0x7747a282fb062a 0x114428981e103c6 0x3cb626584ef09e2)) (q (w 0xbe458b8bf71261 0x3cb418b831905f6 0x11444b785130082 0x2fde26584ef09e2) (w 0xbec18a8b671241 0x13bc27884510a26 0x27141bf4b678996 0x203c41b8ff10c4e))) (q (q (w 0xa246f9881b0f7a 0xc64118823505f2 0x1040f08015062e 0x132c278896f0a26) (w 0xc5c0ee8b669be7 0xecc6f98f4505f6 0x144c0208be117ee 0x16a5b3c96f0996)) (q (w 0x2d9c4564bf78146 0x219a1cacc47072a 0x28bc3c687f308f2 0x25947f847f38dd6) (w 0x1f9c3f588331022 0x258c4078ff0915b 0x4aa5b3c2311036 0x13b41be856f115a)))))))) (q (q (q (q (q (q (q (w 0x3ecc008801b0032 0x33c26585130082 0xe54623801f12de 0x22b64b28a68803f) (w 0x3cb63a5834b0f21 0x3e162b785691e05 0x3e1423c8fc71079 0xbec18a88ad1e5a)) (q (w 0x1040f081dd1e8a 0x15a4278896f0a26 0x13bc2b888730ade 0x37cc7a2483d8996) (w 0x20f418b82fb162e 0x132c289804109de 0x144c0208be112de 0x311c00f896f0996))) (q (q (w 0xa4c361401f872a 0x21fa1cac2b70466 0x21fc37946c390ce 0x21ce1cc8910907b) (w 0x22b616182b71035 0x21aa58bc4570cf9 0xad26f9c5750ada 0x194c30b42b58582)) (q (w 0x165c48b42c18cfe 0xa2476982309e8b 0xad63dc881b056a 0x3f92769c3711e81) (w 0xad41174f418872 0xd6427842b59772 0xcbc190435989de 0xdac79b8b8c9773)))) (q (q (q (w 0x3e161b58f36971b 0x2e3633f8b8d13d9 0x396a7c6c5491a89 0xec7fc4fa18b2e) (w 0xfc01b82309f57 0x6c27d5cfab0a2e 0x3e241df83c10592 0x3e320d8c1dd0622)) (q (w 0x3ec648b81cd0f36 0x1e6c2cb81bb1b5d 0x16ac2d18fb111c2 0x248448e8c47003e) (w 0x1e6c3ce89269f63 0x20b641688e29f67 0x2fe436485c71ef5 0x13c46a48a9708a2))) (q (q (w 0x3ede1658f6309de 0x112c7ddc4530d91 0x39d47bd4fbf94d2 0x228e01388a29ceb) (w 0x39d67b185531ce9 0x3eee5e28fbb087d 0x172c364845317f1 0x3eac0ee8311078a)) (q (w 0xb2c7b18fbb1c22 0x3eee2d284cb1f6e 0x38441e283111f55 0x3eec2768e850b92) (w 0x132c7db82cb1ec6 0x2fe41b983be9f77 0x3754364878b08a6 0x3eaa7e1c2cb1ec6))))) (q (q (q (q (w 0x219c3fe8e110362 0x16bc7e1844b087e 0x3edc7dd8e7509da 0x311c26582cb1ec6) (w 0x13c20d8cfb1003e 0x132c27787fd9f02 0x7c2d585af0b62 0x20b641688e09f03)) (q (w 0x165c6d4c5491b51 0x20b42d585a3122e 0x6c42d18c471222 0x6c6490801f0b56) (w 0xf7c70582fb0761 0x13bc278884f062e 0x11dc78a482d83c6 0x20b41ef82fb1e2b))) (q (q (w 0x78c26584f1062e 0xad617c82b4905b 0x31fc2ad86f30cda 0x11dc75c843f0be6) (w 0x3ec1ee8ced0a2e 0x3eac4168e1101e6 0x15ea7dbc4cb03c6 0x13b464985531dea)) (q (w 0x38443dc888f1f6e 0x3eac41680fb01e6 0x132c7d881b103c6 0x15ea0d8c01f188e) (w 0x29a277acc930aa6 0x13bc2ba8fb18b62 0x3ede26584f11a92 0xde41448b670779)))) (q (q (q (w 0x8c411a86ef05f2 0x78400a83170632 0x35242ba8fb70002 0xef626584ef09e2) (w 0x13ac3b384531a39 0xc3c7d5830d0dd6 0xc3607980fb0996 0x3eac3dc8f151be5)) (q (w 0x1d9e07980fb0996 0x132c187830d09da 0x3844262430d877a 0xc445274b67877a) (w 0x132c2758b671f56 0x2d9e00f81b1077a 0x3c5623b812b0a2d 0x3844003843f0fd6))) (q (q (w 0x1e07980fb0996 0x19e410883fb1661 0x1d0c379876110de 0x132c6f98867114e) (w 0x1c2d885750aa6 0x15d43b381dd0622 0xc345b384ed0aa6 0x6c400f8c47077a)) (q (w 0x19dc15a430d8996 0x3ae42f98c7f0de6 0x33b421e855b0a2e 0x20b407d80f3000e) (w 0xc340f18c771f56 0x6c400f8c470996 0x23846d788e68363 0xc362d5801e856b)))))) (q (q (q (q (q (w 0xef6482879b1215 0x1d9e3c286971079 0xf8c3c2c859100d 0x145c01b803f1f82) (w 0x29a43f5c00108ee 0xef47c6482d8002 0x235c0e085a31216 0x210c7df483d920a)) (q (w 0x2cc473a84ec9663 0x132c41e8b318596 0x29a241ec5b10b5e 0x1c1c3094b678036) (w 0x245c3cd891c9c23 0x245c6ef891c9f1b 0x2cc441e8f8d1232 0x20f62d885af0996))) (q (q (w 0x3b447f89f51221 0x7c6238921107a 0x7c2d58f810362 0x2cc631e8612907b) (w 0x2cc26efc68b0409 0x8941864b318bee 0x2f5e1358bd6861b 0x20727c0c26d03e1)) (q (w 0x20142fa86f3069a 0x3dac7f68f810ffe 0x6c41e8b670ab6 0x6c43f58fab000a) (w 0x1fae2658225003e 0x34c42885f50de5 0x2d9c2ad8ea107c6 0x89441e801f0996)))) (q (q (q (w 0x33b240ec7eb0036 0x20747dc8ea1819e 0x28400d801f0fd6 0x3f023f5c4cb044a) (w 0x207628b803f006e 0x89441e84550fd5 0xcbc46c445589d6 0x201423b881c8fd7)) (q (w 0x3f43ee87e11062 0x3c0a40ec0050002 0x3e06750851708ee 0x204c41987c11e29) (w 0x4400c8ff1101a 0x3c5640e8f810006 0x115427685530aea 0x2840d884cb107a))) (q (q (w 0x57a22ac225003e 0x25f27c0cd151a22 0x20147544fb78e4a 0x3a943f08fab1c12) (w 0x2840d884cb01fa 0x71c47047e1844a 0xe445a64805837e 0x32704c91d0f4e)) (q (w 0x2ef417a829f1b2a 0xc0418181ff0406 0xe444be8321079e 0x382435a876d074a) (w 0xa7e4bc8725122e 0x24443f5880511b2 0x2d9c276856711fe 0x16bc2d887431d46))))) (q (q (q (q (w 0x168c0d880a10996 0x11540768225003e 0xbd6112883d061a 0xbdc379886f1be5) (w 0x1c94088897d053e 0x23642b3874312f2 0x23fc40282250fd6 0x6c405084cb130e)) (q (w 0x16ac48882f50b46 0x20f4112801f0b62 0x83c7d4429f844a 0x1f1c40b885d05eb) (w 0x3a8403485170f92 0x11567d5822f046a 0x1a428b82f50465 0x1f8c07e8005019e))) (q (q (w 0x201c42e87bd0f9a 0xeec22a81f10ffe 0x175c3b481af06ee 0x2845b3844b08a6) (w 0x7c2d285a90362 0xa7c112857118f6 0x7c62658de90036 0x1f9a17ac2cb0d91)) (q (w 0x8ba22ac12b0e8a 0xb241bb8a851c3e 0x1a41d483a71f12 0x18943108fc113ae) (w 0x3bcc06985170de6 0x16c4433881d0fc2 0x16bc3a18ea31e2a 0x1f3c40484cb0362)))) (q (q (q (w 0xa7c00f80a1098a 0xb2c6074625844a 0x189442182b3057e 0x7c42658b6709da) (w 0x3a8c00f85b10b5e 0x7c6112829f0e86 0xacc15f82cb08a9 0x547a782350a2e)) (q (w 0x20b47238003003a 0x3524277857509e2 0x7c0d8829f03e2 0x3ec426582250142) (w 0x15d400f8d4909e2 0x89426581f109de 0x145a0f8c225107a 0x9c214fc233006e))) (q (q (w 0xdea22aca7705fe 0x315c11746259e2e 0x3c0c4f9874592c6 0x3eac779851708ee) (w 0x1da43a386030cee 0x6c400f8fed0ec6 0xf7c63b82250142 0x1d1e0f884cb09da)) (q (w 0x3eac37980d31d49 0x156c7b586030bfa 0x3f406986f28ab7 0x131453b87e50bfa) (w 0x132c27683df0e86 0x89405081b1003e 0x275a2fec98703e2 0x8bc3b4c2930522))))))) (q (q (q (q (q (q (w 0x3c0a3e3c743189a 0x34c28b86f30be6 0x1f863a18005019e 0x647a585f31fe1) (w 0x207607e80010022 0x131440a87e50fc2 0x7c2a984cb0b62 0x2840d881f10aea)) (q (w 0x207a3f0c5fd044a 0x19dc37982fd0e8a 0x1d162f986070eae 0x1d123abc75704e1) (w 0x189428b87610c06 0x17cc37982fd01b2 0x3bdc7ae881e8c4b 0x1a411782cd1786))) (q (q (w 0x18043e38ff1042e 0x3643ab86f30ec2 0x143128f030a2e 0x1a643388b30e86) (w 0x1bcc3b0834d05fd 0xec47d586010c06 0x20543e7884100d2 0xf7c2d88743098a)) (q (w 0x154c2ba87e109e2 0x6c400f84cb0bfa 0x1a60f882250142 0x2acc23b820d053d) (w 0x1f743f188310f7a 0x29da07ec0fd1d4a 0x3f4069874304e2 0x1d1c1ef83770ab6)))) (q (q (q (w 0x132c4c384ed18f6 0x31dc0d8801f0142 0x181207ec22503e2 0x9c62f987450fa6) (w 0xa7e3ef880f1039 0x1443387451e05 0x1d5c791876085ff 0x1f1c17f851701b2)) (q (w 0x2cec7da42ff8e86 0x1bcc3c782fd01b2 0xbfc0ef86011f12 0x16c443387430996) (w 0x7c2a981f118ee 0x3c0a17ec005044a 0x33c069851704e2 0x132c00282fd09e2))) (q (q (w 0x7c463b85b110ce 0x1a400f80fd0aa6 0xdbc40c40d3844a 0x180430186f30ec2) (w 0x13c41ef87b91f56 0x1d0c43580d3053e 0x132c07e85530b62 0x31dc05081b1003e)) (q (w 0x1a6112806903e2 0x244447f89f51241 0x2840d8801f0b56 0x13bc0768069044a) (w 0xe0448b40d38996 0x243a07ec7eb1242 0x3f448288d71b52 0x2842d585fb1222))))) (q (q (q (q (w 0x89400f85a30362 0x34c2b3806903e2 0x3f61cc842081a7 0x2384138c1bb18f9) (w 0xecc2fd872f11ae 0x34c27780ed1242 0x1a418681f10996 0xbf611280a10362)) (q (w 0x247424b86971ba9 0x145c71685e70802 0xa7c00280cf0b2e 0x168c0d880a10996) (w 0x70443085b103e2 0x21ac2a48225003e 0x16bc27683dd0b62 0x132c06984ef1242))) (q (q (w 0x89400f806903e2 0xa7e186891705fa 0x247217ec0691241 0xbd407682ff9982) (w 0x1f0c22b81db09e2 0x245c7bd8c9307ba 0xc3403481f10996 0x7c2d8829f0aa6)) (q (w 0xe0617e80d3044a 0xbd41de8fa11215 0x24147bd87c308ae 0x16c417e838111ae) (w 0x2840d8829f0aa6 0x34c03481f1003e 0x84a00fc30d044a 0x1efc417881304ae)))) (q (q (q (w 0x17cc4cf862b07f6 0x13ba034c5f30de6 0x2e3c5c240a181f2 0x37c2069c7a705de) (w 0x18520d8c0890cc2 0x7c632a81f50d06 0x19540fa86830c2d 0xbd64f083ce853f)) (q (w 0x280c725874f1c61 0x279416a839d13c2 0xbf63908393110e 0x2362186c6f513bd) (w 0x154e47f838181f2 0x7ba2adc0930061 0x1bac18945fd8c06 0x1d1632d8d188c4b))) (q (q (w 0x1d1e194870f0c31 0x39923e1c6431b81 0xdcc40f47c78a92 0x73444847cf86da) (w 0x238407c89048fbf 0x189631287628fc3 0x1f8e32a867f0c2d 0x6c23a3c65b0e8d)) (q (w 0x3e447141b18a92 0x39e428b47e5920e 0x25d20aac12502aa 0x323f5c4af080a) (w 0x5c40b782610132 0x224204cc18b030a 0x22432d87c702aa 0x1e1fd8006903b)))))) (q (q (q (q (q (w 0x2ec4618097088d 0x6140c581730116 0x3404d84468117 0x20b675388f48137) (w 0x1f0a41ec6690c15 0x302437c72503f2 0x2a4060490f85ae 0x27d602f814e93bf)) (q (w 0x2d9e16c82e504c1 0x9825c2ca730131 0x61404a8c0f82e2 0x7ba63eca730316) (w 0x1ecc301826d0ffe 0xc64375801d0ec2 0x4a40938f53062a 0x3d92660c01f01f2))) (q (q (w 0x5c417a4d198a92 0x3656092896e85eb 0x36a647f832d1221 0x5442ea805d1f39) (w 0x37c637e8b5c9bd3 0x16a704c1b51f25 0x2f8270fc219015a 0x39962898e318082)) (q (w 0x1d1213fc16f04fd 0x15244cb474583f2 0x39e61ba8cc0932f 0x1b1a752c01d06b1) (w 0x2d8c1304ea98d36 0x15c45224b6394e6 0x23f43908cea948b 0x1d40068303148a)))) (q (q (q (w 0x4940df815b00fe 0x317462385ab12de 0x311e076801f11da 0x57c67f8d151a21) (w 0x311c47a81d90a92 0x7c4768c5d01da 0x1fc03a8d0a988f 0x4440e5815b12fa)) (q (w 0x25bc47e81250e42 0x7c62e85ab1c8e 0x62c0ff809c91fb 0x4441c889790642) (w 0x159c7458d19096a 0x152467f84cb09de 0x33f24bccc5d03b2 0x25e42d1896f024a))) (q (q (w 0x23d40ec854919fe 0x23b462e8c4711fa 0x31744788999003e 0x11c421f48fd803e) (w 0x175453e8ebf1ede 0x25e62d5814101ee 0x239a4bec5ab1489 0x1e7445e81a71516)) (q (w 0x86402d806f079e 0x344cd83d1015a 0x7cc0fb89e104c2 0xc9419083010606) (w 0x25f447587210726 0x25e446b88db139e 0x49447e801f01da 0x296c1fb85ab12de))))) (q (q (q (q (w 0x2aa431b40ad8996 0x246c38783010c9e 0x3a744908721064a 0xc3448c81f307be) (w 0x132c1c88d6b0642 0x24624bec8d91222 0x193c32d891b1e62 0x3403b89cf8866)) (q (w 0x132c46c896b0212 0x25f4488839107b6 0x1cbc28685c50a9e 0x296c02083f709ca) (w 0x114472385ab12de 0x2b4277856909e2 0x23fc47e8da90996 0x2bfc2b38db0815b))) (q (q (w 0x3448e891902de 0xe444b580d31ad6 0x1ee401980ed122e 0x3a8c2d885af10d6) (w 0x23640dc80f701e2 0x25f605688fd0e86 0x2442522cf6f0989 0x13ac41e497d92fa)) (q (w 0xc8447181db15fe 0x239c1c880ed1ad6 0x1d0c470880501a6 0xbd64cd82f4907b) (w 0xe44190818503e6 0x132c277856711fa 0x13c0d04aff8372 0x13e17a899b0346)))) (q (q (q (w 0xe943b68a371235 0x247402782e1079e 0x168c48b800d01a6 0x23f4084811b0722) (w 0x25f40568aff0372 0x23f46d488ff1222 0x34e0e38916809f 0x248217ac79f05f9)) (q (w 0xbd449042fd8656 0x13c17ac1b9122e 0x23fc48888fd015a 0x4012027c8fd1b52) (w 0x3dc3dc88471be6 0x104067832d107a 0x1d0c3c6847912de 0xbf2195c4cb0a26))) (q (q (w 0x3b448b832d0372 0x23f402780ad0656 0x1bcc310887e85fb 0x3cb480883530eae) (w 0x1e32195c7430f1a 0xcac265851315ae 0x144c3c6847910ce 0x261c2ba856d09e2)) (q (w 0x1d5e265874312da 0x23f419680ad05e9 0x244402782fd0eae 0x262c416404f91fe) (w 0x7c19081f71122 0x2b62d58391037e 0x392c32d89e104a1 0x44405642f583f2))))))))) (q (q (q (q (q (q (q (q (w 0x7c027899911fa 0x1cc099815a815b 0x9fe097827e85fb 0x4442d587df124d) (w 0x7c4cc88fd015a 0x266444840ad809e 0x289447e8905003e 0x1d5e05685ab009e)) (q (w 0x26a2416c2e11335 0x3403981330a92 0x24143ab810f0206 0x266447e85ab015a) (w 0x3822056c04f003e 0x13c47e896f024a 0x23ba027c8ff015a 0xf7c64c40ad803e))) (q (q (w 0x1d5e00f84cb09d6 0x20f607880f70761 0x16bc4c387571105 0x1d0c75184cb098a) (w 0x29a463d8454908f 0x211c07880f709d6 0x132c26285b10b5e 0x11563a1804f1d46)) (q (w 0x3240548ab70131 0x13042f587ab05e2 0x53c0d488c3010e 0x20f42b380330076) (w 0x1cbc22a84f109da 0x1d542d180ad0766 0x6ec2658517098a 0x2667ff88d9009e)))) (q (q (q (w 0x2bc25586ad0929 0xcc48d8b850136 0xfdc265883d1f8a 0x165c0dd80f701e2) (w 0x24640fc874688ab 0x3e323a3c3db07ba 0xcc72284011872 0x6ec2cb818502e6)) (q (w 0x125415581a490ff 0x26c09e80af0956 0x382c226887f170a 0x219421f874709da) (w 0x62c0b9816f08aa 0x6ec2cb839f030a 0x16ac2d184cb0a1a 0x23641fb85b10b5e))) (q (q (w 0x1d5c21f409b8e42 0x261c2788f4908a2 0x145c2d885af0136 0x26449088d90996) (w 0x2667ff80ad009e 0x17c42fb8e0d1235 0x1c940fc865b0c32 0x13c41ed83df1232)) (q (w 0x13145228815107a 0x4a4288801f0996 0x3e341328e748137 0x248477a86d103da) (w 0x1afc17b8766815f 0x24640fc82ff0652 0x13b422b844d015e 0x1ffc3a389210e42))))) (q (q (q (q (w 0x1ecc3df888f087e 0x3dc41e8597073e 0x2be490872111b2 0x26c05787fd130d) (w 0x132c46c81270252 0x16bc2d580ad003e 0x26604c8fff0b62 0x26c265884709e1)) (q (w 0x16ac7bd80ed11b2 0x16c42d7898708a2 0x26426580ed09e2 0x1e3a04cc0ad009e) (w 0x224448b409b8d3e 0x16ac0da8333015f 0x2ba09ec099015a 0x2244cb41ed8382))) (q (q (w 0x264088813c8667 0x4940da8ea68133 0x1fa46f98838827b 0x1d0c4b6812b0752) (w 0x132c2898041180e 0x4f44b7412b92de 0x2cca09ec099015a 0x11561d487870426)) (q (w 0x3dba09ec1110279 0x4ac2b6843f01ee 0x33c27687431d46 0x11e44b784cb09e2) (w 0x4ae2658513138a 0xbfa262c5f318c1 0x131448c81f91872 0x15ec75c8457089a)))) (q (q (q (w 0x219444787311e82 0x248407b883d105e 0x3b426588d9122e 0x144c0208c07015a) (w 0x13c406784ed027a 0x264095896f0996 0x25e446c412b809e 0x144c4b784f10256)) (q (w 0x4ae09e84cb0132 0xbfe06784eb1071 0x188437980d90fe5 0xbfc4c3856d1e06) (w 0x271475183a908f2 0x104603874312da 0x13c4b784cb0a26 0x11bc23d808a85ff))) (q (q (w 0x1572045c4011c42 0x3b940458e9d08aa 0xe7c2cb87471a3a 0x245c49081bb0e42) (w 0x219427580ed003e 0x5043db880d0762 0x1fd475081690286 0x144c020801b0f72)) (q (w 0x301c4b780cf0996 0x6c2758ea11cde 0x132c2898041015a 0x4ac17f804f12de) (w 0x7e46e0408b8132 0x11e4662891c82d3 0x8a475c8fe71c42 0x24643ab83df10ca)))))) (q (q (q (q (q (w 0x139448d864f02d2 0x132c28980410e5e 0x261c22883db12de 0x31ca0b4c9210e42) (w 0xec44178865111e 0x132c2898041180e 0x2c843a48f7a8453 0x5a448e844d87f2)) (q (w 0x7e446c89210fc6 0x2b411483df1232 0x4f4265851312de 0x114404c82ff07b6) (w 0x4ac027808b130e 0x2b409388d8815b 0x2b604c813d12de 0x132c1ac87f919d9))) (q (q (w 0x8a60d6815082d3 0x1cbc00a83df0c76 0x236409381690766 0x261c05685c50a9e) (w 0x139409e812b0116 0x144c020872f0a1a 0x13c04c896f0996 0x9b4189404f91fe)) (q (w 0x1e3c35c83be8117 0xdd43b08b051f12 0x1d5473a40998e86 0xce44de87ab059e) (w 0x247427880ed015e 0x179c2f488c3097e 0x168c39785671a32 0x70427689170a92)))) (q (q (q (w 0x154c27840ad922e 0xc2400f84cb015a 0x7c47785ab009e 0x4ae62683be815b) (w 0x380406f810f1311 0x16ac48b81c1015e 0x180c1368678827b 0xdd404c87610632)) (q (w 0x7c275813d137a 0x3a8c43388a7009e 0x2b42d785b10e86 0x3b44de80ae8133) (w 0x264527898706ea 0x245c0e0804f003e 0x11447be40998b56 0x16ac05685af0132))) (q (q (w 0x2be0f689168133 0xf7428b80071235 0x55448c81250c9e 0x2bc044881d0f8e) (w 0x70404c898701da 0x13c265813f122e 0x2b41ed85af0b56 0x9b400e85fc800f)) (q (w 0x2661ba87610632 0x36ba057c69f0d81 0x3134057891d0f4e 0xde41b8875d103e) (w 0x3d2473c8cc11222 0x3dec43381bb0e86 0x2846ae856708a2 0x1c48b88d90aa6))))) (q (q (q (q (w 0x168c02783090996 0x2b42d885af0b56 0x37ca003c01f11de 0x13b407980fb0f72) (w 0x2641d540ad89e2 0x219c40188450656 0x13ac2b68df31066 0x2b414b87431d46)) (q (w 0x144c02089c508f2 0x3ec53140998996 0x13bc70c8f2d01e6 0x10414b8099149e) (w 0x25b44b78513138a 0x13c00f84cb0e86 0x3e47184099800e 0x132c4b784f10a26))) (q (q (w 0x3842056c007009e 0x341432a867f0e3a 0x741db8318827b 0x49c2e8835902a2) (w 0x114427584cb1592 0x16dc7ea41558082 0xdac15a8a1b02d3 0x239c70d879b0376)) (q (w 0x159c7c1815511d6 0x7b602085c508a2 0x22347cb8f410801 0xdcc7c48ed910c6) (w 0x7b41d481551c36 0x13c00f8c071f06 0x144c02085c508a2 0x556003896f0996)))) (q (q (q (w 0x1e4a0f6c1ef062d 0x386a15acf891676 0x114443382b506e6 0x386a15ac04107f2) (w 0x11e42ea8793076e 0xad615a8f0308e2 0xbfe109880f10d5 0x10cc327844d1235)) (q (w 0x6c448e851307ee 0x1c26585c50a92 0x2b422883db0132 0x301c15a41b18112) (w 0xad6020856908a2 0x24846488d671239 0x106431a432b9222 0x193c51b821d08de))) (q (q (w 0x11561fb891b1e06 0x3e5c74282911f21 0x1ad422a83f91412 0x43c081800d0656) (w 0x26f448881cb1cbe 0x4942898041056a 0x6c448b856912de 0x13c00f84cb027e)) (q (w 0x2b42288099000e 0xad617c83aa8363 0x19846d78e7f02d1 0x5a60e3879f05de) (w 0xa5c758884d0569 0x3adc1ef88650f22 0x3c0c75c84010e92 0x11347c78667135e))))))) (q (q (q (q (q (q (w 0x144c4908451009e 0x24442e280070996 0x5544888169123a 0x26449080ad0ace) (w 0x23644b78129024e 0x273a04cc0070362 0x37a40d588c3010e 0x26448b854f0ad2)) (q (w 0x25bc094851307ee 0x13ac22881b111b2 0x143427280ad07b6 0x266003872f0996) (w 0x2840038e6512dd 0x13c04c84cb09de 0x13e25686b2800f 0x1e00f800711dd))) (q (q (w 0x7e18a826b03dd 0xf5204cc5b7088d 0x4443ef40ad85d2 0x198c2a3873a82ab) (w 0x6c659c863282d3 0xc215ac5471365 0x1efa195c61715ee 0x25e4289444d8252)) (q (w 0x2c1a22ac4cb12de 0x9bc624447b8396 0x2d62275c297098b 0x15346ff454f8f2e) (w 0x18ee2b884ee8bfb 0x2b2a368c64d1a41 0x1aa4319473183ea 0x5bc07583248e8f)))) (q (q (q (w 0x93a075c3030212 0x3dea3abc2d90432 0x1bc61a476787ba 0x1f7e3cd8d048f8f) (w 0x1f8e33f86550c29 0x9823f9c68b04c1 0x1c48f47f59596 0x380c5b587f48ff3)) (q (w 0x934128829b073e 0x1f4039800c8feb 0x20761fa84368ffb 0x16420a84411b49) (w 0x7dc16c8cd1049e 0x33bc19387af156e 0x2240aa8111147e 0xa6c7978b2e82ab))) (q (q (w 0x198c767824d064e 0x1ca4382854d0112 0x207241cc71b1ae6 0x207666884410906) (w 0x1ca439e86d502a9 0x2242a687010e0a 0x143427286631ae6 0x271a0aac7f90e36)) (q (w 0x11846dc48478a96 0xc3243fc8b10ef2 0x1fd2441c111073e 0x4440b047f583f2) (w 0x334440e841500ae 0x1c143fa883903ee 0x35cc044854d1bae 0x143427281550cc6))))) (q (q (q (q (w 0x24720aac7f90e36 0x2ba0b0c91b1686 0x20f421f481d989a 0x22463948dd29073) (w 0x132c07880f700d1 0x204066800c80d3 0xf7c21987b900ee 0x1d7c2788df307b6)) (q (w 0xfdc1fd83f900d2 0x29fc0b087430d2e 0x8944908919123a 0x55433188d91236) (w 0x151c15a87970996 0x1fe438d8b3f06ca 0x11041fa897480d3 0x18d4150841910a6))) (q (q (w 0x1dc10e8a37081a 0x5860aa88d8819b 0x16ac20cc1ad1569 0x3b41c8830c91fb) (w 0x24443d18ddd0c76 0x248448b8c3d11fa 0x1a43fc86630996 0xb8c3e3497582c2)) (q (w 0x25e61fc85188f8f 0x245c22ac5ab08a9 0x1ca474980cc92fb 0xf7c27840cd8cc6) (w 0x3b842d5856f1d3a 0x174c4c4c1ad0996 0x3401980cd1236 0x24641cf896b0f8a)))) (q (q (q (w 0x6b42d5871b09ca 0x38a2066c97d122e 0x3cac2f9877b03b6 0x1cdc1c9894f0dfe) (w 0x25344c989270da2 0x69c76f497d8e36 0x2ed43be89e50ace 0xe4c3cc87370dfe)) (q (w 0x25f4331871b1222 0x1a40b08975019a 0x373a034c7f90cc6 0x3cac30c861507ce) (w 0x1c6c0b483650e02 0x1b52066c1f90cc6 0x7e43a28b6d084e 0x198c511871b0e76))) (q (q (w 0x5a6337867082c3 0x1c6c193870502c1 0x23f4490416183f2 0xc9e46c80cd122e) (w 0xbd403b80811791 0x1f147094671924e 0x24c41c882f512d6 0x3b44c342f58ae2)) (q (w 0x3340b0867105ea 0x1fe40aa83270e36 0x350445d40cd80d2 0x1fd403b8081001a) (w 0x1fe43318069019a 0x3361cc890080d3 0x247a034c06911fd 0x1a60038069066a)))))) (q (q (q (q (q (w 0x23fa0aac5971b1d 0xf9c30b406980d2 0x2aa43a341618d02 0xc3c30442f584c2) (w 0x4ae1d4812a864f 0x2472057c2bb015d 0xdd45aa46718f42 0x19c436ac74300d2)) (q (w 0x1b5636a891c8ce3 0x10cc21b84830829 0x1f162d889788e8b 0x24643fc86711241) (w 0x15e02b800c8ce3 0x4cc0978a570019 0x1fd60dd8a170a96 0x22ee30c83db09e1))) (q (q (w 0x3f1447ec01d176d 0x17dc48d87c5087e 0xc6417d81db1176 0x2a842ba856d062a) (w 0x1fd43e2c8d90aa6 0x196418480070996 0x49403483750e2e 0xcce19f83328feb)) (q (w 0xdd418484cb0f89 0x17dc79b88ba8f8b 0xdd438b86590996 0x2c8428886289177) (w 0x246c34b83150dde 0x24743e283811176 0x1c5c32c87430666 0xcce3fa806906ea)))) (q (q (q (w 0x24843fc87a10ce2 0x1bd438086188ce3 0x12a60d784a88f8b 0x15c43fac375149d) (w 0x19c448b80691177 0x25ae78e88d88ce3 0x24824bac1b50bf9 0x43c02b46718ce2)) (q (w 0x198c58980df165e 0x262202bc0890a9a 0x1a407c814b0252 0x88a4bcc5d3035a) (w 0x88e128824d0536 0x27ca14dc5f714cd 0x24424bec5750ada 0x245c33887f90f4a))) (q (q (w 0x264e30084f09313 0x24424cbc36b1781 0xa6c11146718ce2 0x11ea111c71703f6) (w 0x1964111429b81da 0xa6e14d8e468447 0x23644c487f90ce2 0x1ff4111800c88f7)) (q (w 0x139402b8133025e 0x1fe433887a30676 0x17f202bc47b11d6 0x11ec47580570396) (w 0x15e3fc86710676 0x88e0d584a50bad 0x1a402b8acf1241 0x3f442e740579312))))) (q (q (q (q (w 0x17f625d85ee88f7 0x17b42f785b71fe9 0x268c338c4bf19e6 0x27a23fec5c5000e) (w 0x244455085670a8e 0x1fe402b80690ffa 0x26262a38d448ffb 0x1ff649081bb0ff9)) (q (w 0x24624ccc64d0e79 0x24443fc86d50666 0x38da199c9210ffa 0x1ff646c86d5867e) (w 0x15c45d86d511c1 0x245a4d4c0690ff2 0x1a44d489af9e3a 0x25e2199c9110666))) (q (q (w 0x24824bcc1ad0b56 0x268c4d943338666 0xccc19d8057000e 0x1a5472149a98ff2) (w 0x1b4437c8d23137b 0xcec33186d511ca 0x2a642158a40938f 0x17ec17789bd0dc6)) (q (w 0xcec4d489b30cc6 0x26f63fc80570666 0x1b544de8e4111cd 0xccc02b89a9138e) (w 0xad448b49a98ff2 0xccc19d8057056b 0x3e431d89bd8ff2 0x26a603484cb1352)))) (q (q (q (w 0x238a4decacf1379 0x196439e46d58daa 0x15c00389a30daa 0x26a43fc83330676) (w 0xccc14d88d880af 0x1a44de80570ff2 0xfec53040579242 0xcce0d78b908537)) (q (w 0x5b60b687f10ffd 0x7ba32cc0ab0191 0x1b5618a831706e6 0x1d9e278876709dd) (w 0xedc4108ee11ef1 0x3c9c0f747f186e6 0x13bc1ef8fac9353 0x3f5a4dec4cb09e2))) (q (q (w 0x13c427783df1ede 0x1d9c21c80f90996 0x15c3aa80f912de 0x1e423b3c4cb00d2) (w 0xf7c3df883b1f12 0x49c07c84cb09e2 0x3d6a4e3c7490252 0x1d9a4e7c81f1f12)) (q (w 0x1d9e034896f138e 0x17524e3c0f91379 0x6b44e389e18932 0x4a409385d0938f) (w 0x285e16a8a0293cb 0xe345398b671bcd 0x32d45b38de0871b 0xe3632a867f071a)))))))) (q (q (q (q (q (w 0x52a50dc06315c5 0x3e40d685ab138e 0x2edc7528318938f 0xf9c70887789447) (w 0x174a512c71d0d12 0x9ac7cc4a378ace 0x245a520c34b147f 0x1fe402b8a458f2e)) (q (w 0x2a2a530c5ab14af 0x2c4c3fc4a63835e 0x1a4184855301da 0x1fe43ca891c94cf) (w 0x29844b74a9980ae 0x236419f897494c3 0x25d653081250ff2 0x13c41ac801502a1))) (q (q (w 0x4a454c84cb138e 0x3e40d6814b024e 0x25d60348a5712ea 0x1fe44ba8ad300ad) (w 0x32ec5398c6892eb 0x25d43fe87f894af 0x1f8c73f83f494c3 0x33642168241048a)) (q (w 0x245a122c4bf130a 0x168c0aa43f59cae 0x9141fb85130a8e 0x197c2a387350e02) (w 0x139448e8917056a 0x1fe44ba87150996 0x1ed452b424580ae 0x174c2b387150e52)))) (q (q (q (w 0x1f8e32f84cb0b56 0xe345128c251a09 0x1f8c48d89791232 0x6b42e985670cbe) (w 0x15c3fc89750ffa 0x91648e82450b56 0xe3609483fb1631 0x5523f1c2c71db1)) (q (w 0x25d42d189170a8e 0x1f124bcc7f900ae 0x13c41ed8a011bb2 0x151c33189190e6a) (w 0x25e448b82b50ece 0x1fe438a84cb0ffa 0x15e533897500ae 0x271c27889e502a1))) (q (q (w 0x6b42e9856f0296 0x299c2d5824514c2 0x15e02b84cb00d2 0xf4a034ca730ef9) (w 0x20b41e942459336 0xe6415ac1b91512 0x315469147679222 0x1d9c19d89108f8b)) (q (w 0xa74501476792ea 0x1dfc3338a7a8ffb 0x1ca43258af8905b 0x1244249836292eb) (w 0x122c59243638d5a 0x1ac415382ab055a 0x25e63758b20855b 0x262a4c2c9751235))))) (q (q (q (q (w 0x15346bd89e596a6 0x153a52bc33d0396 0x1c5437f891710e6 0x153c42389168a9f) (w 0x1d46ca8162908f 0x43c081854d001a 0x16ac52b833d0396 0x298632b891894af)) (q (w 0xcf44238a5711b1 0x266a423c91111b2 0xe7644383d3073a 0x375a156c3630559) (w 0x6ac7174887866e 0x299e0d58a9c94af 0x159c54cd0070ef9 0x2862d584cb0142))) (q (q (w 0x348c2f88e291c39 0x1c540f180a10d2a 0x338c1304a9d8f32 0x1dfc3a7868b1336) (w 0x34b44c385670efa 0x3e44398a9d1232 0x211c3cc871511de 0x192c6ee88ff0ece)) (q (w 0x1b9254ec1b90f32 0x295c4614aa98986 0x2824b8c8ef12e2 0x25c2050c8730d2e) (w 0x21cc050891d0cba 0x28607c87671236 0x1c544238799153a 0x2eec0d38a3692e3)))) (q (q (q (w 0xe4c6ee86571746 0x1e642d588ff0662 0x245a4b8c76712e2 0x203c4564a9d8a8e) (w 0xfd2564cff1046a 0xfd632587990e2a 0x17b2565c64b1cad 0x19c46184c10132)) (q (w 0xbe44564ad399e6 0x2d2456982351586 0x4a409387b901a6 0x17cc30483df12de) (w 0x246c530891d03c6 0x197448b85470f32 0x33cc2c1844695a7 0x34c5a48ad78bd2))) (w 0x1cd456985a315f3 0x245c3cc87150a8e 0x1fac8ef07ea 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,8120885333),(5,1040455223477985427),(15,722987208043732520057752944644),(39,1085498917272559790),(43,92914571714625),(52,9445872513900345000110),(69,490925348289396781),(71,8412530502476195242009),(76,123710025089228),(77,67077793103919),(80,2854839792544414598101146746847691614785544217),(82,114361021644945),(86,77380144655278989490208928),(87,62129655259183),(88,67102983767830900373586054),(89,5192923329947298464132501670723678),(102,1139514621653680180),(104,1153060605445120093),(105,12953329760),(115,12081062043),(117,846777897163341971),(126,633901773527669423098509394068),(128,68725181653069),(131,125908376821907),(149,67074571862063),(158,77380587593330983257538729),(170,1153060607929073880),(176,1085495068914720932),(180,37783101318059662709833774),(182,161084493742107),(186,1126021967399051411),(187,9224227824150620029075),(191,66800826099900788803485832),(200,1004423675800354956),(201,959367887847833774),(202,508966138433806377),(205,633901773785923822537653264552),(216,609139043437913678974176051366),(222,972861642219094161),(246,722987208043732522256977526788),(248,9003096601389706879145),(273,508960090381033489),(275,454896551270391828),(276,436884899660726280),(284,101716705206406),(286,1153060608130326709),(289,72544293960510362747142292),(290,9445602263833815384224),(300,220455974060076),(312,5132063716900431783532682330439828),(319,8191345248616261517459),(333,31133160660864922755940356),(335,1085493417432424617),(340,8191327264454321750151),(342,41377089738915545639144968064291045526),(343,1153027619828441233),(346,1153027620096901289),(352,1139543212245418148),(361,4501496501875354517541),(372,132504104681649),(378,609139345669368582630597296297),(382,6789163015433339699335),(383,27203708975703518253211654),(390,1112492474403037332),(400,846777897163456660),(403,3726683693039764267029),(405,5111761501465224958596606862622853),(409,508960088569397265),(424,33853944789827131569438764),(428,30226281806164425760096260),(431,9298023808193998979227),(432,75869098218849482701185192),(433,8818584112559427944598),(434,136905372737720),(435,76171403532808471092560027),(436,8523395679932774531204),(446,53332421550148),(448,83568588398613),(449,33853944789827131770781740),(451,12953559214),(454,495452589698260999),(458,4169450593401734242312),(462,633901772974109457307475026080),(465,1135012671898681519),(472,224851335888900),(478,9482765963555997745204),(506,42041886295814109944260364420082212889),(524,4612122919273994133529),(528,633901773527669423098173849748),(543,224306412503116),(550,14942254526617757040644),(554,436896998315204629),(573,807167736801559851526183862278),(575,9187586568370605457577),(576,4058707082415199346758),(581,67707742001203571661652110),(592,436895898266763281),(596,831929559901757939104627564577),(606,8892253978219376681096),(610,4021678471983831351342),(611,594281344819665946943039864968),(618,14351972260597132320786),(624,77380587593332631719485609),(627,68723839295520),(629,33551713172779043142451252),(637,8006846303025088307334),(639,1031445275444158597),(641,990910679573102740),(645,9261364524272049627284),(655,999917878962077846),(658,123709488226454),(660,1013428127954239648),(679,1139547611499069504),(681,98966247743509),(685,7231862348606625349765),(688,1044961022799683748),(744,3689691126247949672454),(762,213861857525859),(766,77380144799410672119685280),(779,1062977070777794724),(782,67077793439806),(786,563000534983155748),(794,1071984270166769830),(796,8523422683936004055175),(797,563003285440184340),(812,7674777876553801015432),(824,1153054010859258016),(862,1639378441399312433),(865,3763586205431351590988),(872,9445854496202427924649),(874,722987208486467894123423760388),(876,79171347030041),(920,9335097462319832473769),(924,1153058410180829368),(926,1153058409375531192),(927,192970331111500),(930,70126184012817578937352326),(931,74357830281905344559308966),(937,1139529467276443669),(939,72846340749790159054110855),(941,76473450268042321884119185),(946,68726725247036),(947,9335173990518820085824),(948,8388993063),(950,68727060881470),(959,1153060608667254972),(961,382838957635182617),(962,2662693),(985,213856219611140),(986,109407917236306),(987,216055242866692),(988,218254266122244),(989,9187541525778134745284),(990,213858904293420),(991,222652312633348),(992,3318039),(993,9003051565391419875492),(994,75264192600716634282008670),(995,779215655006249095),(997,3252489),(998,3318025),(999,1819489987679658030),(1000,3219725),(1001,37782953708079925550268453),(1002,3318029),(1003,414377896640176147),(1004,3186959),(1007,9335178533710396661980),(1008,8264952076524132671509),(1009,279794096063107694074792304646),(1010,8412526029114077519893),(1012,3252503),(1013,8523328114940160647304),(1014,1153060608666992819),(1015,3350807),(1016,153823748644475007592568984539406925209646),(1017,1139541013222080686),(1018,68725651284021),(1020,16643711061),(1022,77380587606836832391102641),(1024,3219749),(1025,3252517),(1026,106113677393944),(1028,3350821),(1029,3186983),(1031,3252519),(1032,3285287),(1034,3350823),(1035,216057927548972),(1036,1787960941393371154),(1037,217707194990636),(1038,67077793480751),(1039,222105241501740),(1040,224854020571180),(1043,3285297),(1045,56631425687559),(1046,633901772789619450735701172265),(1047,2140056527769685770244),(1048,213861052039244),(1049,216060075294796),(1050,220458121805900),(1052,27203967239144241109311494),(1053,454899300049461268),(1054,1842018978516606982),(1056,3350845),(1057,26391030702085),(1059,9335173945438708957208),(1062,3350847),(1063,486444288650321940),(1065,131957436063918),(1066,3252549),(1067,53332488675408),(1068,3318085),(1070,3187015),(1072,3252551),(1073,3318087),(1075,222657145061452),(1076,14647120165776485146642),(1077,217709342736460),(1078,14757800630218742456338),(1079,1040457421158785193),(1080,224307217989731),(1081,16980090944),(1084,3285329),(1085,3318097),(1087,42540427933790804778689814218214670489),(1088,563009333827764284),(1089,1139546507760279705),(1091,1139547610426024089),(1094,3318109),(1096,9187577554024525136041),(1097,3318111),(1098,454900949786730537),(1100,117112149942406),(1101,1139534415078260870),(1102,18135842856281024290144260),(1103,18135842856281025699545094),(1105,98967322140813),(1106,3285357),(1109,486444289120182308),(1110,1783487578738401321),(1112,633901773896676373164203933900),(1115,633901773527669425848832401556),(1116,68726255394893),(1117,563003285440045109),(1150,3136216737647807332357),(1158,977380083239649332),(1159,52896740328292604724740232),(1201,2089311044680134223620899460161575),(1202,463924093772251215),(1203,1139548160517644476),(1204,101167217877125),(1205,5608373201693143736373),(1206,8389378110),(1207,51682885672982),(1208,626472924587340762090417332288),(1209,6308913214),(1210,1153058410180960409),(1211,10268852361),(1212,62129319952435),(1213,73751596286481079238598804),(1214,37782363340203724858834988),(1215,51682885394454),(1216,117107988676740),(1217,1121523314164293729),(1218,1153058410180321382),(1219,50583374045204),(1220,9445854494552758141088),(1221,10268893316),(1222,84122774151309),(1223,9002984002601855647877),(1224,972894631594729605),(1225,3726688205987186515988),(1226,1157562001754161216),(1227,7121271971551084273725),(1228,9445854489054595711145),(1229,12953575596),(1230,7969862735735947444360),(1231,60480052568134),(1232,119305065365528),(1233,119305065463832),(1234,977380085454241844),(1235,8302025742199402438809),(1236,30225285519868054475153412),(1237,9335174030110970544343),(1238,9445854497302006997205),(1239,8264704341708907126809),(1240,3542193746401240399948),(1241,1153058408301527209),(1242,1049444273005002792),(1243,76473561187228334610489557),(1244,9003074083391570215081),(1245,106115288473640),(1246,250093207596888787963529584660),(1247,101709120864280),(1248,9076843046387410722982),(1249,1040450275608510614),(1250,8389509214),(1251,279804977834501421714704343065),(1252,1108009217821393049),(1253,7382745171),(1254,118210855846020),(1255,14905478169996619628588),(1256,9003002018649834406093),(1257,47834460618772),(1258,563017030409134125),(1259,8389509182),(1260,122060287959175),(1261,14563876948),(1262,1153058409979486392),(1263,6494042131851214160008),(1264,508960090515693600),(1265,990910679573176468),(1266,972878685320454295),(1267,999883789940473998),(1268,9445818456959310561440),(1269,7382745139),(1270,9445872508951536042172),(1271,139104663568468),(1272,62129319837744),(1273,3320765255823988736044),(1274,144128933447737351),(1275,9002970478057333629075),(1276,7895891064022731325464),(1277,9335178524913699397813),(1278,32946549349750620708782124),(1279,1153060609606779061),(1280,109407715909714),(1281,77380587606836832189685934),(1282,972861642084778119),(1283,84122639433780),(1284,62129319952446),(1285,1139529467276443796),(1286,121510666346702),(1287,14832804046),(1288,101715093651496),(1289,1044953874564694152),(1290,7969952814327443906713),(1291,633901773675207332047424463017),(1292,1153060607593439420),(1293,238708374114541573),(1294,1108004270019068039),(1295,10402971780),(1296,69219120699700039325655188),(1297,247613700556279139054196506630),(1298,9445872504003733717197),(1299,72846340790327503502999688),(1300,1153060607592603709),(1301,1013428677844189334),(1302,6510305342),(1303,6308741171),(1304,10268876934),(1305,16980353230),(1306,46733808001044),(1307,121502545199136),(1308,1139548161390158005),(1309,131407076188334),(1310,77380144857964063808397509),(1311,4575080794195117850661),(1312,4575080795294830805029),(1313,8892199939422498898056),(1314,141304224751712),(1315,454896551270359060),(1316,118761551667348),(1317,117108257235078),(1318,9187325324955051303060),(1319,8389361724),(1320,8389492796),(1321,136901614051380),(1322,136901613223960),(1323,436871705521192977),(1324,454892702644117542),(1325,53332153090118),(1326,45633759518740),(1327,33854018585810625662386222),(1328,16712015972),(1329,508960090515578897),(1330,623995533130310267332200071364),(1331,436871705521209361),(1332,3689754181594427990020),(1333,4612194984565687156772),(1334,16980336855),(1335,1126021967399051474),(1336,76473561146694288360972484),(1337,16980091054),(1338,463926291520200745),(1339,8389492828),(1340,76473634987712128990462130),(1341,486444289657053225),(1342,53332421550112),(1343,131956697178221),(1344,633901471333153050184327495884),(1345,1153058409375523029),(1346,563017031214440493),(1347,1153027619828400288),(1348,140750441873584),(1349,508960090515308561),(1350,16712114228),(1351,136901614182452),(1352,67626139820052),(1353,50583239548948),(1354,414377898519330836),(1355,292763115857453076),(1356,77380587606836832189136990),(1357,14362091615),(1358,16711884896),(1359,604186074354943536044875022504),(1360,4612100396326712680473),(1361,33854018585804027250196524),(1362,563017029805252677),(1363,81919790981188),(1364,9445818463007429492881),(1365,990895284665188492),(1366,8744680032226770059404),(1367,67623992074260),(1368,563009333223923732),(1369,1819489987478298665),(1370,563003286044188704),(1371,12685058222),(1372,563000536661000252),(1373,9261364506677514371220),(1374,77380587498732848476881044),(1375,382843355278901268),(1376,9002839869819446468756),(1377,382835108740366361),(1378,463924644199129120),(1379,8117414157133011886213),(1380,34155917801135631725821958),(1381,9445854497302812352737),(1382,53332153114694),(1383,4612122915425703338009),(1384,1318928),(1386,1765446242529656878),(1387,77380587521269540660543648),(1388,36876370028337545041420332),(1389,1153060608667197628),(1390,9445854497302812360917),(1391,1121531562716471480),(1392,8560320698775009263749),(1393,238708374114467845),(1394,990895282853150867),(1395,7674638263316085088398),(1396,68725651243059),(1397,563000534983155732),(1398,963862685744357416),(1399,1153058410315186389),(1400,130300517253180),(1401,9187586568371679199385),(1402,9187586561773334364313),(1403,138554573168781),(1404,77380587521269540660453472),(1405,972878684850667668),(1406,1080989263284093020),(1408,999903581149773966),(1409,9187586561773334241433),(1410,563017031214342189),(1412,292766963879641105),(1413,9187586561773535666329),(1414,1013430876867526816),(1415,990910679572062229),(1416,130299712094256),(1418,59380406312996),(1419,13429788191944442880044),(1420,495452589698629654),(1421,138544975421525),(1422,1153027620096901265),(1423,7674633757517434462344),(1424,67077793439838),(1425,9445854497301537136824),(1426,1121523316177813670),(1427,74357239914028594649227462),(1428,9076811514592278274246),(1429,9076770979995400183955),(1430,563009333827960868),(1431,70126110225840184721842312),(1432,9003096605238333579460),(1433,60480052568102),(1434,1121531562515243192),(1435,73752887558569537844977832),(1436,131957435981998),(1437,4095641104608263618604),(1438,1121530463137751224),(1439,1121530463137833144),(1440,62129320009766),(1441,62129320009798),(1442,62129655570480),(1443,9445746396616225038496),(1444,9445872500154570481824),(1445,626468994951359375908892221589),(1446,9445818439364976771232),(1447,9445746394417134698656),(1448,9445746394416664912032),(1449,972878685320454277),(1451,1121523316177961144),(1453,1080990366486618164),(1454,1126004373065261234),(1455,604181237950603191448037507108),(1456,846777897163235461),(1457,9335043388884110278804),(1458,9445872513900143747260),(1459,132503634845865),(1460,9076843046387410083975),(1461,1022420481855627428),(1463,77380587521266241387331744),(1464,936845490254913671),(1465,8560329700476370092167),(1466,1080943079768596521),(1467,8117414159882596286597),(1468,56631627399206),(1469,76473561092628545058742366),(1470,9445872497403912102053),(1471,1071978770998018193),(1472,67076719501344),(1473,8855464055267173736489),(1475,9335065929974743187604),(1476,139101174472878),(1477,8855301925678172479529),(1478,633901773564567414845756317716),(1479,77380144655275690485457056),(1481,125355601207437),(1482,216195324518277137),(1483,454896551270432809),(1484,9003002017000365129797),(1485,4612194980714644938793),(1486,2324523968508660645906),(1487,7047444454062500708488),(1488,9002857885867424759941),(1489,633901773084789919550507647136),(1490,1747442840008957956),(1491,68727060865116),(1492,508942496047636512),(1493,41210692803473677302574517615045312660),(1494,564567155771016743521914978452),(1495,3136320334185749331972),(1496,508960089911697440),(1497,1080994217999302821),(1499,382843355748802580),(1500,7121289988698641997972),(1502,106115355779217),(1503,7382483003),(1505,68726255132717),(1506,1837530776884428881),(1507,15053052130835049431118),(1508,99515802632324),(1509,7382769755),(1510,15053052131384536842321),(1511,118207634522244),(1512,508967237811044429),(1513,9261373529272213880982),(1514,1126004373065261237),(1515,727939572958922749751106805766),(1516,67102504152482784566427789),(1517,28413077526199610064093228),(1518,75319768064036),(1519,4575067281746565644332),(1520,3136185196506557620230),(1521,9445872510600199241915),(1522,14631444625),(1523,968371786755506323),(1524,14429888659),(1525,1468220762757849127),(1526,167679415926828),(1527,387322213545590788),(1528,25995041243861188786429956),(1529,73752444949314404689027219),(1530,80274080784516),(1531,7305658333200229924999),(1532,37480722248671019093557292),(1533,26297236003449925537939460),(1534,12953329680),(1535,1139531666433941652),(1536,9335151509363248971948),(1537,33852284393686771224117264),(1538,14429642884),(1539,6308765755),(1540,1026918033095172228),(1541,4575211414528975290444),(1542,4575220423377497473100),(1543,11678351515),(1544,14905473675745324285998),(1545,7969930302377627287687),(1546,9003002018649834406069),(1547,1139529467276443829),(1548,1139529467276443853),(1549,122609976590540),(1550,14967038156),(1551,4169419068205819101221),(1552,626471412470813042770552012880),(1553,936845490254913669),(1554,139105066926284),(1555,9445602264933595480209),(1556,1432212305764409390),(1557,855786744276238478),(1558,7637744768020833730696),(1559,1139543212782264511),(1560,1108007568553975958),(1561,77380587498735597255950484),(1563,614076294861681134167680811156),(1564,62129655570512),(1565,68726725288021),(1567,1643868844672458756),(1568,127008492937429),(1569,563003285440167968),(1570,68727060865084),(1573,3542180230654153293840),(1574,8187682863),(1575,4612194980717128228900),(1576,972895730905170070),(1577,981903480452644999),(1579,56631627227183),(1580,9076770979996205465732),(1581,33853944789819434383802372),(1583,8043753311868067922052),(1585,68725651243067),(1586,134702322122836),(1587,4132476041012858945552),(1589,3726679202636424126496),(1590,119861197504711),(1591,544758000333941088814342766726),(1592,3099395315889445421062),(1594,382828510462550021),(1595,68726255427661),(1596,14942367147398458343440),(1597,68725651284027),(1598,9335043388883304874129),(1599,59380540940324),(1600,30528771529027799841030148),(1601,17115798344727454071571910245534973956),(1602,53332488609824),(1603,1459212464192790532),(1604,1121517267924459668),(1605,59380540940356),(1606,1513271053555212304),(1607,141304223629376),(1608,141295566585920),(1609,55531578957860),(1610,2515249074903823188992562502352900),(1611,106114751266832),(1613,307042983687456031321362907180),(1614,130857387729111),(1615,56631627014151),(1616,9445872513900345000045),(1617,302086689357514680561196957728),(1618,454889953395154949),(1619,127008023158934),(1620,35737349513248),(1621,67076719501374),(1622,8560329700476840444040),(1623,8892371093803612373128),(1624,486444291670548557),(1625,16175022289),(1626,9445872508951535780027),(1627,292766964148019217),(1628,1153060609606459485),(1630,222657614962764),(1631,217709812637772),(1633,1121518367436087446),(1635,118211795656837),(1636,68726725247067),(1637,1108004270019068111),(1638,88255311515560969450618884),(1639,8560262145932203794567),(1641,74357498236005667501834374),(1642,8892375597402098376839),(1643,8560293671679284527240),(1644,1044953874766020741),(1645,70126110225840185393381574),(1646,454914145603756037),(1647,16712015984),(1648,563017030878896181),(1650,1153058408234393753),(1651,33853944789819433645621292),(1652,68010194880076613185478804),(1654,108099036648620036),(1656,9445746397715736682656),(1657,1153045214162182304),(1658,68727060881502),(1659,7969822190145161560209),(1660,563012083211083824),(1661,84122438541444),(1663,7969822201690503454853),(1664,76473782561672966145056988),(1665,9335065929974743072916),(1666,9445872513900143747292),(1667,108311694352518),(1668,9335174032858675683512),(1669,99517815898244),(1670,7969822190145161461895),(1671,972878684850626695),(1672,84122774061188),(1673,118761685311583),(1674,7969822190145161560199),(1675,7969961814928219381908),(1676,8302034753243592204433),(1677,1747451636101980164),(1679,9003002020299101733012),(1680,9445854496202495418552),(1681,9187550532977523703905),(1682,9003074085041173471396),(1683,6789122479188201316485),(1684,1121526065091354820),(1685,9076770979996407218326),(1686,1121527164602982497),(1687,62128715882575),(1688,9187523510828929777860),(1689,125908847091925),(1690,136904567349432),(1691,7121298999747664085137),(1692,9003042553245705347282),(1693,1031448024491663570),(1694,9445872506202488479932),(1695,9445818463007429894320),(1696,12147925126),(1697,436899747497435168),(1699,9445818456959444770976),(1700,52232909922324),(1701,1153054010859249824),(1702,4612194980714980483113),(1703,9187469459386929922181),(1704,9445872513900345000129),(1705,9445818456959444811991),(1706,120960776315013),(1707,9076870068535266394319),(1708,8302034753247350358097),(1709,1071984270166999255),(1711,7969714099905612644485),(1712,1031443076219551892),(1713,1067452079008948356),(1714,1153060608667254977),(1716,7969862735735947444372),(1718,9445872510600803426485),(1719,14647165178680061501444),(1720,1062977070777933988),(1721,1121531563521417369),(1722,127008022667411),(1723,9445854496202495418584),(1724,1153058410180960472),(1726,9445854496203099398360),(1727,9445854496202428293336),(1728,9076798002144061571207),(1729,1080994217999245484),(1730,1121518367436087431),(1731,1121523315976626344),(1732,9076798001593970114695),(1733,9187577559523157352663),(1734,76473561187228334476247204),(1735,1153045214564942040),(1736,1139547611500126389),(1737,9445746396616224137297),(1739,77380144857964063808102545),(1740,139102651064525),(1741,508960090515251217),(1742,74357129229057803783684231),(1743,1139529467276443801),(1744,7121289990348714901664),(1745,8892375597402702774408),(1747,118761685901447),(1749,15101255815),(1750,8302034753247350726816),(1753,77380144848956864553558185),(1754,1031445275444158612),(1755,1031445275242569881),(1756,9445746396616225063065),(1757,9003002018649833898131),(1758,139104395829441),(1759,1031443076219043987),(1761,8302025743848535875744),(1762,9445872495206566863053),(1763,1071984270166909094),(1764,77379554490087314971697305),(1765,1013431976714764496),(1766,1013431976446263501),(1768,9224385468831423414426),(1770,508967236401635369),(1773,1121523316177952936),(1774,9445854497302006735029),(1775,76473302878739515617616004),(1776,9445818463007429746864),(1777,122602056712224),(1778,1062977070777794597),(1779,77380144848956864486310063),(1781,9076798003793396162710),(1782,131407076245681),(1783,70126147096801536703266948),(1784,1126034609769251003),(1786,9335137994716412084412),(1787,9335174032860353724600),(1788,9335065929974743187652),(1789,9187523500931043066009),(1790,9335178535360133562461),(1794,77380587593334832286630057),(1795,901253294632539205489865859109),(1797,1837528577726980174),(1798,10847149439983603220486),(1799,1842007436194955310),(1802,15101280465),(1803,247606143699950350403966746630),(1804,563017029805056045),(1807,7305698876042572267655),(1808,1468229559052197894),(1809,9187577547977010069652),(1810,4612194981816908029993),(1811,436900846270357521),(1812,130298906689572),(1813,60479448473622),(1814,9335137992517052792985),(1815,184665178586120209),(1817,1153058409174278328),(1818,1153058409375269017),(1820,125908511531156),(1821,224308627095628),(1822,9335178535360133824573),(1823,27204004159657838140555282),(1824,563012082741289047),(1825,68726859505751),(1827,563003285574426644),(1828,7121289990348714901657),(1830,3468379737510098706453),(1831,1031445275242807444),(1832,9076843046387410346119),(1833,73753035317191154398240964),(1834,175378145067084),(1835,9445854497302812360929),(1836,9445818456959310102681),(1837,1153054010859290777),(1838,131957302001805),(1839,6789163015433339715732),(1840,9445872513900344942780),(1841,9261364524271848161428),(1843,139105066983577),(1844,9445746396616225054880),(1845,12839492372788973043793),(1846,436900847075991577),(1847,436899747228819481),(1848,9445818456959310536864),(1849,436896998047211552),(1850,4575301489820795904048),(1851,114905475432480),(1853,4612122914324513988628),(1854,77380144848956866029813934),(1856,1040449725516685462),(1857,139102651064468),(1858,1837521980522930254),(1859,454892702778163205),(1860,463893304023654407),(1862,633901773896676370955582980116),(1863,68917073743762315646640276),(1864,140754468692149),(1866,1153060606586691772),(1867,9445746396616224669841),(1868,25390246427772384673071110),(1869,423386199231766547),(1871,508962289807368260),(1872,108099036849946628),(1876,508963388110798895),(1877,53332421533776),(1878,62127776063527),(1879,3984951630216428855321),(1881,279804977871408416812245041188),(1882,1040455223679320279),(1883,7382720599),(1884,3763487110841554223108),(1885,3505273228957730586668),(1886,1022438075987951764),(1887,53332622811168),(1888,16712130662),(1889,9187577554574280949862),(1890,131956831281231),(1891,83019436843090),(1892,37480131907821365780660300),(1893,2271852729299684337512623165022254),(1894,125347882672165),(1896,8892402627796626940069),(1897,68723436593188),(1898,1475820599486753849348),(1899,9445800424966601416864),(1900,2140029502325107515398),(1901,60478978646078),(1902,9335174032859279843512),(1903,53332488675360),(1904,436899197473169440),(1905,722987208006830026910370938884),(1907,454892702778335252),(1908,8560118009301034123397),(1909,1067474069577007252),(1910,7969862734087149789317),(1911,67077793480783),(1912,8560329705974398263431),(1916,990909029164458132),(1917,120960574496901),(1918,1153058409308422328),(1919,68725987008574),(1920,9445746397715736731808),(1922,563012082741321776),(1923,9003096605238199337156),(1924,216195324652494865),(1925,549493036447842323),(1926,95668787273879),(1927,8191250690617682165895),(1928,108312298430598),(1929,7969682573058617966726),(1931,55531914371117),(1932,1842007985816510510),(1933,31131795439656287464644612),(1934,4612122914324849532953),(1935,3579096234046903074820),(1936,309512213530320782689804173358),(1938,436884902143983641),(1940,68726725238869),(1941,1112492474403037348),(1942,6308732987),(1945,162179173105668),(1946,309518561313305554164793163820),(1948,4058747620857078947877),(1949,34156176249234388490338350),(1950,810742502202318997),(1951,549493033964593171),(1953,67077122302031),(1954,16980353120),(1955,454899299512557576),(1957,454917444138770437),(1958,463926292795170823),(1960,454917442997755909),(1961,382843355748802585),(1962,7382507579),(1963,901257829432690471489281269780),(1964,508958440778506319),(1965,62128715710511),(1967,831924723608170158328480210953),(1968,62127776325680),(1969,62128782958640),(1970,8302034753247350358161),(1971,283753167957860360),(1972,9335178535360133824705),(1973,68726725271643),(1974,15053106176229332729888),(1975,1842020078028251140),(1976,68726724976693),(1977,309517654139239919536151314476),(1978,13429788191944442781740),(1979,27203708975711765798461486),(1980,15053052124237509902368),(1983,8302034753247149424800),(1984,7969822190145161560196),(1986,103914922221588),(1987,563017031214809165),(1988,222105711403052),(1989,8301863583471933505684),(1990,141304223629408),(1991,139104060448961),(1994,67627347927078),(1995,62129319952422),(1996,4575080794195117850668),(1997,56631426015279),(1999,7932861148003331915924),(2001,1819487788455018533),(2002,391835709247488007),(2003,319781964573900807),(2005,391858250309730311),(2007,508942496181723153),(2009,1157564208629153856),(2011,1031430429688086681),(2014,2398360480549229871108),(2023,441403896880578610),(2026,123710025187532),(2029,68725315878991),(2036,8389255239),(2037,33551491978487742350098473),(2039,4612176961917619044372),(2040,10847144905045612494854),(2043,15101305038),(2049,1432205708694642746),(2051,16845226078),(2052,76473561164703736517214302),(2056,68726724984891)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693899 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e8a569c36b0631 0xcc46ee86570372 0x23fa57fc799120a 0x151c6848b078662) (w 0x1d9c4b883f515fe 0x1ca405043f5908e 0x1c54423879907ea 0x366c15788c28143)) (q (w 0xe4c0cd8b65123a 0x1bfc3cc88ff0662 0xfd442387670b56 0x34c67940a18142) (w 0x66c04c8af88337 0xfd2157cb490337 0x28648880a10a9e 0x213a1facc251161))) (q (q (w 0x395a2a7c3191452 0x71c12247678cae 0x25c63538634908f 0x812514c087163d) (w 0x1a9c3714af984f2 0xf545ae82e895ff 0x9c3b9818a9627 0x1fe258fc6190c26)) (q (w 0x43c58f40a18142 0x56a58fc71d07de 0x344c58b5580ea 0x2d7610f863696b3) (w 0x1c743098ddf0c31 0xfbc101861896db 0x2e4602a8636970b 0xba41f38de1088d)))) (q (q (q (w 0x36325d1c6130e9a 0x1c1c5d14bb58e3a 0x19fc38e8b65196a 0x2eee33f89189747) (w 0x34627780d1109d 0x2f061128309068d 0x2e8a5eac3ad17a9 0x1b9c5904ba38ca6)) (q (w 0xd6617d8358984b 0xf52056c99b0159 0x10144b84a17942e 0x29c61f38a7092e3) (w 0x348257fc4ad15fd 0x1df261ac9750682 0xecc61a4c3d8b16 0x1a1c1304c358142))) (q (q (w 0x78c07c8318988f 0x247c3238c349893 0x30d43ca891e986b 0x31563538d56986b) (w 0x30d661a8715123d 0x246a62ec54d0681 0x199c48c81e318fe 0x1dee3ca87150ef6)) (q (w 0x1cde39b8c5d0e69 0x2841d9877b0dfe 0x30d432e87950e2a 0x1aac36d477b91fe) (w 0x3eac6764c5d895a 0x162c62e844698c3 0x31fc33387790b3e 0x1bfc48d81e314e6))))) (q (q (q (q (w 0x312446c854d0e6a 0x19741b587950e2a 0x1dee3bd8c351232 0x49c2b78f4b1905) (w 0x52c77085d30252 0x1dec47f4c358be6 0x34626580d08ef7 0x247a415c82b1d41)) (q (w 0x9e430a477b8ef6 0x1bfc3808b65153e 0x19443ca867f0e3a 0x2841d9873696cb) (w 0x194438e879516ca 0x1dee477891f0ef6 0x1e443c683a71675 0x312631e8d2496cb))) (q (q (w 0x29623f2c9750fc9 0xb2c52d8eb90086 0x31a64ba88e698bb 0x31743f0c9750fc1) (w 0x111c23787e518d2 0x132c07c80fb01e6 0x13bc30f87150142 0x20ac4b749758996)) (q (w 0x3ec2d5891b0be6 0x20ae48c891701f2 0x261a639c4af0185 0x162c2cf89751056) (w 0x1cda2c5c77b0ace 0x1ca438a83b30c96 0x1d043e247378142 0x2b4c06847c58e0e)))) (q (q (q (w 0x2c443bc40d183c6 0x256405086970596 0x255c2d58697200e 0x1cdc0688959129a) (w 0x3462c587150ef6 0xb2c62e84991ec1 0x1f9463487e10b17 0x1c5405084cb0c3e)) (q (w 0x1cde07980fb01f2 0x20aa3f0c36b1129 0x3463bd80d10e6e 0x26239bc7291595) (w 0x6ec0aa8cf31692 0x34606885470fcb 0x12ac2dec5bd0bc9 0x34606888ee9057))) (q (q (w 0x24624bac49b0ba9 0x271e050891d138e 0x2cbc565c40d0019 0x62a62ec10f0206) (w 0x21462e815d131a 0x6d41b58a631186 0x139432588d90a9a 0x261c2d58a470ace)) (q (w 0x26364e380a1123a 0x78c2d58979062d 0x246448e898d1236 0x3443bd8797122e) (w 0x132c5f0851492f3 0x271e2d580f9131b 0x162c52d83fb1319 0x3cc07d84cb0b56)))))) (q (q (q (q (q (w 0x28448e8a4501f2 0x3443bd89791232 0x162e0e48cf681a3 0x3a32068c0d111dd) (w 0x1d3c3f949798d12 0x1a242cf87788fe7 0x1f145b2895c931b 0xdac1b9877d0e82)) (q (w 0x159c7708a230e2a 0x4a42658e6d0ade 0x2840d6814b024e 0x219c7c4495d8b56) (w 0x1f143c687911d8a 0xdac1b9877d0e82 0x159c2b782cb078a 0x6b4736895d1dc2))) (q (q (w 0x257605085ab0e2a 0x132c511804114b5 0x1de43838a9e948b 0x1df42b38986948f) (w 0x291428a4b6586d6 0x16ac38a84cb16ca 0xc5438a8b64948b 0x1cd437f8a4505f6)) (q (w 0x1c544ae88d90a9a 0x257647786570bf6 0xb2c1e18c751f79 0x25be094896e948b) (w 0x1c5437f8f450ef9 0x245c1a08e3296cb 0x4fc4ae80a10766 0x2d961b58b6497c3)))) (q (q (q (w 0x144a511c4cb1445 0x31a648d8c5d87f6 0x31a451182fb0629 0x1cd46bb8b650996) (w 0x17ec4ae87150cae 0x245c0e08ad69447 0x25e41a08a230b46 0x195c39a873d0dfe)) (q (w 0x28438a83b30996 0x25745f089a312ba 0x271a4aec77b01a2 0x132c46c898518ba) (w 0x25e638a85ab01f2 0x263441580990bd1 0x1c5448b8597039a 0xecc39e83410dfe))) (q (q (w 0x28438a86570e6a 0x3e44bc89a312f2 0x29124aec0d112ba 0x52c1e2812706e6) (w 0xb2c2d581ad12de 0x16ac1d487f092df 0x34b23f8c0a106da 0x25e64c582ad855a)) (q (w 0x282448d85f7163e 0x143419988c30392 0x195c2d587970766 0xdac3f883338142) (w 0xe842fb8a9e8fe3 0x2824199891b0eea 0xcce32b85ab0e2a 0xc544f9869d13d5))))) (q (q (q (q (w 0x261c2b78569152e 0x1fc419983a70752 0x24744b785ab11b2 0x2fe2199c8ef0142) (w 0xccc48b47f1889e 0x34b448d43338f2e 0x1eea4b7c6950d2e 0x25e458f83ef0eea)) (q (w 0x271c62e891b0bee 0x143432b88d9036a 0x3e43cb83b30996 0x245c19980a10b56) (w 0x1dec068895d0f2e 0xcce030814e81a3 0x36e2068c0d111fd 0x1fcc3bf477b8a96))) (q (q (w 0x1b1a3f9ca730efa 0xaec3e7495d8f16 0x26162cb87f292f3 0x167c25c809708d9) (w 0xc4a4c3c68907ce 0x43c56349a383ba 0x5740158618938f 0x138a511c07f07de)) (q (w 0x3ad2074c0e90ac6 0x1cac76e44e38a5e 0x58632981608ac7 0x35fa4b8c64712e1) (w 0x1c946b64a458e2e 0xaa629b82a8958f 0x1faa294c1bb0a51 0x75c68c47eb810e)))) (q (q (q (w 0x1d9e38b876683af 0x2e124c4c7a11311 0x191c62a4ad78e4a 0x263638e898c963f) (w 0x1fca5b2c2691935 0x1c744c247f38e3a 0x2e162398f58930b 0x1a3a0cdc5c50335)) (q (w 0x119421384250eae 0x81c18082610a0a 0x1844637800904fa 0x1c2c3c087110a12) (w 0xc84390859d064a 0x1a3a212c39f023e 0x18343be828113ba 0x1c0c28084650e7a))) (q (q (w 0x1bfc2c787790a7a 0x109e3cb87151646 0x174211ecac70479 0x6dc3e345d18076) (w 0x9fe081827e8c1b 0x1cda0cdc79f0335 0x37da3abc7150f2e 0x3dbc7bc47c78cba)) (q (w 0x1e5448e82cb194a 0x52c2e98ee11972 0x277605085ab035a 0x24741568d9b15a1) (w 0x24642e98cb90f2a 0x52c09287c513ba 0x245c46c85ab035a 0x14343258757110e))))))) (q (q (q (q (q (q (w 0x27b2156c0a10766 0x1f161cf8795146e 0x2f7c443c26f0d81 0x1e4c1e283a70752) (w 0x1f1448e82cb0d2e 0x6b461a89190eaa 0x246c18480a10b56 0x162c46142ad855a)) (q (w 0x1f1c2c5c91d14c6 0x16ac05081111106 0xab446c8a550a9a 0x2dbc22342ad8612) (w 0x165c0dd8e911056 0x2642f247c5873e 0x1e5c3e240999056 0xab61568917153a))) (q (q (w 0x1d9e3cb8d910ecd 0x17923e2c3371c69 0x3423e3c5b70b06 0x19743e242ad855a) (w 0xab447747c58f2a 0x1fc63f886c6855b 0x1df43bf874f188d 0x15c050488394e6)) (q (w 0xcfc46c42ad855a 0x1d342c1887e93bb 0xab615687f890ff 0x10d431a84890d61) (w 0x103410e805b1c3e 0x1fe603a843480b7 0x28de34e86971d71 0xc5a531c7bf1f45)))) (q (q (q (w 0x115446c4ac783c2 0x162a568c2ad122e 0xcdc2a680ed0b56 0x34448b80a10f8a) (w 0xcde48f8ad1055a 0x31ca2c5c07902b9 0x3a3c55e47c58156 0x3b43cb8597073e)) (q (w 0xab60688337055a 0xcda2f5c1bb0bd5 0x247c15680d10ece 0xab62618a2881a3) (w 0x34219bc7951af9 0x3002050c0a100ae 0xedc55740d18d1e 0x160c2db85e88ecf))) (q (q (w 0x12ae2558dc29453 0x2a7a050c0070141 0x2abe2fb8c4904f2 0x1e6c33f85971c09) (w 0x174423889bc95a3 0x15bc0a88a5b0baa 0x274c0a585d3024e 0x17462d584cb035a)) (q (w 0x1c841cf8be304c1 0x1c1c37c877c937b 0x2c8e2d88eb893a7 0x2dbe12a836d1c2d) (w 0x153a5f0c36d16c9 0xbec18b454f83c6 0x30d65c08ad89803 0x49c0a54c478dd6))))) (q (q (q (q (w 0xdb41b989ce9893 0xc640f5889c939f 0x15542894c559076 0x317643188671c42) (w 0x1554634c1290a29 0x1264637c86718ba 0x320e7c483c098e7 0x26b264cc4d3146d)) (q (w 0xe410b4c9b8f2e 0x32d63a688b0994b 0x14ec5b6802b1a05 0x17dc32083eb0ac2) (w 0x19fc5578df49973 0x16642234aaf8c7a 0x136c5054cbb8b0e 0x1e641a04cc18216))) (q (q (w 0x192c4898add15be 0x331639480a113de 0x2dda668c59d1ac9 0xfac2b08b6d0056) (w 0x338e2fb859d0c82 0x280a662ccc5123d 0xc62501c3d505b6 0x1f3a675c3c5045a)) (q (w 0x1efc1b68ab31952 0x52c0328ceb024e 0x23bc47f8fa502a2 0x13441d88bc49953) (w 0x175424c8eb914b6 0x134452d4ced8b56 0x230c4398b1c99df 0x23bc1a38a57163b)))) (q (q (q (w 0x33143978ca91222 0x220c16e83d49953 0xd1c58e4cf78732 0x32a40d681ab1222) (w 0x256258eccc50e5e 0x1752654c90b109e 0x400c3c64cfd9ce6 0xa4452c89189a33)) (q (w 0x2acc0db83c319c6 0x33ac1b5836d0f9e 0x3242675c8ff11de 0x49c3df8ceb19da) (w 0x5440a588c300ca 0x23bc4898a571f4a 0x2c7430f80a10eaa 0xc647968ac89a3b))) (q (q (w 0x2b2417c83169a43 0x11ec2688bc49593 0x3cb444f447b8b9e 0x2c5c3648395115a) (w 0x217c450847b0b9a 0x1edc3d983b10f72 0x11442be43958b56 0x296c37684d10c0a)) (q (w 0x2843aa86bf146e 0x15f451b8cee915b 0x22b4333866b2012 0x217c442847b0b9a) (w 0x1d543db87b30762 0x28dc715447b8142 0xe522e6c5ab0a32 0x34840ee81e103c6)))))) (q (q (q (q (q (w 0x16ac3aa8127028a 0x38ac0328c98872b 0xe540a685150a32 0xd2c0098a62872b) (w 0x16ac7d28394915b 0x6b447788ff1922 0x187c3aa8b1d1a3a 0x199c35b900894c7)) (q (w 0x20dc14b87bc962f 0xdfc5179009106f 0xc5c333866d1e5a 0x1d540f1884f0632) (w 0x298e53188d8963b 0x3e241e089790785 0x230c3df8cea92f3 0x244c488806700ca))) (q (q (w 0x52c01b812711de 0x3fc264cc0a102a2 0x14ec74b4ceb83c2 0x25fc59185169a3b) (w 0x62a28bc6f105f6 0xc5a591c093023a 0x19428b8cb91d9a 0x23fc477861f028a)) (q (w 0x1efa0a2c0a11226 0x2b2444f87cf03c2 0x2abc4c2891d050e 0x1c7c30f854f1232) (w 0x23bc47f8a970b1e 0x3ab42278e068a2f 0x3e2410b83bf015e 0x1edc3df88a9101a)))) (q (q (q (w 0x2b2411981e11ede 0x49c28b8f8d0596 0x3e9454b8145029a 0x23fc48989171222) (w 0x187c5318c9911de 0x19042b041458142 0x121406445178bee 0x21ca4c2c0ab034a)) (q (w 0x1ff41ec4aaf8766 0x2abc06987fd87a6 0x245c38f858f0f3e 0x2840a28913068e) (w 0x23645318cc50e5e 0x3ba413e8208828b 0xa741304a638492 0x2abe15d8c54853b))) (q (q (w 0x1b42564ccc10019 0x3e22368c33b0f32 0x7ec5704c99858e 0x114c75d4ae18bee) (w 0x28bc04d86090c0e 0x331637586ef0616 0x2bc76d8eb7178d 0x3dbc3dc881b0d3e)) (q (w 0x20ec1b68cc51d0e 0xefa5e3c129024e 0xefe0948bc7155e 0x3ae2557c27904c1) (w 0x1f3c62a4bc78076 0xea41db8c54998b 0x52c093844c9a43 0x113618a8e87076e))))) (q (q (q (q (w 0x32661e08c990789 0x16bc26887490ab9 0x16dc1f284469a4b 0x179c25584371a5b) (w 0x17446184c10a76 0x52c0a681a70352 0x284489858f0c9e 0x355e00a86089a8b)) (q (w 0x1efc0a886ef0616 0x3e246908c55089a 0x49c48e83bf0752 0xc2e48c883b0252) (w 0x1a1460c87091a01 0x1e6c25f8099077f 0x163c38f853b0616 0x1f3a04cc0a11226))) (q (q (w 0xc2e4bc8c9904a6 0x2da402d444d8f7e 0x34ec38184db001a 0x2b842fb81250a76) (w 0x24446a2858f0132 0x2b4432780a11226 0x23fc4888d450132 0xc2c24c8c5c80b7)) (q (w 0xae479240998b56 0x1f246628f8900d6 0x1f2641d87b70f7e 0x20ec3e48c471d0d) (w 0x26dc48c47c9835a 0x3afc04c891d0f92 0x187c73785ab0baa 0x54405089130e3e)))) (q (q (q (w 0x6b40a58129024e 0x894488805b122e 0x16e0a288ff0c9e 0x1e7c2e2853b055d) (w 0x244c157c5c501a6 0xa5c45647c98142 0x25cc01d8315062e 0x14644bf8e2b09a6)) (q (w 0x22b60a685ab0a2a 0x3c5c3c6883706fd 0x1bac37782f9145e 0x11ec0f58e870632) (w 0x247438f87551232 0x284489859d10e6 0x42c5fa447b8b56 0x13640b98e4f033a))) (q (q (w 0x29c44cd87eb088e 0x11ec2fb873107d6 0x230c439859d1646 0x1c7c30f81a70356) (w 0xecc32780a11226 0x22b40948127024a 0x34620cec7c9122e 0x3cb43758a2f1096)) (q (w 0x126418c831718ba 0x17542e98ebf0026 0x33da23dc5ab19da 0x1e742ce8cd1185e) (w 0x244c38f81a7033a 0x2e245f1419d8142 0x1b8c27086a904c2 0x11ec48e8c9105de)))))))) (q (q (q (q (q (q (q (w 0x17542e984970ace 0x4a42d5819d02a2 0x1f2448b88ad024e 0x1c7c327805b0766) (w 0x2843aa88ff1226 0xc5202dc1450c3e 0x16c46c414585f2 0x34ec3848d5080b7)) (q (w 0x11ee0858ae4833b 0x2c92270c7291935 0x14c24541b18362 0xc6413283c48f93) (w 0x303c0d147eb86e6 0x20de3258ade8347 0x22b6394864b15b9 0x371422349798f32))) (q (q (w 0x28a473485ef136f 0x20162c785c5100a 0x1a638f859d00d1 0x22da514c21b1105) (w 0x14ec6da4ad18a76 0x2b460768ad095cb 0x2b425f1c7091a75 0x16c076858f15ca)) (q (w 0x1c2429d8b8695a3 0x163c0dd8e7097eb 0x2b4648b8ad1181f 0x111a455c1e31155) (w 0x1842264c2f87e2 0x311e07780f5028e 0x2b460508ad11225 0x175475f8c730615)))) (q (q (q (w 0x24740d68c739cde 0x326e2d5861f1222 0x28a433f82d914c5 0xd142ce8e051106) (w 0x2b4464d86490e3e 0x6b42d58c729453 0x31ce0d683c094c7 0x246446181e31729)) (q (w 0x1b8c33f82b105be 0x1aa424b86470db6 0x23bc44181ad0baa 0x1c7c2d5859d1222) (w 0x244c5688a291936 0x50422646a98142 0x113607780f50252 0xd1457286391135))) (q (q (w 0x1aa43d8859701da 0x32e448c434580b6 0xb2c623823503c6 0x16c488891d11de) (w 0x244c1a286a90f62 0x1ad47c643458142 0x2f1a1a2c6a9068a 0x50c28c8e2b08f2)) (q (w 0x50e2d580ef01ea 0x223c7108cef1cd5 0x53c0948f6f10ca 0x6b42ea8e6f0286) (w 0x187c05087551222 0x16c1a285ab01ea 0x16745fa877c868b 0x1c7c1d9891710e6))))) (q (q (q (q (w 0x11e61a2805b01da 0x193c20bc4170c61 0x1424505878d0d2a 0x1df437f87090e82) (w 0x1c7c439859d13a6 0x33b231cc5ab0766 0x3bc07a81290282 0x1aa40d3814e8d53)) (q (w 0xd1c2ce87fd0286 0xecc30f891d10e6 0xd1423c86390e3e 0x105a1a3c05b01da) (w 0x282c3c686950c8e 0x1bfc38487410a12 0xe642ce89d30efa 0x1c7c23c85ab068e))) (q (q (w 0x244c1a2805b01da 0x1e7c48b43478142 0x230a20bc345068e 0x6ac2848a0b09f6) (w 0x14540a780330992 0x247435481430b9a 0x187c38f83990b3a 0x1e7407780f501da)) (q (w 0x28420b89130b56 0x50e1a2834700b6 0x23fa199c1290665 0x138448b41438286) (w 0x132471143458c9a 0x1c541a285ab0a2a 0x2444226891c868b 0x1c5436880ed068a)))) (q (q (q (w 0xcda1a2c14300b6 0x1c542ce83450a82 0xd1605089130286 0x1e5c29e8a45116d) (w 0x14142068898868f 0x192c2a08435086e 0x11365b4800c882f 0x140c012870d09b6)) (q (w 0x192c2a084170a0a 0xd0441b40258e52 0xd161a281430e52 0x50c1a2871512f1) (w 0xd1a1a2c0a11226 0xd1e38a853d066e 0x348c20bc487088d 0x9438684d907ca))) (q (q (w 0x243450585030c96 0xd1c48287150e5e 0x3b405089030b3a 0x50e1a2814300b6) (w 0xf141e083a71565 0x5d60ba8446868b 0x16bc1a3c4d10a29 0x111c0dd84aa88f3)) (q (w 0x1ecc3ee80fe89c3 0x50e0a188d881ff 0x145227dc1b718f9 0x3fe07f8ea109a6) (w 0x22fa2e6c1130285 0x2fda31cc2cb059e 0x28c061448b8916 0x340c683815c8187)))))) (q (q (q (q (q (w 0x1d429f8b8709b6 0x17340e0853f02ba 0x44c44d45cd8286 0x117420b47dd8286) (w 0x50c09987dc882f 0xce417e445d8b9a 0x117622e891685fb 0x7343cd858f1cb1)) (q (w 0x253433388aa8b9b 0x2e623eecd050ef2 0x153c44a87fd81da 0x2c3c18c48838e3e) (w 0x1a1c0564899912a 0x2b63be877f0e9e 0x240e050845d1225 0x1082486c0a11225))) (q (q (w 0x1402210c1130b3a 0x25e638f858709b2 0x2b200bc01703dd 0x2b638f859d0372) (w 0x2d7a3fec7fd14f5 0x2b24e9c4c90dda 0xe6473040ad8732 0x197456e4a298e3e)) (q (w 0x2b761448c0295a3 0x341409e874d185d 0x220c38487dc827b 0xf6c53d47dd8e3e) (w 0x1c243338509161f 0xdac3be877f16bf 0x1c7c2a780ed0fba 0x1bbc7148d008fbb)))) (q (q (q (w 0x1c7c4418b970e12 0x1df25ccc1e30b1e 0x2e641b58d3d16be 0x163c38f854f01da) (w 0x2e66384850096bf 0x1c7c28480ed1719 0x186c79e8508971b 0x25ee08c897a978f)) (q (w 0x1cc45b38de704c1 0x195433f87070e9e 0x150c60c413d827a 0x17bc43f89b696cf) (w 0x163c38f853f03b2 0x3b40e980fc90ff 0x242a07ec9590a9e 0x23ec07e89b7847a))) (q (q (w 0x76473440fd8b1e 0x1c7c0ce4bf58a7e 0x2fd443f419d8b1e 0x12c42de487f8b1e) (w 0x1c244c684468b7b 0x2e224c6cc2f1bf2 0x3eac3df4b8985ba 0xbe417d801b1566)) (q (w 0x2e5c44a83190de2 0x2b44944bf583c6 0x23d42ce87dc9807 0x31f611e8904988f) (w 0x33ea64dc2b30785 0x32e6282815d09b6 0x20b2662c0ad11e1 0x3afc2e98c710ace))))) (q (q (q (q (w 0x31c43f0482d8142 0x14547d580cf105a 0x159c2a780ed13a6 0x1c7c0508ebf0ba6) (w 0x3bec65c40cf83c6 0x1c7c46c87e18a86 0x14540928141034e 0x1c7c2a780ed13a6)) (q (w 0x16ac067859d03c6 0x3bec4c587e0905b 0x32e611e890093a7 0x300c662882d015a) (w 0x20b4623894c905b 0x31fa416c82d18fa 0xf1462a8b65061e 0x2d961dd8bf4861f))) (q (q (w 0x28ba07fc84301fd 0xe407f8ee71a42 0x6b45b28a59046a 0x28447781e3019e) (w 0x1947a340cf8b56 0x300e5ce882f16cb 0x33c623c23d11fd 0x235c50389d2819f)) (q (w 0x20b262ac71f047a 0x16744e940cf819e 0x6b4471882d8226 0x1f82662c71f034e) (w 0x2462676c1b50226 0x1f7463e40cf819e 0x33e067894d11ea 0x326a3eec64715fd)))) (q (q (q (w 0x16740674aff8752 0x326e66888f0819f 0x341438483eb1719 0xe5c3298a4699df) (w 0x27b433f871f0726 0x291c1cf8900948f 0x33c2ce89ed19de 0x125c15886e0948f)) (q (w 0x692683c5d5078a 0x121425988bd1316 0xb7c46144898912 0x6bc24486e10fe6) (w 0x1a5468381a7035a 0x16ac3c8878d074a 0x19fc5c683f3185e 0x34143a687410e12))) (q (q (w 0x367a244c9ed06d6 0x341c0d688d7134a 0x1c2433f878d0d2a 0x27b41b58d050e82) (w 0x8f405084890b56 0x12260678a470b3a 0x33a16fc2df04c1 0x16742448c7d19de)) (q (w 0x12261cc88f0819f 0x22ac370c3991251 0x329411747f386d6 0x12243f980cc917b) (w 0x2d9c0a144898cce 0x111c59088f90fe7 0x220c37049a591f6 0x1fcc5ad46e186d6))))))) (q (q (q (q (q (q (w 0x1e344d286e1088e 0x1c243a0874d0b56 0xe7c38f84890ef2 0x33444804489819e) (w 0x1dc43848c9b0dc2 0xe7c38f84411162 0x3182244c0cf0912 0xbec4bf81410036)) (q (w 0x78c5cb83190de2 0x167424446e1912a 0x7560ea8a028913 0x22fc54581a70841) (w 0x108647d871f03aa 0x10843b8c23d0285 0x1e4459083a511f2 0x23ec38f877d0e82))) (q (q (w 0x23c42ce850d15da 0x1c7c3fe854e8843 0x23340ea81428fe7 0x25645908a8b12ae) (w 0x1ff63be87410b56 0x2a2c0a181d51181 0x1ff43f9890b16b6 0x1e34384877f0cce)) (q (w 0x1d042d58791074a 0x255a0eac71f0efa 0x2d6c3f98ca91642 0x1404076815900b6) (w 0x3b5c3478e950a12 0xe940ea81a70166 0x199c2d587910f1a 0x1df43a087090efe)))) (q (q (q (w 0x1224210823d0e3e 0x32e202dc59d019e 0x1df433387090fe6 0x1674494871f0efe) (w 0x33c244842100b6 0x1324500842e80b7 0x2ce5b38543010a 0xb2c4ac8bf51215)) (q (w 0x1aec75b886682b3 0x5620eac3c51932 0x39cc0ea88fb047a 0x16ac1e285d51d7e) (w 0x1c7c41688d483ab 0x10860ea81ad034e 0x28462a86e11989 0x12260d681a70b56))) (q (q (w 0x16741b5842103aa 0x26da210c0cf00b6 0x2f5a3fec9590fe6 0x26462e8bdf1026) (w 0x134452d85150082 0x1ff45908ec90133 0x1c243a08791076a 0x39cc3bf877d0cce)) (q (w 0x174c2ea8ebf0ace 0x2843aa81d515fe 0x16ac60388ef0e3e 0x1e441db848883ab) (w 0x16ac38f877d0e82 0x108447781d50b3a 0x33202dc0cf00b6 0x30a459040cd873e))))) (q (q (q (q (w 0x1d0465041d59412 0x12262648ec68843 0x1ff64bd85431429 0x22561f585430a01) (w 0x24724bdc77d0e12 0x1c7c4bd49a5819e 0x233c0e18a0292f7 0xe944bd87710e3e)) (q (w 0x1df43a08b210f22 0x26942e98a8b0ace 0x21cc2d5805b0e3e 0x1c7c5cc877c8ee3) (w 0x276c1f5859d12f7 0x280c46749b78142 0x1e4447283a50356 0x69c3be87411642))) (q (q (w 0x2f1442681d49403 0x50c2ce8a00909b 0x26dc11e85ab0e3e 0x21cc02d80cf123a) (w 0x31e23b8c9110ee2 0x175475f8f891ce6 0xf1415f82c90782 0x101c2234a018b56)) (q (w 0x2cc4bc800d085e 0x150c0838efb010a 0x17542b3849707d6 0x16ac1e286390ba6) (w 0xe9c76c40b386d6 0xe3415d82c71f2e 0x298c1e286970782 0x2ea446a85ab11da)))) (q (q (q (w 0x1dc402d80b3047a 0x1b1a059c9a506d6 0x285634b8b451eea 0x1674089871f13a5) (w 0x236405989d3834e 0x2ce3b880b3035a 0x338a523c5431ac1 0x9644244b8d847a)) (q (w 0x3b245a2809884b3 0x17542b38499162e 0x2ea457f85d31d7e 0x301c16580a10eaa) (w 0x2e3447240998b56 0x16ac54c8697136e 0x1c7c04c81ad034e 0x2cc4d288ef0b3a))) (q (q (w 0x2d1202dc05b0ee2 0x2f1a04ccb210842 0x1de4383870907d6 0x2ce38f8b450cce) (w 0x220c45587091941 0x2cc4a744218e3e 0x2414210894d08ba 0xb2c1b5823d0742)) (q (w 0x33c4a88399124e 0x253a210c05b11ea 0x1674210477188ba 0xe9461388ca8843) (w 0x2cc3c782b1059a 0x1d0422e894f0d2e 0x1c7c3bf877d0d16 0x33c02d895111ea)))))) (q (q (q (q (q (w 0x1c243f9894d0842 0x8f45148667120a 0x23d4493859d19a2 0x2d143b840b380b6) (w 0x254405982cb0cce 0x33c02d830911ea 0x167411e877f120a 0x259a02dc42100b6)) (q (w 0x44c0e582431cce 0x2122059c3990b3a 0xa440ea82131022 0x2d0c5998a0907f6) (w 0x2aec4b340cf8d2e 0xf340c582431726 0x33b2121c425023e 0x286c6464421824a))) (q (q (w 0x1f3c43d87bf08bb 0x49c51683a9035a 0x1f823b8c4d10a2a 0x44c2ce871f036a) (w 0x3b242688515024a 0x3afc2e985d51ce6 0x1fce3aa85ab0142 0x1fca408cc931815)) (q (w 0xf9423647f393a6 0x16c3ce89109107 0x47c5d548ab8b8a 0x24162ce80cd1202) (w 0x150c28284890fc1 0x1cbc05987b08913 0x2ce45585c500b6 0x2b8a3f0c0651edd)))) (q (q (q (w 0xfe44cf49a580ca 0x247234cc699136f 0x1c7c12149d39156 0x652121c3990b3a) (w 0x50c472869716f6 0x1c7c2ce83990486 0x29ec07a8c869437 0x2c5c0ca8909163a)) (q (w 0x2840a1859d0732 0x173c42882430e3e 0x2843aa8c0b1062 0x22ac05989d31436) (w 0x28a62e2805b11de 0xb0c3a587bd1109 0x1b1c3c6857d056e 0x28a424c869d0b9e))) (q (q (w 0x274c47780a10eaa 0xe643548b1c910b 0x1c7c0a18b5b0b3a 0x2c8426885151d6e) (w 0x274c50d82430e92 0x16c47788ab0166 0x49c51b46a98b8a 0x1bb452d85150082)) (q (w 0x204422881e50c0a 0x127c33585cf0d7e 0x286c35488850872 0x2cc050875513a6) (w 0x22ac2e2805b11de 0x171402d872f0f62 0x83c42646a99156 0x1a5c7cb8eb71842))))) (q (q (q (q (w 0xe64121814312ae 0x1aa44ac89290b3a 0x16c47788ab0166 0x2ce2d5871f0b8a) (w 0x296411a803901fd 0x319a07fc1e31eae 0x302c2e985cf035e 0x1ad405980a10eaa)) (q (w 0x8bc40a8ca48487 0x1a940ef8f47116a 0x79441746a995b2 0x189c379822f01b2) (w 0xedc37086a90be6 0x145428980410772 0x3fac62e40d98752 0xea450087cf076a))) (q (q (w 0x12220f2c5d50ba6 0x159c0f28a07036a 0x28b475b80d90ba6 0x14540208c070e92) (w 0x28412184d10a26 0x1ad447780b30e3e 0x1b9c2f98ad88d53 0x114430286e183be)) (q (w 0x182a408c4571926 0x113c22586050dc2 0x2cc35488110b9e 0x1222354c6b511de) (w 0x229455980ff140e 0x159c2be888b111a 0x1c7c05087550b9e 0x10e435a813f11de)))) (q (q (q (w 0x33f40d38c07087a 0x296a07fc0b30d52 0x3fc23884751396 0x16c39787b10d52) (w 0x16ac05983b30b8a 0x174c25485ce81ff 0x1e4460380d888e3 0x17542e785570f1a)) (q (w 0x1a14441448989a2 0x6240c78495088e 0x30dc5c9818b0322 0x79446b811f073e) (w 0x1cbc5168eb70d2a 0x1041fb85510766 0x125c26885130a2a 0x23bc07f86b50912))) (q (q (w 0x90c05985d30ace 0xb261648b94831f 0x17cc254cc6f1821 0x2bfc0f28c030de6) (w 0x49c6038a2d1d6e 0x1042e98557031e 0x122426885130a2a 0x23bc05986b50486)) (q (w 0x28b406c8eb6831f 0x13440c78c070e92 0x1ad447780b30486 0x2eaa0c7ccfd01b3) (w 0x7962ce811f073e 0x50c47286a1136d 0x63c0d381ad03ca 0x2cc1d9872f01b2))))))))) (q (q (q (q (q (q (q (q (w 0x112c53d40d981fe 0x7942e788d7089e 0x3afc0d381ad1022 0xecc39780d90872) (w 0x1ad407f88ef0166 0x2cc1d987b10b56 0x3662e2805b0e5e 0x302c26884210a29)) (q (w 0x2843aa8cfd0ba6 0x33142ce85ab0e3e 0x33f207fc0d90166 0x1dc4500418f8b56) (w 0x134428a8129035a 0xb2446642438b56 0x79461b81b703b6 0x90c483811f073e))) (q (q (w 0x1d542e985d51816 0x16ac1d9872f0142 0x3fc47181ad031e 0x36447780b30d6a) (w 0x3fc6628ebe81ff 0x1ec406c80b30b56 0x16c39780b30766 0xa440ea40b38b8a)) (q (w 0x1a9206ccf971412 0x140a07fc78d052e 0xfac0eac5430226 0x76c5ee84308487) (w 0xb261f585170c82 0x3dbc10b80650465 0x219412182c911ca 0x1aec62e84011026)))) (q (q (q (w 0xfdc0208c8f1642 0x3adc2898515052e 0x3b242688749145a 0x17542b3849719fa) (w 0x23bc05087550ba6 0x16ac2e2805b0166 0x85c2d58ebe842f 0x3adc72a80d8842f)) (q (w 0x90a164c69712ca 0xb22121c0b30b3a 0xb262d58b210dd2 0x1a5c164849f1841) (w 0x4944c242c98b56 0xebc16d8515088e 0x142427d84c909b2 0x122a210c59d0e3e))) (q (q (w 0x38ac10583a5024a 0x23e434b8f971412 0x28c210811f0286 0x261c591800d00e2) (w 0x6ac1cc88bf08f6 0x69c2e2850d11aa 0x1c0c31b420b87d6 0x2d8c284840d043e)) (q (w 0x80c0ff811f001a 0x17dc28b86410286 0xfac38f88e508f6 0x108407683948913) (w 0x11ec006803300e2 0x233c48489871646 0x12240d583eb0286 0x246a1cac1a70732))))) (q (q (q (q (w 0xfdc5b1800d16ba 0x144c345860f0406 0x132426d89670652 0x3af438187090e22) (w 0xb241ca811f0a12 0x69c38f820b0732 0x90c05989d307d6 0x24442d5859d042e)) (q (w 0xfdc67d842e8417 0x3bec44a84c90a26 0x174c2ea8567092e 0x16ac083854307d6) (w 0x1c7c0da882c842f 0x2cc38f82168593 0x1d5467e8c0a842f 0x235a1cacebf0142))) (q (q (w 0xdac18f81510632 0x3af402e878101da 0x184c21881db0e0e 0xfdc1f586530582) (w 0x19fc1ca84d10a26 0x125c2e985670e3e 0x16c39787b10baa 0x85c1d980b30b8a)) (q (w 0x3be202dc5ab0416 0x6b446c40b387d6 0x16e105805b0486 0x36ca105c6971d6d) (w 0x196c21b42178f3a 0x90e1f585430112 0x29c218fc50f0de5 0x3bc1d843958e1a)))) (q (q (q (w 0x12bc32c442181ea 0x122e3ce80ac8913 0x15f632d83eb0861 0x3b52307c7f311b1) (w 0x52c0a784d301ea 0x196628c83fb0a2a 0x52c26880f51929 0x1a1675f85d30a2a)) (q (w 0x21243db887908b9 0x1bcc17c83ab108a 0xa5c3108129024e 0x28b475b85150a26) (w 0x33f476484d10aae 0x2842ea85d31d7e 0x20ca22ec60f0eaa 0x36434b88451d6e))) (q (q (w 0x3afc22e84990d53 0x50c48d88ff0baa 0xec342445d8fe6 0x19640a785190936) (w 0x2b14764449b8baa 0x2fea32cc6ed09a2 0x145428c80110076 0x1b7a008c14f0296)) (q (w 0x1bcc158830f1776 0xea434a8621078a 0x28b475b87710a26 0x198476484d10aae) (w 0x3afc48e818f180e 0x174c24d8129092e 0x1d5411280a10baa 0x2b8c0f58d56861f)))))) (q (q (q (q (q (w 0x183c187805a8937 0x3b242ab8b20861f 0x1d5432c8965061e 0x174c2ea8ebf0142) (w 0x3c5c65b8c8c861f 0x1bcc40c8b9d10ee 0x117418788fe8a2b 0x3adc1d486a4861f)) (q (w 0x31bc4598ec9145a 0xc3c484818f14c6 0x11742ea85d31d7e 0x50c30780a10eaa) (w 0x1092187c5ab0fe6 0x16c488845d865a 0x145448c4659861e 0x288428983a90c42))) (q (q (w 0x13442ab8a2d1d6e 0x301c764811f073e 0x159c75f85d5031e 0x196400881270ba6) (w 0x28402d830f0612 0x3b22008c60f0eaa 0x440c786971d6e 0x1d542ea85d31d7e)) (q (w 0x16a008c5ab0142 0x12a222ec30f08ba 0x3b245168eb7052e 0x63c00880a10eaa) (w 0x183c75f85d30baa 0x1ad43d8823c8023 0x1714397845d0022 0x3082008c5ab061e)))) (q (q (q (w 0x32440a1891b0d2e 0xf3c50b8497065a 0x1bc051899b0192 0xbb400685ab0c1a) (w 0x230c2ce8b2308f6 0x1c7c3aa891110e6 0x6b40d387f300b6 0x4630780110356)) (q (w 0x41c1f58acb0865 0x16e57085430112 0x120c223839516cd 0x22412189790866) (w 0xc3e1f5871f0a86 0x3af43c080ed15a5 0x50a1cac7070e3e 0x16e28b805b03f2))) (q (q (w 0x23bc48c8b5f11fd 0x117600889170f36 0x1172254c011122d 0x1176254879b047a) (w 0x12a42c78be31a01 0x117638f845d0cfe 0xefa28ac1c711e1 0xefe29d858f0e3e)) (q (w 0x9622abc7c7088d 0x364107874b0586 0x3667cb8b210132 0x96608c853f116d) (w 0x183e47d8b4311ed 0x8d2310cf5512c5 0x9b425383c5016e 0x20cc5fc887504de))))) (q (q (q (q (w 0x2d146ea844f170a 0x2de34b82cb1d6e 0x33c2d185150bd1 0x1e7c2c788fb11ee) (w 0x145600888f511e2 0xfac4bc882b1319 0x163c478879f0a2a 0x145600888f50a76)) (q (w 0x3e2443a8faf094d 0x19b433588671066 0x34b232cc6c10d8e 0x71421685e70956) (w 0x3adc32c86390982 0x1a64307869707ee 0x23ec397866511ee 0x4447a853b0b1e))) (q (q (w 0x1174164851511aa 0x1e047c288ec8c1f 0x1c343848b4b0c36 0x714255468581da) (w 0x1a245a284470c72 0x2b944bc86850cce 0x145430783eb1a76 0x23d447d858f0a76)) (q (w 0x145622e80110e3e 0x1d2c5df8353063d 0x19b433589630d52 0x6545a18b331d6e) (w 0xc7e34c85f30d2e 0x9b443a8f5f0469 0x113c5c28bf91066 0x1a5c75b8b450d8e)))) (q (q (q (w 0x24a443f88e286a7 0x236c12c89008c1f 0x3b4307854f100a 0x96629d858f116e) (w 0x96612c879f1221 0x25e4307ce15086d 0x29d411a83db00ba 0x188231cc53b03c6)) (q (w 0x2ccc75b866d0cd6 0xb2c34b8b451686 0x96448e89190a2a 0x96622e84a90a2a) (w 0x1b1a07ec0fd1259 0x26634b80991b26 0x8ac0a6851101b1 0x1a5c5a18b330132))) (q (q (w 0x3b42c785150e3e 0x96407e853b116e 0x347206cc45d0952 0x24a41a98b83038e) (w 0x443aa80fd01b2 0x12a412c858f0a2a 0xc7c49440d988ba 0x117406c879f125a)) (q (w 0x10b206cc4a90a2a 0x3407ec437009a 0x43409084b507ca 0x153c415890b07ea) (w 0x3b42c7871f12b2 0x262090c53b116e 0x163c38f81210596 0x114c5f041218a76))))))) (q (q (q (q (q (q (w 0x18e463f82b302b2 0x1d5418481e314ea 0x12a439786650a2a 0x56622e895901b2) (w 0xecc09f872f04e1 0x440ac83bd023e 0x199412c80d90242 0x12a422e85150e5e)) (q (w 0x1a5c75b86588243 0xb2c12c80110d32 0x2dc28a80d90242 0x443aa80d90242) (w 0x1e7c0ce40d98a2a 0x3ce404c4121925a 0x1a5c18c83150dde 0x1c7c4bd836b019a))) (q (q (w 0x2b94076853b07d6 0x236a04cc1210b1e 0xfac04c879f03aa 0xfe435440cd8b1e) (w 0x168c22385130892 0x13040e285e70956 0x24b41a982cd118a 0x1d5406680990f3e)) (q (w 0xfac4bc85fb0022 0x163c69d84c90a76 0xfac0ea88e68133 0x17ec0088755016e) (w 0xd4a05bc0990b1e 0x26405b891d0596 0x145425480d90bf6 0x246c22e80110eaa)))) (q (q (q (w 0x249c7d980ac8133 0x3ecc60740ad8022 0x12a2056c0ad0022 0x19ac17f40b7855e) (w 0x372a066c6bf1d5a 0xfec29d80cd092e 0x2d0c5998eb70b46 0x163c34c8697019e)) (q (w 0x2dc493892d1252 0x2641128011015a 0x4416488e0815b 0x12fc4158556816f) (w 0x163c3cd83bf0a76 0x2d1206cc0b7019f 0x3cec7598ed904ca 0x1a645998eb707f6))) (q (q (w 0x17cc48e86971686 0x48611283a70752 0xfec2d18d590199 0x1a640e08b331d6e) (w 0x247434b8b431412 0x163c29f82250242 0x26406c88d91232 0x12a205bc0b7015a)) (q (w 0xfec28c40cd819e 0x134c74d40cf8252 0x5660e88f6481b3 0xfec32c8c570fc5) (w 0x2d0c75b8b33177e 0x48448e86970d32 0x33448c82250022 0x2b604c80ad016e))))) (q (q (q (q (w 0x2de2c7813d0fbd 0x44470865b061d 0x2da090c0ad0132 0x19cc5a240b78f36) (w 0x3b6440682c71066 0x29c4270413d8426 0x196c69d89790e1a 0x163c38f853b07d6)) (q (w 0x48605680990242 0x14ec32d8a250335 0x12a4488879f0b1e 0x2dba0cdc099015a) (w 0xed450a419d85f2 0x6743de8e171142 0xdcc0458b4483a3 0x1b9c30e81d1058e))) (q (q (w 0x67409e862b0dde 0xd3c0b6408b8d2e 0x3bc06e83150daa 0x2ba06ec00305f6) (w 0x5b612982bb0fe2 0x143c06e808b8116 0x17ec58c8e2b07f2 0x1a5c75b838d044a)) (q (w 0x3adc1fc808a81bb 0xea409e408b8d2e 0x309430e85b103a3 0x22c31786290dce) (w 0x3adc06e8127033a 0x1d5448e8697071a 0x12a405b85fb044a 0x4840cd8099015a)))) (q (q (q (w 0x2304260857c8117 0xfdc02e81a9023e 0x3b458c814d0296 0x3e5c603813c81bb) (w 0x3adc1fc851102da 0xe9c0e8413d8d2e 0x1b9c612861d0b62 0x37409e862f0c52)) (q (w 0x1a5c1c68eb715ca 0x8943aa808b123a 0x12a405b858f0bf6 0x4840cd8099015a) (w 0x44481808b9236 0x1c0c3278e508023 0x2ecc19440998e1a 0x17341cf80ad8f02))) (q (q (w 0x340c384871107ca 0x1c7c29f8119134e 0x2de25480110b1e 0x1c243478e950a11) (w 0x30cc4fd877f04fa 0x163c38f879f0726 0x4865be89bc81bb 0x37411e85e31209)) (q (w 0x2dc00883090e5e 0x4408f80cd0952 0x8f42f181e481bb 0x12a405b80110e5e) (w 0x48205bc0dd0766 0x11943c040dd873e 0x1c24388839f015a 0x163c38f8b871a06)))))) (q (q (q (q (q (w 0x12a406680b70022 0x226a05bc011023e 0x47c29d8b870132 0x12a40458011016e) (w 0x2de30883288133 0x33610183f30c35 0x3470a840d0859 0x14ec6748979021a)) (q (w 0x4410184a90b1e 0x1904309805b0d16 0x2642fb851707d6 0x2b2008c71f0116) (w 0x1c24388896708ca 0x1ccc02dcc170a06 0x167408f8425073e 0x193c31b408b8e3e))) (q (q (w 0x1bec28e40998812 0x48652e84ee815b 0x18c209ec0f90295 0x1acc768416d8c96) (w 0x66e12d8441096e 0x179a0cec66719c1 0x37c20e8c5b70b02 0x16411041e58dee)) (q (w 0xba2109c6330c62 0x160c6c7422b870a 0x9c61cb877e84b3 0x199c7c742af8d0e) (w 0x14bc201851c8567 0x16e467842c78b72 0x16d412c42ff8a5e 0x2b637a80ac861f)))) (q (q (q (w 0x55218fc13502c5 0x5563cf852f0b76 0x1e4a1a7c6ff17a5 0x32021a9c5ad0d3a) (w 0x33740a58151006e 0xef63d8877e870b 0x5da1cbc3971335 0x268a0bbc74f0712)) (q (w 0x15ac21f438986f2 0xdc00a8bae877f 0x52c0a884f309de 0xe401d862c87e7) (w 0x319a1facc9f029e 0x3c821fdc2b90576 0x1472224cab918f6 0x245222ec7050e22))) (q (q (w 0x1c49244a9921a 0x2084454867c89a7 0x143e24f8bd089c3 0x2c2228ac63f0c31) (w 0x67430b45578352 0xc6418a81db0dd6 0x4449a45cd86ea 0x197c51345e38142)) (q (w 0x18646b187ba8c23 0x38d230ec6510e2e 0x9a411746218cba 0x6c20efc1df18fe) (w 0x115c4d841b18c7e 0x18e639f85b28c5b 0x180c28185670ec9 0x16546d6465987b6))))) (q (q (q (q (w 0x11de23b89f28ccb 0x19ce0af8f9f0685 0x3cc267c4cf09dd 0x1a16420837e81e7) (w 0x147c058848f033d 0x67e2c68b468163 0x123e19e87a30c41 0xb42310ccbd1f11)) (q (w 0xe6474a468f97da 0x2fac31446a58f32 0x15ac66446a98c56 0x1b862b88ab08d77) (w 0x7ae0f58b151d0d 0x6c2399c1c7169d 0x16042f441b18e52 0xb3c0d483c48e7f))) (q (q (w 0x1f1e0d48e2e8ee3 0x31a204cc72d0131 0x15dc3df84d10b5e 0x223407a80f901de) (w 0x13062608b0c8aef 0x1f7e29981351455 0x1efa3f1c5a31ced 0x1ac2078c0f101ee)) (q (w 0x1fc631b8631054e 0x1fce43588610d51 0x213a23fc53508fd 0x150428048058cd2) (w 0x3e1c1488eba9023 0x3602409c62f0eda 0x16d46c048198b72 0x20b63938d1e9057)))) (q (q (q (w 0x10c2417ce5314c9 0x9f423082050046 0x2712424ca650c26 0x1eda426cf630d3a) (w 0x1c406147b781de 0x192c2028cda8187 0x21de5748b9690eb 0x1c84385876f0649)) (q (w 0x20de39488368edf 0x30b243cc5730bad 0x16fc6f5487f839e 0x22163348c7e9107) (w 0x222e24684910a3d 0x2c9a446cb9119a5 0x2fca44ac72d081e 0x16342fe48a18e4e))) (q (q (w 0x228626d88a08bfb 0x9fa452c59115c9 0xd7c0c5427f836a 0x16d46f5435f8306) (w 0x12c43d085e49157 0x1c5c2fb85148bcb 0x22ce2c485048a2b 0x26aa45bc5911efd)) (q (w 0xc6245fc5350cba 0x175a460c26704ca 0x21d2080c5710202 0x5b43f88441090e) (w 0xf641b5876082db 0x1d0c3348f050562 0x23560878d5e919b 0x98246bc69d12f9)))))))) (q (q (q (q (q (q (q (w 0x1d2459048e18556 0x217c4308833197e 0x2ec456287f291c7 0xda660283688fe7) (w 0x2662476c5c9145d 0xa0447048f18676 0xa061ae86e50dc6 0x19b45a2826518fd)) (q (w 0x238638c8ad084cb 0x3c22456c7191159 0x1be46c348f7859a 0x23ee47186a891f3) (w 0xb765a682dd070d 0x3bf2480ca890372 0xd9a481c7a50a8e 0x42c28440e981d2))) (q (q (w 0x108e211850286cf 0x1cac29c81351bd5 0x14b426b851c8a13 0x1a0c59849058e56) (w 0x120c48285a0920f 0x1df22d0c45f088a 0x356c38487810d96 0x6f2482c6fb0e1a)) (q (w 0xa9c31b41bd826a 0x1cb420485f70c82 0x1fca153c6af0d62 0x19846cb46af94fa) (w 0xbcc61347f38986 0x3fe07f87909213 0xd2c3af84eb1389 0x13ae3a1896d149e)))) (q (q (q (w 0x3562ac80d51c7d 0x302275c1ad09d5 0x101c2be455997b2 0x136c1b3457d80ee) (w 0x26021b3c72307d6 0x37c006490b823a 0x182a4abcd851986 0x3e6c3c7426b84d6)) (q (w 0x13ae27585d292b3 0x3cb44f983770755 0x1d0c3c889c5052e 0x17f2425c8671096) (w 0x162453749638f4e 0x1404788856492cb 0x261e13383c2930b 0x2aaa4c6c0ed02a1))) (q (q (w 0xb6e16d8bbd070e 0x3222408c7191021 0x135c2968d4f12ae 0x2e4251809092af) (w 0x6fc72f4091817e 0x3940c140b98672 0x2fe26f8b2b0a46 0x90431b841b0a29)) (q (w 0x1ca42fb86570476 0xce607a87b681cb 0xa7231bc1351339 0x30a14ec35d04ea) (w 0xeb461540c38972 0xf8225cc1b7177a 0x10ec2bc47b7802a 0x1c49a45798afe))))) (q (q (q (q (w 0x266626e8a788aff 0x2e2a2ccc5990f01 0x30bc309499d96ea 0x2844a449a38e46) (w 0x119c69449a7927a 0xfac483446b88d6 0x7040e849078e46 0x26de25b84369357)) (q (w 0xd2c26249cb87ca 0xe4c3cf839c898b 0x1a341384393838e 0x110422185c284e3) (w 0x80c6858324873b 0x2712346c3210e4a 0x8824e9c96d052e 0x125402882a5854a))) (q (q (w 0x1c5436840518c6a 0xcde38a83368da3 0x27da4fdc64315c1 0x16fc28449f78e4e) (w 0x271e0e489c68a13 0xbf2500c71d14e1 0x1c9406642fd837e 0x184619d8610819b)) (q (w 0x20aa0bbc3ad02ed 0x71426043ad89ba 0xd8637b8360838b 0x1662260c4d912c9) (w 0x1e745d145998e3e 0x9638c80249057 0xa023fec7270ff9 0x12142d04281853a)))) (q (q (q (w 0x6c62fb81b0853b 0xb6a2d0c44110e9 0x3bc60042db839e 0x25963ce8cf690eb) (w 0x3b2a339c5370ce5 0x1ca40b643fb87f6 0xd7c13c818a82db 0x3bac1af4a079146)) (q (w 0x16dc2f5435f95ee 0xddc65b45eb8b0a 0x285651e8a809413 0x1bca50bc173088d) (w 0x16bc07f46c38d86 0x22d671d88b5087e 0x1cac19a871b08fd 0x1ab4429842c88ff))) (q (q (w 0x1ab63258d23080a 0x134e49784d31245 0x286e32083ef0c31 0x1cb42fb86411381) (w 0x45608a8bb89383 0x61a061c0970185 0xebc4cd8387012a 0x28960858dba9443)) (q (w 0x24e2513cb431231 0x1afa514c0a10022 0x352431c4a2b89c2 0x28de0dd85ee945f) (w 0x111a51ec5bb0bd1 0x11cc4e24a5d8b6a 0x210421f447588ea 0xa4414b862e94c7)))))) (q (q (q (q (q (w 0x1cfe2db873e8c5f 0xd8a537c65d1b15 0x118c66d4a71911a 0x19946364463885a) (w 0x29ee0b98dd094f3 0x2a6626c85811a75 0x6f2555c1ab11a5 0x192c57941bd8a6e)) (q (w 0x7841d84ab18e52 0x2aee2c48e4e9567 0x17dc28b83eb1091 0x14ec02d48498e46) (w 0xe7c390808b0f62 0x16e08f823d0b3a 0x8f60a587e102a1 0x1f8615f83770789))) (q (q (w 0x169421f8bc510f1 0x5922d4cf6d0b52 0x3c5c52848798226 0x16ac4e94acb8cee) (w 0x2b4e1b7901095a3 0x8ca570c8311749 0x192c698420d841a 0x2ba60d68c4295c7)) (q (w 0x3a6411e885b0f6d 0x18aa3dbc33318e2 0xb7a34dc69b041e 0x6ec5a842df85d6) (w 0x102c0428f1285d7 0x8c2b04af38a3e 0x822584c70d1bde 0x93c12682730056)))) (q (q (q (w 0x9363318b2f1306 0x1d0c53b84c50ec5 0x131629b8af284e7 0x1e022c5c10f0b15) (w 0x113c3af49838dfa 0x2dc2579c5730b9e 0x212258ac2f30986 0x5bc0c148498c82)) (q (w 0x1d440f882f4962f 0x29e20f8c5f70dee 0x9a434742f58a5e 0xf5a347c6bf0d8e) (w 0x8ae3d183d30456 0x1eda3a8c4511549 0x181e304860708a6 0xeb61d68819088d))) (q (q (w 0x24da00dc01b15c1 0x388a304c011000e 0x6b41e247b78e32 0x29e6036800c9033) (w 0x32552c1b70185 0x123c48e4b1980f6 0x2c7603a8d0c891f 0x8aa593c39111fd)) (q (w 0xcc43d18b8f1336 0x28f2115c8ff123a 0x195c39a4b2b9fee 0x4744c74b478e2e) (w 0x2d2e1ed8a74931f 0x290c30882a3155d 0xf641ae82810856 0xcec17789b307ae))))) (q (q (q (q (w 0x2a1a140c65d0f46 0x3e473d435d8f46 0x1e8c16e835c8857 0xd76567891485bb) (w 0xd74308c4a91241 0xac30e435d9226 0x19741f58d610ac2 0x1c0438189190a82)) (q (w 0x187618487a311c2 0x3b9c0768b4b0a0d 0x2aa2283c5ab12fe 0x199c0d588c3192e) (w 0x78c2f98c7f0c0e 0x1c642728507024e 0x238430e87030a82 0xa041ae865d0f46))) (q (q (w 0x2384760822b123a 0x8ac48e835d0f46 0x245448e828111de 0x1bf437b8b1286bb) (w 0x1b94155804e8a0f 0x325a027c3c70dba 0x199c02783d514ae 0x1d0c575836b0ebe)) (q (w 0x244c49080f90ae2 0x1be46c38a83117e 0x19743d185350e6a 0x23bc14082dd0e56) (w 0x2474115828106ba 0xebc3418e7c809f 0x2362115c3c71336 0x111a027c48f009e)))) (q (q (q (w 0x157c5a8828199e6 0x2a7425f89890bde 0x13c3d189170557 0x32027c1b9123a) (w 0x16dc53d42dd9b56 0x30c43828be686bb 0xebe09c810b02de 0x355437a8ccb141d)) (q (w 0x27641d7800d131e 0x3c021d7c52b09ae 0x114c62d43c783a6 0x1d74587850287ab) (w 0x16344f144538ace 0x1636203842c891f 0x7dc05c82fd1a21 0x32141c240b99772))) (q (q (w 0x181e17d8f0a85fb 0x336230ec4690d25 0x17ba341c6470812 0x2a522afc5ed0abe) (w 0xf6c6f246dd81f2 0x1d7612d86928dfb 0x123a2dac5b51aa5 0x13341a8448f8a76)) (q (w 0xc623d1c4f30ea2 0x25fe1bc8a5104da 0x4524c4c4551c8d 0x265c52741fd83fa) (w 0x159c727499792da 0x278e75f8c0a9367 0x2502514ca291289 0x18244a145e38bc6))))))) (q (q (q (q (w 0x29ee2b98f348c13 0x3382543c81715a9 0x7d430a86670e86 0x17dc39889210e2e) (w 0x244419a88ff0c7e 0x1a42398cb570676 0x1c5c28a861507e2 0xc621f8c63f0bee)) (q (w 0x160426c850501da 0x29143d781db0e2e 0x244419a88ff06ea 0x2a564908b570676) (w 0x1d0c54a819d1345 0x244419a88ff1242 0x18cc592848d0676 0x1ca431f8b57046e))) (q (q (w 0x3bc4564419d8bee 0x17dc0ce8143122a 0x2d5c19a833f0c7e 0x38c389419d93f6) (w 0x3bc426b8c89001a 0x1dac3b98143122a 0x27ec0ce861507e2 0x18fc2fb87170e52)) (q (w 0x2d5c19a833f148a 0x335c28e40e38e62 0x39420482a709be 0x3bc45ab8729001a) (w 0x222a072c63f0bee 0x39c4cc8447031a 0xb401481890316 0x1dcc48b8d2301ca)))) (q (w 0x1a443cb84a90eea 0x1ca428a861508ca 0x291431f85f70e2e 0x2d5c19a80e30e62) (w 0x53 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,8120885333),(5,1040455223477985427),(8,139102516093015),(11,10773348923201055662093),(13,3320792278522472734741),(15,722987208043732520057752944644),(18,9187519001181854236820),(20,75264487748623469211099300),(39,16711688304),(40,589329584920774334878307631272),(43,92914571714625),(45,9335133490566223364277),(52,1153060609606721710),(69,77682819084269485421142197),(71,8412530502476195242009),(72,5435965562736259462538561948024836),(76,1040455773166313638),(77,67077793103919),(80,16979255381),(82,114361021644945),(86,1103503968993730758),(87,62129655259183),(88,549710667369788644338594611334),(89,1031445275242340500),(91,604186376475573839181181763732),(92,7121289988698977542292),(95,609132998218447722479778685068),(97,112710680453255),(102,8707894651364685815941),(103,463922444504342535),(104,626471413208863008534209872044),(105,12953329760),(106,28715161434176124608938005),(108,51682885181459),(110,9445872497403442348197),(113,75264487748623469211459753),(116,623996137740766997391422685339),(117,846777897163341971),(120,1824004580007124998),(121,50583239565331),(126,1044953874766004359),(127,13503566162689428013134),(128,563003285440143392),(131,125908376821907),(138,7121289988698641997957),(144,414377898989232148),(149,67074571862063),(158,382835107532316694),(161,1139537711398584407),(162,32989308690452),(170,139103322169537),(172,1013431976714764433),(176,132506520756388),(180,37783101318059662709833774),(182,5050914272654343878450337447313606),(186,9224371956932157210771),(187,1139516821147631763),(191,66800826099900788803485832),(199,53332153065504),(200,1004423675800354956),(201,959367887847833774),(202,508966138433806377),(205,8892375605099149762725),(207,9445746394417000456352),(209,8191210148325296963726),(216,9187559539626887987366),(222,118207768854673),(226,123709823836305),(232,8302021240249244057760),(234,120960574849177),(235,1013431976714248337),(239,463926289976598566),(242,134702926627003),(245,486444288650149893),(246,722987208043732522256977526788),(248,621520257551542803344121356457),(254,7121289988699245977733),(261,62129319927895),(262,216198623388565511),(265,74357719601440902301991080),(267,76473450484245892672528553),(273,508960090381033489),(275,454896551270391828),(276,436884899660726280),(277,633898146455071686178689769657),(284,101716705206406),(286,15089828488004130512916),(289,1031441426616230041),(290,9445602263833815384224),(294,338959623536557242864760999504959482429537),(300,9445872500154973249752),(306,62129320009773),(309,486444289657118765),(312,9445872497405053116589),(313,4612100384781706362926),(319,122060555886739),(320,9445746395516713402528),(333,31133160660864922755940356),(334,76171514123198172359172303),(335,1085493417432424617),(338,92370185085062),(339,1080995317578129614),(340,999917325045055623),(341,9445854494552757633120),(342,1085463728806428817),(343,9445872508950931841197),(345,139103321989229),(346,1153027620096901289),(352,1139543212245418148),(355,1108009217821393103),(356,16980287641),(361,4501496501875354517541),(365,990898032773046412),(366,123709487726724),(367,132503634845841),(372,132504104681649),(373,1153045214162190541),(378,8302034752147771941024),(382,30528956027997583424299028),(383,1153045214095073440),(389,1819516376227160096),(390,1112492474403037332),(391,9445872500154771898583),(399,7969961814928219381896),(400,846777897163456660),(403,3726683693039764267029),(405,5111761501465224958596606862622853),(409,391835709717291015),(411,1139547611097522392),(412,1769943792292634630),(418,1819489987612450848),(419,51683154124822),(423,1130522268155822230),(424,33853944789827131569438764),(425,62128917176382),(428,247613700556247612757293187076),(430,137454054760658),(431,623994324093756124721187127444),(432,9261292448533922095272),(433,8818584112559427944598),(434,136905372737720),(435,125908847075475),(436,1040453574210543748),(446,53332421550148),(448,83568588398613),(449,33853944789827131770781740),(450,30528771529027800646492180),(451,12953559214),(452,562979093835259945),(454,495452589698260999),(457,1139534413736378549),(458,626468994877572400713564594212),(459,139101174489277),(462,123160269340877),(465,1135012671898681519),(470,74357239914028594649202823),(471,14899929301),(472,224851335888900),(478,626472622134718654160500687036),(479,15053106167432971141196),(483,9445746397715736731841),(490,4132561619850535206916),(505,27808430148951556166459412),(506,3800484196624749502471),(509,277325772619590373231521382449),(523,131406270963909),(524,4612122919273994133529),(528,1842001386330562566),(529,8117540287063730061449),(530,139102516609205),(531,1139547610023633080),(533,4612122914324513988633),(543,224306412503116),(548,2535529008627654552108231844962350),(550,74357498236005664011919492),(553,4381527881580363850244113905917993),(554,436896998315204629),(558,999917878962077875),(561,70126110248360382821957830),(565,1121523316177870989),(568,831929559901816493596499083329),(570,8389271631),(571,28715308972093318854197292),(572,6107619350),(573,990909028627644563),(575,136903627546793),(576,4058707082415199346758),(580,932341890627543176),(581,139104395894977),(583,123709353992340),(589,3726683684792017559557),(592,436895898266763281),(596,16980295892),(597,1013430876934627488),(604,869292044929081486),(606,8892253978219376681096),(608,137453853434069),(610,999917325045121169),(611,594281344819665946943039864968),(615,50583239294995),(617,1117010369560707136),(618,14351972260597132320786),(624,37480722248663321169739820),(625,127008694296791),(627,68723839295520),(629,4612122919274463789081),(637,1139531663681945745),(639,1031445275444158597),(641,990910679573102740),(643,77380292445406010682081440),(644,136903896260761),(645,9261364524272049627284),(647,508967237811183693),(650,1121523316177797284),(651,127008962683044),(655,999917878962077846),(658,123709488226454),(660,123709488275664),(679,77380587498685011130130452),(681,98966247743509),(683,292766963879583761),(684,549703714607479820272136208520),(685,7231862348606625349765),(687,9445746396066469249184),(688,1044961022799683748),(689,1139547610023649464),(699,1002760449472315026431040233493),(700,1567320846489067604),(702,8449568166842706763911),(703,1008922872884494423),(709,7969714099905612619909),(710,8560262142083846406279),(716,9335178530960543686844),(720,75264155693712196463362255),(724,15053106176229332672544),(730,9445818456959310586071),(734,9445818456959310561487),(742,70126147029208501911461908),(744,3579060210200840708116),(753,1139533865389334624),(754,75264524615086170844102863),(757,140752589643984),(762,213861857525859),(766,77380144799408472895103136),(771,549493036447866899),(772,1139536064412590180),(774,95119098388615),(775,8560302679978654859400),(776,14363033724),(779,1062977070777794724),(782,1135037413527888044),(784,3579096234050057658412),(786,563000534983155748),(790,4021822604766240997454),(791,56629546967087),(794,1071984270166769830),(795,7969961819877632319624),(796,3542202753600629358668),(797,563003285440184340),(812,534854477731978009061391564837),(818,1013431976446238880),(824,1153054010859258016),(825,614083246332713362876699689108),(833,8892371093803612373125),(834,15089995133836673368108),(838,8449455563656137965702),(839,279807697290302658488111005712),(844,508963389520404559),(845,508963389318750249),(850,1139547608681324737),(852,12027772588649064611918),(854,616566683636709948980993753185),(855,279807698139006029709242441760),(861,68726725288027),(862,1639378441399312433),(865,302088200883787143912926838834),(872,1139547610426122409),(874,722987208486467894123423760388),(876,79171347030041),(878,414377898519330841),(880,563009333559468052),(894,1062977070776754213),(921,9445746394417134698689),(923,1153058410180960481),(924,1153058410180829368),(926,1153058409375531192),(927,9445746396066469290144),(930,70126184012817578937352326),(931,74357830281905344559308966),(936,68727664648261),(937,1139529467276443669),(939,139104932913377),(941,76473450268042321884119185),(942,1135037413527748783),(946,68726725247036),(947,4538191810746502094868),(948,8388993063),(950,68727060881470),(951,9482766002593493065876),(952,508942496047505425),(957,9445854485756329459865),(959,1153060608667254972),(961,382838957635182617),(962,2662693),(977,170161456459304728462840461282468753145876),(985,213856219611140),(986,109407917236306),(987,1121517267790217364),(988,218254266122244),(989,9187541525778134745284),(990,213858904293420),(991,222652312633348),(992,3318039),(993,9003051565391419875492),(994,932333093527847048),(995,292756517445337105),(996,67707742001203571661652103),(997,3252489),(998,3318025),(999,1819489987679658030),(1000,3219725),(1001,37782953708079925550268453),(1002,3318029),(1003,414377896640176147),(1004,3186959),(1006,1153054011261837488),(1007,123709488152729),(1008,562985690569449504),(1009,122609573044256),(1010,140754468741336),(1012,3252503),(1013,292763115857379348),(1014,1153060608666992819),(1015,3350807),(1016,74357793388417197140459718),(1017,1153054011731288209),(1018,68725651284021),(1020,8560262142083242074247),(1022,7859195787042723635353),(1024,3219749),(1025,3252517),(1026,4612194980714175078420),(1028,3350821),(1029,3186983),(1031,3252519),(1032,1121517267790217412),(1033,20771662167918654156906220293265506348),(1034,3350823),(1035,216057927548972),(1036,436884902009765913),(1037,217707194990636),(1038,67077793480751),(1039,222105241501740),(1040,224854020571180),(1043,3285297),(1045,1139543212245393596),(1046,8117553797861740028052),(1047,623995533130310267332200112324),(1048,213861052039244),(1049,216060075294796),(1050,220458121805900),(1051,136904701550776),(1052,27203967239144241109311494),(1053,454899300049461268),(1054,1842018978516606982),(1056,3350845),(1057,26391030702085),(1059,9445746381770938843308),(1060,623994323872435739779399057576),(1061,4612109406275619094589),(1062,68727060684848),(1063,486444288650321940),(1065,131957436063918),(1066,3252549),(1067,53332488675408),(1068,3318085),(1070,3187015),(1072,3252551),(1073,3318087),(1075,222657145061452),(1076,14647120165776485146642),(1077,217709342736460),(1078,14757800630218742456338),(1079,1040457421158785193),(1080,224307217989731),(1081,16980090944),(1082,29139474259987),(1083,4612140932571314167849),(1084,7969952807728964640904),(1085,3318097),(1087,7637821338010592051336),(1088,563009333827764284),(1089,1108005919353659542),(1090,563012082741321764),(1091,508967235126427693),(1094,74357498236005667501834391),(1096,9187577554024525136041),(1097,3318111),(1098,8523409190731657134287),(1100,544758907138594382882588139556),(1101,1139534415078260870),(1102,18135842856281024290144260),(1103,18135842856281025699545094),(1104,972894630655205523),(1105,98967322140813),(1106,125909182619796),(1109,9076811514592278274198),(1110,140754200355029),(1112,633901773896676373164203933900),(1113,9002997515050207035540),(1114,15053047623386191741004),(1115,1013431976244936864),(1116,68726255394893),(1117,563003285440045109),(1118,88859811093664354722414601),(1119,139104932995287),(1120,29140346839060),(1126,633883637574033570398586331237),(1130,972865490711134341),(1131,309519166071345247860969291820),(1136,1153058410315260117),(1137,12064679587595298652236),(1142,436900295306797089),(1144,9445854489054595784873),(1147,508929300431577105),(1148,1121531012893565096),(1149,279807698139006029709242384460),(1150,3136216737647807332357),(1152,140753663172792),(1153,1121523315909337272),(1154,626470506219363903182596628668),(1155,1085494519158972589),(1156,9445818439365111021713),(1157,14295408774),(1158,16980279383),(1159,52896740328292604724740232),(1195,1121518367771648213),(1196,549499634591744047),(1198,508958990064410672),(1201,72846082639509208333557920),(1202,76473561187221734990266528),(1203,1139548160517644476),(1204,101167217877125),(1205,5608373201693143736373),(1206,8389378110),(1207,1121522208880844897),(1208,132506654990502),(1209,6308913214),(1210,436900846203306001),(1211,10268852361),(1212,1139531116745236676),(1213,77380587498748243787415740),(1214,37782363340203724858834988),(1215,68723033874452),(1216,117107988676740),(1217,9335178530961013309619),(1218,41543324325933788479261859339272626310),(1219,292768064733552672),(1220,563003285574426649),(1221,10268893316),(1222,81915763957768),(1223,1098997070630109317),(1224,972894631594729605),(1225,3726688205987186515988),(1226,1157562001754161216),(1227,58337459990946486531375196),(1228,76473634987712128990503090),(1229,12953575596),(1230,1080969473349263401),(1231,60480052568134),(1232,119305065365528),(1233,71335183677961896652873934),(1234,238713322386694149),(1235,1139547059529613432),(1236,30225285519868054475153412),(1237,8302021240249244057753),(1238,9445854497302006997205),(1239,8264704341708907126809),(1240,3542193746401240399948),(1241,1031441426750275677),(1242,1049444273005002792),(1243,8892375597402568556680),(1244,9003074083391570215081),(1245,106115288473640),(1246,9445872497403442348204),(1247,101709120864280),(1248,127008962699430),(1249,1040450275608510614),(1250,8389509214),(1251,990895282383364229),(1252,1108009217821393049),(1253,8892375597403105501320),(1254,118210855846020),(1255,14905478169996619653173),(1256,9003002018649834406093),(1257,8389378095),(1258,563017030409134125),(1259,8389509182),(1260,122060287959175),(1261,14563876948),(1262,136901614182424),(1263,6494042131851214160008),(1264,508960090515693600),(1265,307038449662306733038871625760),(1266,972878685320454295),(1267,999883789940473998),(1268,9445818456959310561440),(1269,7382745139),(1270,9445872508951536042172),(1271,139104663568468),(1272,62129319837744),(1273,3320765255823988736044),(1274,144128933447737351),(1275,959370087072440467),(1276,7895891064022731325464),(1278,32946549349750620708782124),(1279,1153060609606779061),(1280,1139538264443338957),(1281,5192923329947298464133601450786961),(1282,972861642084778119),(1283,623988277804270927761212965012),(1284,562985690569318417),(1285,1139529467276443796),(1286,121510666346702),(1287,14832804046),(1288,101715093651496),(1289,1044953874564694152),(1290,633901471333153050184327495877),(1291,13826097307),(1292,1153060607593439420),(1293,9003051565393433100421),(1294,1108004270019068039),(1295,10402971780),(1296,8117436692174384349329),(1297,4949482416688578074015010187821189),(1298,1098999269854716051),(1299,125351909711942),(1300,1139537163924217958),(1301,2515298598550835377058386100469804),(1302,6510305342),(1303,29017724939481407440912404),(1304,10268876934),(1305,16980353230),(1306,46733808001044),(1307,1153045214430691536),(1308,1139548161390158005),(1309,131407076188334),(1310,9445746396616225120416),(1311,4575080794195117850661),(1312,4575080795294830805029),(1313,8892199939422498898056),(1314,1153058409308528856),(1315,1031441426750316692),(1316,118761551667348),(1317,117108257235078),(1318,9187325324955051303060),(1319,8389361724),(1320,8389492796),(1321,136901614051380),(1322,136901613223960),(1323,436871705521192977),(1324,454892702644117542),(1325,53332153090118),(1326,1013432526134952140),(1327,33854018585810625662386222),(1328,16712015972),(1329,174278633439308),(1330,623995533130310267332200071364),(1331,436871705521209361),(1332,3689754181594427990020),(1333,4612194984565687156772),(1334,16980336855),(1335,1121530463808921815),(1336,40878608940755437874383258188831326368),(1337,16980091054),(1338,463926291520200745),(1339,8389492828),(1340,689131017068421252),(1341,37783027504065619404734508),(1342,53332421550112),(1343,131956697178221),(1344,633901471333153050184327495884),(1345,1153058409375523029),(1346,563017031214440493),(1347,288265014660677676),(1348,140750441873584),(1349,508960090515308561),(1350,16712114228),(1351,136901614182452),(1352,67626139820052),(1353,50583239548948),(1355,292763115857453076),(1356,125909182669013),(1357,14362091615),(1358,16711884896),(1359,604186074354943536044875022504),(1360,4612100396326712680473),(1361,33854018585804027250196524),(1362,13758505095),(1363,81919790981188),(1365,9297807599672186118169),(1366,8744680032226770059404),(1368,1121530463137497241),(1369,15089675365617135403014),(1370,563003286044188704),(1371,12685058222),(1372,563000536661000252),(1373,1031444725486993556),(1374,77380587498732848476881044),(1375,382843355278901268),(1376,9002839869819446468756),(1377,382835108740366361),(1378,463924644199129120),(1379,238718270792957957),(1381,68726255534125),(1382,53332153114694),(1384,68725987008559),(1385,68726725025851),(1387,1044961022799421573),(1388,36876370028337545041420332),(1389,1153060608667197628),(1390,33852284393686771089858576),(1391,1121531562716471480),(1392,3320792278522472734724),(1393,1121523315238371524),(1394,1031448024491663508),(1395,7674638263316085088398),(1396,4612122914325856264217),(1397,563000534983155732),(1398,963862685744357416),(1399,1153058410315186389),(1400,130300517253180),(1401,563017030140936269),(1402,9187586561773334364313),(1403,138554573168781),(1404,851279296895164548),(1405,972878684850667668),(1406,1080989263284093020),(1407,35737282355232),(1408,999903581149773966),(1409,9187586561773334241433),(1410,563017031214342189),(1411,136902151184436),(1412,574473397090852727759310225545),(1413,9187586561773535666329),(1414,1013430876867526816),(1416,130299712094256),(1418,1085473623806976135),(1419,990879888885047436),(1420,80274080735366),(1421,138544975421525),(1422,972878685320454279),(1423,1108018014988288207),(1424,67077793439838),(1425,8117526762517664243845),(1427,12953559092),(1428,9076811514592278274246),(1429,9445746394417134682272),(1430,563009333827960868),(1431,70126110225840184721842312),(1432,9003096605238333579460),(1433,60480052568102),(1434,1121531562515243192),(1435,73752887558569537844977832),(1436,131957435981998),(1437,4095641104608263618604),(1438,1121530463137751224),(1439,1121530463137833144),(1440,62129320009766),(1441,62129320009798),(1442,62129655570480),(1443,1153058410315161816),(1444,9445872500154570481824),(1445,887265758219247657),(1446,9445818439364976771232),(1449,972878685320454277),(1450,6789122479188201341063),(1451,1121523316177961144),(1452,6789122479188067106948),(1456,846777897163235461),(1458,3726535061606871801861),(1460,9076843046387410083975),(1461,1022420481855627428),(1462,626467786025566774630070681732),(1465,8560329700476370092167),(1467,8117414159882596286597),(1468,56631627399206),(1471,1071978770998018193),(1472,67076719501344),(1476,1139543209829441713),(1483,454896551270432809),(1485,4612194980714644938793),(1486,2324523968508660645906),(1487,7047444454062500708488),(1488,9002857885867424759941),(1491,68727060865116),(1492,508942496047636512),(1494,564567155771016743521914978452),(1495,3136320334185749331972),(1496,508960089911697440),(1498,9335137996365948010660),(1499,382843355748802580),(1500,7121289988698641997972),(1502,106115355779217),(1503,7382483003),(1504,1116994422614433833),(1505,68726255132717),(1506,1837530776884428881),(1508,99515802632324),(1509,7382769755),(1510,15053052131384536842321),(1511,118207634522244),(1514,1126006022332702901),(1517,28413077526199610064093228),(1519,4575067281746565644332),(1522,14631444625),(1524,14429888659),(1527,387322213545590788),(1528,25995041243861188786429956),(1531,7305658333200229924999),(1532,37480722248671019093557292),(1534,12953329680),(1535,1139531666433941652),(1539,6308765755),(1540,1026918033095172228),(1541,4575211414528975290444),(1542,4575220423377497473100),(1545,7969930302377627287687),(1546,9003002018649834406069),(1547,1139529467276443829),(1548,1139529467276443853),(1549,122609976590540),(1550,14967038156),(1551,4169419068205819101221),(1553,936845490254913669),(1562,302091223272154688574290493472),(1564,62129655570512),(1565,68726725288021),(1566,9445872513900344991932),(1567,1643868844672458756),(1568,127008492937429),(1570,68727060865084),(1571,140754468642868),(1572,391830761445163027),(1573,3542180230654153293840),(1574,8187682863),(1575,4612194980717128228900),(1576,972895730905170070),(1577,981903480452644999),(1580,9076770979996205465732),(1583,8043753311868067922052),(1585,68725651243067),(1586,134702322122836),(1587,4132476041012858945552),(1589,3726679202636424126496),(1590,119861197504711),(1592,3099395315889445421062),(1593,436884902144081945),(1594,382828510462550021),(1595,68726255427661),(1599,59380540940324),(1601,1819489987612475424),(1604,1121517267924459668),(1605,59380540940356),(1609,55531578957860),(1612,1819516376227217440),(1614,130857387729111),(1615,56631627014151),(1617,302086689357514680561196957728),(1619,127008023158934),(1621,67076719501374),(1622,8560329700476840444040),(1623,8892371093803612373128),(1624,486444291670548557),(1625,16175022289),(1626,633901773675297423283573186764),(1627,292766964148019217),(1629,139103053717710),(1630,222657614962764),(1631,217709812637772),(1632,139102718173331),(1635,118211795656837),(1637,1108004270019068111),(1638,88255311515560969450618884),(1639,8560262145932203794567),(1642,8892375597402098376839),(1644,1044953874766020741),(1645,70126110225840185393381574),(1647,16712015984),(1648,563017030878896181),(1650,1153058408234393753),(1651,33853944789819433645621292),(1653,88859811116179601865359365),(1657,1153045214162182304),(1658,68727060881502),(1660,563012083211083824),(1663,7969822201690503454853),(1668,9335174032858675683512),(1671,972878684850626695),(1673,118761685311583),(1674,7969822190145161560199),(1675,7969961814928219381908),(1677,1747451636101980164),(1681,9187550532977523703905),(1682,50583642497050),(1683,6789122479188201316485),(1685,9076770979996407218326),(1687,62128715882575),(1689,125908847091925),(1690,136904567349432),(1691,7121298999747664085137),(1692,9003042553245705347282),(1695,9445818463007429894320),(1696,12147925126),(1697,436899747497435168),(1699,9445818456959444770976),(1700,52232909922324),(1701,1153054010859249824),(1702,4612194980714980483113),(1703,9187469459386929922181),(1705,9445818456959444811991),(1706,120960776315013),(1709,1071984270166999255),(1712,1031443076219551892),(1716,7969862735735947444372),(1719,14647165178680061501444),(1720,1062977070777933988),(1721,1121531563521417369),(1722,127008022667411),(1723,9445854496202495418584),(1724,1153058410180960472),(1729,1080994217999245484),(1731,1121523315976626344),(1732,9076798001593970114695),(1733,9187577559523157352663),(1740,139102651064525),(1741,508960090515251217),(1742,74357129229057803783684231),(1744,7121289990348714901664),(1745,8892375597402702774408),(1747,118761685901447),(1749,15101255815),(1755,1031445275242569881),(1758,139104395829441),(1759,1031443076219043987),(1763,1071984270166909094),(1764,77379554490087314971697305),(1766,1013431976446263501),(1770,508967236401635369),(1773,1121523316177952936),(1777,122602056712224),(1782,131407076245681),(1783,70126147096801536703266948),(1789,9187523500931043066009),(1790,9335178535360133562461),(1797,1837528577726980174),(1798,10847149439983603220486),(1799,1842007436194955310),(1802,15101280465),(1803,247606143699950350403966746630),(1804,563017029805056045),(1810,4612194981816908029993),(1811,436900846270357521),(1814,9335137992517052792985),(1817,1153058409174278328),(1820,125908511531156),(1822,9335178535360133824573),(1823,27204004159657838140555282),(1824,563012082741289047),(1825,68726859505751),(1827,563003285574426644),(1828,7121289990348714901657),(1830,3468379737510098706453),(1831,1031445275242807444),(1837,1153054010859290777),(1838,131957302001805),(1841,9261364524271848161428),(1847,436899747228819481),(1850,4575301489820795904048),(1851,114905475432480),(1856,1040449725516685462),(1857,139102651064468),(1858,1837521980522930254),(1859,454892702778163205),(1860,463893304023654407),(1868,25390246427772384673071110),(1871,508962289807368260),(1876,508963388110798895),(1877,53332421533776),(1878,62127776063527),(1879,3984951630216428855321),(1883,7382720599),(1885,3505273228957730586668),(1886,1022438075987951764),(1887,53332622811168),(1889,9187577554574280949862),(1897,68723436593188),(1900,2140029502325107515398),(1903,53332488675360),(1905,722987208006830026910370938884),(1907,454892702778335252),(1910,7969862734087149789317),(1911,67077793480783),(1917,120960574496901),(1919,68725987008574),(1920,9445746397715736731808),(1923,9003096605238199337156),(1926,95668787273879),(1927,8191250690617682165895),(1931,55531914371117),(1932,1842007985816510510),(1933,31131795439656287464644612),(1934,4612122914324849532953),(1935,3579096234046903074820),(1938,436884902143983641),(1940,68726725238869),(1941,1112492474403037348),(1942,6308732987),(1945,162179173105668),(1949,34156176249234388490338350),(1951,549493033964593171),(1953,67077122302031),(1958,463926292795170823),(1960,454917442997755909),(1961,382843355748802585),(1962,7382507579),(1965,62128715710511),(1969,62128782958640),(1971,283753167957860360),(1972,9335178535360133824705),(1973,68726725271643),(1976,68726724976693),(1977,309517654139239919536151314476),(1979,27203708975711765798461486),(1984,7969822190145161560196),(1987,563017031214809165),(1988,222105711403052),(1989,8301863583471933505684),(1990,141304223629408),(1991,139104060448961),(1994,67627347927078),(1996,4575080794195117850668),(1997,56631426015279),(2002,391835709247488007),(2003,319781964573900807),(2007,508942496181723153),(2011,1031430429688086681),(2023,441403896880578610),(2026,123710025187532),(2029,68725315878991),(2036,8389255239),(2039,4612176961917619044372),(2043,15101305038),(2052,76473561164703736517214302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693899 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8dc07180990951 0xb62fb8b570052 0xb449083750631 0x244c2a9802903b6) (w 0xcd447f833f01c6 0xa65ab833b1222 0xc4a016ce431229 0x7c426c871305ee)) (q (w 0x244c30a89a303b6 0x348c78e86cb0d4e 0x1e84490891706ea 0x23fc48880290f2a) (w 0x1ca419a833b13ba 0x291431f85f70e2e 0x390c490402996ae 0x18fc2fb8d230d2a))) (q (q (w 0x1852071c915122e 0x1644089835f140e 0x1fe411040e5839a 0x84c0d88b3910a6) (w 0x1e8431f85f70e52 0x3a40c340e7948a 0x2a7c57b869108d2 0x394073825b0746)) (q (w 0x1e843d28341039a 0x17dc38b872901c6 0xa45ab8a450c7e 0xc7418d818a81c7) (w 0x1a4423484650a2a 0x12ac22340e595ee 0x614235817301cf 0x142074c1bb0316)))) (q (q (q (w 0x1784223840514e2 0x3a42ec85950b0a 0x1ca430a831d0636 0x291431f85f70e2e) (w 0x6ec5ab83310052 0x1ac4786836280a3 0x39412d82130362 0x17dc39481bb00a2)) (q (w 0x2d5c19880290c7e 0xcc452287af01c6 0x268a028cb5701c6 0x244c18e850509b2) (w 0x174c55a86150ace 0x348c0d686cb0d4e 0x1443d089170b56 0xc241988a551222))) (q (q (w 0x17dc38b891501c6 0x24845228b570c7e 0x12a2028c0291bb6 0x14401484e51bb6) (w 0x1ab44bc84468053 0x1e542fb83eb1402 0x1443cb89170c7e 0xa60148913148a)) (q (w 0x12a2028c46f088d 0xa4071c5410a6a 0x3a654e802881cb 0x248401685350051) (w 0x3a4691869501ca 0xd12014c63f0bee 0x385a072caff0f9e 0xc3a074c31501de))))) (q (q (q (q (w 0x33820c4c7970a62 0x15c48a418d8dd6 0x150461d891280af 0xa448c89210cd2) (w 0xc2a0cec917123a 0x38c0ce41b1997a 0x6742e28a9c833b 0x7c62b88ba6833b)) (q (w 0x1e9438c89171226 0x1b444788ec31242 0x2464326861f0676 0x84e0ce891d0052) (w 0x93417bc1b502c9 0x23fc78e88d90112 0x193430f8ec30e36 0x23fa126c02909ca))) (q (q (w 0x93419a89dd1e3a 0x245c488819d1242 0x4940a5424d8426 0x5b40d6870d1386) (w 0x11fc20489dd0aa6 0x1c5425488911ae6 0x19340148729049a 0x84c48b8911033a)) (q (w 0x121460d424d89ca 0x1d4c0a4805d086a 0x135c6cc8c41024a 0x50c48a8ca70812) (w 0x193458188d9035a 0x84c48889170e52 0x244c38c8891066a 0x35dc3d7819d049a)))) (q (q (q (w 0x193412689130e32 0x24620a4c213033a 0xdd448e8029188a 0x84c488833511fe) (w 0x5260a487571242 0x244c0b6840900ad 0x52476188370df2 0xa40ce864d0c3e)) (q (w 0x114a02bc2131222 0x78c596884f01da 0x3554512800c8293 0x23bc0a48b9a82db) (w 0x150401489190cd2 0x67458387ae833b 0x22b448e875500ae 0x136470a419d8b8a))) (q (q (w 0x47c2c88505004a 0x1e941a085410e32 0x15c456819d122e 0x16c1a04025827e) (w 0xa402b88ad0f32 0x960128921027e 0x24446a682c91241 0x246402b88ef123a)) (q (w 0x236452a833d0052 0x2cbc0de4025804a 0xa429c8409010a 0x148c0a984c680b7) (w 0x361c204870d0a3a 0x1e5c02d85390e52 0x248438a864b1aee 0xcf452a89111a9a)))))) (q (q (q (q (q (w 0x15c477813f0a72 0x940148919123a 0x147c386888c80b7 0x21620785b9112a) (w 0x12423380bf0019 0x111c21a8ae319b2 0x2142ee85d90bb6 0x148c28e864b09c6)) (q (w 0x35e438687290812 0x21629a8d870df2 0xd043cc81f11241 0x35e40428917011e) (w 0x236429a8d870df2 0x15c477891500b6 0x244c0148919123a 0x391c490405b804a))) (q (q (w 0x18410640858142 0x350c5e289f3107a 0xdbc24f8499010a 0x6b43f08ba90bae) (w 0x29546a68910810b 0x3aba05fc13f067a 0x23bc05f88d90cd2 0x1a7c54289f2817f)) (q (w 0x1d0c67c8ad30d3a 0x15b42ba86690596 0x24620a9c0a11242 0x2844908029174e) (w 0x2fc583891102a6 0x244c02d80a11242 0x24740148919004a 0x212012c05711de)))) (q (q (q (w 0x2cf448b89150ae2 0x353447f871b167e 0x16e16580291232 0x21638a8b3d0951) (w 0x23bc488805b1242 0x1394042405b89ca 0x2fe47c8b3c810b 0x248448181f1122d)) (q (w 0x247402b805b010a 0x16e01280291232 0x1c6c47f81e3189d 0x246405089211562) (w 0x240c48840858052 0x28449088ff1a9a 0x21448b80291232 0x21438d8ab0810b))) (q (q (w 0x247402b88ef004a 0x245202dc05b11b2 0x9402b805b017e 0x15c41b891280af) (w 0xddc4104025804a 0x16e0c6831480af 0x21da042c1e31131 0x16a2042c0850ace)) (q (w 0x167464440bf847a 0x23e04788fe82a7 0x63617c836d172d 0x28da0cec66914d5) (w 0x244447f8aa10ace 0x1cdc02789210e36 0x1ad425f87570a8e 0x19143d089ad1226))))) (q (q (q (q (w 0x6f63948917004a 0x12fc2d08ff70ef5 0x19143d089ad0052 0x6f446c854b0e52) (w 0x2f3a0dec917004a 0x137c22641f18092 0x1a0c0f885230e1a 0x1ca42df8cb3195e)) (q (w 0x245429a84090c8a 0x8ec65741f1804a 0x137444680991966 0x2b428e873b0e1a) (w 0x14d420481f10a3e 0x943228729122a 0x111c1f289128133 0x10d41fb8405159a))) (q (q (w 0x132c27641f1886e 0x12c152420d8ae2 0x1a9c4b884950476 0x244c56f83e5088e) (w 0x1ca421683db041a 0x6f404c8cb303e2 0x2602106c0250c8a 0x111c4898a490042)) (q (w 0xfdc0268405159a 0x26432281f1041a 0x1360128cb3037a 0x1534489841911b1) (w 0x16ac02789110a82 0x336c24b8856841b 0x244c2b88acd07ee 0x10d436786348427)))) (q (q (q (w 0x10341a08077043a 0x1edc006811f0226 0x13c2c4898f144a 0x191456f87190d6a) (w 0x1364012872911c2 0x1342218213049b 0x1ad40148645041a 0x13604c81bd004a)) (q (w 0x1b7a126c5410499 0x8ec11c82210eba 0x1a9c4b881f10096 0xe7412685c31966) (w 0xa43948adf0a82 0x1d540de85c50c8a 0x13404c850d004a 0xa42d085c283e3))) (q (q (w 0x32cc10681bd0b8a 0x14340de80250d6a 0x1360f8804d0132 0x6f401286b50419) (w 0x13422182130132 0x1914014809903e2 0xcda014c1bd004a 0x94014892101c6)) (q (w 0xa61658cf8804b 0x1360ae858b14f1 0x10d204cc5a5068d 0x6f62198635082e) (w 0x54c660811d0019 0x7c65828f7282a7 0x22ca106c13518a1 0x19640ce421389b2))))))) (q (q (q (q (q (q (w 0x2dca0cec6691102 0x293447f422196d2 0x44608888fe8473 0x336211dcc0d0ba9) (w 0x1540de424d9c2a 0x13e405b40558092 0x1d2431c40b78e22 0xa9655b88fe837b)) (q (w 0x24ca18dc69d02d1 0x34fa18ec5410a6a 0x28ec150825b0d26 0xcc625f8cdb1502) (w 0x148219ac66501cd 0x1cd219bc4df0272 0x183a1a2c7150f2e 0x1aca1a3c3eb1532))) (q (q (w 0x6ac46287f3055a 0x9448d42ad834e 0xd8e4be8ba686bf 0x3d0c5d3857311f5) (w 0xe7634b87430be6 0xe8e33681e918fd 0x35521f8c72b1651 0x261428244058b3a)) (q (w 0x103e3a685870e3e 0x17a220bc6b5009d 0x71c2a38cf31fee 0x12d417544198f4a) (w 0x33cc20c85b7088e 0x10663d281c70a8e 0xdfa221c4431969 0xe445ea444d907e)))) (q (q (q (w 0x114e05584468723 0x35a2235cd391161 0x44c524447f826a 0x12565d088fe891b) (w 0x1cca263c6f71cc5 0x132e3d384bf0a5e 0x83620185370419 0xf4a276ca6d088d)) (q (w 0x13b21ebc3d71712 0x180c27944ed9b7a 0x29617980a489f3 0xbce54c853b0669) (w 0x1bbc37689931585 0x47c47f451581f2 0x14862dc85e4823f 0x31422a9c37515d5))) (q (q (w 0x1656441844718da 0x174a181c30311fd 0x313436345a18ad6 0x311407445a58d3e) (w 0x1d0c582837105f2 0xf0e4ae83c28b6f 0x23fa157c79d055d 0x189c52d432f865e)) (q (w 0x9b61368b448b73 0x28822e1c0111219 0x266c1738ae7032e 0xb9e09b8ca6832f) (w 0x23fa1cdc39b11fd 0xc2418341f383e6 0xc8e19188fe860f 0x23fa2ecc96911fd))))) (q (q (q (q (w 0xe3c47f4325864a 0x46608c88fe871f 0x23fa194c32911fd 0xc2409143218642) (w 0x46e08d88fe8247 0x23fa084c10911fd 0x43447f4105820a 0x176e39088fe821b)) (q (w 0x23fa2eec72711fd 0xcb447f45e18e4a 0x7de0fb88fe865b 0x23fa180c30111fd) (w 0x7e447f438b8716 0x7fe0ff88fe83f3 0xd02101c20311fd 0xc241a143418612))) (q (q (w 0x81618482048687 0x23fa104c3090411 0x27fc47f439f873e 0x183e58588fe8bcb) (w 0x23fa319cb6111fd 0x2dac47f463f9582 0x192e60b88fe8c8b 0x23fa326cbe911fd)) (q (w 0x319447f4659966e 0x1a0e4c888fe8cdb 0x23fa349cabd11fd 0x2eb447f41938326) (w 0x1ab667f88fe8d4f 0x23fa359cdb711fd 0x28e447f46cb9a82 0x1be667288fe8da3)))) (q (q (q (w 0x23fa389c3091bdd 0x37ec47f471b998e 0x1c9677688fe8e43 0x23fa393cf2b11fd) (w 0x21bc47f47299f6e 0x3ae07588fe8e63 0x23fa186c30d11fd 0x109447f47379792)) (q (w 0x1d4e1848b6c884b 0x23fa3abcad711fd 0x37447f475d937a 0x1dae3fe88fe81bb) (w 0x50a066c0cd11fd 0x22c47f41438612 0x1dce5dc88fe8117 0x2be2339c3090ce5))) (q (q (w 0x1dbc47f47758612 0x1ede45088fe8edf 0x228a3e7c9f711fd 0x20b447f47f98612) (w 0xd861b088fe8ffb 0x23fa1c9c39311fd 0xc24424468d8d1a 0xc261848b08905b)) (q (w 0x23fa08ac11511fd 0x7f447f40b98172 0x2de05b88fe83fb 0x23fa41bcc1511fd) (w 0x28d474343918722 0x1bc4561483d87be 0x54009884989e2 0x1d4c2fb8a1a802b)))))) (q (q (q (q (q (w 0x1d4e3e185f70c82 0x1aa62f986970d51 0x3bbc794881d03e1 0x7c663b87430cd2) (w 0x1f0e07d88fd0631 0x3dda429c0f5158d 0x1b047b5834b189a 0x27144eb8a511dde)) (q (w 0x32b2437c7431f0e 0xdd43b848778a5e 0xc041c583288ee3 0x220632682dc8717) (w 0x220e17f852f1655 0x221202bc36f00ad 0x76439241e983d2 0x45c3ba861a8e4b))) (q (q (w 0x45e28085030e1a 0x21ba3bacd551301 0x12d429448858cd2 0x14bc6aa82dc896b) (w 0x29740ba42dd8216 0x1bdc28183ed001a 0x141437a83ad058e 0x14bc25a84d705ba)) (q (w 0x164c63641758b22 0x2a3453742c78b06 0x15cc2b5835085bb 0x1d0c3b187611e86) (w 0x12d61cc882a875b 0x2452294c0110951 0x164e489858382ea 0x170c490488b922e)))) (q (q (q (w 0x2482445c88b0b87 0x96422340a18142 0x96629782ff1692 0x12a43cf80d30b76) (w 0x222c49084e5122e 0x1be2445c3a91222 0x1a0478346f98f42 0x4dc0ae468187ce)) (q (w 0x22a2446c0750a6e 0x210633d837f1082 0x8d233cc4570cf1 0x7e430b489180c2) (w 0x32cc21b48958cb6 0xe5c5a648998ca6 0x1a421cbc79d07ae 0xc0c19243d78eee))) (q (q (w 0x3dc40f186788eef 0x389a33cc2551da6 0x1fcc37188c9092e 0x44c52346e38cc2) (w 0x186c14180308fe7 0x386440940318402 0x146c34b87431da6 0x132448a891b1242)) (q (w 0x72c0ae420189ae 0x186c0ed8201024a 0x1c3401885670d22 0x4448a42018e46) (w 0xfdc48e8201123e 0x292c00680b309ae 0x1904220842f080e 0x150c21b86570ca6))))) (q (q (q (q (w 0x8061f5810712ee 0x292c100834305ed 0x10bc21b8657080e 0x41c4bb824307d6) (w 0xf5c19442018a86 0xc41008203019a 0x101c525800d0166 0x1c3438887230882)) (q (w 0x150c21b8653085e 0x28341f5810712ee 0x2ce1f581d509b2 0x1572066c483088d) (w 0x3ab43ac81690b4e 0x60411786c902ce 0xdac47781cb059a 0x27c2100c625123a))) (q (q (w 0x26d44958243933a 0x8044614283923a 0x189476983750506 0x1bca100c7f903b6) (w 0x1b1c78d86230eb2 0x189411783790d92 0x253c4a888cb059a 0x76c007820111ea)) (q (w 0x252c42b8954801f 0xc4348861b001e 0x125c4bb84c90bf6 0x11bc70a84f70ace) (w 0xfac3868a65095e 0x12b4241882d0e46 0x41c26c845f088e 0x32007c4d70166)))) (q (q (q (w 0x150c27b800f140a 0x3aa2007c10712ee 0x3c0ea4031856e 0x1184066400f87d6) (w 0x1c8c32d89b90866 0x1364386854307d6 0x756059810712ee 0x1c342198a010199)) (q (w 0x118408b8598819b 0x1c2439184471976 0x45c3c0420189b2 0x45e384859d0e46) (w 0x251c46482cd0d91 0x199c48f801111e6 0x194c10084af022e 0xfac00780cd0cae))) (q (q (w 0x125c4bb84d70a86 0x75408384d90166 0x253c1218950801f 0x125c394885711ea) (w 0x10cc32089150ace 0x111c25684af0906 0x75400786b308be 0x135c4bb80b31c2a)) (q (w 0x41c1f5871109b2 0x12bc609400f8a86 0x3e00787f28167 0x3582066c58f0bc5) (w 0xfac04080210612 0x1dc6d184468043 0x1364389800d0d02 0x140427f8a250e1a)))))))) (q (q (q (q (q (q (q (w 0x41e32983eb0e46 0x1c4c00684ad0af9 0x194c1f584db088e 0x111c256858c822f) (w 0x45c4c08d6083ab 0x41c2cd858903aa 0x2262100c3eb0ca6 0x41c2c482010042)) (q (w 0x32010c65307d6 0x84c38681d50eae 0x1c8c08f8a491ac2 0xfac01087b70ca6) (w 0x6ac42b88c88043 0x41c42b88de820f 0x136408f8aba820f 0x41c2eb41d5888e))) (q (q (w 0x227a083c52b001e 0x3d0c568897f1096 0x15cc72780ed0e86 0x234c067855109b2) (w 0x6ac46488cf088e 0x14ac2b381d50b92 0x25fc42583ac8403 0x393c07687431e86)) (q (w 0x23942b9856b09b2 0x75410088eb088e 0x3c2fd88ef0b92 0x12b408385670d6a) (w 0x8424b84c3096e 0x295c2d588c88403 0x393c07685d515da 0x8044fc856709b2)))) (q (q (q (w 0x14ac24b84c3020e 0x12dc223800f0042 0x26347274107895a 0x1c3403385870356) (w 0x237c47984471192 0x41c33f80110c26 0x194c00783eb0e46 0x12dc26180210a56)) (q (w 0xac1024107895a 0x29dc2b38e4f03aa 0x1b3449086310e06 0x2cc448386670cfe) (w 0x1c8c08385f70a2e 0x12b425b865307d6 0x2442015c021083a 0x2944670836b07b2))) (q (q (w 0x2a6c2ea41078e86 0x8dc4908107034e 0x1b5c36686d30c6a 0x145c59886670cfe) (w 0x194c1f587230e62 0x8420e84970a56 0xad449241078056 0xab446d41d58b56)) (q (w 0x7542ea81a707b2 0x1b4c36b84ad092e 0x29441b5874319c2 0x3f6c42541d58cce) (w 0xc5c3788a9b0dc6 0x393c07681d5137e 0x33842b385730ad6 0x8940078a7714a2))))) (q (q (q (q (w 0x76c010852b020e 0x199c3a1802b03f2 0x75636986cd0dae 0x3b4467897f14f5) (w 0x159c2ea8ebd0356 0x80642b85ab1c86 0x23240d58de30981 0x8063838ed30402)) (q (w 0x29ec75e80ed12fd 0x239442b8e430b12 0x111c769820111be 0x3c39181d50c26) (w 0x130c24b852b0ca6 0x41c1f584ad096e 0xac0fc81db0042 0x189407689b2820f))) (q (q (w 0x1b6446c41d58632 0x8be2d184c08403 0x111c11782010ba9 0x3c08385610e0e) (w 0x12dc26184970ca6 0x2aac4754107895a 0x237c0d588c88403 0xe52100c2010022)) (q (w 0xb0444a861303b6 0x194c1f587230cfe 0x8bc2d5894a845f 0x125c2eb85d50ace) (w 0x130c08382010056 0xae00780210a56 0x245a083c4d9088d 0x12dc25681070056)))) (q (q (q (w 0x245a015c0210a76 0x752100c0210a76 0x136408b41d586ea 0x8be5788616822f) (w 0xfac0ea837503b6 0x23ac27a85670ca6 0x8429588df0022 0x69c4cb4237801e)) (q (w 0x26fc17785ab0ba6 0x44475823711b6 0x84295800f11be 0x8de11285670402) (w 0x199c36f86950059 0x194c49082ef14ee 0x80401580210a56 0x19fc10b402d8ace))) (q (q (w 0xb60158653005a 0x8fc16c8a3b0861 0x85e3d686e50db6 0x75649081d51221) (w 0x1c8c59882170c2d 0xfac015853b0ca6 0x842a0802d0b3a 0x252c7378930842f)) (q (w 0x842b3852b14ee 0xb4100859d046e 0x2482016c2170cce 0x199c2b3821794ee) (w 0x194c1f582c10c2e 0x8fe579884a846f 0x59c69285ab0e86 0x111c1b5818108de)))))) (q (q (q (q (q (w 0x166c2c486250372 0x2454008892103aa 0xb411b81db0ff2 0x13d42b382010a56) (w 0x2482016c02109fa 0x236400885ab09d6 0x804295800f122a 0xb601680210ace)) (q (w 0x17411885b91c85 0x101c477891b0862 0x340ed81f9163e 0x1c0c26484db020e) (w 0x393c2b086810eae 0xfac391811f1d7a 0x2484016802b0ca6 0x8429589150022))) (q (q (w 0x1ed421841678402 0x1a0426481170046 0x1c8c75e8e4f0ac2 0xb4015865307d6) (w 0x804010852b122a 0x266c3e4402d82ce 0x49402e829f0862 0x295c0a5815111de)) (q (w 0x6e458a88c30356 0x42c2e6800d1222 0x59c01680ed023a 0x245446c80111242) (w 0x14ac329800f07d6 0x80401580210a76 0x860108541123e 0x36fa015c6ab0dbd)))) (q (q (q (w 0x1c4059402d8216 0xb3425286c88167 0x1c6c086800c822f 0x47c71c410d9c72) (w 0x59e08f8ae4823b 0x16a411e83330841 0x80670788b483ab 0x328a0ffc1ff0651)) (q (w 0x15cc2b5826909ce 0x33840d6812b078a 0x8de3a18375149e 0xc9a11ec5a70b41) (w 0x73c59142438dde 0x111a0e7c59d0732 0x332c50e8c1d081e 0x1cac29684d71832))) (q (q (w 0xa0e47183fe84d3 0x512021c0431db1 0x16ec6a9429f86da 0x4d42ca42ad8f36) (w 0xea47ad42b58a6e 0x24c08d818a859b 0x3e47f786dc85ef 0xf6c0ed88488613)) (q (w 0xc9e07c86130c2a 0x4de036813702b5 0x1a5c2d28ead1f29 0xdb64c383c082b7) (w 0xa2662682891f29 0xe56279844b07e5 0x444326888d0019 0x4d40da853711aa))))) (q (q (q (q (w 0xf5e5538328875b 0x14bc32b872b0689 0xab62cb82ac881f 0xe4220ec6970d5d) (w 0x3854586444b8e9e 0x20f2257c4e30907 0x9bc13540fb81f6 0x26943df80e484d7)) (q (w 0x130605180c0896f 0x11d435085b10901 0x136658d89128903 0x136e48980071229) (w 0xc62273ce89096d 0x1e4c7c489cf03ba 0x375424c85c710ce 0x3e434b856f0ad2))) (q (q (w 0x13de1ff8b4289eb 0x13f6096800300d5 0x10ba27fc0a9121d 0x94447745179966) (w 0x146e593832084a3 0x15462ed83990649 0x10be2328461085d 0x11fa0fcc1f911dd)) (q (w 0x245419785370222 0x7f61c781fc88c3 0xcbc08283030aa1 0x4561018114871f) (w 0x1dda23fcb9f04c1 0x10944d34105820a 0x1546230832f0a1a 0x15f619781bf16b1)))) (q (q (q (w 0x24d22c3c13316a9 0xf3c1d280071dfe 0x41449085e11812 0x6fc2be87cf071e) (w 0x2e4197877308c2 0x1ea40f282e8820b 0x6fc19783d30bb6 0xba425487a883cb)) (q (w 0x14343b581e50cb2 0x6fc19783d308c2 0x454017899b1c92 0x2e4197810503fa) (w 0xd841c8402f8ee6 0x39241e987a905d2 0x6fc0fe81151336 0xbc2a880b9065e))) (q (q (w 0x15f44c580ea805f 0x3e2a017c32f005e 0x1a9a075c00d025e 0x3ac68a81058bbe) (w 0xbc0df8c0907b2 0xcbc19285e10472 0x592075c0b90ee6 0x7f43198847020a)) (q (w 0xc9401785e101d6 0x2e40df832f0472 0x1524392800c8173 0xc0c0df832f0b0e) (w 0x1ab400640eb8172 0x3ac01785870a9a 0xcbc0df80b90606 0x2c72017c111164e))))))) (q (q (q (q (q (q (w 0x1cc47740b9837e 0x3ae4f2815e80e7 0x4165a98a311f01 0x6fc19e854d0172) (w 0x45600789188173 0x320f2ca4311dd 0xd2c5df41fd9aea 0xc5c3778f168473)) (q (w 0x2082174ca3f1f32 0xf041e283a7057e 0x2a8a15fcaff1e32 0x222c04d430388fa) (w 0x6f622781bc865f 0x30e219ec8bd0469 0x4240c243618cde 0x35242d9418582de))) (q (q (w 0xe462948914871f 0x1b405184b90ab1 0x7241cc89c7001a 0x9dc1de43a584fe) (w 0x2e7c060826105be 0x5ec299817d02e2 0x4dc68789e7034a 0x349c006806d0146)) (q (w 0xe9413f81c90686 0x5ec5cf40c1826a 0x13403689e7034a 0x162c0068f0f00a6) (w 0x4d40e485390a3e 0x10445fb404d84fe 0x1b458084470546 0x62c00680a9012e)))) (q (q (q (w 0xe7c08882f709f6 0x9fc1d2804d0182 0x13609a8a6d0392 0x29cc518806d173d) (w 0x7240cc81870306 0x72406140a9812e 0x30653685c1088e 0x14e41cf84ff0685)) (q (w 0x349c2c589c700f2 0x60c50f81350392 0x7240608a3109f6 0x29b42e08447012e) (w 0x28c40ab84c080f3 0xe6416d8191079e 0x111c04b80a900f2 0x1e653681c90b82))) (q (q (w 0x18340b8817b08fd 0x1e402689e7034a 0x4cc0e481130952 0xaa2054c0a300da) (w 0x247a051c0a300f2 0x28c25483910a8a 0x1b603680a9140a 0x13ea051c2c90951)) (q (w 0x20c087809309fe 0x1e413f804d001a 0x1360e4806d0146 0x115c2eb406d9466) (w 0x2e0411e8bda80f3 0x28e33088ee8107 0xfc2054c30502ed 0x14ec0cf40c18a62))))) (q (q (q (q (w 0x43e2ee88368187 0x311a099cab50141 0xe843ad408b8116 0x2de2ee80b6826f) (w 0xa220abc71d0ea5 0x1a7c18d4171851e 0x16e1ba805a82ef 0x4aa0bdc26f1081)) (q (w 0x6e4283412b8e86 0x60e1fc848082fb 0x520c3c9890141 0x17cc1fa401581ee) (w 0x5260a480848323 0x23ba0ccc33f11dd 0xb84477419f8cbe 0x72617188ee834b))) (q (q (w 0x23ba11ec2e511dd 0xb5447741f383e6 0xa2617688ee84ff 0x23ba147c2ef11dd) (w 0x195447742a38cc6 0xb5632188ee8553 0x23ba16fc65b11dd 0x193c47742e18c92)) (q (w 0xb9619d88ee85c7 0x23ba176c32d11dd 0xb6447742ef85e2 0xb5e16b88ee85b3) (w 0x23ba043c08711dd 0x1f447740898112 0x1be03788ee80fb 0x23ba03bc07711dd)))) (q (q (q (w 0x86447741f783ee 0x86e10d88ee8433 0x23ba10ec21d11dd 0x7ec47741f583ea) (w 0x20604088ee83f7 0x23ba120c24111dd 0x92447742f1951e 0x91e12388ee8493)) (q (w 0x23ba127c24f11dd 0x894103424b8496 0x8161128204840f 0xd0217bc2250691) (w 0x8941a14305844a 0x5f64cd817c844b 0x186418dc27d0409 0x184a196c7170f76))) (q (q (w 0x1cea18dc6190636 0x224219433b8332 0x1a8c4ac433f8a6e 0x8c45e18adc8683) (w 0x28246414231846a 0x1c8c30d43438352 0xe964bf8a868693 0xc5a1e9c333096d)) (q (w 0x4e07a814d0026 0xf8a1acc6f106b1 0x21da1ecc4f108a2 0x177419443f1897e) (w 0x3c426787be87eb 0x87e10f89c087f3 0x13c49888bf1249 0xe6461e4411923a)))))) (q (q (q (q (q (w 0xbb41e8444f8e9a 0x171c2d289f287a3 0x11863a185730b5a 0x57c0ae82250111) (w 0x7ec1f7832a88fb 0xcae3d08d4683f7 0x24ca23fc5310a41 0x11c06344818b76)) (q (w 0x9c10240478196 0x9e30d846d04f6 0xd22063c11f0a35 0x19a40a440cb9d7a) (w 0x88466c800c8693 0x19042fb82a7090e 0x886204872d193a 0xa9e01d80410299))) (q (q (w 0x284a236ca0f1aa9 0xdd404244878146 0x3e471c8934896f 0x87431a44b981da) (w 0x124695440d881a 0xbc439d40498816 0x168c67a44c18546 0xa8c172873a899f)) (q (w 0x66e0cd820489ff 0x8161f38653136d 0xc6a260ca8d0981 0x9ec10445078e1a) (w 0x14c02c824b018a 0x242618cd505de 0x58c0398a308013 0x8f4128405382be)))) (q (q (q (w 0x33e41498a5880b3 0xdc40a240c5856e 0x3b4c559843e828b 0x2b7a0afc1690cde) (w 0x141c40841638546 0x8f638c865707d6 0x267c4e28f9b08ed 0x1d0c2f98b3b0f1e)) (q (w 0x33e2d580ce84f7 0x12c13081f304a1 0x86c3a3404b8432 0x12c124429385c2) (w 0x92629f8dc88097 0x111a23bc5fd088d 0x17f42f484b10b02 0x92629f81d90492))) (q (q (w 0x17f4258c73f1fa9 0x7660ec853f0492 0x111a124c53b1e01 0xbfc2af85ef08d2) (w 0x12c42f642ff8a5e 0x724142446992c6 0x185204ac1f5012a 0x72638e868b03ea)) (q (w 0x1ce039807d0019 0x1f613b827d04a1 0x3f3a036c06d1185 0x29c22341f58aaa) (w 0x11e02380c9012e 0x25e1f1878503dd 0x29e0a28ce700b5 0x7ea04ac68b0129))))) (q (q (q (q (w 0xffc70641fb85be 0x16213ec5f30322 0x102c6c4405983e6 0xc8c19087110d96) (w 0x141e1ee8e9e850b 0x18541ed870f07ad 0x199c1ebc5e10c2e 0x2ae41ed822e8a37)) (q (w 0x146e1b5851a845f 0x1ca290c96b122d 0x1b82039c165025e 0x125439b412f81f2) (w 0x86c1274165864a 0x2fda24ac2e105b2 0x104c10e806f0276 0xc5c37e84f280df))) (q (q (w 0x19f461f837c8827 0x1b0424c826f17f2 0x27346c4437d8d8e 0x2ddc1944529801a) (w 0xe6c0ff45458236 0x1b2c34641ff8bc2 0x3b8a2a4cb270737 0x210c14b82910052)) (q (w 0x2fc1bb880900ae 0x3c940d688190b52 0xbc46c40298596 0x13e437040579222) (w 0x9bc3af40bf8ae2 0xdc463142978ec6 0x4ee09d8d9c89f3 0x3dc211dc23b0bad)))) (q (q (q (w 0x272a1a8c25506a2 0x108a2a8c0a30112 0x10b402a845f0eea 0x14ac2048ca70866) (w 0x114c064405587ca 0x2422064c1b7097a 0x111a1f2c79d0732 0xbbc25e80c90966)) (q (w 0x248402688c28847 0x114e7968782809b 0x108c12081371335 0xa24536839707ca) (w 0x1e343b38792826f 0xa2611c8f988483 0xe261c48b9719cd 0xe5e18a8a41062d))) (q (q (w 0x278218fc1b5063d 0x219c18543e58b5a 0x6b42b7856907ca 0x38c151833a87cb) (w 0x1cac19dc71511b2 0xf9648e83e5123e 0x247a211c1b70845 0x260a1f2c3e5117e)) (q (w 0xc7439a445f8e16 0x27bc2868795033e 0xc7648f872b07ca 0x342259c3e51225) (w 0x2664183825d04be 0x17e421a8485088e 0x366469982a30816 0x14b40a98a250092))))))))) (q (q (q (q (q (q (q (q (w 0x944f784b312ae 0xf9448f831d0e56 0xb5430a40498ace 0x1cac0858c5881a3) (w 0x32246a784d70a6a 0xb5629a815389ae 0x247c2b385711226 0x1260248921060f)) (q (w 0x17dc31e867f064d 0xf963238904863b 0xb52205c35f123d 0xb5648f89130ace) (w 0x83c4108bc51ba9 0x1a5c0c683a314b2 0x13d446c44858596 0x1c1c71e8ba88967))) (q (q (w 0x111c0d786891402 0x29841068a6d009a 0x12142b384b31232 0x247449087150ad2) (w 0x247c183804905aa 0x22fc49040498816 0xc1c48f8049009b 0xb563d085b48093)) (q (w 0xb5422384bb05d5 0x14c416ac47f0f42 0x1c646c58916860f 0x14d45a3447f833e) (w 0xe8404a44b38e56 0xe860248916812b 0x12ee2b183b30609 0x62425d8e150ef5)))) (q (q (q (w 0xd1415181898f2e 0x1cac2b383a10a62 0x12f609a80528977 0x13d6298856705a9) (w 0x1cac1d983051669 0x155c0ac88d08a5b 0x15561ba8d4d11ce 0x16ec2aa852d1231)) (q (w 0x24842b384f50a62 0xbd227ac3a10976 0x7342dd87df0a12 0x13d61d084f50a5b) (w 0x23640ac87711185 0x14c42dd8307123a 0x7340cc84bc82b3 0xe8429884f502b2))) (q (q (w 0x5662b384bb1242 0x16ec0dd8a6d0669 0x159c0248953060f 0x1244a9852f02b2) (w 0x12fc586433582b2 0x254c2b381bb0743 0x220a25dc1590092 0xecc25d87ab0376)) (q (w 0x56419a804912a6 0x22ac37f835c8093 0x179c70a815989ba 0x104219ac5bb026a) (w 0x1ad428680490eaa 0x54e2b381528977 0x1240a984171245 0x249c2b8893082a7))))) (q (q (q (q (w 0x13d6172873c882f 0x12ec0a9804f082d 0x54e29a86b50092 0xabc0dc899b12c9) (w 0xb5e16b89de882f 0x14d43cc872b168d 0x155602484bb9222 0x9c44cd8a031185)) (q (w 0x199c6658117088e 0x6e43be877f0e12 0x1cac3cc87150732 0x110c3aa850d0822) (w 0x159c29a87990e2a 0xb9439c42718092 0x1e6438a855504e2 0x245c02481531222))) (q (q (w 0x246c67a892084e3 0x255c2d18025123a 0x54e0a982710ace 0x245a15ec2bd0d8d) (w 0x54e138815309b2 0x9c629a82a30e79 0x48a0a9c153123d 0x2a416d84fb0126)) (q (w 0xe6469b83cf04be 0x5f420b40a98372 0x235a091c2af0732 0xb94138417d8d3e) (w 0x54c48f825f8f4a 0x28f2157c0491222 0x247c29887a503a6 0x153a16dc1530ace)))) (q (q (q (w 0x103c491892901f2 0x1714490899502ea 0xc1439d43cf91b6 0x13742b2841f0dee) (w 0x120c58681730182 0x306298872b0376 0x10dc0118b110c2d 0x125c363402387de)) (q (w 0x5ce29886570046 0x24b41e784cf0181 0x12415782db1256 0x159c0a9891f004a) (w 0x54c48f853105aa 0x107c01340c18ace 0x1e04383834f0636 0x9e22383e70d12))) (q (q (w 0x247c0a9c0b91221 0x206a024c0490182 0x145a060c37106f2 0x2041f684450806) (w 0x1f5c09642af88da 0x4f418580370f82 0x4f607c81ad02a2 0x3b9a16aca491839)) (q (w 0x214c1ea42db9526 0x13bc279875f0de2 0xf3e07c8a9101f2 0x14bc2928159088d) (w 0x7ee04081fa8807 0xc1e2978597060d 0x8140b0807f0335 0x199420141618ca6)))))) (q (q (q (q (q (w 0x73429981350b76 0x6e40d282448337 0xc44f942059512 0x33d41b085ad0b4e) (w 0x9161728d088063 0x1eba0c4c5970311 0x1cac38c8a8309fe 0x24421b0c2a30a6a)) (q (w 0x91629a872b048a 0x14341cec39d1231 0xb9469a835f1242 0x9164888917048a) (w 0x916122825f1221 0x9a409ec13d1225 0x1cac024833b122e 0x245a12fc50d123e))) (q (q (w 0x97c1b088d9027a 0x12448f82450a1a 0x97e3fa8920827b 0x91409e82a3068a) (w 0x247c29a872b0092 0xa7407e413d923a 0xc12122ca0f1216 0x1cac69a8b470f4a)) (q (w 0x9a4490429d8a6a 0xd1625d89208677 0x24641b0c2db1225 0x104607c89128807) (w 0xcee19d83450806 0x38e432b85350489 0x1d542e28d3307d6 0x24741af850d073a)))) (q (q (q (w 0x342678336848b 0xf9c6294345943a 0x137426f832d001a 0x125c61183450e1a) (w 0xdc41bc88c30062 0x244c1c0842b14ae 0x195c3d783cd0796 0x14d43958d35168e)) (q (w 0x14341ce87550b8a 0xcec122891d06be 0x3854399403191b2 0x14d44888917061e) (w 0x91601889951242 0x1d0c48b829d15f9 0x247c0248031048a 0xe041b04031827a))) (q (q (w 0x248448c82691226 0xecc18287f51a6a 0x121421e84f6848b 0x4f4024824484d3) (w 0x247a018c031123e 0x27243d7413d8312 0x1c5437d82710172 0x66429a82a30e76)) (q (w 0xfdc31441898e56 0x280438685f10a46 0x4d41068509088e 0x1cac29a865712de) (w 0x2d1c05c85c50f5e 0x245a122c72b0a6a 0x24741228921081e 0x2e429687ae848b))))) (q (q (q (q (w 0x14d45a382450eaa 0x247c018835f0e56 0x208443282688173 0x63452c820f0422) (w 0x143416589190746 0x6360a9818906be 0x245c6a6813d1241 0x6340c481531232)) (q (w 0x247448f80310172 0x244c29089208063 0x4f655089128173 0x24420c4ce890f7d) (w 0xc40c6c6b5009e 0xc1456f420f923e 0x1ad4027865d0e56 0x1362a9804c8423))) (q (q (w 0x1340768a0f1911 0x135c29a872b1996 0x13645f85c50172 0x134490847f0279) (w 0x4f6108804d917e 0x171409e88bf0171 0x4f655089348173 0x84409e830506c9)) (q (w 0x83c02680b91242 0x1ad402788bf0092 0x13646c891f0062 0x13445f825f02a5) (w 0xc6024891f0062 0x302c22b84510c09 0x1362d88b208093 0x17cc050820b0091)))) (q (q (q (w 0x25b44e98a868093 0x1bdc28540b98b5e 0x17dc39180d0827b 0x12fc29d846881a3) (w 0x6ac4fa41538f4e 0x293c3168760841f 0x18c3df42118e86 0x18c3df8342848b)) (q (w 0x32dc7c4425f86ea 0x9fc1c342698782 0x1ea4138ca89040a 0x150c43c429d8b8a) (w 0x1a24345809c861f 0xcb62ce84fa813b 0x1bfc3818c1908d5 0x13d219dc71515de))) (q (q (w 0x34c46643438546 0x151c3d28342868b 0xe06018891486c3 0x15041a187991241) (w 0x25e405984468687 0x247c1a189108167 0x1e6417282708687 0x2841a1893f1246)) (q (w 0xb96018891f122a 0x21fc48b81171185 0x360c72e844704ee 0x8f433386a50852) (w 0x101456d897b0676 0xe642ce8799089e 0x248448f85410e32 0x214c14d411785ca))))))) (q (q (q (q (q (q (w 0x82c59086eb0a1e 0x1a5c2d588751686 0x24ac493891503c6 0x8f44948031004a) (w 0xb9448f8541080a 0x9de08b89310b3a 0x24c413b82c911b5 0x12a449f4117822e)) (q (w 0x2454050811704ef 0x219a08bc91d0062 0x1242e9429b8e92 0x2cc1f589190d32) (w 0x16ac6cd88c3154a 0x1c642ce816d035a 0xc448a89170a82 0x1c344174049923e))) (q (q (w 0x1c641f584371022 0x12449040b38a82 0x12648f811706be 0x1ce0da807300a5) (w 0x236208bcd550479 0x12649080490592 0x9da11ec9e30ba5 0xc448a80a10092)) (q (w 0x14f43f24049923a 0x12448989210f2e 0x247c01889150142 0x9de2b584f88093) (w 0x1241af8e41122d 0x32172c381123e 0x283a040c08100ee 0x2cc2198745080e)))) (q (q (q (w 0x941f5802d0102 0x2472016c5410546 0x45446c40b385ca 0xea41d3804285cb) (w 0x289c3b68b4103d2 0xd84488891b1232 0x1d540128031005a 0xb648f80b30092)) (q (w 0x14f43d284cf078d 0x7a4712892883d3 0xb408b804906be 0x247c059853d0b22) (w 0x7a46a6891883d3 0x14f4024802d022e 0xb60598591123e 0x247208bc1d1088d))) (q (q (w 0x3aec590402d805a 0x1d920e8c7430aea 0x14a0f4cb2d0622 0x14e0da819913ca) (w 0x3fda19dce4106bd 0x1064488434399e6 0x742059c0b3123e 0xe9c1d48743150a)) (q (w 0x244c1af8a4f0eda 0xc4059891506ea 0x24740168049123e 0x12648f818d005b) (w 0x2ce0dd85470ce1 0xb6410c82090495 0x1a4040800d04b6 0x1bfc01084051982))))) (q (q (q (q (w 0xb40cf854111c2 0x1a64898921123e 0x5440e8cc4904bd 0xcc00480ed1186) (w 0x1c0c040800d0a0a 0x844708d55144a 0x67c76f85670a82 0x1c640d68381005a)) (q (w 0x244c0348049123e 0x16f423b4069922e 0x1c0c2c881bb06ba 0x244c29e89ad0dfe) (w 0x247c016819f00d2 0x1244d780a080d3 0x2a744f442098702 0x247c55085670376))) (q (q (w 0xe040508f1d005a 0x1a603482090092 0x41a0e8c1d10451 0x1084282843f08de) (w 0x2446181d101da 0x20400689cb0066 0x15040108d55144a 0x3b7c2d085670ae6)) (q (w 0x244c48b87190b56 0x1e844908209033e 0xe0401680690f2a 0x245a004c049123e) (w 0x1e840248009035a 0x2648f802d00d2 0x28449084271225 0x21d42734069922e)))) (q (q (q (w 0x8448c81e303a3 0x6b42d581331226 0x1242058381005a 0xd9448b41338012) (w 0x1241d983050266 0x247c016813f0012 0x4ce095889e8013 0x1ca104cf1b172d)) (q (w 0x268446c81990226 0x2372039c009123e 0x268448f807300a6 0xc1439e40538012) (w 0x24475865d0f2a 0x247c01686b5009e 0x244d080530592 0x21417240739242))) (q (q (w 0x247c039818d06ea 0x14c00489a1005a 0x2446c40539226 0x245445d80a08013) (w 0x245c02480530062 0x7341a18e5a8063 0x247c004854b0f42 0x1052004c031005a)) (q (w 0x219a016c42d01fa 0x207c2b9856b1dde 0x1d0c1b88ba70cd2 0x12613388868063) (w 0x17d43798eab09a9 0x1e32029c1ef0ffe 0x26a039c69d0b5a 0x257a0c6c2b71ece)))))) (q (q (q (q (q (w 0x1cb448d41999452 0xeec73a8972839b 0x3d4c27884f3076e 0x9b418c422981f2) (w 0x26a418c424b9182 0x10c315425b8f06 0x1bbc17c80438c52 0x113212fc289062a)) (q (w 0x124125426790ce 0x33ac3dc424b8d2e 0x18bc543426d901e 0xb260a2876d12fe) (w 0x11e405c81290b6d 0x2462182c743160a 0x275a068c91b01a2 0xc0e543896d0606))) (q (q (w 0x19e422b8577114d 0x1c7418e43439ee2 0xd7e71f87d2863b 0xd861bc867714a1) (w 0x3fe4578cbf01fd 0x1d0c62687690465 0xd963d389008467 0xdc64bf81450605)) (q (w 0x24821bcc237122d 0xd7c1a843818916 0x3b4c7b884f90ad6 0x1a841c7435185f2) (w 0x207c4eb896d1126 0xea4792435f950e 0xe44490417182e2 0x31343b48a58870f)))) (q (q (q (w 0x327448c438f8e86 0x1a541c8c91b122a 0x366c16886c1073b 0x209440f84e1197a) (w 0x382c11143a3902e 0xe7434787930d7e 0xe8c21c849f150e 0x50402243a39042)) (q (w 0x7d42e983c1828e 0x27c65e821507fa 0x202c42e85f5178a 0x2024252849f0fb2) (w 0x7bc02987ff100e 0xc54074801901de 0x1cc17c87830626 0xe7414440198e96))) (q (q (w 0x245200cc3a30032 0x14e490891702aa 0x266c0d140198032 0xb8c0dc85f70392) (w 0x124424989211232 0x1ad448d83910d62 0x4a00cc019050e 0x2f1436440e9825a)) (q (w 0x114411141c99e76 0x3cec0e4860505a2 0x205c412882113e6 0xeae1d58a2c8747) (w 0x211418a86ef0746 0x1bca1d1c8171f32 0x129406d823b0a2a 0x54401b806b025a))))) (q (q (q (q (w 0x5321e3ce870296 0x21b400280db00d6 0x17fc27980058de6 0x172c16886c90c06) (w 0x208c1e381ab0b92 0x20c441a87cb0fd2 0xf1e18b8e8710d6 0x17c448a82e31ab5)) (q (w 0x175c2288605079b 0xf74300800487cf 0x1f443e6808d08b6 0xb444128829104e) (w 0x1b241f381ab0b92 0x28b41e3849f0cd6 0xc5c1cb891b1e5a 0xbe43a58e87062a))) (q (q (w 0x1a7434a80190746 0x116401e80ba800b 0x6ac111805f041e 0x27cc5e281c905a2) (w 0xeac40b88251042 0x207c40b87bf108a 0x182c188835a811b 0x8ec3fb86b702d6)) (q (w 0x2ee17c883515c2 0x2ec24f866b07cd 0x27c02240bb8d2a 0x1f6c04fc21507fa) (w 0x20cc40788610f72 0x217404f416b90d6 0xce404fc7d91016 0x1b2416888251046)))) (q (q (q (w 0x172c0b581c98cd6 0x2ec0a381410356 0x246c3a580f90f22 0x1407a80ef011a) (w 0x72205dc0190d3a 0x51c0a0816b093e 0x2ec3c58d9b047a 0x1407a80ef01f2)) (q (w 0x7d205dc0190d3a 0x27c428416b879a 0x1bb430283e118e2 0x15740a381410d6e) (w 0xd540b585d30b9e 0x10ec2d38a2d1b36 0xbe43a5891b0176 0x3e407a80ef011a))) (q (q (w 0x6434a869d000a 0xbe403983a2800b 0x1b0204fc3150dd6 0x1bcc11182d10bfe) (w 0x32f406a8c0b1052 0x1d2c189878d0b4e 0x3e4287808d05f2 0xa2404f80ef01ea)) (q (w 0x366c1ab868e811b 0x16b424c835300e6 0x1600c8005011a 0xc5a046c03702a1) (w 0x2340a5409f85a6 0x2ee1718dc6811b 0x14a06ac2d30625 0x129415e4005800a)))))))) (q (q (q (q (q (q (q (w 0x5ae001812c80a7 0x1bac41f837f0629 0xd4c04d8a2d10ce 0x172c24d41c984ae) (w 0x3a1c37586ef0f1a 0x544046806a841f 0x1ae65f85cb0f96 0x1d2418a86851789)) (q (w 0x83c035878d0dd6 0x95c0e4828b0d8e 0x83e34f80530a1e 0xfe01f803d0531) (w 0x53c01c80350531 0xd611d86bd007e 0x3ab4363828d0089 0xd40a381410b96))) (q (q (w 0x229c210886107fa 0x219c21f886b0c0a 0x28b43c9801b0dce 0x1a7c28783530136) (w 0xf0411e403581f2 0xdfc1fe80d50f12 0x108443088690486 0x10fc435801b107e)) (q (w 0x2f2c07780f910ce 0xa2c36086c70932 0x83c01a8291052a 0x6e34f82570a1e) (w 0xd64898c411235 0x11cc35f860309e2 0x1afa01fc5a3122a 0x99a022c66b1962)))) (q (q (q (w 0x6418a8317007e 0xfc07c8034807f 0x1d243c985a3008a 0x245437586e70dd2) (w 0x1a7c00d832f1116 0x2400c800504ae 0x10d426f8080800b 0x138c70a85bb0a3a)) (q (w 0x1024171872d0a5e 0x1600289108033 0xb3c54584a50785 0x54404684fc8037) (w 0x1d245e240358296 0x6c45e686be807f 0x3567aa882109c2 0x35424f80790d7d))) (q (q (w 0xcb44894079873a 0x85610d89211186 0x246c10a80bb1229 0xfc2ea40bb8d2a) (w 0x143c41081b10f1a 0x3e403c80bb1eaa 0x1f0400d803501da 0xfe0d6830b0f9a)) (q (w 0x219a03cce1510ed 0x1b242bc84a30aba 0x1e1c379809f0a2a 0xbec06d80d70f16) (w 0xd409682cf1f5e 0x52c34e87c10f9a 0x2ee34a8391011a 0x18d410a890b1225))))) (q (q (q (q (w 0x24541718409081a 0xee460f831881af 0x28bc3a48791076e 0x14542838867094e) (w 0x6a41c880d70452 0x246c34a869d0176 0x27c24e829a8177 0x1b0436386d50cd6)) (q (w 0xb3c03182fb01b6 0x1f043e68035025a 0x200c04681510296 0x250406682f2813f) (w 0x24844898c411286 0x10e42398a2a842b 0x2410a8d490b66 0x310448a42158b46))) (q (q (w 0xeec09042299226 0x3524433857b1ec6 0x85411485150a0e 0x27c0d382410b46) (w 0x21f444788970176 0xa7c410881f1036 0x24201fc03f1236 0xb3c02f814f007a)) (q (w 0xc2c3ea87bf01ae 0x3d407780f91236 0x6a406b403d807e 0xfc07c891b007a) (w 0xed45889008807b 0x1ec202fc79306d6 0x181433387791136 0xc4c0f7804507c2)))) (q (q (q (w 0x27ac3a086e700be 0x124438f878d1976 0x248411489130b46 0x241d986b50e5e) (w 0x1efc01988030d2a 0x208440f881b10b6 0x3bc01e86951eaa 0xfc07680f901ea)) (q (w 0xc074403d9236 0x26c79281bc807f 0xb341d486c71ec6 0xf415d80af0d3e) (w 0xe044884005800a 0x48a01ec005123a 0xa3c3ce87dd1466 0x247401e8923008b))) (q (q (w 0xf649080051236 0xd2c2b78cab14bd 0x3e6414480f30e96 0x29f400a889d17de) (w 0x3e40a58151011a 0xc54476812080bf 0x24607c8f99150e 0x297c27983dd1231)) (q (w 0x1e3c65585a70b92 0xbe43a58453072e 0x17e07c805f0122 0x20fc2188cbd1ced) (w 0x13c42b7837f07b6 0xbec06d80f3062a 0x23402e801517de 0x24607c814b02a2)))))) (q (q (q (q (q (w 0x27e48881371185 0x27a057c0870845 0xb8404881a70356 0x95c48a8409123a) (w 0x248448e831d00be 0xf6002891b007a 0x17e49584cb129d 0x2466208d991839)) (q (w 0x246c05dc019122d 0x25d201ec03d122a 0x2ffa06bc9f3197a 0x52c2e980ed0ace) (w 0x329c62081250b46 0x10c43f1852681d3 0x159c1b583db07ca 0x36c079831509e2))) (q (q (w 0x540928bef05f6 0x5440a5808d00ba 0xb84074891301f2 0x24540e689210812) (w 0x3ce0d6891d1236 0x4de4a3801912a1 0x54402e83f1122d 0x352a02ec0f905c2)) (q (w 0x1740d389171f1a 0x4dc49080911226 0x14079891b122a 0x6c44f04005807a) (w 0xf653e8bb110ce 0x14ac1578cc118bd 0x247202eca6d1b32 0x1542234045808a)))) (q (q (q (w 0x15662085c10b7e 0x14048c5c30011 0x124c24881a2800b 0x270464e87f10436) (w 0x1024171872d0bee 0x4de171805481e7 0x3cc48c82e9044d 0x1144cd81b90d6a)) (q (w 0x94c12a82631222 0x385417f40459236 0x138c7c7879f03a6 0x104402240f39222) (w 0x15ec42a8888808b 0x1e3422883e31a92 0x79c0908bb70d2a 0x6b448983910dd6))) (q (q (w 0x1fac41d83150632 0x11420883730a1a 0x2484002891b026e 0x6640a18914800b) (w 0x252a022c009000a 0x1600280450122 0x135c46181cf18b1 0x3a0c48880df0a56)) (q (w 0x245c653812514ce 0x65c054404582ea 0x76c1ed81568123 0xb6c36e84f31232) (w 0x2f9404840a981f2 0x2ff4054856714da 0x244c07c8a571186 0x243978bc11222))))) (q (q (q (q (w 0xdfc0398a628123 0x55448b40df8ad2 0x24602280911222 0x5d448b81ad01d1) (w 0x496427891881d3 0x15bc48e867b063a 0x244c05480f9007a 0x6b415f88a901ca)) (q (w 0x140e6809101d2 0x714461403d9236 0x244c2cb80f90f8e 0x24401e80e9122e) (w 0xf60e680051236 0xcf444880651e65 0x77412982c3046a 0xc6413781248123))) (q (q (w 0x247448980f9063a 0x21d40e680450122 0x3a4208404583ba 0x1448d8045152e) (w 0x37a002c921007a 0xc6437582f908a2 0x3e418b86dd157e 0x240028386807b)) (q (w 0x6b406c83d2800b 0x83c12f40458b56 0x34cc076824b1232 0x135c34b859d1416) (w 0x2472048c0050a56 0x97a02ec09100ba 0xffa048c6970496 0x724471862f054e)))) (q (q (q (w 0x2440ad849f0932 0x24600284110496 0x27c2b381ab05f9 0x24743ce81b90246) (w 0x2474439882b1232 0xdac6fe409f81f2 0x1c1c07c83150826 0x1f0a054c71d064e)) (q (w 0x15a4534878106d6 0x13c427784510ace 0x2a437586f11e86 0x1c7433f83270e0e) (w 0x37e07c891d1232 0x20cc40a885f04f9 0x2b141c2856f1d0a 0x322074c5f314fa))) (q (q (w 0x130c17780c994da 0x24740d588c5010e 0x3e407480de8247 0x244c051809f0246) (w 0x1402e8091123a 0x17600485c3122a 0x34cc2808b4b1231 0x24638f852b0b3a)) (q (w 0x245426b800500ba 0x244c04fc0090022 0x8b41be83148247 0x10745d881510dde) (w 0x7840f180f90d2e 0x56c24f837c824b 0x50e34b8289056e 0x48437585c91641))))))) (q (q (w 0x7840928143062a 0x3e4125803d03c6 0x1402e850d0246 0x37c3298918807b) (w 0xbe40bd40df923a 0x3b9c427831907ba 0x3e406f81e314ea 0x17404f803d1226)) (q (w 0xf60048387000a 0x1b542f98ac504f9 0xd4096806305f6 0x1f044318803101e) (w 0x23440f881b0f9a 0xa7c3f5814b02a2 0x35835a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,684615319926775833),(3,8120885333),(4,983093),(5,1040455223477985427),(7,15369674905),(8,139102516093015),(9,238718269719232517),(10,382835107062423557),(11,10773348923201055662093),(12,127008694263848),(13,508960088569151505),(15,722987208043732520057752944644),(16,16175112405),(17,574473397201519646763572379696),(18,2040039),(19,23112715642944329421682900174310629753216408395817),(20,309519165554809381203818651673),(21,72846488539933675336630447),(22,70126184012817579743232196),(23,12953264180),(24,309519165702428367590812663852),(26,2089328375538046854600078513086484),(30,76470166459323387407147033),(31,84023517541915675404058629),(33,33249260510066138878935080),(34,3579060199204919255065),(35,65894131807253458274287751),(36,62129789444141),(37,574460400068223070638363279400),(38,549501283859095631),(39,16711688304),(40,14631403599),(41,508967237542338577),(42,127558852731093),(43,4295393304),(44,72846340749789057327202344),(45,563009331411722260),(47,8892366589646644969536),(52,1121497470607294551),(53,1967628964645228185828289180467204),(54,139102046593040),(55,1040449721154461736),(57,67077793390671),(59,9195020328),(60,8560329705424844152968),(62,8744801627218558124072),(64,9799016488),(65,2535603287145963891630405574819872),(66,65289853135170858488602665),(67,9731907624),(68,10268778536),(69,9335174029560946270260),(70,17593863929863),(71,8412152194057900466201),(72,76472491149959166670839849),(74,1139536611417137192),(75,30225949706237499448532996),(76,53332421566486),(77,67077793103919),(78,9335119980312466137220),(80,8322211925),(81,16175145000),(82,1085481872358785169),(83,2535578529251208416403032958664724),(84,626468995062080303468965675033),(86,1103503968993730758),(87,132505782067240),(88,549710667369788644338594611334),(89,140754200436961),(91,71637304380335269904613428),(92,4612095893826529869868),(93,127008022200360),(95,4612140935321770827796),(96,1783494176009527342),(97,1153045213960839328),(98,4612194980714175127593),(99,959372835851370548),(100,76473450389657104210337928),(101,71335072956957909446852756),(102,9335047914476721348704),(103,463924093771784199),(104,8707822559678337679400),(105,12953329760),(106,168798831569538613543334717767138222112800),(107,8214616077050182993134397591650321),(108,51682885181459),(110,9445872497402972512308),(113,16980582617),(114,1819489987142688800),(115,8302025744948584349856),(116,2089338282383682048945492741791764),(117,972878685320454292),(120,1824004580007124998),(121,1139537714418999360),(125,55531041890309),(126,1044953874766004359),(127,119688157651861513295216716),(128,563003285440143392),(130,972878685320454278),(131,117112150016204),(132,10000425012),(134,1031442526463115316),(135,990910679573217332),(136,10268876852),(138,14295441508),(139,68010047306143817268822176),(140,117108257234996),(141,10000310324),(142,125908511531060),(143,14295408692),(149,68723839303727),(151,4612172460519162552345),(153,309504657079761810266274299910),(155,127008023158824),(157,9076798001593970188423),(158,1130524467246309524),(162,68723436593172),(164,65289853135174709530763305),(169,1085491219550183584),(172,1013430327178879126),(173,62129319837743),(175,20771479616322655425964912011175411718),(176,596756620619762809667620085801),(177,1121531561441165352),(178,9002857885867223072820),(179,1031448024491663412),(180,37783101318059662709833774),(181,1252047976952545285),(182,1098999269854716038),(184,463924092295569433),(185,616563358869295494634306125872),(186,15101255893),(187,4612194986215491715130),(190,37783101327068511701778476),(191,66800826099900788803485832),(193,68726389661775),(194,990895282853142580),(195,53332153114649),(196,122407539449927765715992580),(198,549501280100622344),(199,53332153065504),(200,463926289104052231),(201,959367887646474292),(202,508966138433806377),(205,15101255833),(206,65289853238766847614820412),(207,136905372803112),(210,106114751766568),(230,16577650790),(232,31132238170519606145581081),(234,309519165554809374606010613785),(235,1013431976714248337),(236,9445818456958840610969),(239,463926289976598566),(242,8892199939422297325608),(244,4612172462718655569941),(245,486444288650149893),(246,722987208043732522256977526788),(248,563012082606972981),(249,95118829191208),(250,53882311630898),(251,90718635196456),(252,125905154768936),(253,9298240002964197515304),(254,1040449721691324548),(255,1031422182813761588),(256,2271882441674015916060615085867054),(257,125905155432500),(258,1153027620096901160),(259,1026915284114505769),(260,255046175683581609833285345284),(261,62129319927895),(262,14430101657),(264,4612118413475276505148),(265,1098998720098902164),(267,16912318556),(268,96218475716648),(270,127004801294376),(271,1040457422433804423),(272,8855477612803086016658),(273,508960090381033489),(274,1116998273119723561),(277,633898146455071686178689769657),(279,70126146885093315647807548),(280,2535578529552997117917126090424328),(281,68722631188488),(283,563003284097769497),(284,7382474811),(285,37480279454750158468251680),(286,37480279499791652702765088),(287,37783433305411993782042685),(290,14941975299592166645766),(291,6789194543930004275240),(292,1153045214564884640),(294,8560302679978654875781),(295,8560118009300832550952),(296,8560118009300698333224),(300,9445872500154973216928),(301,16617074100696583481937785751116873732),(306,62129320009773),(308,14905261978520593309713),(309,55529901105197),(310,119989650971256303785148422),(312,140750441873448),(313,4612100384781706362926),(315,563003285842649141),(317,37782732347149391365619756),(319,106114751782952),(320,9445746395516713402528),(321,279805582297406721582111973382),(322,609140251994726333643394154548),(324,4575287961427445661740),(327,132504104607784),(329,9076883578784056729640),(331,68727664771117),(334,76171477301752223733915688),(335,35738087759892),(337,16712015912),(338,12685000756),(339,39034340671495),(340,132506789388328),(341,9445854494552757633120),(342,139104395993303),(345,139103321989229),(346,135254360293529),(352,1139543212245418148),(355,1139534415615680711),(356,37783101291027068889767956),(362,1004421478589571220),(363,6457081081462711713832),(364,132503030849576),(366,1121528813467656244),(367,15638241320),(368,132506789404712),(369,15638257704),(370,14295007256),(371,1040449725718012039),(373,1153045214162190541),(374,106115287646248),(376,136901613223976),(378,8302034752147771941024),(379,1116998273120534569),(384,12550823988),(385,37783064393032022905700396),(386,309519165333448451769615319065),(387,16980386007),(388,4612176957519572533273),(390,1112492474402766900),(391,959367886438342792),(397,604184865318429929678664278057),(399,972895729361297544),(400,846777896022474804),(401,9002857885867223318580),(402,9002857885867223187508),(404,9002857882567748780084),(405,9187564039927511048352),(408,42540407629094653273488819960795529420),(409,391835709717291015),(410,8302025743849005252761),(411,1108007568621101203),(413,1121465034276085847),(415,8560257632985922347048),(416,67077122310191),(417,20771459301727517779307730661254832149),(418,633883637573875937813887492192),(419,8560320698225455177864),(420,65289853135177458309832745),(423,1130522268155822230),(424,20771459304201282127099282206251982866),(428,30226281675577079130800132),(430,137454054760658),(431,20771276760038969220325133987350937620),(432,68726255165485),(433,309519165702374333741468598316),(434,132506252222648),(435,125908847075475),(436,1040453574210543748),(438,35738289020960),(440,37783064393032022570156052),(444,1008875040370237465),(449,33853944789827131770781740),(451,14362312825),(452,20771459333908819869865572055300554793),(453,1098981124422664244),(454,495452589698260999),(455,563005482315669545),(456,130848729628758),(457,1139534413736378420),(458,27808430162463454560198676),(461,1031427681109983284),(462,61029741264982),(463,16980090932),(464,1085491220020125856),(466,37781293329957262450868244),(470,14429659188),(471,14899929301),(472,224851335888900),(478,626472622134718654160500687036),(479,15053106167432971141196),(487,2535578529251798802285384077484057),(488,77378373754336014173110312),(490,4132561619850535206916),(491,584377824689692690899568074804),(492,97926681156481205154250756),(505,27808430148951556166459412),(506,7859159749997756579892),(508,14942277077601376845828),(509,277325772619590373231521382449),(514,139102718173317),(520,116551789518869),(528,1842001386330562566),(530,139102516609076),(535,1067471872701546632),(543,224306412503116),(548,2535529008627654552108231844962350),(549,139101174456372),(554,436896998315204629),(558,999917878962077875),(559,1139540462862303411),(560,309519165554845425396550680620),(561,70126110248360382821957830),(568,831929559901816493596499083329),(570,8389271631),(572,6107619350),(573,990909028627644563),(574,614083548564078190692953915445),(576,1013432525932642388),(577,1013430877068910752),(579,8892303533760746422312),(580,932341890627543176),(582,118761551667353),(583,123709353992340),(586,8892371076208741384232),(592,436895898266763281),(596,16980295892),(597,1013430876934627488),(599,1040455223746420896),(600,77379554494590914934702240),(601,140754200338647),(602,139104396026049),(603,65289853135170858824146985),(604,69219268282609242130817045),(606,7969961814928219381800),(608,1121531561641410600),(610,999917325045121169),(611,1130524467044843668),(613,132506252402881),(617,1117010369560707136),(620,138552692973661),(621,14363033721),(625,127008694296791),(629,4612122919274463789081),(630,1139543211305976001),(636,68725651234869),(641,990910679573102740),(650,454917993894682649),(653,574473395282612384192801513524),(655,999917878962077846),(660,9076798001593969688708),(674,73752592410659409078820916),(676,1031430429889052724),(680,8892303538159262834728),(681,563000535318700052),(683,292766963879583761),(685,7231862348606625349765),(688,1044961022799683748),(699,1002760449472315026431040233493),(703,1008922872884494423),(705,15101239382),(713,15100198996),(722,67077793251375),(731,37783101092859337825787910),(737,8322490455),(744,3579060210200840708116),(748,101166680678452),(749,16980549684),(750,16443416628),(752,16443547700),(754,1153060609606778932),(757,140752589643984),(771,549493036447866899),(772,1139536064412590180),(775,9187586561773535436852),(776,14363033724),(779,1062977070777794724),(782,1135037413527888044),(784,3579096234050057658412),(791,56629546967087),(795,7969961819877632319624),(796,3542202753600629358668),(797,563003285440184340),(799,9002839868169843277876),(802,1022420481855488052),(805,1139529467276443700),(806,14429610036),(818,1013431976446238880),(822,134698496589876),(825,614083246332623287035660238901),(832,1099010815599329485),(833,972894631594336308),(841,77380587498732847335899188),(845,508963389318750249),(852,12027786099448148049998),(861,68726725288027),(865,302088200883787143912926838834),(869,10000318516),(872,1139548161390157876),(878,414377898519330841),(892,9187564039927040778292),(912,9187523500929902125108),(915,1112492474402897972),(936,68727664648261),(939,1044961022799028276),(942,9445872497402972569652),(950,68727060881470),(951,9482766002593492795444),(977,170161456459304728462840461282468753145876),(985,213856219611140),(988,218254266122244),(990,213858904293420),(991,222652312633348),(993,46733271146501),(994,932333093527847048),(999,959370087072161844),(1007,123709488152729),(1008,562985690569449504),(1012,3252503),(1014,1153060608666992819),(1015,3350807),(1022,8117553797861739757620),(1024,3219749),(1025,3252517),(1026,4612194980714175078420),(1035,216057927548972),(1036,436884902009765913),(1037,217707194990636),(1038,67077793480751),(1039,222105241501740),(1040,224854020571180),(1048,213861052039244),(1052,27203967239144241109311494),(1061,4612109406275619094589),(1062,68727060684848),(1063,486444288650321940),(1068,3318085),(1072,3252551),(1073,3318087),(1075,222657145061452),(1077,217709342736460),(1079,68727060938860),(1080,224307217989731),(1082,29139474259987),(1085,3318097),(1088,123709487611956),(1090,68727060938853),(1106,125909182619796),(1109,9076811514592278274198),(1115,1013431976244936864),(1116,68726255394893),(1117,563003285440045109),(1119,139104932995287),(1130,972865490711134341),(1136,1153058410315260117),(1147,508929300431577105),(1157,14295408774),(1203,1139548160517644476),(1206,8389378110),(1207,1121522208880844897),(1210,436900846203306001),(1211,10268852361),(1214,37782363340203724858834988),(1215,68723033874452),(1221,10268893316),(1229,12953575596),(1234,238713322386694149),(1237,8302021240249244057753),(1240,3542193746401240399948),(1245,106115288473640),(1247,101709120864280),(1250,8389509214),(1253,8892375597403105501320),(1254,118210855846020),(1256,9003002018649834406093),(1257,8389378095),(1258,563017030409134125),(1259,8389509182),(1260,122060287959175),(1261,14563876948),(1270,9445872508951536042172),(1272,62129319837744),(1273,3320765255823988736044),(1278,32946549349750620708782124),(1285,1139529467276443796),(1287,14832804046),(1288,101715093651496),(1289,1044953874564694152),(1290,633901471333153050184327495877),(1291,13826097307),(1292,1153060607593439420),(1294,1108004270019068039),(1297,4949482416688578074015010187821189),(1302,6510305342),(1303,29017724939481407440912404),(1305,16980353230),(1306,46733808001044),(1316,118761551667348),(1319,8389361724),(1320,8389492796),(1321,136901614051380),(1322,136901613223960),(1323,436871705521192977),(1327,33854018585810625662386222),(1330,623995533130310267332200071364),(1331,436871705521209361),(1332,3689754181594427990020),(1334,16980336855),(1338,463926291520200745),(1339,8389492828),(1341,37783027504065619404734508),(1342,53332421550112),(1343,131956697178221),(1346,563017031214440493),(1347,288265014660677676),(1350,16712114228),(1356,125909182669013),(1358,16711884896),(1361,33854018585804027250196524),(1366,8744680032226770059404),(1377,382835108740366361),(1378,463924644199129120),(1381,68726255534125),(1384,68725987008559),(1388,36876370028337545041420332),(1396,4612122914325856264217),(1401,563017030140936269),(1402,9187586561773334364313),(1403,138554573168781),(1405,972878684850667668),(1407,35737282355232),(1410,563017031214342189),(1411,136902151184436),(1414,1013430876867526816),(1419,990879888885047436),(1420,80274080735366),(1422,972878685320454279),(1423,1108018014988288207),(1424,67077793439838),(1427,12953559092),(1433,60480052568102),(1441,62129320009798),(1442,62129655570480),(1445,887265758219247657),(1458,3726535061606871801861),(1468,56631627399206),(1471,1071978770998018193),(1472,67076719501344),(1485,4612194980714644938793),(1486,2324523968508660645906),(1491,68727060865116),(1492,508942496047636512),(1495,3136320334185749331972),(1496,508960089911697440),(1498,9335137996365948010660),(1499,382843355748802580),(1502,106115355779217),(1504,1116994422614433833),(1511,118207634522244),(1519,4575067281746565644332),(1522,14631444625),(1527,387322213545590788),(1528,25995041243861188786429956),(1534,12953329680),(1539,6308765755),(1549,122609976590540),(1553,936845490254913669),(1562,302091223272154688574290493472),(1570,68727060865084),(1571,140754468642868),(1573,3542180230654153293840),(1574,8187682863),(1587,4132476041012858945552),(1589,3726679202636424126496),(1590,119861197504711),(1593,436884902144081945),(1594,382828510462550021),(1599,59380540940324),(1605,59380540940356),(1609,55531578957860),(1612,1819516376227217440),(1615,56631627014151),(1619,127008023158934),(1621,67076719501374),(1629,139103053717710),(1630,222657614962764),(1631,217709812637772),(1638,88255311515560969450618884),(1639,8560262145932203794567),(1644,1044953874766020741),(1645,70126110225840185393381574),(1647,16712015984),(1648,563017030878896181),(1658,68727060881502),(1673,118761685311583),(1675,7969961814928219381908),(1677,1747451636101980164),(1687,62128715882575),(1689,125908847091925),(1690,136904567349432),(1695,9445818463007429894320),(1699,9445818456959444770976),(1700,52232909922324),(1709,1071984270166999255),(1719,14647165178680061501444),(1720,1062977070777933988),(1722,127008022667411),(1741,508960090515251217),(1744,7121289990348714901664),(1747,118761685901447),(1749,15101255815),(1766,1013431976446263501),(1770,508967236401635369),(1782,131407076245681),(1790,9335178535360133562461),(1798,10847149439983603220486),(1802,15101280465),(1814,9335137992517052792985),(1817,1153058409174278328),(1820,125908511531156),(1824,563012082741289047),(1825,68726859505751),(1830,3468379737510098706453),(1831,1031445275242807444),(1847,436899747228819481),(1856,1040449725516685462),(1857,139102651064468),(1868,25390246427772384673071110),(1883,7382720599),(1886,1022438075987951764),(1887,53332622811168),(1897,68723436593188),(1903,53332488675360),(1911,67077793480783),(1917,120960574496901),(1919,68725987008574),(1931,55531914371117),(1935,3579096234046903074820),(1938,436884902143983641),(1951,549493033964593171),(1953,67077122302031),(1958,463926292795170823),(1960,454917442997755909),(1969,62128782958640),(1972,9335178535360133824705),(1976,68726724976693),(1987,563017031214809165),(1988,222105711403052),(1990,141304223629408),(1997,56631426015279),(2002,391835709247488007),(2003,319781964573900807),(2029,68725315878991),(2036,8389255239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2693899 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x5c401a80ed1d05 0x176002803d0a1a 0x14340b884110069 0xe1c002803d00ba) (w 0x2d2c28040358012 0x18e26b809080bb 0x127c24c86a901a9 0x1a5c5d486c706e6)) (q (w 0x24607288630596 0x19fc04683590151 0x247448c80f90ca6 0x7440f180631226) (w 0x6b457f89a50122 0x143401a803d000a 0x2a407c8a3480c7 0x194c33f893307b6))) (q (q (w 0x78c30480210582 0x2440e8894703b6 0x240d68aff008a 0xd401e800500c6) (w 0xd6400f8ac2800b 0x36c1ec401f81f2 0x201c3d9885907f2 0x7e07c801f0ffe)) (q (w 0x10c70686a107fd 0x205c406881f10c6 0xf625c894c806b 0xa9c0a6803916f1) (w 0x91201ac035193e 0x52c0a8808d024e 0x5401b801e8073 0x7e07c814b02a2)))) (q (q (q (w 0x241c38307122d 0x12c2002c921000a 0x18e29d82490186 0x308c0068071008d) (w 0x2465f28bbd008f 0x246c17180551229 0x5dc2308a7680ab 0x27e4eb896d145a)) (q (w 0x2340a587e902d5 0x14c2e58cbf00d6 0x1a7c2d28f87138a 0x5143a1809f150e) (w 0x16b4697405392fe 0x1d4400e8a6907aa 0xc2426684f3017e 0x244c31d8571025e))) (q (q (w 0x143a1897f00aa 0x14ac16a83ae803b 0x3e402a891280d7 0x5141d2401d803a) (w 0x31146b78ed2811b 0xc144258a8710d6 0x1d0c5798b0500e6 0x16ac4b6808d01ea)) (q (w 0x39340c740a995a2 0x802061c5ab1fd2 0x2a40618a5f04ee 0x390c4b68af3011a) (w 0x1d0c00e85ab15a2 0x760028237000a 0x35c2052c4c30149 0xd0401a40a985be))))) (q (q (q (q (w 0x247401089190be6 0x1d0c4bf814500a6 0x53a01ac005003a 0x18bc2e580410076) (w 0x7bc7698a8702b6 0x32fc33488070f72 0x2c147c3886f197a 0x1d0c34b876d1642)) (q (w 0x10fc33a81e88077 0x2a1c4108a7b145a 0x24642f983410086 0xd42020c7431e86) (w 0xd8402084f90ae6 0xec48e80211232 0x3d0c01a80f501de 0x1394002801d0e86))) (q (q (w 0xc2405f87a2806b 0x244c31d8571025e 0x3d0c208897f00a6 0x7401a80050e86) (w 0x293a01ac005046e 0x1ee421f80c10ad6 0x2bcc04680f50842 0x16ac11b80d912da)) (q (w 0x1d0c0678f4315a2 0x1062b983be8077 0x1400e803b0069 0xd61268368803b) (w 0x14545f782fb1e7d 0x154489801f002a 0x1d0c0a58151006e 0x5c1844037800a)))) (q (q (q (w 0x16cc23a86c5017a 0x6cc4e282951a92 0x1fec626869f0136 0x1fa44008817112e) (w 0x53409687e70fde 0xc00080fb002a 0x60a2897f0e86 0x11bc14386b10721)) (q (w 0x275c4e28639011a 0x25fc2b6817d0aea 0xe35a81f1028a 0x1b74279866f012d) (w 0x40f8800314ee 0x144bf80551226 0x2512000c037003a 0x2ec48a400380be))) (q (q (w 0x74000891d0006 0x25140ba89388003 0x2e00582208007 0x24d200ac4cb1245) (w 0x5e4a78941026e 0x102429784810069 0x111a01ac17509c6 0x12ac09e810706ba)) (q (w 0x6ec2c8853b091e 0xb8c01a8933006f 0x3e400e80170006 0x7ba000c00101da) (w 0xc5c40087ef007e 0xffc377885f10ca 0x2347f482a71f36 0x19a43b6897f0592)))))) (q (q (q (q (q (w 0xbd2001c69710de 0x5d400a401782b2 0x1e9c4884015922e 0x7c0d389171a8e) (w 0x271414885a31666 0x541af86a313ae 0x247448a897f028a 0x5d401e40038006)) (q (w 0x21bc3348411122a 0x1400e80030d2e 0x5448a401f8002 0xc07c801f123a) (w 0x600e80050002 0x199c0ed80d109b5 0x24286831914a2 0x11ec04083468007))) (q (q (w 0xb8c48c85910a76 0x246c0dc800306d6 0x4a409387b88007 0xb4401c80b5029a) (w 0x1ef445c88230d92 0x20744d8881f1036 0x19a45d381eb1dde 0x563a1814512fe)) (q (w 0x143400a800309b5 0x1c4bf81450172 0x1eac03140038012 0x245c00181bb09a6) (w 0x2428687550e5e 0x34c12440038d6a 0x1c48887a71226 0xdc44e985a3122e)))) (q (q (q (w 0xe001891d0012 0x244a00ac0d302a5 0x3b407c8917006e 0x740028003003f) (w 0x4c0f640038002 0xb247cd85110dde 0x16dc40184211042 0xe34334886b087e)) (q (w 0x33d4582886f1f0e 0x1d0c3b6820b0d2e 0x9ec49440138306 0xd648e8021002a) (w 0x24a43a886751915 0x136c0108015006a 0x25fc0a280b9122e 0x24743a180090a1a))) (q (q (w 0x4001801f0026 0x2492000c01d000a 0x1002001c92b0032 0x134423c85130252) (w 0xda009c43d0b5e 0x7400f401581da 0x12fc4e581168033 0x12ac04087ab0146)) (q (w 0xdc0dd810b00c6 0x96a00fc53b0b22 0x2edc18c86030256 0xdd43e1897f00b6) (w 0x1cbc00f8912806b 0xd400483b30eaa 0x245c00280010032 0x69c0314001803a))))) (q (q (q (q (w 0x251c3d582cb078a 0xdd425b89430042 0x243aa872f0766 0x251200cc53b02ea) (w 0x168c07e8b210c82 0x38542c888b702da 0x250c1f58a990e46 0x18c3d3891d0692)) (q (w 0x249429d8743038e 0x5d400280010032 0x25f4165884c8033 0xc6409581e3014e) (w 0x154c2ba897f053e 0x76489837501f2 0x24745e083651221 0x7e00080090e5e))) (q (q (w 0x3e1c51782b71ec5 0x1d0c34b8cf506be 0x246a01ac14512fe 0x7c401a89190016) (w 0x14bc2e2801f0d6a 0x164c07c801d122a 0x6600280010032 0x30403280610f71)) (q (w 0xe3c04288750462 0x245c52b891903c6 0x247401089150a56 0x1b0a00ec14506f2) (w 0xffc17d80db0592 0x172c43087b90296 0x27147c385a7197e 0x1a7c2d2806500c2)))) (q (q (q (w 0x25fc04f8a870466 0x1d0c0398805028a 0xde400e8917003f 0x207c0c48302803b) (w 0x78c1c783611da6 0x32ac43340359286 0x2a1c40f8675145a 0x78c1c781491da6)) (q (w 0xf61b089188073 0x14ac3a180391231 0xd448b803d0073 0x3d41bc891d0042) (w 0xc201ac01d01de 0x1d0c5828b9b018a 0xf6543809e8063 0x159c0ed86670195))) (q (q (w 0xfe27c8ed31ee2 0x1844e28f871e3d 0xfc01e82330d3e 0x2504018894307d6) (w 0x245a018c743160a 0x2c140188e390072 0x3b407a80ef006a 0x761bc8743003a)) (q (w 0x29d463f8a2d13f9 0x3b4c1818a871e86 0x1d0c0f1838f06c2 0x15c44bf83ce8063) (w 0x8dc018891301f2 0xd4208801e806b 0x400e8917046e 0x9ea00cc019000a))))))) (q (q (q (q (q (q (w 0x3b4c18180b90cea 0x12dc1c783610292 0xdd4099401d83c6 0x24740108918803f) (w 0x9b200ec53b003a 0x21c430387bf00ca 0x207c410881b0eda 0x3e9400f8145011a)) (q (w 0x312a01ac743160a 0x16942d880671f0e 0xd44e9818d0d3e 0x3e940a2801f0172) (w 0xd2400a8743160a 0x5629d85c5003a 0x767d2897f003d 0x1bc423c8fdb0421))) (q (q (w 0x7e07283890282 0x143401ac4db0011 0x16c46978fda8073 0x5600a8038807f) (w 0xd0c22b8577003d 0xdd45278ce10256 0x5400c401f8e86 0xc0a00ac0050002)) (q (w 0xe3c427867504f6 0x15fa01cc14512fe 0x10e004894d0042 0x10c568803b06e1) (w 0x7405c891d0072 0x1ee200ec97f028a 0x3b4c181881b1e9a 0x25340f1838f06c2)))) (q (q (q (w 0x254400f89350042 0x7e07780f501f2 0x3fc52f88610025 0x16ac01d80c315e6) (w 0x7c3a18ad11c86 0x1ae47d34013803a 0x3dc404c851902be 0xf406c8141028e)) (q (w 0x16ac0228eff011a 0x245c0ea8ad11c86 0x4c01f8743160a 0x40028019002a) (w 0x165f280468003 0x31b428f8cd9179d 0x6ec6e683a10b0a 0x12fc29785bb1b56))) (q (q (w 0x446c40138146 0x5bc09c80b08003 0x111c37a89d0802b 0x17042df8a1d141e) (w 0x135c03583af1216 0x3b402d40198a56 0x761ba8669033a 0x822005c52f0015)) (q (w 0x1e9c0ec401f8512 0x22417180788073 0x72c29b84bc8077 0x138c01d403d9376) (w 0x245c48a80011236 0xf601e80008077 0x246201fc53f1355 0x242868387003a))))) (q (q (q (q (w 0x10e0898000803b 0xb9c19f83ed03f9 0x448a82e30812 0x6d44c5847c808b) (w 0x293c2b38efb0226 0x14342a1838706ea 0xecc000872f008a 0x72c18740458012)) (q (w 0x14e0228910808f 0x1144df8089008d 0xd40298001027e 0x102450982b4806b) (w 0x73429b808905c6 0xd6000861f006a 0x301c1b08a7b149d 0x246c488811506ea))) (q (q (w 0xd400085ab1c86 0x70401f80e6806b 0x293c2a884bf0ace 0x244400e8375123a) (w 0x3c2a18035122e 0x26ec023400f8002 0x3e0008089001e 0x245400783870011)) (q (w 0x1e0038912801f 0x3e004800f09b5 0x10c0da81350ce5 0x3c00080090e5e) (w 0x2734243891c803b 0x111c08181af0036 0x29b433988d500da 0x248409a81b5041a)))) (q (q (q (w 0x3c04485370e5e 0x244a01ac0010012 0x244400e80351176 0x125c16789f0803b) (w 0x9642f388c31f1a 0x7042dd82c703ae 0x14cc286803b0fbe 0x2484000800f122e)) (q (w 0x2d0c4944035803a 0x24b437a87011446 0x384455800d083e 0x2c42418b0d1c5a) (w 0x36ac163867303ae 0x4d429980090e5e 0x1f7c1fb85bb0382 0xd449389310002))) (q (q (w 0x3c286801d0076 0x159c0da8334806b 0xdd448b8a4f0a66 0x5a01dc00f0002) (w 0x66c49340178b76 0xd400e80010076 0x19cc000401d801e 0x3a01ac0090e5e)) (q (w 0x2007c01d007a 0x243978225063e 0x6d401a401d801e 0x3400081310206) (w 0x400e807f00ea 0x13b400ec0010a6e 0x8aa01ac001041a 0x106c0d086370792)))))) (q (q (q (q (q (w 0x147c006831b02f2 0x1c042df8a2313b2 0x194c15a84470dea 0x4d429b800f02c2) (w 0x4106801d037e 0xd401889208077 0x1ad400e83b31232 0xd648b800f0076)) (q (w 0x23545368a33004d 0x4d429b800f0732 0x4106801d037e 0x1c7c02e40278e3a) (w 0x3c26b81151976 0xee000820d0a6e 0xf7c599869b003d 0x246453a85f304ca))) (q (q (w 0x248401d8913004e 0x247434b800f0766 0x54006401f803a 0x168c46a89d9098a) (w 0x247448d801f19ea 0x6fc09a8537006a 0x136200ac01d0002 0x244c27785671ed2)) (q (w 0x57421780ed122e 0xd3c37d84c912ee 0x10247408ca7056a 0x14dc00a872d1aea) (w 0x7400081bf026a 0x5400b87de802b 0x40df81350a6e 0x6d40754015803a)))) (q (q (q (w 0x89400085430086 0x5e004800f0e5e 0x760048015070d 0x448b80310229) (w 0x7400b83b3001e 0x247400b80010072 0x7e08a8000802f 0x400f89db0691)) (q (w 0x3c00e801709ca 0x600a800909b6 0x42e287b1188d 0x41cf89668013) (w 0x263978008801f 0x47200ac2ed018d 0x9fc13040178002 0x192c38883f4803b))) (q (q (w 0x7e000811f073e 0x3a013c5fb05c9 0x272018c59d027a 0x3c00287110a8a) (w 0x131c1e58e4f0316 0x311c1b381b90ffa 0x17842ce8425023e 0x24000839907d6)) (q (w 0x59a004c9210042 0x244a080cd0002 0x247c4908011002e 0x408f80308013) (w 0x3c05b8502802f 0x167408f839f1416 0x167408f813d0002 0x248400485410002))))) (q (q (q (q (w 0x3e1c582608013 0x52018c6450c29 0x166c34840158002 0x1d5408f81ff1d7a) (w 0x1584000870f0012 0xd61f582df0152 0x184c5328af71559 0x1d542f083eb0c82)) (q (w 0x408f85f70012 0x408f88a48073 0x7e401080348077 0x344c27540358002) (w 0x34cc086852b0ace 0x245c00089150012 0x2c9c01c403d804e 0x39046cd891b17fa))) (q (q (w 0x8448e80090b56 0x247401480011222 0xd400080090042 0xec0138917007a) (w 0x42c8810e8013 0x37f41eb40218e06 0x1c1c1cf80010bc2 0x29da013c67f176a)) (q (w 0xa6000822f0a36 0x2bea01ac0010759 0xd448a40398222 0x402b403b91b2) (w 0x143400484da807b 0x1f4018403b8076 0x7e412885e104ea 0xec48f40318002)))) (q (q (q (w 0xaa40fc80268077 0x244c26c80278002 0x9c490403f8012 0x24489803f0052) (w 0x9e00082a903f2 0x244c01fc4550ba1 0x20c468d84f08087 0x2e040768033175e)) (q (w 0x117c3a0876f02ca 0xe7c33f89ed0f02 0x17ec2b384d90ade 0x244898a7d0bc2) (w 0xf5422440458002 0x248410b87e10202 0x16b453e8c7515fe 0x28ca023c1ad0ba6))) (q (q (w 0x1c4422f800d0276 0xc8418683250406 0x1934023867f073e 0x168c2d6839501da) (w 0x31d402285d30bae 0x9c17b8913122a 0xecc2f085fb0d6a 0xec021813f035a)) (q (w 0x14a2013c0010012 0x1a2408d84470b82 0xef450c86930dfe 0x1934536839f0bca) (w 0xa8400740458002 0x2dfc055848902fe 0x2540db8c6d17ca 0x17845368a330b3e)))))))) (q (q (q (q (q (q (q (w 0x3e000808703f2 0x242b3804509b1 0x3c34940458b8a 0xfcc64c80ed06d6) (w 0x16b465e88c31242 0x174c11180290b46 0x1ec40fc82df008a 0x2ec42e289150766)) (q (w 0x10c0138913123a 0x401d81ad0012 0xa65a2891a801f 0xef41cd821f0cce) (w 0x159c26c804501ba 0xbdc48e85c50012 0x116000803b027e 0x16b43c5804913e5))) (q (q (w 0x3c941d380450ba6 0x2bfc5d482cb06d6 0x247453e8bb1001e 0x9c3d88913122a) (w 0x17141d981ad0086 0xe0a007c0090076 0x2e042e985d70b4e 0x230c32680a4804f)) (q (w 0x9c0c381ab122a 0x1d0c5278a7704de 0xec2fd892109b2 0x244c00789110d6a) (w 0x244425a80010012 0xbb414e4027801e 0x422540458002 0x29b43268004808f)))) (q (q (q (w 0x70c0238bbd0002 0x944018801c800b 0x152419180770602 0xb7c0fc85e1164e) (w 0x3c488800105da 0x299c63a8bf08063 0x1260d588f714ae 0xd2c11c876d0739)) (q (w 0x19bc65e883f06f6 0x293c53b84eb052e 0x1449084d90e86 0x245400789110bf6) (w 0xc400380491186 0x244898027123a 0x3e48f80010076 0x1c043ab898b0071))) (q (q (w 0x195c2a68a530c1e 0x306a013c001001e 0x1d5c00689d91b4e 0xc600085e10d02) (w 0x12a2013c02711b1 0x3c0048921117e 0x34d476f89148073 0x1d5426c800f05e2)) (q (w 0x230a01dc0010012 0x1b4c2ab843700f6 0xfbc194861706d6 0x287400682030236) (w 0x1934018870f0e1a 0x12cc39586510bc2 0xec000800f0a6a 0x13c01c8911035a))))) (q (q (q (q (w 0x2452018c027001e 0x244c4888031007e 0x3c0138009009e 0x14e468b4027923a) (w 0xe605089148063 0xe201dc0711631 0x34d401fc9151c82 0x9448d802705e2)) (q (w 0x400780091226 0x3c4b78dd48093 0x32029c0270092 0x129401188c3199e) (w 0xe43268053092e 0x12416580091226 0x2484071802712de 0x8e000800f0cae))) (q (q (w 0x2452024c3370019 0x17143d78e410966 0x246c1d980270d6a 0x8c3aa800f004a) (w 0x14e0008b268047 0x34d4012803f1235 0x2c1c01380091226 0x400780231222)) (q (w 0x8e0008322801f 0xc92013c0010bb1 0x4583403f8002 0x15e000832880ab) (w 0x47a02dc0010641 0x4546405d8002 0x18600085da80bf 0x1782031c0010bb9)))) (q (q (q (w 0x418040658002 0x1b6000820280d7 0xa92038c00114a9 0x431f40738002) (w 0x1e6000864c80eb 0x2e7203dc0010cd9 0x45ef407d8002 0x216000868280ff)) (q (w 0x64a043c001011d 0x4368408d8002 0x2560008720811f 0xc3204bc0010e4d) (w 0x43ae40998002 0x22e000808a8137 0xe4a04ec0010f9d 0x4666409f8002))) (q (q (w 0x2a600084ea814f 0x43a055c00104e5 0x421240b18002 0x2de0008108816b) (w 0x44205cc00114a5 0x408c40bb8002 0x2fe00086ca817b 0x1be2060c00105b9)) (q (w 0x444040c38002 0x31e00082f0818b 0x2842017c001005d 0x417640cb8002) (w 0x33e00081f6819b 0x7ca068c0010309 0x41e840d38002 0x36e000828481ab)))))) (q (q (q (q (q (w 0x130202cc00100b1 0x402540dd8002 0x12e58e81048003 0x342c28c6d19b1) (w 0x14bc6d583a10cca 0x1e42dd8653097e 0x3c48b891d0376 0x6ec2f5828081bf)) (q (w 0x6ec3d082aa81c3 0xfa071c91d122e 0x38c48f40e580a6 0x3c00480df09b6) (w 0x38e035826081bf 0x1c4422e835d05e9 0x2fc03680570e16 0x71c0328053018a))) (q (q (w 0x15e2978dab0b76 0x7ea032c0730301 0x36ac06280bf060e 0x3c48b80df0d6a) (w 0x1eac17580e080db 0x125c183872f0a5e 0x1a5c48b86b51baa 0x5cc02440738766)) (q (w 0x36ac039891f0e56 0x1b429782cb0b76 0x245c005891b0d2e 0x2e06f86b5001e) (w 0x245c00580571221 0x82c0b4400b801e 0xe9c542897d0ebe 0x1d0c026876d0752)))) (q (q (q (w 0x2454012891b0072 0x2c26d891f1226 0x38ca024c0df0012 0x12448887a500aa) (w 0x245c00584db123e 0x322004c009001e 0x2e26180790076 0x12a007c0191225)) (q (w 0x3c48a4049836a 0x12e00c8934801f 0x29a026c03511b1 0x3dc07884e9100e) (w 0x17cc0c880e90de6 0x31aa02bc009010e 0x15c52f406d8ade 0x1d2c1a682391956))) (q (q (w 0x2c46182b900fe 0x1b448e8a7d1242 0x6b41b68c731232 0x2e0048f250562) (w 0x2ba41b78cab07f5 0x3c94639800b0e86 0x6b448c806d14fa 0x2b1441c400b8012)) (q (w 0x21c2f9819101d2 0x15e004806d14fa 0xed416280d704d1 0x1ce1d383a9035a) (w 0x10c43678a330135 0xf6c6ad8293163e 0x98c78b826b0be2 0x230c039881900fe))))) (q (q (q (q (w 0x24644908a6d015e 0xea403c80810146 0x1ce0048409074e 0x15c405489d50c41) (w 0x246c0e680730e86 0x29f4036800b00ae 0x21c48c891d035a 0x16b44ba400b8012)) (q (w 0x134005891680db 0x285c032400b801e 0x156c3e282d707d2 0x3405f80cf0126) (w 0x1e401d81b700de 0x6c02b88c31236 0x2404381ad1232 0x3c026800b122e))) (q (q (w 0x3682005c9151222 0x9fc007c0530372 0x34c01f806b04c2 0x33402e801500a6) (w 0x3340f2401b80c6 0x69406982468077 0x1e7406a404d819a 0x16a02bc399051e)) (q (w 0xea02dc00d019e 0x237201dc0770432 0x3a00dc02f0036 0x81406987a9051e) (w 0x2d402980cd002a 0x2b141414065819a 0x2a037c5f31686 0x25c06d407380ca)))) (q (q (q (w 0x168c11d8c9303b6 0x88c6cd806d094a 0x1ec04888c70356 0x11c0dc8399126e) (w 0x24ec49f8a6d00f2 0x2fc02d406d8012 0x8143ce806c80ef 0x1cc49f8399019a)) (q (w 0x16a00dc00b0036 0x28c000405b813a 0x9740698027001a 0xa3c0668079001e) (w 0x2c00d8755008a 0x18c02e80e48003 0x40328934801b 0x6446e40018016))) (q (q (w 0x4005802f010e 0x3a000c04b0012 0x1ea414780a300b2 0x33403c82710102) (w 0x13400e824e801f 0x11c0408077043a 0xb8c1cc80cd00f2 0x1a1c3f680228033)) (q (w 0x1e7402b899b01a6 0x6e1cc8061019a 0x1ba00ec3b30079 0x246c01981ab0942) (w 0x1400c80771186 0xe6400e80cd00f2 0x2448c801b123a 0x245c0058001001e))))))) (q (q (q (q (q (q (w 0xecc043803c8003 0x2c00089170012 0xec1304001922a 0x3402d80d300d6) (w 0x33402e801500a6 0x1cac29a80dc800b 0xc2005c001122a 0x1c446c80bb036a)) (q (w 0x2400580870002 0x232000c915122e 0xb8424a805901c6 0x170c48f400b8112) (w 0x2448c400d8002 0x29ec43d8470801f 0x1a845658af31f12 0x17cc4b689c5074e))) (q (q (w 0x3c00ac7430b56 0x32c005891a8033 0x6446c8007123a 0x4006891f1222) (w 0x544ea8c348017 0x16ac4888919035a 0x400580090e86 0x2d4490400b801a)) (q (w 0xe4489800b018e 0xaa00cc0010a1a 0xb64507861d095a 0x17404680b100ea) (w 0x58c38187050012 0x67c063805f0a82 0x64005891d0eaa 0x23642a680488033)))) (q (q (q (w 0x406380430037 0x2e00580191222 0x5c00f8687040d 0x150c00bc009080a) (w 0x23a4000801112c2 0x400589210022 0x189c0ef807c8033 0x28b475b81f50a26)) (q (w 0x7e2f985ab09a2 0x8e0d680a10479 0x3fc5518b650f71 0x8c3a48eb7003e) (w 0x301c0c78e6f1d7e 0x256c57f833301b2 0x7e00481ad0b56 0x400f8011123d))) (q (q (w 0x24bc0088930803f 0x2c0008019003e 0x442e1893c8023 0x2b62008c0010142) (w 0x2754109848d00a2 0x246446c89db002a 0x18c27287430b56 0x20a00ac00900ba)) (q (w 0x1d0c5798ad10fc2 0x5400040198b56 0x200ac0111222 0x3d4200cc1ad0032) (w 0x295c1d885f31d32 0x319c21f8a5f00ce 0x36419985d5031e 0x64488401f8b56))))) (q (q (q (q (w 0x46008800b002a 0x4448f80070001 0x2400b808a8023 0x4400589210a82) (w 0x2e404c8af4802b 0x9e40428206802f 0x2bd404a80170e06 0x2405e80b90a82)) (q (w 0x440058cdf11b2 0x208402085d28017 0x111c237896d074e 0x174524821313aa) (w 0x6b44e987431232 0x17c2a080090b56 0x54008800b0002 0x1434308400b9222))) (q (q (w 0x44038801a802b 0x4402180008023 0x2472005c9110016 0x230a002c00b000a) (w 0x7c06881ab014a 0x247448c80530372 0x2ac2b3856b0012 0x390c568896d15e6)) (q (w 0x1d0c27283b30b56 0x2c006801d000a 0x5400040058002 0x14003891e8023) (w 0x16005804f0002 0x3bbc62286bb047d 0x3c33487430b56 0x1e00680050002)))) (q (q (q (w 0x1435a808b1241 0x1c19d8009000e 0x39040088001000a 0x9448d8001000a) (w 0xda000c917000e 0x160c000400580ba 0x1c01a84da800f 0x30c48e400791b2)) (q (w 0x23a2005c001123e 0x245400588e70182 0x2482003c001000e 0x2005c001055a) (w 0x117401f400d8026 0x293c636836b015a 0x37341d085670b0a 0x16ec6d581bb017e))) (q (q (w 0x14bc1d9872f05ee 0x3409f8001097e 0x1e488800b000e 0x245400384cb0001) (w 0x6ec1954007923a 0x1c00085bb123e 0x25243d080b28017 0x2474000800b000e)) (q (w 0x160028000800f 0x1c005c50d09b6 0x84470400d923e 0x4006853d0f42) (w 0x1bfc04789208023 0x17c3d0865d0e6a 0x4e00680010a8e 0x119450a8ded1a7d)))))) (q (q (q (q (w 0x1d541988441005a 0x151c25f865d0026 0x1e8401280070a1a 0x240088001001a) (w 0xc1c0004007923a 0xd8c489400d9242 0x1a7c1b7837702ea 0x29fc4378a511dde)) (q (w 0x1c35a80011232 0x245400680090e86 0x2484066809e801b 0x3400140119222) (w 0x3400840038002 0xacc49040118002 0x1c00881951222 0x46000800d001e))) (q (q (w 0x248448d80f30001 0x4600689150022 0x1c34b8885001d 0x1da001c0030022) (w 0x36ac066805300f2 0x2442001c0030002 0x12bc000400d801a 0x654000891b03a6)) (q (w 0x445d385670cd2 0xc007800d000e 0x2e0058003922a 0x2dc58b400d923e) (w 0x118c66d808108ce 0xd7470a842d086a 0xa8c06e86ff0e06 0x2d0c1fb81bb153a)))) (q (q (w 0x42e289191236 0x140068025000e 0xb2c01440118012 0x1448980a10cd2) (w 0x4400780070006 0x1a2002c00d004a 0x1543d2891b068a 0x247c4888919004a)) (w 0x1c00085c5000a 0x4800b0006 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h27 h28 h44 h52 h58 h59 h63 h64 h78 h91 h100 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u79 := (R (R (R Z3965 u15 15) u27 27) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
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
  have good : Claims4 f s2693899 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R u1 Z3 1),(R u1 Z3 1)⟩,Z928,(R (R Z1788 u33 33) u36 36),Z2551⟩,⟨⟨(R u100 Z183 100),Z3701,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1111 85),(R Z1983 u167 167),Z2791⟩,⟨⟨(R Z484 u14 14),Z4035,(R Z484 u14 14),(R Z484 u14 14)⟩,(R u121 Z1268 121),Z2164,(R u121 Z2936 121)⟩,⟨(R u78 Z718 78),(R Z1525 u14 14),Z2356,Z3209⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3525,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z983 u81 81) u91 91),(R u100 Z1855 100),Z2606⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3810,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1159 85),Z2026,(R u63 Z2823 63)⟩,⟨⟨Z505,(R (R Z4063 u27 27) u91 91),Z505,Z505⟩,Z1335,Z2219,(R u121 Z2979 121)⟩,⟨(R u79 Z773 79),(R u78 Z1546 78),Z2376,Z3307⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3604,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1029,(R u101 Z1889 101),(R u100 Z2676 100)⟩,⟨⟨Z400,Z3901,Z400,Z400⟩,Z1194,(R u100 Z2055 100),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z566,Z4124,Z566,Z566⟩,(R Z1441 u91 91),(R u100 Z2263 100),Z3105⟩,⟨(R u79 Z810 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u79 Z2426 79),Z3326⟩⟩,⟨⟨⟨Z149,Z3645,Z149,Z149⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1934 101),(R u100 Z2692 100)⟩,⟨⟨(R u65 Z437 65),Z3931,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1219,(R u121 Z2109 121),Z2909⟩,⟨⟨Z615,Z4162,Z615,Z615⟩,(R u85 Z1482 85),(R u101 Z2317 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z897,(R (R Z1734 u33 33) u36 36),Z2475,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z934 u81 81),(R u100 Z1799 100),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u100 Z187 100),Z3745,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1130 21),(R u101 Z1988 101),Z2796⟩,⟨⟨(R u78 Z491 78),Z4043,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1288,Z2168,(R u121 Z2940 121)⟩,⟨(R u78 Z722 78),Z1530,(R u78 Z2362 78),(R u63 Z3227 63)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3550,(R u65 Z68 65),(R u65 Z68 65)⟩,Z992,(R u100 Z1860 100),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u79 Z334 79),Z3817,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1169 85),(R Z2034 u36 36),Z2839⟩,⟨⟨Z521,Z4071,Z521,Z521⟩,Z1339,Z2250,(R u121 Z3027 121)⟩,⟨Z794,(R u63 Z1562 63),Z2387,(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3610,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1037,Z1905,Z2680⟩,⟨⟨Z404,Z3908,Z404,Z404⟩,Z1199,Z2064,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z586 u28 28) u140 140),Z4130,(R (R Z586 u28 28) u140 140),(R (R Z586 u28 28) u140 140)⟩,(R Z1445 u91 91),(R u100 Z2267 100),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u78 Z814 78),Z1639,Z2439,Z3352⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3663,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1080 21),(R u101 Z1939 101),Z2764⟩,⟨⟨(R u65 Z450 65),Z3937,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1223,Z2126,(R u57 Z2924 57)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1496,Z2330,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z901,(R u100 Z1751 100),Z2484,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3503,(R u1 Z37 1),(R u1 Z37 1)⟩,Z946,Z1809,Z2586⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z3752,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u21 Z1140 21),(R u101 Z1998 101),(R Z2803 u117 117)⟩,⟨⟨(R u78 Z497 78),(R (R Z4050 u27 27) u91 91),(R u78 Z497 78),(R u78 Z497 78)⟩,Z1305,Z2188,(R u121 Z2944 121)⟩,⟨(R u79 Z754 79),(R u78 Z1538 78),(R u78 Z2368 78),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨Z87,Z3559,Z87,Z87⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u100 Z1867 100),Z2641⟩,⟨⟨(R Z349 u69 69),Z3823,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1182,Z2045,(R (R Z2856 u117 117) u127 127)⟩,⟨⟨Z542,Z4077,Z542,Z542⟩,Z1433,Z2255,Z3096⟩,⟨(R (R Z799 u14 14) u15 15),(R (R Z1601 u91 91) u127 127),(R u63 Z2399 63),(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1041,(R u37 Z1910 37),Z2684⟩,⟨⟨(R u1 Z411 1),Z3914,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1203,(R u57 Z2076 57),Z2896⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4137,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,(R u21 Z1456 21),Z2276,(R u121 Z3150 121)⟩,⟨(R u78 Z818 78),Z1654,(R (R Z2457 u44 44) u176 176),Z3373⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3670,(R u100 Z174 100),(R u100 Z174 100)⟩,(R Z1102 u150 150),(R u37 Z1959 37),Z2768⟩,⟨⟨Z463,Z4019,Z463,Z463⟩,Z1227,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨(R u79 (R u78 Z647 78) 79),Z1507,Z2341,Z3193⟩,⟨(R Z908 u17 17),Z1755,Z2488,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3519,(R u1 Z43 1),(R u1 Z43 1)⟩,Z968,(R u100 Z1847 100),Z2591⟩,⟨⟨(R u78 Z290 78),Z3765,(R u78 Z290 78),(R u78 Z290 78)⟩,(R Z1154 u151 151),Z2019,Z2812⟩,⟨⟨Z501,(R (R Z4057 u27 27) u91 91),Z501,Z501⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2975 121)⟩,⟨(R u79 Z766 79),(R u78 Z1542 78),Z2372,Z3303⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3599,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1020,(R u37 Z1873 37),Z2645⟩,⟨⟨(R Z374 u136 136),Z3866,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1190,(R u100 Z2050 100),Z2863⟩,⟨⟨(R u79 Z551 79),Z4117,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1437,Z2259,Z3101⟩,⟨(R u79 (R u78 Z806 78) 79),Z1614,Z2413,Z3321⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1914 37),Z2688⟩,⟨⟨(R u1 Z420 1),(R (R Z3924 u27 27) u91 91),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1215,(R u121 Z2096 121),Z2903⟩,⟨⟨Z607,Z4144,Z607,Z607⟩,(R u21 Z1464 21),(R u37 Z2287 37),Z3167⟩,⟨Z822,Z1658,Z2464,Z3382⟩⟩,⟨⟨⟨Z178,Z3692,Z178,Z178⟩,(R u85 Z1107 85),(R u37 Z1970 37),(R Z2776 u53 53)⟩,⟨⟨Z475,Z4027,Z475,Z475⟩,(R u57 Z1242 57),Z2152,(R u121 Z2932 121)⟩,⟨(R u79 Z657 79),Z1518,(R Z2352 u14 14),Z3205⟩,⟨Z924,Z1782,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,(R u1 Z5 1),(R u1 Z5 1)⟩,Z929,(R u100 Z1796 100),Z2560⟩,⟨⟨Z184,Z3703,Z184,Z184⟩,(R u85 Z1112 85),(R u101 Z1985 101),Z2792⟩,⟨⟨(R u78 Z486 78),Z4039,(R u78 Z486 78),(R u78 Z486 78)⟩,(R u121 Z1271 121),Z2165,(R u121 Z2937 121)⟩,⟨(R u78 Z719 78),(R Z1526 u14 14),Z2358,Z3210⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3545,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z988 u81 81) u91 91),(R u100 Z1857 100),Z2607⟩,⟨⟨(R u79 Z331 79),Z3811,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1166 85),Z2027,(R u63 Z2824 63)⟩,⟨⟨Z509,Z4068,Z509,Z509⟩,Z1336,Z2220,(R u121 Z2980 121)⟩,⟨(R u79 Z774 79),Z1548,Z2382,Z3308⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3606,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1030,(R u101 Z1891 101),Z2677⟩,⟨⟨Z401,(R (R Z3902 u27 27) u91 91),Z401,Z401⟩,Z1195,(R u100 Z2056 100),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨Z567,Z4125,Z567,Z567⟩,(R Z1442 u91 91),(R u100 Z2264 100),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u79 Z811 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2429 u127 127),Z3327⟩⟩,⟨⟨⟨Z152,Z3649,Z152,Z152⟩,Z1076,(R u101 Z1936 101),(R u100 Z2693 100)⟩,⟨⟨(R u65 Z440 65),Z3932,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1220,(R Z2112 u97 97),Z2910⟩,⟨⟨Z616,Z4163,Z616,Z616⟩,(R u85 Z1487 85),(R u101 Z2320 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z898,(R (R Z1735 u33 33) u36 36),Z2480,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R u65 Z21 65),(R u65 Z21 65)⟩,Z936,(R u100 Z1800 100),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z247,Z3746,Z247,Z247⟩,(R u21 Z1131 21),(R u101 Z1995 101),Z2797⟩,⟨⟨(R u78 Z492 78),Z4046,(R u78 Z492 78),(R u78 Z492 78)⟩,Z1293,Z2169,(R u121 Z2941 121)⟩,⟨(R u78 Z723 78),(R u78 Z1532 78),(R u78 Z2365 78),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3551,(R u65 Z69 65),(R u65 Z69 65)⟩,Z995,(R u100 Z1862 100),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u79 Z335 79),Z3818,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1170 85),(R u100 Z2042 100),Z2842⟩,⟨⟨(R (R Z533 u15 15) u27 27),Z4072,(R (R Z533 u15 15) u27 27),(R (R Z533 u15 15) u27 27)⟩,Z1340,(R u100 Z2251 100),(R u121 Z3028 121)⟩,⟨Z795,(R (R Z1574 u15 15) u27 27),(R u63 Z2388 63),(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3611,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,(R u37 Z1906 37),(R u100 Z2681 100)⟩,⟨⟨Z405,Z3909,Z405,Z405⟩,Z1200,(R u57 Z2067 57),Z2887⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4131,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,(R u21 Z1449 21),Z2268,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u78 Z815 78),Z1650,Z2444,Z3353⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3665,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1081 21),(R u101 Z1941 101),Z2765⟩,⟨⟨Z455,Z3938,Z455,Z455⟩,Z1224,Z2135,(R u57 Z2925 57)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1500,Z2332,Z3186⟩,⟨Z903,(R u100 Z1752 100),Z2485,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3505,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z957 u17 17) u27 27),Z1811,Z2588⟩,⟨⟨(R u78 Z284 78),Z3755,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u21 Z1142 21),(R u101 Z2000 101),(R Z2804 u117 117)⟩,⟨⟨(R u78 Z498 78),(R (R Z4054 u27 27) u91 91),(R u78 Z498 78),(R u78 Z498 78)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2945 121)⟩,⟨(R u79 Z757 79),Z1539,Z2369,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨Z88,Z3560,Z88,Z88⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u100 Z1868 100),Z2642⟩,⟨⟨Z353,Z3824,Z353,Z353⟩,Z1187,Z2047,(R (R Z2858 u117 117) u127 127)⟩,⟨⟨(R u79 Z543 79),Z4114,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1434,Z2256,Z3097⟩,⟨(R (R Z801 u14 14) u15 15),Z1606,(R Z2404 u15 15),Z3317⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1044 21),(R u37 Z1911 37),(R u100 Z2685 100)⟩,⟨⟨(R u1 Z414 1),Z3916,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1206,(R u57 Z2080 57),Z2899⟩,⟨⟨Z599,Z4138,Z599,Z599⟩,(R u21 Z1458 21),(R u37 Z2278 37),(R (R Z3155 u117 117) u127 127)⟩,⟨(R u78 Z819 78),Z1655,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3376⟩⟩,⟨⟨⟨Z175,Z3689,Z175,Z175⟩,(R u85 Z1103 85),(R u37 Z1960 37),Z2769⟩,⟨⟨Z469,Z4024,Z469,Z469⟩,Z1228,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u79 (R u78 Z648 78) 79),Z1511,Z2343,Z3198⟩,⟨Z920,Z1758,(R u57 Z2490 57),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3521,(R u1 Z44 1),(R u1 Z44 1)⟩,Z969,(R u100 Z1848 100),Z2592⟩,⟨⟨(R u78 Z291 78),Z3769,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u85 Z1156 85),Z2020,Z2813⟩,⟨⟨(R u78 Z502 78),(R (R Z4058 u27 27) u91 91),(R u78 Z502 78),(R u78 Z502 78)⟩,Z1325,(R (R Z2196 u59 59) u171 171),(R u121 Z2976 121)⟩,⟨(R u79 Z770 79),(R u78 Z1543 78),(R u78 Z2373 78),Z3304⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3601,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1023,(R u37 Z1875 37),Z2646⟩,⟨⟨(R Z375 u136 136),Z3868,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1191,Z2051,Z2869⟩,⟨⟨(R u79 Z556 79),Z4120,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1438,(R u100 Z2260 100),Z3102⟩,⟨(R u79 (R u78 Z807 78) 79),Z1620,(R u79 Z2415 79),Z3322⟩⟩,⟨⟨⟨Z139,Z3641,Z139,Z139⟩,(R u85 Z1060 85),(R Z1931 u166 166),(R u100 Z2689 100)⟩,⟨⟨(R u1 Z421 1),Z3925,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1216,(R u121 Z2100 121),Z2906⟩,⟨⟨Z612,Z4146,Z612,Z612⟩,(R Z1470 u157 157),(R u37 Z2290 37),Z3168⟩,⟨Z883,Z1712,Z2469,Z3384⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3694,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1108 85),(R u37 Z1971 37),(R Z2777 u53 53)⟩,⟨⟨Z479,Z4030,Z479,Z479⟩,(R u57 Z1245 57),Z2154,(R u121 Z2933 121)⟩,⟨(R u78 Z702 78),(R Z1521 u14 14),(R Z2353 u14 14),Z3206⟩,⟨Z925,Z1785,Z2541,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3493,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z930 u81 81),(R u100 Z1797 100),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u100 Z185 100),Z3742,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1128,(R u101 Z1986 101),Z2793⟩,⟨⟨Z488,Z4041,Z488,Z488⟩,(R u121 Z1280 121),Z2166,(R u121 Z2938 121)⟩,⟨(R u78 Z720 78),Z1527,(R u78 Z2359 78),(R u63 Z3225 63)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3546,(R u65 Z65 65),(R u65 Z65 65)⟩,Z989,(R u100 Z1858 100),Z2610⟩,⟨⟨Z332,Z3814,Z332,Z332⟩,(R u85 Z1167 85),Z2031,(R Z2829 u53 53)⟩,⟨⟨Z512,Z4069,Z512,Z512⟩,Z1337,Z2221,(R u121 Z2981 121)⟩,⟨(R u79 Z775 79),Z1553,Z2383,Z3309⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3608,(R Z113 u131 131),(R Z113 u131 131)⟩,Z1032,(R u101 Z1895 101),Z2678⟩,⟨⟨Z402,Z3903,Z402,Z402⟩,Z1196,Z2057,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z570,Z4126,Z570,Z570⟩,(R Z1443 u91 91),Z2265,(R u57 Z3111 57)⟩,⟨(R u79 Z812 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2435,Z3328⟩⟩,⟨⟨⟨Z155,Z3651,Z155,Z155⟩,(R u21 Z1077 21),(R u101 Z1937 101),Z2695⟩,⟨⟨(R u65 Z443 65),Z3933,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1221,Z2117,Z2911⟩,⟨Z617,(R u85 Z1490 85),Z2325,(R (R Z3182 u64 64) u190 190)⟩,⟨Z899,(R u100 Z1749 100),Z2482,Z3420⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3500,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z942,(R u100 Z1801 100),Z2579⟩,⟨⟨(R (R Z268 u5 5) u14 14),Z3747,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,(R u21 Z1132 21),(R u101 Z1996 101),Z2799⟩,⟨⟨Z495,Z4047,Z495,Z495⟩,Z1294,Z2170,(R u121 Z2942 121)⟩,⟨(R u79 Z751 79),(R u78 Z1536 78),Z2366,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3553,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1001,(R u100 Z1865 100),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u79 Z343 79),Z3820,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1171 85),(R u100 Z2043 100),Z2851⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z4075,(R (R Z538 u15 15) u27 27),(R (R Z538 u15 15) u27 27)⟩,Z1431,Z2252,(R u121 Z3039 121)⟩,⟨Z796,(R u79 Z1582 79),(R u63 Z2390 63),(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3612,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,(R u37 Z1907 37),Z2682⟩,⟨⟨Z406,Z3910,Z406,Z406⟩,Z1201,(R u57 Z2070 57),Z2888⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4133,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R u21 Z1452 21),(R u100 Z2269 100),(R u121 Z3137 121)⟩,⟨(R u78 Z816 78),Z1651,Z2450,Z3357⟩⟩,⟨⟨⟨Z172,Z3666,Z172,Z172⟩,(R u21 Z1083 21),Z1957,Z2766⟩,⟨⟨Z459,Z4017,Z459,Z459⟩,Z1225,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1501,Z2335,Z3187⟩,⟨(R Z904 u17 17),(R u100 Z1753 100),Z2486,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3506,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z958 u17 17) u27 27),(R Z1817 u97 97),Z2589⟩,⟨⟨(R u78 Z287 78),Z3756,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u21 Z1143 21),Z2009,Z2806⟩,⟨⟨Z499,(R (R Z4055 u27 27) u91 91),Z499,Z499⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2973 121)⟩,⟨(R u79 Z763 79),(R u78 Z1540 78),(R u78 Z2370 78),Z3301⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3561,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u100 Z1869 100),Z2643⟩,⟨⟨Z370,Z3825,Z370,Z370⟩,Z1188,(R u100 Z2048 100),Z2859⟩,⟨⟨(R u79 Z545 79),Z4115,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1435,(R u100 Z2257 100),Z3099⟩,⟨(R u79 (R u78 Z804 78) 79),Z1608,Z2409,Z3318⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1046 21),(R u37 Z1912 37),Z2686⟩,⟨⟨(R u1 Z415 1),Z3922,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1213,(R Z2086 u33 33),Z2900⟩,⟨⟨Z601,Z4139,Z601,Z601⟩,(R u21 Z1461 21),(R u37 Z2281 37),Z3158⟩,⟨Z820,Z1656,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3378⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3690,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1104 85),(R u37 Z1961 37),Z2770⟩,⟨⟨Z473,Z4025,Z473,Z473⟩,Z1231,Z2144,(R u121 Z2930 121)⟩,⟨(R u78 Z651 78),Z1513,Z2346,Z3199⟩,⟨Z922,(R Z1763 u97 97),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3522,(R u1 Z45 1),(R u1 Z45 1)⟩,Z972,(R u100 Z1849 100),Z2593⟩,⟨⟨(R Z296 u69 69),Z3773,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1157 85),Z2021,(R u63 Z2814 63)⟩,⟨⟨(R u78 Z503 78),(R (R Z4061 u27 27) u91 91),(R u78 Z503 78),(R u78 Z503 78)⟩,Z1328,Z2217,(R u121 Z2977 121)⟩,⟨(R u79 Z771 79),Z1544,(R u78 Z2374 78),Z3305⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3602,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1026,(R u37 Z1879 37),Z2674⟩,⟨⟨(R Z376 u136 136),Z3895,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1192,Z2053,Z2875⟩,⟨⟨(R Z562 u91 91),Z4121,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1439,Z2261,Z3103⟩,⟨(R u79 Z808 79),(R (R Z1627 u28 28) u160 160),(R u79 Z2417 79),Z3323⟩⟩,⟨⟨⟨Z141,Z3642,Z141,Z141⟩,(R u85 Z1062 85),(R u101 Z1932 101),(R u100 Z2690 100)⟩,⟨⟨(R Z429 u137 137),Z3929,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1217,(R u121 Z2102 121),Z2907⟩,⟨⟨Z613,Z4150,Z613,Z613⟩,(R u85 Z1475 85),(R Z2299 u173 173),Z3178⟩,⟨Z894,Z1729,Z2471,Z3412⟩⟩,⟨⟨⟨Z181,Z3696,Z181,Z181⟩,(R u85 Z1109 85),(R u37 Z1972 37),(R Z2778 u53 53)⟩,⟨⟨(R Z480 u14 14),Z4032,(R Z480 u14 14),(R Z480 u14 14)⟩,(R u57 Z1254 57),Z2156,(R u121 Z2934 121)⟩,⟨(R u78 Z703 78),(R Z1523 u14 14),(R Z2354 u14 14),Z3207⟩,⟨Z926,(R (R Z1786 u33 33) u36 36),Z2547,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3495,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z932 u81 81),(R u100 Z1798 100),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u100 Z186 100),Z3743,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1129,(R u101 Z1987 101),Z2794⟩,⟨⟨Z489,Z4042,Z489,Z489⟩,(R (R Z1282 u81 81) u91 91),Z2167,(R u121 Z2939 121)⟩,⟨(R u78 Z721 78),(R u78 Z1529 78),Z2361,(R u63 Z3226 63)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3548,(R u65 Z67 65),(R u65 Z67 65)⟩,Z990,(R u100 Z1859 100),Z2613⟩,⟨⟨Z333,Z3816,Z333,Z333⟩,(R u85 Z1168 85),(R Z2033 u36 36),Z2838⟩,⟨⟨Z516,Z4070,Z516,Z516⟩,Z1338,Z2222,(R u121 Z2982 121)⟩,⟨Z777,(R u63 Z1557 63),(R u63 Z2385 63),Z3310⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3609,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1036,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u100 Z2679 100)⟩,⟨⟨Z403,Z3907,Z403,Z403⟩,Z1197,Z2061,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z576,Z4129,Z576,Z576⟩,(R Z1444 u91 91),(R u100 Z2266 100),(R u57 Z3112 57)⟩,⟨(R u79 Z813 79),Z1637,Z2437,Z3351⟩⟩,⟨⟨⟨Z158,Z3661,Z158,Z158⟩,(R u21 Z1078 21),(R u101 Z1938 101),Z2753⟩,⟨⟨(R u65 Z449 65),Z3936,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1222,Z2124,(R u57 Z2923 57)⟩,⟨Z618,(R u85 Z1493 85),Z2329,(R (R Z3183 u58 58) u190 190)⟩,⟨Z900,(R u100 Z1750 100),Z2483,Z3424⟩⟩⟩,⟨⟨⟨⟨Z35,Z3501,Z35,Z35⟩,Z943,Z1808,Z2580⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z3749,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u21 Z1133 21),(R u101 Z1997 101),(R Z2802 u117 117)⟩,⟨⟨(R u78 Z496 78),Z4048,(R u78 Z496 78),(R u78 Z496 78)⟩,Z1296,Z2181,(R u121 Z2943 121)⟩,⟨(R u79 Z752 79),Z1537,Z2367,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3557,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u100 Z1866 100),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u79 Z346 79),Z3821,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1180,(R u100 Z2044 100),(R (R Z2853 u117 117) u127 127)⟩,⟨⟨(R u79 Z539 79),Z4076,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1432,(R u100 Z2254 100),Z3052⟩,⟨Z797,(R u79 Z1587 79),(R u63 Z2394 63),(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1040,(R u37 Z1908 37),(R u100 Z2683 100)⟩,⟨⟨(R u1 Z408 1),Z3911,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1202,(R u57 Z2074 57),Z2893⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4134,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,(R u21 Z1455 21),Z2272,(R u121 Z3138 121)⟩,⟨(R u78 Z817 78),Z1653,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3359⟩⟩,⟨⟨⟨Z173,Z3668,Z173,Z173⟩,(R u21 Z1085 21),Z1958,Z2767⟩,⟨⟨Z462,(R (R Z4018 u27 27) u91 91),Z462,Z462⟩,Z1226,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨(R u79 (R u78 Z645 78) 79),Z1504,Z2340,Z3188⟩,⟨(R Z906 u17 17),(R u100 Z1754 100),Z2487,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3517,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z962 u17 17) u27 27),(R u100 Z1846 100),Z2590⟩,⟨⟨(R u78 Z288 78),Z3757,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u21 Z1144 21),Z2011,(R u63 Z2811 63)⟩,⟨⟨Z500,(R (R Z4056 u27 27) u91 91),Z500,Z500⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2974 121)⟩,⟨(R u79 Z764 79),Z1541,(R u78 Z2371 78),Z3302⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3598,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1017,(R u100 Z1870 100),Z2644⟩,⟨⟨Z371,Z3854,Z371,Z371⟩,Z1189,(R u100 Z2049 100),Z2862⟩,⟨⟨Z547,Z4116,Z547,Z547⟩,Z1436,(R u100 Z2258 100),Z3100⟩,⟨(R u79 (R u78 Z805 78) 79),Z1609,(R u79 Z2412 79),Z3319⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1050 21),(R u37 Z1913 37),(R u100 Z2687 100)⟩,⟨⟨(R u1 Z417 1),Z3923,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1214,(R u121 Z2093 121),Z2901⟩,⟨⟨Z605,Z4141,Z605,Z605⟩,(R u21 Z1462 21),(R u37 Z2284 37),Z3166⟩,⟨Z821,Z1657,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3380⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3691,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1106 85),(R u37 Z1969 37),Z2771⟩,⟨⟨Z474,Z4026,Z474,Z474⟩,Z1235,Z2150,(R u121 Z2931 121)⟩,⟨(R u79 Z656 79),Z1515,(R Z2351 u14 14),Z3204⟩,⟨Z923,Z1765,(R u121 Z2516 121),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3524,(R u65 Z62 65),(R u65 Z62 65)⟩,Z981,(R u100 Z1850 100),Z2594⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z3774,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,(R u85 Z1158 85),Z2025,(R u63 Z2815 63)⟩,⟨⟨(R u78 Z504 78),(R (R Z4062 u27 27) u91 91),(R u78 Z504 78),(R u78 Z504 78)⟩,Z1331,Z2218,(R u121 Z2978 121)⟩,⟨(R u79 Z772 79),(R u78 Z1545 78),(R u78 Z2375 78),Z3306⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3603,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1027,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2675⟩,⟨⟨(R Z378 u136 136),Z3900,(R Z378 u136 136),(R Z378 u136 136)⟩,Z1193,(R u100 Z2054 100),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z565,Z4122,Z565,Z565⟩,Z1440,Z2262,Z3104⟩,⟨(R u79 Z809 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u79 Z2421 79),Z3325⟩⟩,⟨⟨⟨Z146,Z3644,Z146,Z146⟩,(R u85 Z1066 85),(R u101 Z1933 101),Z2691⟩,⟨⟨(R u65 Z434 65),Z3930,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1218,(R u121 Z2106 121),Z2908⟩,⟨⟨Z614,Z4152,Z614,Z614⟩,(R u85 Z1481 85),(R u101 Z2304 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z896,Z1732,Z2473,Z3415⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3697,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1110 85),(R u37 Z1974 37),Z2790⟩,⟨⟨(R Z481 u14 14),(R (R Z4034 u27 27) u91 91),(R Z481 u14 14),(R Z481 u14 14)⟩,(R (R Z1256 u17 17) u27 27),Z2158,(R u121 Z2935 121)⟩,⟨(R u78 Z715 78),(R Z1524 u14 14),(R Z2355 u14 14),Z3208⟩,⟨Z927,(R (R Z1787 u33 33) u36 36),Z2548,Z3488⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
