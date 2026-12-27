import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2753221 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 57349) (lf 57349)) (lf 55528894275589) (lf 14631420108) (lf 13208337187768711561254)) (node (node (lf 9887797121271134814221) (lf 3375461) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 8560118009301034123400) (lf 14430150867) (lf 132507192058031)) (node (node (lf 99516339626131) (lf 92369177608216) (lf 99516339626131) (lf 99516339626131)) (lf 3959873587) (lf 14967070931) (lf 8255135803)) (node (node (lf 1270064576834273307) (lf 126458065109076) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 12550824091) (lf 17114603743) (lf 3449251))) (node (node (node (lf 9463472261) (lf 3195205) (lf 9463472261) (lf 9463472261)) (lf 1026919682631049348) (lf 13758931085) (lf 1621357445551800360)) (node (node (lf 13892722831) (lf 3211631) (lf 13892722831) (lf 13892722831)) (lf 15906250925) (lf 117112149942421) (lf 13577312605488510992464)) (node (node (lf 30238247673875) (lf 116558702215196) (lf 30238247673875) (lf 30238247673875)) (lf 101716973740181) (lf 53332555702301) (lf 1153060609606910172)) (node (node (lf 121506572181645) (lf 131956697071716) (lf 121506572181645) (lf 121506572181645)) (lf 8523341883) (lf 1585320401457250336) (lf 3522833))) (node (node (node (lf 4764917767) (lf 3359055) (lf 4764917767) (lf 4764917767)) (lf 127005875314855) (lf 14027448463) (lf 68727060930605)) (node (node (lf 7674638256168252833928) (lf 3252619) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226791) (lf 119311441748167) (lf 8892402629997261095088)) (node (node (lf 100615582834823) (lf 138549740404776) (lf 100615582834823) (lf 100615582834823)) (lf 105015777091763) (lf 139103322218709) (lf 141304358887615)) (node (lf 855771900466610318) (lf 516129) (lf 1859683) (lf 3277083))) (node (node (node (lf 22541129293829) (lf 3539287) (lf 22541129293829) (lf 22541129293829)) (lf 57727649128457) (lf 132506252353743) (lf 1135039063399170220)) (node (node (lf 46731190509587) (lf 3506559) (lf 46731190509587) (lf 46731190509587)) (lf 7583703057) (lf 123709622509721) (lf 137454121795762)) (node (node (lf 1261025489527685140) (lf 125356540198966) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 101717107875993) (lf 69825498701915) (lf 17249050849)) (node (lf 10805813393) (lf 56630687883271) (lf 130307766132901) (lf 3195179)))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 1106053) (lf 1106053)) (lf 95119098552453) (lf 7315529805) (lf 127008828350631)) (node (node (lf 112710479126669) (lf 3506533) (lf 112710479126669) (lf 112710479126669)) (lf 1433773) (lf 14430134419) (lf 140203773452463)) (node (node (lf 99516339658901) (lf 116558433779736) (lf 99516339658901) (lf 99516339658901)) (lf 12550840499) (lf 16846119067) (lf 17114816731)) (node (node (lf 102814874558611) (lf 123159664394326) (lf 102814874558611) (lf 102814874558611)) (lf 483357) (lf 140202699579599) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3342661) (lf 10000375941) (lf 10000375941)) (lf 30239321546759) (lf 1695823) (lf 16175145191)) (node (node (lf 927837190414786694) (lf 3375473) (lf 927837190414786694) (lf 927837190414786694)) (lf 1062946280693858444) (lf 121510330671253) (lf 13577312604388730732592)) (node (node (lf 47832447000599) (lf 126454307012636) (lf 47832447000599) (lf 47832447000599)) (lf 828761849185206420) (lf 105181121531399715726983244) (lf 140754468831452)) (node (node (lf 990878240020267148) (lf 138553901154406) (lf 990878240020267148) (lf 990878240020267148)) (lf 69823216705591) (lf 141302345490649) (lf 3277077))) (node (node (node (lf 11208302727) (lf 3342673) (lf 11208302727) (lf 11208302727)) (lf 127005338427527) (lf 16040845519) (lf 13429788191944442740780)) (node (node (lf 10134659219) (lf 3375485) (lf 10134659219) (lf 10134659219)) (lf 16040452239) (lf 122609976631495) (lf 1007699)) (node (node (lf 14429642899) (lf 116560312827956) (lf 14429642899) (lf 14429642899)) (lf 105015777091735) (lf 139103322218653) (lf 1153061709118554334)) (node (lf 999903581619536014) (lf 55531042021381) (lf 15436906723) (lf 3326245))) (node (node (node (lf 9740061023700435124228) (lf 3342685) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 10920940888539839889416) (lf 123709085556881) (lf 62129856897103)) (node (node (lf 46731190542357) (lf 92368640737296) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849681) (lf 14564368537) (lf 15638143161)) (node (node (lf 101715094462613) (lf 139650191573046) (lf 101715094462613) (lf 101715094462613)) (lf 12416622761) (lf 69825364451415) (lf 3162371)) (node (lf 15100813457) (lf 118211393151111) (lf 1062977070778040484) (lf 3326251)))) (node (node (node (node (lf 1089541) (lf 3375425) (lf 1089541) (lf 1089541)) (lf 125905424130181) (lf 5167947789) (lf 1044962122311188646)) (node (node (lf 918828891648401540) (lf 3424615) (lf 918828891648401540) (lf 918828891648401540)) (lf 1417261) (lf 46734814781461) (lf 1144046262788145326)) (node (node (lf 117110136316053) (lf 126454038577176) (lf 117110136316053) (lf 117110136316053)) (lf 12550824083) (lf 68725987057755) (lf 2072701)) (node (node (lf 1286173) (lf 138552827412566) (lf 1286173) (lf 1286173)) (lf 1024053) (lf 9371954918371161194702) (lf 3178761))) (node (node (node (lf 13221666949) (lf 3293511) (lf 13221666949) (lf 13221666949)) (lf 56628540203047) (lf 6375989319) (lf 15638241449)) (node (node (lf 88520417992841) (lf 3482023) (lf 88520417992841) (lf 88520417992841)) (lf 7449485359) (lf 990909030104334484) (lf 141303419363505)) (node (node (lf 10256777027746147745798) (lf 98967321215016) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 34638307680295) (lf 105181121531399715324264476) (lf 1720444884832075870)) (node (node (lf 10805764239) (lf 139654889193596) (lf 10805764239) (lf 10805764239)) (lf 140200551866551) (lf 123709622460577) (lf 3375385))) (node (node (node (lf 11208417415) (lf 3473749) (lf 11208417415) (lf 11208417415)) (lf 1035927981531652230) (lf 1712209) (lf 139104396091597)) (node (node (lf 12013723795) (lf 3473789) (lf 12013723795) (lf 12013723795)) (lf 3288719377) (lf 999917878962176150) (lf 679987)) (node (node (lf 14429905047) (lf 126455917625396) (lf 14429905047) (lf 14429905047)) (lf 855785096552530086) (lf 139103053652125) (lf 1148555359906676926)) (node (lf 2214830105) (lf 117111747289221) (lf 57731139018789) (lf 3326247))) (node (node (node (lf 84122371432581) (lf 3375457) (lf 84122371432581) (lf 84122371432581)) (lf 101716168335525) (lf 1080978823360118928) (lf 69826438291535)) (node (node (lf 46731190509573) (lf 117657408552976) (lf 46731190509573) (lf 46731190509573)) (lf 132503030800529) (lf 6376104027) (lf 15571026104)) (node (node (lf 119307280490633) (lf 1867876) (lf 119307280490633) (lf 119307280490633)) (lf 1531963) (lf 123710025195735) (lf 3227907)) (node (lf 123705863905425) (lf 126457663250566) (lf 1892455) (lf 3277107)))) (node (node (node (node (lf 2483200005) (lf 3506497) (lf 2483200005) (lf 2483200005)) (lf 125906229436549) (lf 15906513101) (lf 62129454243941)) (node (node (lf 1216014783430647814) (lf 3228009) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 368677) (lf 1531270608053633044) (lf 62129856946225)) (node (node (lf 117110136283269) (lf 92369446043676) (lf 117110136283269) (lf 117110136283269)) (lf 3557187605) (lf 53332555767885) (lf 141304224768237)) (node (node (lf 88521223397525) (lf 131956428636256) (lf 88521223397525) (lf 88521223397525)) (lf 8389042205) (lf 1585320401457348688) (lf 3326217))) (node (node (node (lf 1543577607) (lf 3244363) (lf 1543577607) (lf 1543577607)) (lf 10847144912193109417990) (lf 100949364644900102929432590) (lf 68727060930661)) (node (node (lf 7674566190327676371080) (lf 3391859) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7449600047) (lf 1540282755446358038) (lf 141303419347153)) (node (node (lf 118207768879251) (lf 117659019165736) (lf 118207768879251) (lf 118207768879251)) (lf 1396149973036711974) (lf 139103053766869) (lf 14093884496544365527102)) (node (lf 14966841505) (lf 17114325175) (lf 9445746397716005191840) (lf 3490073))) (node (node (node (lf 1122313) (lf 3408215) (lf 1122313) (lf 1122313)) (lf 26940786663433) (lf 53331750395921) (lf 139104127590573)) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (lf 3288702993) (lf 123709622509781) (lf 2056371)) (node (node (lf 13745439023113) (lf 1490998) (lf 13745439023113) (lf 13745439023113)) (lf 855784546461073558) (lf 9298167940976811278492) (lf 17249067249)) (node (lf 53328528744465) (lf 125358017388676) (lf 13134550210374361710628) (lf 3457321))) (node (node (node (lf 684626317392527492) (lf 3490145) (lf 684626317392527492) (lf 684626317392527492)) (lf 6789194545579406164104) (lf 5704933395) (lf 13503584177088541343790)) (node (node (lf 83418980840616371454885892) (lf 131951059927056) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1466419) (lf 14967087323) (lf 8389615707)) (node (node (lf 7969822190145161576596) (lf 2080894) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4228341811) (lf 140202833862871) (lf 3318163)) (node (lf 29139809902597) (lf 181425459019852) (lf 61029808365639) (lf 3473717))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 155653) (lf 155653)) (lf 10773132750418941878276) (lf 1679437) (lf 13208364209916567142438)) (node (node (lf 86321394720901) (lf 3391845) (lf 86321394720901) (lf 86321394720901)) (lf 8560118009301034107016) (lf 14698586323) (lf 140203907735759)) (node (node (lf 117108525670547) (lf 98966247473176) (lf 117108525670547) (lf 117108525670547)) (lf 3691405331) (lf 16846151899) (lf 17114833147)) (node (node (lf 10537361555) (lf 131955623329876) (lf 10537361555) (lf 10537361555)) (lf 16845856923) (lf 140202699612375) (lf 3457285))) (node (node (node (lf 10000343173) (lf 3227973) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 15906611405) (lf 132506789404901)) (node (node (lf 11745222791) (lf 3285391) (lf 11745222791) (lf 11745222791)) (lf 11611185293) (lf 121510599237829) (lf 13577312605488510992432)) (node (node (lf 47830433718291) (lf 117658213859356) (lf 47830433718291) (lf 47830433718291)) (lf 101716973625493) (lf 68725987057693) (lf 140754468946156)) (node (node (lf 720662262378037388) (lf 138553766936676) (lf 720662262378037388) (lf 720662262378037388)) (lf 4228309039) (lf 1585320401323032608) (lf 3391763))) (node (node (node (lf 4765048839) (lf 3211601) (lf 4765048839) (lf 4765048839)) (lf 127004935774343) (lf 14966972615) (lf 68726792429645)) (node (node (lf 1543675923) (lf 3449251) (lf 1543675923) (lf 1543675923)) (lf 11745419407) (lf 119311441748119) (lf 9445818464106941382832)) (node (node (lf 118207768879239) (lf 139649252048936) (lf 118207768879239) (lf 118207768879239)) (lf 101717107957927) (lf 123709890928797) (lf 140204578824415)) (node (lf 999887088542466190) (lf 175926021586976) (lf 6913040483) (lf 3178789))) (node (node (node (lf 22541666164741) (lf 3195229) (lf 22541666164741) (lf 22541666164741)) (lf 10920688686960707141640) (lf 123709085573265) (lf 1135037413527748780)) (node (node (lf 46732801122323) (lf 3539327) (lf 46732801122323) (lf 46732801122323)) (lf 91882494582086001678942224) (lf 14564384921) (lf 17248887001)) (node (node (lf 1261021641035644936) (lf 126456051843126) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12416639145) (lf 53332690001999) (lf 141304224686305)) (node (lf 15100813469) (lf 1468220762757849094) (lf 128108474179749) (lf 3244331)))) (node (node (node (node (lf 1204357) (lf 3277117) (lf 1204357) (lf 1204357)) (lf 125905692598437) (lf 5436448781) (lf 131407143297191)) (node (node (lf 112711552868493) (lf 3539301) (lf 112711552868493) (lf 112711552868493)) (lf 1532077) (lf 14698569875) (lf 131407143362735)) (node (node (lf 117108525703317) (lf 117657945423896) (lf 117108525703317) (lf 117108525703317)) (lf 12148170899) (lf 9224371956933029675162) (lf 17114816699)) (node (node (lf 120407060603027) (lf 125358687682646) (lf 120407060603027) (lf 120407060603027)) (lf 1024059) (lf 14967038159) (lf 3358983))) (node (node (node (lf 11074117765) (lf 3211591) (lf 11074117765) (lf 11074117765)) (lf 56628540153895) (lf 5436465223) (lf 15638257833)) (node (node (lf 44533509398537) (lf 3408241) (lf 44533509398537) (lf 44533509398537)) (lf 1433647) (lf 990910679573217476) (lf 132507192107241)) (node (node (lf 47832446984211) (lf 131951865233436) (lf 47832446984211) (lf 47832446984211)) (lf 99517749035156) (lf 105181121531399715726983196) (lf 2089087)) (node (node (lf 990879889489035404) (lf 139653412798566) (lf 990879889489035404) (lf 990879889489035404)) (lf 69823216672815) (lf 141302345490593) (lf 3211543))) (node (node (node (lf 13355786375) (lf 3375445) (lf 13355786375) (lf 13355786375)) (lf 127005875298439) (lf 14966972559) (lf 139104396091621)) (node (node (lf 10403094675) (lf 3391869) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 118211661586583) (lf 1007667)) (node (node (lf 118209782145171) (lf 117659824472116) (lf 118209782145171) (lf 118209782145171)) (lf 101717107859607) (lf 139103053717709) (lf 1153061709118554302)) (node (lf 999903581216882830) (lf 1459212463857246212) (lf 1876069) (lf 3211559))) (node (node (node (lf 84122371432583) (lf 3211615) (lf 84122371432583) (lf 84122371432583)) (lf 10920940892388331929608) (lf 132505178579089) (lf 62129856897071)) (node (node (lf 29138736029701) (lf 100065222246416) (lf 29138736029701) (lf 29138736029701)) (lf 97318390276241) (lf 15101272217) (lf 17181769944)) (node (node (lf 101715631349911) (lf 1736788) (lf 101715631349911) (lf 101715631349911)) (lf 12416622745) (lf 69825364418639) (lf 3187075)) (node (lf 88521223381137) (lf 127007486173319) (lf 1044961022799544484) (lf 3178801)))) (node (node (node (node (lf 1409359877) (lf 3408193) (lf 1409359877) (lf 1409359877)) (lf 99517413499013) (lf 7315628109) (lf 1071984270166769830)) (node (node (lf 918828892453707908) (lf 3457383) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288703013) (lf 51132995510293) (lf 1974385)) (node (node (lf 99516339626117) (lf 131951596797976) (lf 99516339626117) (lf 99516339626117)) (lf 837769598330101906) (lf 53332555816989) (lf 8389615709)) (node (node (lf 2214830101) (lf 139652339056726) (lf 2214830101) (lf 2214830101)) (lf 368669) (lf 1843297) (lf 3211529))) (node (node (node (lf 13221798021) (lf 3342663) (lf 13221798021) (lf 13221798021)) (lf 56628540137479) (lf 7449731143) (lf 16175145129)) (node (node (lf 97317584773263) (lf 3506545) (lf 97317584773263) (lf 97317584773263)) (lf 4228243495) (lf 990910679573102740) (lf 141303419347177)) (node (node (lf 10256777044238822162438) (lf 100066832859176) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 34638307680279) (lf 123709890978005) (lf 1720444884832075838)) (node (lf 12819112087) (lf 17114325179) (lf 141302345441441) (lf 3408153))) (node (node (node (lf 13355901063) (lf 3490133) (lf 13355901063) (lf 13355901063)) (lf 1384489) (lf 62128917192783) (lf 139104396091565)) (node (node (lf 12013756563) (lf 3506557) (lf 12013756563) (lf 12013756563)) (lf 7583703087) (lf 972895731106496662) (lf 1666398938913718322)) (node (node (lf 118209782145159) (lf 131953475846196) (lf 118209782145159) (lf 118209782145159)) (lf 855785096552530070) (lf 9298167940976811344076) (lf 17249067261)) (node (lf 53328528777241) (lf 125907840311429) (lf 59930162274341) (lf 3375401))) (node (node (node (lf 92918464454789) (lf 3408225) (lf 92918464454789) (lf 92918464454789)) (lf 101716705222823) (lf 1728595) (lf 69826438291503)) (node (node (lf 46732801187861) (lf 123154966773776) (lf 46732801187861) (lf 46732801187861)) (lf 1080961229026328744) (lf 6241869907) (lf 140753059381432)) (node (node (lf 119309428007049) (lf 1884262) (lf 119309428007049) (lf 119309428007049)) (lf 516155) (lf 140202833862875) (lf 3252619)) (node (lf 1351717) (lf 647245) (lf 61029942616135) (lf 3309875)))) (node (node (node (node (lf 4630683653) (lf 3522881) (lf 4630683653) (lf 4630683653)) (lf 810742502202318980) (lf 14027432077) (lf 57731273498665)) (node (node (lf 9731956871) (lf 3178861) (lf 9731956871) (lf 9731956871)) (lf 7315234853) (lf 1531274456545656852) (lf 62129856716849)) (node (node (lf 6641530511650192507012) (lf 98966515908636) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557072917) (lf 68725987057749) (lf 141304224768221)) (node (node (lf 88521223397517) (lf 138553498501216) (lf 88521223397517) (lf 88521223397517)) (lf 11658900732827557789724) (lf 12986944728738600452128) (lf 3293453))) (node (node (node (lf 2617319431) (lf 3260747) (lf 2617319431) (lf 2617319431)) (lf 100617059377319) (lf 14027448519) (lf 62129722662989)) (node (node (lf 7674638247921714299016) (lf 3424627) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702695) (lf 1540278906820018198) (lf 141303419347121)) (node (node (lf 10268893319) (lf 123156577386536) (lf 10268893319) (lf 10268893319)) (lf 1396149973036711958) (lf 121510733455517) (lf 141304358985967)) (node (lf 10403111055) (lf 17114325167) (lf 9445746397716005126304) (lf 3522841))) (node (node (node (lf 13745036271623) (lf 3424599) (lf 13745036271623) (lf 13745036271623)) (lf 57727649128487) (lf 62128917192721) (lf 130307497500845)) (node (node (lf 15944596496403) (lf 3408255) (lf 15944596496403) (lf 15944596496403)) (lf 7583703085) (lf 14564384981) (lf 1859795)) (node (node (lf 18143619768329) (lf 116560447045686) (lf 18143619768329) (lf 18143619768329)) (lf 101717107974313) (lf 9298154428528259072156) (lf 17249067233)) (node (lf 6509830169) (lf 125358554259588) (lf 13134568224772871192612) (lf 3506473))) (node (node (node (lf 756683911430455428) (lf 3514795) (lf 756683911430455428) (lf 756683911430455428)) (lf 8560118009301034123428) (lf 6107619411) (lf 13503584176538181550126)) (node (node (lf 86321931657363) (lf 138548129792016) (lf 86321931657363) (lf 86321931657363)) (lf 3691421747) (lf 14832853203) (lf 8389615675)) (node (node (lf 7969822186296669536392) (lf 117661971955796) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819325107) (lf 15101321431) (lf 3326211)) (node (lf 55528894308389) (lf 1695949) (lf 61029808136231) (lf 3506485))))) (node (node (node (node (node (lf 155655) (lf 3473719) (lf 155655) (lf 155655)) (lf 10773348923201055662084) (lf 5436448837) (lf 131407277777095)) (node (node (lf 95117487743109) (lf 3424613) (lf 95117487743109) (lf 95117487743109)) (lf 385069) (lf 14295916691) (lf 140203907735727)) (node (node (lf 117110136283283) (lf 100065759117336) (lf 117110136283283) (lf 117110136283283)) (lf 11289668611578937106450) (lf 14967070875) (lf 16980599003)) (node (node (lf 12550643867) (lf 138552693194836) (lf 12550643867) (lf 12550643867)) (lf 1126004372998078618) (lf 14967070935) (lf 3482023))) (node (node (node (lf 11074084997) (lf 3260741) (lf 11074084997) (lf 11074084997)) (lf 30239724216359) (lf 15906480269) (lf 15638257893)) (node (node (lf 13892706439) (lf 3309935) (lf 13892706439) (lf 13892706439)) (lf 15906218149) (lf 121510599237781) (lf 13577312605488510795824)) (node (node (lf 30238247673863) (lf 123155772080156) (lf 30238247673863) (lf 30238247673863)) (lf 101167217918116) (lf 68725718556749) (lf 140754468946140)) (node (node (lf 990879889489084564) (lf 139653278580836) (lf 990879889489084564) (lf 990879889489084564)) (lf 8523341879) (lf 123710025212121) (lf 3522835))) (node (node (node (lf 79187223900077411688054791) (lf 3244369) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 100617059360903) (lf 16040714439) (lf 13429734148748914294828)) (node (node (lf 5570224147) (lf 3187075) (lf 5570224147) (lf 5570224147)) (lf 16040452263) (lf 122610110881991) (lf 9445818463007429755056)) (node (node (lf 118209782161559) (lf 100067638165556) (lf 118209782161559) (lf 118209782161559)) (lf 101717107957911) (lf 139103322218701) (lf 140204578824383)) (node (lf 999903581619568790) (lf 1613893) (lf 194620404039779) (lf 3227941))) (node (node (node (lf 22541666230281) (lf 3277149) (lf 22541666230281) (lf 22541666230281)) (lf 10920940892388331929636) (lf 132505178595473) (lf 1957999)) (node (node (lf 15944596496389) (lf 83572547584016) (lf 15944596496389) (lf 15944596496389)) (lf 97318524493969) (lf 15101272277) (lf 17248886969)) (node (node (lf 1261025489527685128) (lf 131953610063926) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12416639129) (lf 69825498701911) (lf 17248952545)) (node (lf 10805780625) (lf 1468229558850871302) (lf 130307497435301) (lf 3260715)))) (node (node (node (node (lf 1204359) (lf 3211583) (lf 1204359) (lf 1204359)) (lf 99517145063557) (lf 6241755205) (lf 1071984270166999238)) (node (node (lf 95118293049477) (lf 3359079) (lf 95118293049477) (lf 95118293049477)) (lf 1532079) (lf 981902380739747986) (lf 140203773255855)) (node (node (lf 99516071190661) (lf 123155503644696) (lf 99516071190661) (lf 99516071190661)) (lf 12550856883) (lf 1810525) (lf 16846119099)) (node (node (lf 12550627475) (lf 126458199326806) (lf 12550627475) (lf 12550627475)) (lf 434221) (lf 17114587351) (lf 3383707))) (node (node (node (lf 13221601413) (lf 3227975) (lf 13221601413) (lf 13221601413)) (lf 56627600613383) (lf 6376005711) (lf 16175145189)) (node (node (lf 82209907429036952849072140) (lf 3441009) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3288719399) (lf 990910679573217428) (lf 141303419363565)) (node (node (lf 47832446984199) (lf 138548935098396) (lf 47832446984199) (lf 47832446984199)) (lf 101167217803412) (lf 105181121531399715726917660) (lf 69827243532351)) (node (node (lf 12819112091) (lf 138554572243056) (lf 12819112091) (lf 12819112091)) (lf 11732696719070832541742) (lf 123709890961617) (lf 3277079))) (node (node (node (lf 11208351879) (lf 3391829) (lf 11208351879) (lf 11208351879)) (lf 819750800968704134) (lf 16040714383) (lf 132507057823949)) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (lf 3288719401) (lf 122609976533143) (lf 811091)) (node (node (lf 12282159239) (lf 123157382692916) (lf 12282159239) (lf 12282159239)) (lf 105015642841255) (lf 121510330736797) (lf 1153061709118423230)) (node (lf 1318945) (lf 1459221259950268420) (lf 55531981545509) (lf 3227943))) (node (node (node (lf 92918464454791) (lf 3318163) (lf 92918464454791) (lf 92918464454791)) (lf 10920940892388331913224) (lf 132506252353681) (lf 69826572574799)) (node (node (lf 46730922074117) (lf 1179664) (lf 46730922074117) (lf 46730922074117)) (lf 132503030833321) (lf 1008925627905638552) (lf 17181769912)) (node (node (lf 101715631349909) (lf 1753174) (lf 101715631349909) (lf 101715631349909)) (lf 12416524441) (lf 12913288357932669026382) (lf 3195139)) (node (lf 123705863938201) (lf 127008023044231) (lf 1062975421309026468) (lf 3309873)))) (node (node (node (node (lf 2483101701) (lf 3440961) (lf 2483101701) (lf 2483101701)) (lf 125906229502117) (lf 14027432133) (lf 1071983720075411622)) (node (node (lf 1171471) (lf 3506535) (lf 1171471) (lf 1171471)) (lf 401453) (lf 1531274456545771588) (lf 62129856946281)) (node (node (lf 117108525670533) (lf 138548666662936) (lf 117108525670533) (lf 117108525670533)) (lf 1482805) (lf 68725718605909) (lf 8389501021)) (node (node (lf 6241394717) (lf 125359358771296) (lf 6241394717) (lf 6241394717)) (lf 1024045) (lf 53332690051153) (lf 3227913))) (node (node (node (lf 7231862348606289805445) (lf 3162443) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10846928735012546469894) (lf 7449862223) (lf 1080992019110461608)) (node (node (lf 114910844559503) (lf 3539313) (lf 114910844559503) (lf 114910844559503)) (lf 7449468967) (lf 1761367) (lf 132507057856721)) (node (node (lf 10268893331) (lf 1376296) (lf 10268893331) (lf 10268893331)) (lf 30239992635415) (lf 139103322218715) (lf 1720444884831944766)) (node (lf 12819112079) (lf 12819292335) (lf 9445746397716005191888) (lf 3424537))) (node (node (node (lf 13356032135) (lf 3539285) (lf 13356032135) (lf 13356032135)) (lf 26940786663461) (lf 53331750412305) (lf 132507057627309)) (node (node (lf 14161240211) (lf 3539325) (lf 14161240211) (lf 14161240211)) (lf 3288703017) (lf 999917878962077846) (lf 2056419)) (node (node (lf 1253401) (lf 138550545711156) (lf 1253401) (lf 1253401)) (lf 828762948696850582) (lf 8265136760400524181660) (lf 141304359002353)) (node (lf 6509830173) (lf 125908377182341) (lf 13134568226422340206660) (lf 3408169))) (node (node (node (lf 92919001325701) (lf 3440993) (lf 92919001325701) (lf 92919001325701)) (lf 97318121824393) (lf 5839167571) (lf 69826438094895)) (node (node (lf 46732801122309) (lf 125353990062096) (lf 46732801122309) (lf 46732801122309)) (lf 1080961229026295952) (lf 8255152219) (lf 2056315)) (node (node (lf 6789122479188201341064) (lf 1966192) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 483379) (lf 15101321435) (lf 3260675)) (node (lf 29140078370853) (lf 745549) (lf 61029942616103) (lf 3375413)))) (node (node (node (node (lf 4630814725) (lf 3547567) (lf 4630814725) (lf 4630814725)) (lf 1026919682631073957) (lf 14832738501) (lf 62129454243881)) (node (node (lf 113809185431687) (lf 3309933) (lf 113809185431687) (lf 113809185431687)) (lf 892973) (lf 121510599237843) (lf 62129722695729)) (node (node (lf 7822122132367603810436) (lf 100066027552796) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1387137825643986964) (lf 53332555767837) (lf 139105067180253)) (node (node (lf 121506572230797) (lf 139653010145376) (lf 121506572230797) (lf 121506572230797)) (lf 1564735) (lf 1585320401457348640) (lf 3211535))) (node (node (node (lf 4764803079) (lf 3293515) (lf 4764803079) (lf 4764803079)) (lf 127005338443943) (lf 14966989007) (lf 62129722662957)) (node (node (lf 7674638256168252850316) (lf 3506547) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819243183) (lf 1540282755446259734) (lf 9445818464107210014928)) (node (node (lf 12282175639) (lf 125355600674856) (lf 12282175639) (lf 12282175639)) (lf 1396146124410372118) (lf 139103053766813) (lf 141304358985919)) (node (lf 12819062935) (lf 1144019321196298414) (lf 9445746397715736690848) (lf 3162395))) (node (node (node (lf 22541666164743) (lf 3473751) (lf 22541666164743) (lf 22541666164743)) (lf 57727112241161) (lf 12396644407632502292496) (lf 139104127393965)) (node (node (lf 29138736029715) (lf 3441023) (lf 29138736029715) (lf 29138736029715)) (lf 3288670225) (lf 119311441764505) (lf 1859763)) (node (node (lf 18143619751945) (lf 117659958689846) (lf 18143619751945) (lf 18143619751945)) (lf 101717107974297) (lf 1826911) (lf 141304358904033)) (node (lf 6509830161) (lf 1630279) (lf 13134568226422339960868) (lf 3522857))) (node (node (node (lf 756688309476966532) (lf 3539297) (lf 756688309476966532) (lf 756688309476966532)) (lf 8560081976655523119240) (lf 5839151123) (lf 140203907735783)) (node (node (lf 99516071190675) (lf 139647641436176) (lf 99516071190675) (lf 99516071190675)) (lf 3959857203) (lf 16846135515) (lf 8523833435)) (node (node (lf 7969822190145161576584) (lf 123159530176596) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819325083) (lf 140202833862863) (lf 3350935)) (node (lf 55528088969221) (lf 1794253) (lf 13208364209916567371846) (lf 3522869))))) (node (node (node (node (node (lf 141838207991812) (lf 3506487) (lf 141838207991812) (lf 141838207991812)) (lf 99517413531813) (lf 6241787981) (lf 128108608413863)) (node (node (lf 95118293082253) (lf 3457381) (lf 95118293082253) (lf 95118293082253)) (lf 163831125229612) (lf 14698602707) (lf 140203773452495)) (node (node (lf 86321931657349) (lf 1245208) (lf 86321931657349) (lf 86321931657349)) (lf 12282405043) (lf 14698569883) (lf 16980598971)) (node (node (lf 14698127515) (lf 139652204838996) (lf 14698127515) (lf 14698127515)) (lf 483381) (lf 17114587355) (lf 3514795))) (node (node (node (lf 13221568645) (lf 3293509) (lf 13221568645) (lf 13221568645)) (lf 56628003282983) (lf 8707854109071898083468) (lf 128108608659625)) (node (node (lf 13892968591) (lf 3342703) (lf 13892968591) (lf 13892968591)) (lf 15906218125) (lf 119311307415701) (lf 13577312605488242360368)) (node (node (lf 47830433718279) (lf 125354795368476) (lf 47830433718279) (lf 47830433718279)) (lf 101167217918100) (lf 68725718556701) (lf 139105000063196)) (node (node (lf 990879889489084556) (lf 131956831289446) (lf 990879889489084556) (lf 990879889489084556)) (lf 8523341871) (lf 123710025212065) (lf 3178773))) (node (node (node (lf 10134560903) (lf 3293521) (lf 10134560903) (lf 10134560903)) (lf 127005875364007) (lf 13893165199) (lf 13429788193594314162220)) (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040583343) (lf 119311441649815) (lf 1007715)) (node (node (lf 12282159251) (lf 1474612) (lf 12282159251) (lf 12282159251)) (lf 105015777091751) (lf 123709890863261) (lf 140204578693311)) (node (lf 999903581619568782) (lf 55531042086981) (lf 15504023779) (lf 3309861))) (node (node (node (lf 9739988966106397196292) (lf 3293533) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 89464347790445215167578120) (lf 132506252353741) (lf 69826572574823)) (node (node (lf 29139004497941) (lf 85771570872336) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849705) (lf 123709622493337) (lf 17248755897)) (node (node (lf 1261025489527668744) (lf 138550679928886) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 101716973658265) (lf 69825498701903) (lf 1157564759124345056)) (node (lf 15100813465) (lf 127008023109831) (lf 1062977070778040516) (lf 3309867)))) (node (node (node (node (lf 9798992004) (lf 3350935) (lf 9798992004) (lf 9798992004)) (lf 125906229469349) (lf 7315497029) (lf 1071984270166999206)) (node (node (lf 112711552966797) (lf 3408231) (lf 112711552966797) (lf 112711552966797)) (lf 12483674284) (lf 1744981) (lf 1080995317645164718)) (node (node (lf 117108257235077) (lf 125354526933016) (lf 117108257235077) (lf 117108257235077)) (lf 12282388627) (lf 53332555817045) (lf 1144052860663316666)) (node (node (lf 981886983818403986) (lf 131955757547606) (lf 981886983818403986) (lf 981886983818403986)) (lf 434205) (lf 17114587343) (lf 3408135))) (node (node (node (lf 11074183301) (lf 3260743) (lf 11074183301) (lf 11074183301)) (lf 30239724199943) (lf 7449747535) (lf 132506789388457)) (node (node (lf 82209907429036952849055752) (lf 3457393) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4228259887) (lf 972894631594852500) (lf 141303419363537)) (node (node (lf 10256632912558071889926) (lf 139648446742556) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1499191) (lf 105181121517887267174711324) (lf 69826438225983)) (node (node (lf 14966595739) (lf 139654083887216) (lf 14966595739) (lf 14966595739)) (lf 12819325111) (lf 123709890961569) (lf 3293463))) (node (node (node (lf 13355835527) (lf 3424597) (lf 13355835527) (lf 13355835527)) (lf 1035923583082487942) (lf 8781650092566125265038) (lf 132507057823917)) (node (node (lf 14161191059) (lf 3441021) (lf 14161191059) (lf 14161191059)) (lf 26941189333009) (lf 999917878962176198) (lf 811059)) (node (node (lf 14429642887) (lf 125356405981236) (lf 14429642887) (lf 14429642887)) (lf 100617327796375) (lf 139103053717661) (lf 1153061708313116862)) (node (lf 18143888220177) (lf 125908377247941) (lf 59930430971973) (lf 3309863))) (node (node (node (lf 92919001325703) (lf 3342687) (lf 92919001325703) (lf 92919001325703)) (lf 97318121824421) (lf 1080987069898670284) (lf 69826572574767)) (node (node (lf 46732801155093) (lf 116557896908816) (lf 46732801155093) (lf 46732801155093)) (lf 132503030833297) (lf 1794139) (lf 17181638840)) (node (node (lf 119307817394325) (lf 1835104) (lf 119307817394325) (lf 119307817394325)) (lf 833265998702641304) (lf 12913288357382577635406) (lf 3219847)) (node (lf 123705863938193) (lf 117661570228358) (lf 1062977070777794724) (lf 3227955)))) (node (node (node (node (lf 4630585349) (lf 3473729) (lf 4630585349) (lf 4630585349)) (lf 125905692565637) (lf 14832771277) (lf 1908841)) (node (node (lf 1216014783430656015) (lf 3539303) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 7315267629) (lf 1531274456545771540) (lf 62129856946257)) (node (node (lf 117110136348821) (lf 139648178307096) (lf 117110136348821) (lf 117110136348821)) (lf 3557187621) (lf 51133398294557) (lf 1711436586065690716)) (node (node (lf 6241361941) (lf 126458870415456) (lf 6241361941) (lf 6241361941)) (lf 1024029) (lf 53332555735073) (lf 3293449))) (node (node (node (lf 1105927) (lf 3195211) (lf 1105927) (lf 1105927)) (lf 10847144907794660253702) (lf 6375989263) (lf 1941613)) (node (node (lf 6493974569610265067656) (lf 3359091) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228243471) (lf 1540282755446358086) (lf 132507057856689)) (node (node (lf 100615582834835) (lf 116559507521576) (lf 100615582834835) (lf 100615582834835)) (lf 34638307581975) (lf 123709890977949) (lf 1720444884026638398)) (node (lf 14966595727) (lf 140200551833775) (lf 8302034753247350751392) (lf 3473689))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 22542605918217) (lf 62128917192781) (lf 139104127590605)) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 26941055115281) (lf 999917328870719638) (lf 2056403)) (node (node (lf 18143619768341) (lf 139650057355316) (lf 18143619768341) (lf 18143619768341)) (lf 855785096552431766) (lf 9298167940976811344028) (lf 141304359002337)) (node (lf 2214797329) (lf 116561924366468) (lf 13134568226422340206628) (lf 3424553))) (node (node (node (lf 92919001391241) (lf 3473761) (lf 92919001391241) (lf 92919001391241)) (lf 128104447385737) (lf 6107603027) (lf 13503521126143398363182)) (node (node (lf 83417800140907063963435012) (lf 126453501706256) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1080961228892078224) (lf 6376087635) (lf 8523849851)) (node (node (lf 7969714099905612644488) (lf 2064508) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1007675) (lf 123710025162959) (lf 3293443)) (node (lf 55528357437477) (lf 745551) (lf 57731273252903) (lf 3391797)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3178821) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1026915284316102788) (lf 15906480325) (lf 62129454227497)) (node (node (lf 11745239183) (lf 3342701) (lf 11745239183) (lf 11745239183)) (lf 11879686309) (lf 121510330785989) (lf 62129454063665)) (node (node (lf 1237015) (lf 1277980) (lf 1237015) (lf 1237015)) (lf 101716973740197) (lf 68725987057741) (lf 141304224653533)) (node (node (lf 121506840682637) (lf 126459138850916) (lf 121506840682637) (lf 121506840682637)) (lf 4228341815) (lf 12986944728738600452128) (lf 3293455))) (node (node (node (lf 2617434119) (lf 3342667) (lf 2617434119) (lf 2617434119)) (lf 100616656707719) (lf 16040730831) (lf 68727060930637)) (node (node (lf 7674638256168252850312) (lf 3539315) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040468655) (lf 122610110882003) (lf 9445818464107210014896)) (node (node (lf 14429659287) (lf 131952670539816) (lf 14429659287) (lf 14429659287)) (lf 1396149973036613654) (lf 123709890928845) (lf 141304358887647)) (node (lf 14966841487) (lf 516145) (lf 9445746396616225063072) (lf 3195163))) (node (node (node (lf 13745036271621) (lf 3490135) (lf 13745036271621) (lf 13745036271621)) (lf 26940786647049) (lf 12396716465226540220432) (lf 1080994217999302828)) (node (node (lf 46730922074131) (lf 3473791) (lf 46730922074131) (lf 46730922074131)) (lf 7583703081) (lf 15101272279) (lf 1728691)) (node (node (lf 10330320810210796666888) (lf 123157516910646) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12416639157) (lf 53332690034775) (lf 17249050865)) (node (lf 10805813401) (lf 56630687948871) (lf 130307766132933) (lf 3162411))) (node (node (node (lf 756688309946753158) (lf 3342691) (lf 756688309946753158) (lf 756688309946753158)) (lf 8560118005452542083208) (lf 6107586579) (lf 132507192058063)) (node (node (lf 117108257235091) (lf 85772107743256) (lf 117108257235091) (lf 117108257235091)) (lf 3557187603) (lf 14832853147) (lf 8523833403)) (node (node (lf 7969822190145161560200) (lf 125358553464916) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16845889723) (lf 15101321423) (lf 3416479)) (node (lf 55528894341157) (lf 1794255) (lf 13208364209916567371814) (lf 3359031))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ce1ef8563096d 0x26d60358071001d 0x1ed44dbc8c310e9 0x44c109832c9373) (w 0x26f618383529377 0x26fe089820d0659 0x12e24e0c6f70e69 0x1b2424a49c388ea)) (q (w 0x1b2439a49c58e2e 0x27264668882938f 0x215c25e49cb9156 0x5944e6c7b10f1a) (w 0x27462c484ce939f 0x1ffa4e9c8d910ad 0x275e3d889d591b2 0x276617d81610676))) (q (q (w 0x233446549db81de 0x167438b887313bb 0x2786321851f13bf 0x278e210841d0351) (w 0x279602e8063000d 0xa1c1d582250671 0x1dcc3e187e3040a 0x1c3b487710ed6)) (q (w 0x27a636e860e93cf 0x1cca4f5c12902c1 0x27405d49ed8cce 0x1d224f7c4010126) (w 0x274c3d849f18dae 0xcea4fac4b913e7 0x201c4fbc7350d96 0x217c3c0878711ba)))) (q (q (q (w 0x15d420049f990b6 0x1b4425c49fb8afe 0x27fe081800e93fb 0x280625584ad0062) (w 0x1c82501c6d70959 0x11d424b4a058e06 0x282609f84d0940f 0x3f4505c10d001d)) (q (w 0x283e46c88d6941b 0x4ec0074a119192 0x27e425c4a13826a 0x744074815e942b) (w 0x1c5c4ee88aa942f 0x1d4c5024a198d42 0x2614325897e9437 0x79c0be4a1d9306))) (q (q (w 0x2886274896a943f 0x13ac4b74a23920e 0x12b2513c907144b 0x23644254a298222) (w 0x204a516c8571457 0x231c41b4a2f919a 0x28ce38187249463 0x235c51ac8d910e1)) (q (w 0x1b4a51cc5a1146f 0xa3a45bc78d116e 0x1d4c3754a3b8776 0x224c458885c947b) (w 0x29064ea87f4947f 0xd4a521c3b906ad 0x23344264a458772 0x215a524c873148f))))) (q (q (q (q (w 0x1e343fa4a35946a 0x21e643d88789497 0x293e2d08a4d9032 0x1cc2528c8c3109d) (w 0x1e1c4704a538d92 0x295e381872294ab 0x1cd252cc207051d 0x90c02b4a5b874a)) (q (w 0x297e46c881094bb 0x4ba3dfc8c70f7d 0x2754408412f8f56 0xf0c530c3390f57) (w 0x246c088892094c7 0x299e0ef817494cb 0xce2534c1df0385 0xbec18e4a6b8ffe))) (q (q (w 0x29be3a9897894db 0x4444a34a7192ee 0x29d646c88a894e7 0x192c3944a77911a) (w 0x1ebe3bc87ae94f3 0xf0a53dc6d90e45 0x21c42d04a7d8f56 0x1f9c436883c94ff)) (q (w 0xc9a540c28707f2 0x2a160828a838616 0x1fa2543c105001d 0x12b23f4c2870efa) (w 0x271c25b4a898902 0x2a3611f80569517 0x2822547c707051d 0x42c4a44a918b1a)))) (q (q (q (w 0x12b2532ca650212 0x15342004a938a9e 0xc1c1934a958a76 0x2a6614f828e952f) (w 0x1ca254dc8cd0fed 0x2a7e2a88a9d8ca2 0x1fea550c36d1269 0xc74551c85310f6)) (q (w 0xbec553c499154b 0x2aae271896c9553 0x2ab644388b110a1 0x168a557c5d90932) (w 0x9043094ab19492 0xec61d8828e9567 0xf0c52fca5f11ad 0x2ac6558849a956b))) (q (q (w 0x1bb255bc87b10a5 0xda43764ab98ea6 0x16ae2d587249577 0x135255ec6370e51) (w 0x23644464abf8af6 0x2b0e37e87349583 0x16d2562c6df06a9 0x14f42004ac78a8a)) (q (w 0x2b2e36884989593 0x235a566c7e7050d 0x2b3e3998a7594ea 0x1002568c5490e49) (w 0x2b5627c8ad3883a 0x62e245818b0a15 0x12e2245ca5f13d9 0x4e40074ad7938e)))))) (q (q (q (q (q (w 0x4dc0074ad98286 0xf9c4b641378282 0x247c1cb897695b7 0x100429d853915bb) (w 0x2b7e25684af083a 0x2b863c687ff0679 0x247c571c38f128d 0x2b9e08a811915cb)) (q (w 0x134456f80c9001e 0x2a545004adf8902 0x2bae2c6897895d3 0x2a1a576c8c3119d) (w 0x2bbe4a38a878232 0x10744bb84af0732 0x247c27c84010a96 0x2b8a578c48115d2))) (q (q (w 0x12ac018800f020a 0x2ba448f8af1095a 0xfbc4b5848115be 0x1b043b34adf80aa) (w 0x3fc0074ae98cc6 0xb7c5314af1821e 0x1d7c4c9898f074a 0xe444c84af38ea6)) (q (w 0x12b257ac2fb15e6 0x134457884af15aa 0xd7c4824ad58902 0xdac4a24af19206) (w 0x1b82578caf106ca 0x4e425683130e36 0x2b562408ad502d2 0x1b2c268855d14b5)))) (q (q (q (w 0x235c19f8339023e 0xf0c408878d0ffe 0xe9419c4af7874a 0x2bee07d800e95f3) (w 0x23343ea4afd820e 0x230c40a4aff8fee 0x107c3304b018fae 0x141628285909607)) (q (w 0x2c160e481c10886 0x2c1e370871b0959 0x3a584c70d0dc1 0xd0c1b74b0b8192) (w 0x2c3e0e681c8961b 0x19dc1fc8a311141 0x7cc1324b11874e 0x237442f8a8a9627))) (q (q (w 0x200c40387810f0e 0x2c561d285650672 0x237458bc8c310b5 0x1b4452d8b19896e) (w 0x2c562b28b150d96 0x200a58dc7030e91 0x2c7e46e8b1d9186 0x1dc2590c7350672)) (q (w 0x1c3f18b239182 0x17ac1528660964b 0xa941414b278bce 0x6a2594c6610542) (w 0x230c3eb41898312 0x1c59188389657 0x1dbc0974b2387f2 0x1c3a097c0070eda))))) (q (q (q (q (w 0xc3c370835306fe 0x1b8439e8352965b 0xf54593473d861e 0x2cc60a3800e965f) (w 0xca2599c8c11071 0x159425b4b35860e 0xe041bd81ca966f 0x29ae3c68a6a9673)) (q (w 0x142a531c3a514c5 0xa3a59dc1870a7a 0xe941e14b3d8612 0x2d0632b85e8967f) (w 0xce25a1c7070dc1 0xbec19c4b458d9e 0x2d260f081c8968f 0x109a5a5c5511591))) (q (q (w 0xa3c007865d0062 0x61c0c280cb0802 0x2d365a581ab034e 0x100400787050315) (w 0x2d2c5a680890106 0xaa25a7c1e10317 0x32c147800f005e 0x1c9c0d581a70e0e)) (q (w 0x11bc20c841b016a 0x2d2c16180a90316 0x62e0fd85d8816b 0xef20d3ca370e69) (w 0x2d460e481c306fa 0x35a3bdc77d0ef5 0x1aec581477d8616 0x17a414185eb0542)))) (q (q (q (w 0xc92581c369041e 0xbb41478b538612 0x1b4419c4b558506 0x1b342ea4b57892a) (w 0x1dfc4268883092a 0x2d66080800e9107 0xc343704b5b8226 0x237433b873296bb)) (q (w 0xce42b388030f02 0x21e42cc48039642 0x2d861e285e696bf 0x217a5b1c8730b39) (w 0x2d9e4038b6590f6 0x2a0a586c31f1619 0x2da60078a838202 0x40454b4b6b937e))) (q (q (w 0x2dbe0fd826496db 0xc341474b718c3e 0x2dd60898a9696e7 0x23742ce83c11381) (w 0x216c3c6878110e2 0x146c23a84b710ae 0x2dde1d28b4690b7 0x1b825bcc3a51641)) (q (w 0x16442808b7b8e0a 0x147407984968a03 0x100432e828e96fb 0x1ca439287050e0e) (w 0x13b43754b7f9696 0x2e0e23a84b69703 0x2e1637584c509d9 0x2e1e24786070b26))))))) (q (q (q (q (q (q (w 0x253a5c4c39112a5 0x1ffc5a34b8b8722 0x2e364a388c90f1a 0x18dc31c85e91715) (w 0x2e2e28d8b8d0e2e 0x2e365c583911289 0x1afc21d86550801 0x2e345c446558d86)) (q (w 0xda413882730caa 0xb04376824d051e 0x1bd4384870b073a 0x88c5c387490e9e) (w 0x1824305860700aa 0xd1c5c2874e970f 0x1af25c2c48f0b26 0x16725c4c6c30542))) (q (q (w 0x2e143764b8d946a 0x2e163058607170e 0x1baa5c3c4c50e91 0x1baa5c7c74f098a) (w 0xe444a44b9189b6 0xd1c12683691722 0x1543768b8f0582 0xda41c8894a9727)) (q (w 0x1d3c1608347049a 0x2e4c37683ef0886 0xe444a34b9380aa 0xd1c1268369172b) (w 0xfbc221874f0582 0x1bb45c984b500aa 0xf0a5c9c6070c16 0x110c1f74b9785be)))) (q (q (q (w 0xaec139824c9733 0x2e665cc874e9737 0xa3a5c2cb851725 0x2d9c19e4b938e16) (w 0x4a417d84bd173b 0x2e8658a8958973f 0x2e525d1c22307ba 0x25e44b68ba306be)) (q (w 0x2e9e5d08978974b 0x25aa3ddc7890f75 0x181c5d28ba99722 0x2eae2c284d0974b) (w 0x5925d2cb851749 0x116c2d04bad823e 0x2e9430386ec975f 0x18e435f8952974b))) (q (q (w 0x3a448d4bb18c6e 0x21cc22885a29237 0x232c4a9877f0d86 0xe945c5c7171716) (w 0x255c5d886f703b6 0xda41388273128a 0x182c30382230dda 0x2ec6120851b0c12)) (q (w 0x76c1d286371715 0x1bb413882730bd2 0x25144ab894f0dee 0x182430586070446) (w 0x25165d882410a36 0x25124a7ca51119d 0x25163038abb0722 0x2e2e3b98771000d))))) (q (q (q (q (w 0x262a5d8c7b302cd 0x2ece31b86390bce 0x11d424b8a2d166d 0x2ede3688496976b) (w 0x2ee63fb884d063a 0x3c387850901ad 0xc7c19182190dc2 0x9341b78509851a)) (q (w 0x198a5ddc6ed0e22 0x2ef635f86c30832 0xff45dfc28b0e1d 0xd7c1eb86e10436) (w 0x179c5dd80330686 0x1bdc38b86370bd2 0xf144e24bbb8e22 0x14242f485eb0c6e))) (q (q (w 0x2eec4ab835f049a 0x123c388884d1196 0x6140e24bc18a36 0x216e2b2885a9787) (w 0x13b25d9cbb3131d 0x25d25e2c48f0b26 0x2ef45e3c9710c72 0xd7c12682890576)) (q (w 0x25141c886ed128e 0x1544838b85174a 0x2f26303860b0e22 0x25d40ed83a5172d) (w 0x24e25e5c93512b2 0x76c58a83a5172e 0x1dfc4098bca972f 0x2ef45e487171196)))) (q (q (q (w 0xd7c12682890576 0x182c02a86f7128e 0xe44376851b0e22 0x241c5c28ba5128a) (w 0x1b2c19e4bbd8c0e 0x2ef44bc4bc98e2e 0x213c5ab4bbd970a 0x1e0440083c516af)) (q (w 0xe94467877f0bd6 0x25645dd8bc10a12 0x9345e284c70982 0x2ef44bc894706be) (w 0x25141c886eb0dda 0x2e145d2848f0a36 0x182430380550446 0x2d5a284c711120e))) (q (q (w 0x233c3c687810ffe 0x10541eb49459192 0x2d5e2f486c10066 0xa3c20084871611) (w 0x86a584c64f0c9a 0x1fa44534b858066 0xe545ddc38b174b 0x1bdc49983a51006)) (q (w 0x114431b86c0977b 0x233c5e0c5a30e2e 0x213c3bf878110e6 0x2eea5e6c51b109a) (w 0xe9457b880305aa 0x11cc3688bbd12b2 0x2f34349851b092a 0x582401c6f703b6)))))) (q (q (q (q (q (w 0x1e3426887b1023e 0xce459087ff0aba 0x1b442488959074a 0x23245e0449188e6) (w 0x1db25ddc51b10e2 0x19dc00388a1118e 0x296c39981250ace 0x25641d28bbd867e)) (q (w 0x2eec3c687ff11ae 0x124424b80df01da 0xaac15d8bcd1006 0x17c45ca835f049a) (w 0x182c30380550446 0x241c0ed851b0dee 0x1cac38887670d26 0x124628486e70b26))) (q (q (w 0x1244401c369128d 0x103c38b44918722 0x1dfc1fc88cb1783 0xf0c3b988131072) (w 0xac433a87710ac2 0x2ef400387330e6a 0x125c3c680ed11ae 0x146c37b8bcd1776)) (q (w 0x484092869303b6 0x19d619c86d1067e 0x125c5dec0d9064d 0x204c3bf884d128e) (w 0x1b4433a82cb0786 0x76c111833905f2 0x164c39587110ece 0xf0a33ac51b0722)))) (q (q (q (w 0x2f3e4088bbb0596 0x247a5e8c2411269 0xc94017800f0202 0x25645e9c307064e) (w 0x1ffc33a8397128e 0x76c2f88bcf0f1a 0x164c39587110ece 0xd4a33ac6f70722)) (q (w 0x2f5e1238bd596e6 0x25644de84c70de1 0x19d41ce83a5128e 0x182c30380550722) (w 0x2f465e889588ceb 0x91c5eb834d1611 0x2d5c2f34b098c9e 0xaec137824c96af))) (q (q (w 0x1c5c31b85e916ae 0x88c4ac83a5128a 0x1824305860700aa 0x1d9c28d848f0dee) (w 0x2d5e2c9872b0e22 0x3c1eb83fd1659 0x2cb62f385e90066 0x131c2608b571612)) (q (w 0x182430380550de2 0x1c443b3848f07ce 0x2c2633a85930e56 0x251a1edc03307b5) (w 0x126c0778b57952e 0xa3a5ecc51b179a 0xc1c37089bd06fe 0x36424d4bdb843a))))) (q (q (q (q (w 0x146c5e68bd917bb 0x2f6e14f8bda97b3 0x1f5a5efc3070649 0x9ac4dbc5a3136e) (w 0x2f8e077894697c3 0x1b825f2cbdf1729 0xa3c5eb830d06fe 0x2f6c5f24be7848e)) (q (w 0x181c26384c117b2 0x9040ed86090c16 0x1e243ee4bd9848e 0x2f6e3c488088fbb) (w 0x9d6137827516a9 0x26fc5aac30b001d 0x3a448e8be5864e 0x9d45e6849b01b2))) (q (q (w 0x9bc5e642758a36 0xbe43688325092a 0x2f3c3c687ff0672 0x88c11e8275074a) (w 0x9be0ed851b0dee 0x1b443ff8af912b1 0x2f345dd84950f1a 0x2f64137824d0576)) (q (w 0x1541118b950de2 0x146c37b860b0c0e 0x1cac388876703b6 0x124458486750b26) (w 0x2cb2137c509120e 0x9d637884c70982 0xa3a248c0ef14d9 0x1e243fe4675830a)))) (q (q (q (w 0x29b61e489708ffb 0x1c5a584cb25050d 0x8545ef4b258c6e 0x2eee20f83d6965b) (w 0x2c0c2f485eb004e 0xd7c13a4bd9841e 0x1b84387828d049a 0xf5c244830b07fa)) (q (w 0x179c2f48033001e 0xd7c59a427580aa 0x116c4db8262966b 0x25d447682df00ca) (w 0x2ec49a89b783b6 0xa3c5f4c2c30576 0x1b8413a870b0eb2 0x122418584150842))) (q (q (w 0x85400783d700fa 0x17a401981f3041e 0x9d602a82230bce 0xa3c212841917d1) (w 0x88c3ac870b0cc2 0x122418586e112f2 0x85410c800f00fa 0x2fa6388805503e6)) (q (w 0x19845f5c75912f1 0xc459a824d0512 0x2fa42f5841f07ae 0x1c4402a827517b2) (w 0x2f660778bb884eb 0x126c0f983c50bd5 0x2f66077884d17b2 0x181c13782751729)))))))) (q (q (q (q (q (q (q (w 0x146c24789070c12 0x1f8c14342758a12 0xce41ce875097d3 0x233c38b86cb0dea) (w 0x213c3c687810ffe 0x253c24b484f9096 0x1b2438b4bed8e2e 0x2fbe42588c9092e)) (q (w 0x2fc636586d117d9 0x213c4ac835f17a5 0x21cc2ce855d072e 0x76c111884d0efe) (w 0xe42298b22909f 0x21cc0b381610b46 0x1c5c465877f0f66 0xf1c364847708f2))) (q (q (w 0x213c24d849714da 0x25c431c81db0a36 0x182c02a897912ea 0x2f4e36385d4909f) (w 0x213e4a38beb109d 0x213a5f5c83907f1 0x9d4284890704de 0xda45f2484f8722)) (q (w 0xc9c1068b5497cb 0x2fd61b48bf3865a 0xae433d4bf780aa 0x204c45583c30d46) (w 0x1be438b88cb0efe 0x2284229845707f2 0x1dcc41c876d0ede 0x22c445748a18ee2)))) (q (q (q (w 0x1aa45fcc877115f 0x15743a84bfb8b46 0xf0c2ce86f5073a 0x232c40a88750e2e) (w 0x1f543eb877f0f02 0x2fec45089e504d6 0x2f1c0ed861f05be 0x1d644b88975126a)) (q (w 0x25e428d82230be2 0x37c06c860b17ee 0xe44427826f128e 0x9be483850904ea) (w 0x9d64d187531349 0x213e3a987591359 0x213c4d8875f135d 0x1c0c5c386ea909f))) (q (q (w 0x2e1e4bc89771143 0xa3c126870716b9 0x1b0c5c482bb04e6 0x161c0c3850a84e7) (w 0x181c5c34bf78e12 0x1eca538ca710c16 0xf5a5c3c7f7119a 0x10743944bfd8066)) (q (w 0x2ffe2f3803307ae 0x2ffa586c2711619 0x2c045e54c018cae 0x25d430f82df04ca) (w 0x3004328824712e2 0x1c143838401051e 0x88c1528b0d0dc2 0x1bb4138893503e6))))) (q (q (q (q (w 0x251c1af8bca9803 0x1dfc3c08bb9102a 0xb7c13287d50fae 0x1af407489750c3e) (w 0x2d2c2aa8417123e 0x1c8c39487050a1a 0x24d46008bff12e2 0x1bac37684c104e2)) (q (w 0x182c30382230b26 0x29c41f3848f0c12 0x1af60f9890704de 0x25c45ffc2df16e1) (w 0x300649a8975128e 0x168443a87810fae 0x109c2288c0383b6 0xc721edc48f07b6))) (q (q (w 0x2b2e3fb884d1596 0x247c602c1e10181 0x59c032838f11da 0x3bc565877f0f66) (w 0xf1420a8935128e 0xf6c10b85e700fa 0x134414f82a30aba 0x91c1af834b051e)) (q (w 0x76c304860700aa 0x241c11181f304e2 0x2bda1edc3e70802 0x24d44ba895905be) (w 0x108403e80ba95ef 0x2bda603c033082a 0x1c6c382870707b6 0x9bc53886090dc2)))) (q (q (q (w 0x9c40ed8b0d0dce 0x241c11186bd0ebe 0x3026074891e87b7 0x23344268b4b092e) (w 0x25c430f82650faa 0x302e286893505be 0xcc2f3872712ea 0x11cc36b8489001e)) (q (w 0x1824303805507b6 0x1af43af827107ce 0xf6e111890703e6 0x22d2606c9c90fa9) (w 0x116c40d86a90f12 0x23b45e582df0c3e 0x2ec4ba893512e2 0xd7c12682c30576))) (q (q (w 0xac32b8419043a 0x121c0078401004a 0x1c6415286e10912 0x9c458683db0c6e) (w 0x29c41f3860900aa 0x1af43af890704de 0x205458e8af8843b 0xbe41edc9591796)) (q (w 0x1c6415286e117ce 0x2bfc6004b0d8446 0x251c10b80ef063a 0x2f9c1878307001e) (w 0x7cc11182f907b6 0x301c0da80c095ff 0x23b44b885e7082a 0x99402c80650c3e)))))) (q (q (q (q (q (w 0x20543c087d704c6 0xa7c151839d0786 0x7cc1118be706a6 0x87a0dac93505be) (w 0x364017849916c2 0x1dfc4a3884d064e 0xa2440986d105f6 0x9344ac8bcb07b6)) (q (w 0x1b843828401036a 0x88c0ed8b0d15fe 0xbc19341b58ebe 0x1f6012807c95ff) (w 0x1bc426384c10369 0x9bc53886bd043a 0x181c304890707ce 0x1af43af897500aa))) (q (q (w 0xc2c5a1828e836b 0x290457c46bd840e 0x25644a382fb0922 0x3c35e8a418446) (w 0x9040f9860900aa 0x83452046bd847a 0x13040da82410d7a 0x181c0f9821d0de2)) (q (w 0x6d6483826f14e2 0x134210ec0ef0639 0x14342ae87250dce 0x1b7c36c85a30b42) (w 0x2c363af89748d7b 0x2c343618b7f1255 0x24aa5a1c6bd08a2 0x1c1c5bf828f0caa)))) (q (q (q (w 0x1bac26086e10e0a 0xb2c1418b43161a 0x21c40b383c300b2 0x47c3c687b11022) (w 0x2be44ed838f0ffe 0x76c07783a505f6 0x94c0da822317a2 0xf9c1378a71047a)) (q (w 0x181c3058609120e 0x2c3455d4b43928e 0x25625a1c6071686 0xa0a5b0c22314c6) (w 0x2d845f982cb0046 0xc2c00781db00aa 0x2d8602a832505f2 0x301e0f080b516a1))) (q (q (w 0x2c605980b10505 0x1ffc4ac8b77128d 0x246a059c7b10f1a 0x2cc0b3491b81de) (w 0xdec0e240b39236 0xa3c38386e10702 0x2cc02c828305d6 0x164c0548c070162)) (q (w 0x1cac34981db0446 0x2ce437040b180aa 0x34c18940b38e0e 0xbac04582a881a7) (w 0x1c64382840111da 0xa3c0e580d30dc2 0x1cac05880b3077a 0x1824120823d16c2))))) (q (q (q (q (w 0xbec4a340b18c0e 0x2c4170895914c6 0x131c2608b6103b6 0xf9c11186f1098a) (w 0x251a058c6070482 0x76c4ac83a513b6 0x1a21dec4d1023e 0x1da448dc76b0f22)) (q (w 0x1ec40b38b39800e 0x4943ff82e10f1a 0x276c5a38a630242 0x2d861d280ef05f6) (w 0x440ed8223128e 0x12244ac8055001e 0xef61208253077a 0x25c40ed820116c1))) (q (q (w 0x1b2c52d4b61928e 0x1e343ff88d715f2 0x76c2d08871180f 0x29045b08958981f) (w 0x116c4764a418446 0x30462c2840096c3 0x1b9c1de8a411682 0xf9c30480b106d2)) (q (w 0x181c1208253036a 0x241c1378a711686 0xef61c7891e8163 0x2c455d894716fe) (w 0x2c61f38607047a 0xf0a520c35f17bd 0x6141c24b43902a 0x304e4dc85a296ff)))) (q (q (q (w 0x30563b9877113c9 0xfe430f883904d6 0x2d042b0856712e2 0x1f5c20087350806) (w 0x1e343c0870511ae 0xc0c40888150dc2 0x2f2c1d282f90d96 0xb7c349895907b6)) (q (w 0xd7c4de4c17926a 0x306e32c85e89833 0xf1403f8035001d 0x7840cd81830332) (w 0xe3c3bf891f1596 0x25c460081fb0faa 0x30644a38c1b01de 0x2cc60b8247051e))) (q (q (w 0x72449a86930446 0x197433a40358396 0x302c1c78727123e 0x93460c894703f6) (w 0x25c449a80550446 0xdbc0cc832a80ff 0x1fc1468247031e 0x130420086f11682)) (q (w 0x1b5c36f8489090e 0x7240e5803508e6 0x6d41f3860900aa 0x241c1378a710162) (w 0x78405a40358c0e 0x251c1de82c30152 0xd4161824d1832 0x1a4c1f380550b26))))))) (q (q (q (q (q (q (w 0x54457b40358162 0x1fe11184c70996 0x1f5c60d83251801 0xd341d78781051e) (w 0xf0c1268815068e 0x154111839d0582 0x247c0f08b4c8153 0xa3c1c788ed0116)) (q (w 0x300c383845108b6 0x30645a086e1128e 0x2bdc2008343048e 0x131426485850de2) (w 0x1fc05480350aba 0xf9c30480550446 0xb7c0ed8693036a 0x181c483826f14e2))) (q (q (w 0x21f201ac0b1126a 0x2be440486bd0f12 0x100438286e105f2 0xaec58786bf0ca2) (w 0x9344ac82c30582 0x1bb413984510446 0x105c394407f8ebe 0x1b8438284010ca2)) (q (w 0x1304139807f0686 0x1bac37684c5098e 0x181c02a89750ebe 0x1fe1f386090c16) (w 0x3bc5a389d702cd 0x2a636587348117 0x275c0b240b595f2 0xd403f419b867e)))) (q (q (q (w 0xd61378a710162 0x126403fca470f65 0x1dac3b480068163 0x13061b48b6a836b) (w 0xd6137803512ed 0x9be3bf884d092d 0x2904193802f16b1 0x99235ec30706be)) (q (w 0x1dfc16f861f0faa 0x125c5da884d109e 0x13b4378478988ea 0x1f62538c35f1013) (w 0x2bde3db8acb9162 0x1dc44f2816704c6 0x2c3e1fc88390ee6 0x4a44f589f30975))) (q (q (w 0x29543984b4d88ea 0x1b2c59b842f10be 0x158c10e884f0b42 0xf341fc81fb17fe) (w 0x1dac3b9881f1072 0x48c00387690ee2 0x58424c805d00c6 0x1fd4425887102ce)) (q (w 0x3bc23a87b10fa6 0x2956287851903b6 0x12ea5acc51d0b39 0x4a417d8b6b973a) (w 0x300e08f84bc9803 0xe8c38b829d1501 0x157c20286cb0602 0x168c19e833f0ac6))))) (q (q (q (q (w 0x232440384950b3a 0x1e343c3884b10e2 0x4a425d885710be 0x1e1e0ed84750a36) (w 0x217e1ee822312b2 0x3c06780c90e79 0xd7c5208327005e 0xe7460c473d860e)) (q (w 0x1cf44a34c0b823e 0x1cf6304805510be 0x25a435e8397125d 0xf743c3873d12ae) (w 0x58239ec0550446 0x217e24b878780fe 0xe441ee885b0e79 0x2be44ea8bce8e7b))) (q (q (w 0x164c4c98767074a 0x164c1b48808979f 0xe444a5848f0c0e 0xd44bb85090e7a) (w 0xccc1e14809920e 0x1ecc40982df02c2 0x21345e6877f131e 0x146c36586d1092e)) (q (w 0x4844f2433383b6 0x2eca5e6c16102ce 0x232c24d8717078a 0x2f343d9877f109a) (w 0xa1c3f187730ee2 0x2f3c3ac83950716 0x2d8a5e7c1db0a36 0x21343a8877f0aba)))) (q (q (q (w 0x1bd437b84971326 0x76c1998bcf0d92 0xaac16082bb0a36 0x2574404824d1272) (w 0x182c30380550446 0x25dc284873d0c12 0x248a199c907006a 0xccc35e8809872e)) (q (w 0x1cf41c8894b00aa 0x241c01a89770a12 0x2d8e5f2824c8667 0x2ecc23b83c50929) (w 0x18dc20486c107f2 0x168c21b8bc908a2 0x1ffc43a80450b3a 0x1ed43c687810f16))) (q (q (w 0x1c09281650f62 0x1de43b8883d13ca 0xa1c3f187e70ee6 0x213446583950716) (w 0x59221bc1db0a36 0x27940038779824a 0xa1c3f187730ee2 0x1dfc3d983950716)) (q (w 0x8f449c81db086e 0x25745b182ab0576 0x3b407489230d7a 0x252c19980d901be) (w 0x88c1ee873d0722 0x1824305860700aa 0x25dc2848035120e 0x2ee40fd898a8667)))))) (q (q (q (q (q (w 0x248a21bc0ef17b2 0x157422888f1169e 0x16742d18065071e 0x1dfc3d9887302ce) (w 0x91c49c8adb086e 0x182430380550482 0x246a21bc0ef03b6 0xa1c5dc87df002a)) (q (w 0xe3417082d30efe 0x298c4008125070e 0x2bd457c808b13b6 0x10dc4ae83a505f6) (w 0x88c1ee8bb5131e 0x25e407781db0ebe 0x114c21c408b8ea6 0xeb41fc82b90ac6))) (q (q (w 0x2c144068839012a 0x1dc40f0876f0ee6 0xe744f288fd0eda 0x47c0918065070e) (w 0x204c0b081670786 0x76c2c983dd0f66 0x17ac13a409585be 0x9d638881f303f6)) (q (w 0xbfc25b8563161d 0x12641e28275043a 0x2543bf87f7109a 0x29543c6884110ae) (w 0x25a4120894305be 0x181c111884f125e 0x14743a987110c12 0x11d4045850f0a32)))) (q (q (q (w 0xf7407781db169a 0x1a422a83f8812b 0x1dcc3c8883914aa 0x1c3b487710ed6) (w 0x16840918127002e 0x21c40b081670932 0x215c3c687b11096 0x11d404a8565166e)) (q (w 0x76c388822307ba 0x22c287851901de 0x2560c384008117 0x205413ac8c30f69) (w 0x22e045896c875b 0x10de5b68b75001d 0x10e608f80d902c1 0xf0c1ce8c19064e))) (q (q (w 0x215c3c687b11022 0x24bc49582df166e 0xc1c1af84371232 0x76c02a83dd0482) (w 0x247458a892e886f 0x2c1402c8bac8a13 0x116c47581e1017e 0x1ec443885a108a2)) (q (w 0x2cdc4b288570f1a 0x164c1ee8565162a 0xb0415d897903b6 0x1424260824d0586) (w 0x15411183dd086e 0x1d4c3af808b128e 0x11d448380350666 0x15945c68b36886f))))) (q (q (q (q (w 0x58460583c28a13 0x217a39ec7b11022 0x1e244d2476988ea 0xa3c52081f3042a) (w 0x1da408f8c19075e 0x25a412082471286 0x14740748b4d0a12 0x88c1ee8475086e)) (q (w 0x22c4a381db0e22 0x241c01a83330ea6 0xf0c1378812886f 0x24e41ce82df0edf) (w 0x251c0ed82411832 0xd421b898f0116 0x3a428e83330ebe 0x1a6c2d14789920e))) (q (q (w 0x1dfc40988730786 0x1b2c24b8733109a 0x1e244ae83a515f2 0x1d4c4c981db0446) (w 0x1d7c01a8437131e 0x241c074851d0666 0x25723c4c8d70ffe 0x1e243688af914e2)) (q (w 0x123c30382230b26 0x264c483808b128e 0xccc01a84370ea6 0x7cc13147898ffe) (w 0xc9416f89e50f17 0x904183835f1272 0x1b4423c833d12ba 0x125c3af898f0446)))) (q (q (q (w 0xfe441c87730ee2 0x168c2b3856108ae 0x213443a87d90b3a 0x1edc3bf87810f0a) (w 0x47c0b087b30f6a 0x251c0ed87ff0f12 0x263c3a989930116 0xccc3af8035086e)) (q (w 0x1dfe48380e90a3a 0xb7c5e6873d12b1 0x1dcc3c8877100d2 0xfe441a88390ed6) (w 0x159c2b0845708b6 0x16742d18039002e 0x21c40b081670936 0x1dfc3c687b11096))) (q (q (w 0x251c0ed851d01d2 0x1d4c4c989070116 0x1d7c01a8437131e 0x1943c5473d8666) (w 0x7840cc88f10656 0xcfc08f81c90396 0x1e0428087ff0fae 0x205456d82f90f1a)) (q (w 0x2bcc16182c11022 0x24e41268b9705be 0x1af44ae84c1074a 0x264c4c7873d1246) (w 0x76c0458947086e 0x164c1ee87530ebe 0xccc30480550446 0x1d2a045c907006a))))))))) (q (q (q (q (q (q (q (q (w 0x11d459b43338e06 0x1406517884c886f 0x2e0235ec39d067d 0x123c01a86070116) (w 0x2df449740358b26 0x2b6c5d483ee8117 0x1cf6303803500aa 0x1cf43b5cba312f1)) (q (w 0x182c16082470666 0x1b8424e87248e7b 0x19dc1d08ba4893b 0x1dfe39887350572) (w 0x23b41c78b49123d 0xfbc3c0c4470886 0x21c42d0845b128e 0x9341a3834b06be))) (q (q (w 0x1e1630386ed00aa 0x7e40b38b870639 0x1dc400389e501d6 0x251c14387e30ee6) (w 0xa4449a877183b6 0xe841d38707051e 0x11f44e381270dc2 0x12dc25e84730da2)) (q (w 0x1e143c6885711ae 0x12d430483dd0aca 0x154126834306be 0x241c0ed86070dda) (w 0x9341a3833312f2 0x181c37680550e7a 0x1b5c24e47738c16 0x9341a1897504e6)))) (q (q (q (w 0x164c27683ef0876 0x1bac3048055096a 0x182c30386ed0e7a 0x2c6c5d342738ee6) (w 0x12d41ee83ef0886 0x15411182730482 0x136c4b642738c16 0x9cc39ec96b093b)) (q (w 0x9ce30386eb006a 0x25b23b9c03512d5 0x14e420047858aca 0x12bc256841d0f13) (w 0x1ed62a587888f17 0x32400780310956 0x136c24084d10f16 0x15743c2805507ce))) (q (q (w 0x1f8e24084d08faf 0x181c378834b12da 0xe841d387708fcf 0x235c59b89c70da2) (w 0x1fde093812310ae 0x16841ce845b0f01 0x1e0640888710786 0x11cc3fb829117cd)) (q (w 0x1e3442b8b37097a 0x76c30483dd0f02 0x90449a82df128e 0xe9c1c687708fef) (w 0x17406e83190742 0x20440b281610786 0x12f442b878d0f62 0x24d416f87f7023e))))) (q (q (q (q (w 0x9041ee81db128e 0x25b44ba805507de 0x1f5c3af86e709b6 0x1dc648382730ee6) (w 0x2c1c0cc80cb031d 0x11cc0e481cb0166 0x1e043c68857166e 0xffc1ee82df128e)) (q (w 0x24d40ed8443088e 0x2ce4ba84b507de 0x2cc3f3844315bd 0x1d7c01a860900aa) (w 0x241c13987730fae 0xd0c1a3834b0482 0x2ce30387710de2 0x25b20ccc69b0b41))) (q (q (w 0x2b942a78a010902 0x88c1ee8ba100aa 0x25b23b8c0b30ee6 0x1e061ee8959162a) (w 0x88c059877109b6 0x2ce1398a6f0ee6 0xfbc26d84810f15 0x142436883da8ee3)) (q (w 0x94c4b6850d03b6 0x20445e543db87ba 0x11cc59b88570f1a 0x1bc41af83db095a) (w 0x94c4b68055150e 0x9321edc3dd0446 0x91c5d0478b952e 0x25b41ed86e70f16)))) (q (q (q (w 0x88c1ee877107ce 0x154543875f0c0e 0x9cc3b980b314de 0x24d2139c253120e) (w 0x2cc543827317ea 0x3a059c0550ee6 0x12140074273804e 0x1545438bf487b7)) (q (w 0x1e36438859c8ee7 0x17aa3ebc7731269 0x3c57487e787aa 0x2ba23fbc30b0ea2) (w 0x12ea406c00f0432 0x136c56f48398da2 0x2b6a420c03507ce 0x182c373874f0ed6))) (q (q (w 0x1dae02a83ef0886 0xcac426c033001d 0x12cc36f84851197 0x12c2478ca87095a) (w 0xcb436f830b109a 0x2a1c478876b064e 0x210412382c100aa 0xc2c3a8880c91fb)) (q (w 0x1bb4193832d0db2 0x1b6418f87f6901b 0x1b043a887668fef 0x86425786630dae) (w 0x67c05d491b8066 0x179436089b7017e 0x3c10f8485095e 0xcac0f9807d1236)))))) (q (q (q (q (q (w 0x20343b586eb0fee 0x88c47e850d0ab2 0x241c304860b0c0e 0x164c0598773150e) (w 0xb0416182890fae 0xffc1fd82470576 0x21041f784430876 0xd7c54b419f80aa)) (q (w 0x1dcc0cf824d0ed7 0xd44b58055150e 0x67e3958766806b 0x2f23b9c0eb02cd) (w 0x23143de47d7810e 0x1fde1c889768f7b 0x28d42d040b38166 0xbbc05e4841897a))) (q (q (w 0x246e1ea84b291fb 0x257649c85651285 0x264e242830f0dc1 0x26de081818301ad) (w 0xd601a80b3128d 0x168a059c3b30ea1 0x28061e189e5949a 0xd4517c36b128d)) (q (w 0x1d4c5d38aaa949b 0x88c5fa878b048e 0x283430386f107ba 0x251c4bb803500aa) (w 0x2c544ab4a55949a 0x25544a584431636 0x138c578836b07de 0x88c52a86eb0dda)))) (q (q (q (w 0x182c303805507ba 0x2ed252ac03502aa 0x24b40798a718a3a 0x26442a989b1034a) (w 0x1c1c3858383130a 0x22242ee45538b26 0x138c3784adf90f6 0x2ba601a83650c0e)) (q (w 0x247c0798a7112f1 0x2bc655581df14e3 0x2360468a711555 0x25dc3a98af10de1) (w 0xd452a83dd06ca 0x2341474af18c0e 0x5d41a786e10aa6 0xa61b280210052))) (q (q (w 0x1b841a6834f1609 0x15457e81ab0e36 0x2bc40148aab14e2 0x111c2c9800b091a) (w 0x25dc1fd87530de2 0xfbc1ff83dd06ca 0x91c01a8ae900aa 0xa6303860914aa)) (q (w 0x2aac538818314d1 0x1d4c0148137001e 0x1bc4223844312ee 0x2954574805507de) (w 0xd41b2860707ba 0xd41b286f11442 0xd9430386ed0c0e 0x13a43784029806a))))) (q (q (q (q (w 0x181c1b28029011b 0x34c0e04029806a 0x2de209bc3150dc2 0x4dc37a895905f6) (w 0x179a09bc55d0446 0x195c5a0834d970a 0x86c1eb85ea8aa7 0x1c1437083130016)) (q (w 0x4da538c5530802 0xb0c14684c9099a 0x4de02a824d0582 0x2fc05b841b08dd) (w 0x29c424384008993 0x2ddc4ac44cd8aa6 0x2ffc3ec88b1100a 0x282426581c88aa7))) (q (q (w 0x93416182c1026e 0x1bac3a9897900aa 0x4de27186f106da 0x77c3ecc38f1255) (w 0xb7c53e45538aa6 0x25844d083a516ee 0x4dc4bc81cd0aa6 0x13343a9875f0446)) (q (w 0xa2414686eb15aa 0x1bc41b68055049a 0x1f4a09bc31509c6 0x154e3ff84cd91b2) (w 0xf9c37881371541 0xd4304860709c6 0x1e0209bc02914aa 0xa609b80290446)))) (q (q (q (w 0xa45378b1b12f1 0x15409b83ef0886 0x5f2014c9770c16 0x32c0e1413783ca) (w 0x18261c789208197 0x1c5a3c0c0d9092d 0x2e9433b47ff8c72 0x28261b6808c91b3)) (q (w 0x1b8252ac3910051 0x21aa1c1c3830702 0x15be2b783f91462 0x12ea059c70b0165) (w 0xdac3784a3196ce 0x29f6271894714e3 0x2b5652a80350c0e 0x251a526ca551499))) (q (q (w 0xb044064a5594aa 0x3c12682130576 0xcb4193830b060e 0xfec221843b17e6) (w 0x293452a8a0d07de 0x182c303805515aa 0xa438880350b26 0x1cc453a86a28053)) (q (w 0x84e09e8352806b 0x1594406c6f714b5 0x295627486ea949b 0x1baa56acb8f1731) (w 0x932574c99d09d6 0xb04376836506da 0x2ba602a8ae915aa 0x15412682c115a9))))))) (q (q (q (q (q (q (w 0x300423a898495e3 0x25544b3899109ca 0x1bac5ca89151336 0x25561ee82230e06) (w 0xcfa579c5010785 0x1d2257ac3c30f56 0x2bc455d89550b02 0x2c1e30586070052)) (q (w 0x257c4c48b9f1299 0x1d242ae8b07121a 0x2aec1ee822312aa 0x181c305802915e2) (w 0x25341c8899a92ab 0x255445086eb09be 0x182c3038af11576 0xd1c56a48a18052))) (q (q (w 0x182c30380551142 0x2ba44bc86070dda 0x2286303860b0052 0x2524aac35f0dd9) (w 0x27ec0e481c5088e 0x266e20f85e8812b 0x19845938b850bd1 0x2ba64a7849495ab)) (q (w 0x25ba578c7dd04c9 0x22844bc8b078eb6 0x120425748a18052 0x84e1b28212961f) (w 0xc745a7c6cf0bad 0x2db626d86f096c7 0x1a8a5bcc3e709d9 0x1b1c39c4acf959e)))) (q (q (q (w 0x1b342fe47398bfa 0x2e1e074891c970b 0x1cc25c6c09f017d 0x149c24b4b8f8cce) (w 0x2e6653a86a6972f 0x1bba5cfc8c311b9 0x1d943764ba189ca 0x18425d2c6291747)) (q (w 0x22125d3c6250b8e 0x15dc2674aed95da 0xc1c57f8a409753 0x121c2b884ce95ff) (w 0x2ee60a5800e9767 0x125a42bc4cd10ad 0x23b2516c9c3145a 0x16043a64bc980ca))) (q (q (w 0x20864638820979b 0xc925e7ca3f0975 0x2f661458309043e 0x2f96029805506a9) (w 0x16d25f3c1f30659 0x11143484bf38ab6 0x19c43398a8097eb 0x302e36686009803)) (q (w 0x22b260bc5c70c1d 0x17fc44886a31186 0x30764e586a2915b 0x221260fc6c70bf9) (w 0x2ab42ea48859186 0x292e52588d69843 0x2242611c6370e45 0x28ac46b4b9f973e))))) (q (q (q (q (w 0x224e458889291af 0x16f2515c4610b79 0x15dc2de4c258af6 0x151c2df4c2788c2) (w 0x15c429b85b89853 0x1336266888c9857 0x214e31c8adf10a5 0x181e269860706a9)) (q (w 0x5e2443c8b1110d 0x1bc2446c17d0046 0x4241964adf8c4a 0x30be36c8326985b) (w 0x126428680d90e4a 0x308c2ee4c31892a 0xcb419381f30db2 0x302e60584ba9867))) (q (q (w 0x1f8a61ac3dd0c01 0x9419647e389b2 0x192c3914c378046 0x260c33389809873) (w 0x260423a898c9877 0x2a6615e8a98987b 0x12ba61fc04b0c21 0x253c38b4c418222)) (q (w 0x1b543a5494f892a 0x311636e83249887 0x16fa623c6dd0651 0x1dec0034c498832) (w 0x312e2bc84d48ef7 0xca21d8c3b70761 0x19943a54c4d8432 0xb141a84c4f873a)))) (q (q (q (w 0xede38183b70e96 0xc1c4de82c106a9 0x314e52f873698a3 0x31563838c51051d) (w 0xd5a62bc5c30bfd 0x1a8a62cc223073a 0xb7447c4c5b8cce 0x207440d4c5d85be)) (q (w 0x317e01581aa9037 0x2da630c29f05e5 0x472631c049009a 0xd42632c00d0012) (w 0x2e7c39b4c6780a2 0x214e429849898d3 0x12b2448c8c31121 0x15742dc4c6b8a82))) (q (q (w 0x31be2e3860c98db 0x12ba516c4751459 0x4f40bc4c71804e 0x31d637b873298e7) (w 0x31de4b383971239 0x1d3c3a686851725 0x26a41cb892898f3 0x31f61cb891e98f7)) (q (w 0x1bd419d839d0e99 0x2ccc4114c7f8d96 0xf0a599c3cd07f2 0x4f45224c819036) (w 0x28ec63c4c83860e 0x17b2059c67d0166 0xecc3a64c858daa 0x1c92643cb93051e)))))) (q (q (q (q (q (w 0xa8c10f4c89951e 0xe040694c8b8056 0xe061ae8c8281a7 0x25257fc35f15fd) (w 0x1ddc003409583c6 0x1db63b680068eef 0x7a003c775000d 0x1e3c022401f8f06)) (q (w 0x1dd63d180c6808b 0xa1a063c7a5018d 0x1f8414347838fbe 0xa1e3f282868f1f) (w 0xc123d1c7ef0609 0x1fcc18247a58fe2 0x1f7e41a83f8860b 0xfe23f0c83707f1))) (q (q (w 0x20f41fc47e59076 0xfe641f83f88fdf 0x1b4a2e2c87f0b89 0x22ec36947f19172) (w 0x20d645f86d28fe7 0x1dd2369c8bd0da5 0x23343f84775919a 0x7e458801e8fe3)) (q (w 0x1ee23f9c8c30fe5 0x20743d047b990f6 0x31e40e80c68f43 0x1f7a3c1c8c50f05) (w 0x231c43147df918a 0x1db6463876c903b 0x1f823c7c8c70f1d 0x23043ca47e1918e)))) (q (q (q (w 0x1f1646087c48f2b 0x208a3e6c8c10f99 0x230441648239182 0x20de4608898905b) (w 0x20923d1c8c10f45 0x228c41748259146 0x1e4518006905f 0x1f92143c8a3050d)) (q (w 0x21b43cb47e59146 0x1e6e436879a8f2f 0x209a3cfc86d0f3d 0x21b4418482790da) (w 0x20ee43688469063 0x1dda41ec86d10cd 0x21b43f7477790da 0x1f2640787c88fdf))) (q (q (w 0x1e623e8c80f0fa1 0x2f5c1ab4799901e 0x20fe3188b02901f 0x2d8a423c00913dd) (w 0x7ec2ee486383f6 0xe3c1c8892c90cf 0xbfc17e8b0890db 0x21fe120861090f7)) (q (w 0x238c44ccbdb0675 0x22c636b87249147 0x22ee2a088b9895a 0x2a0245ec3b106a5) (w 0x175c2ec8297081e 0x230623085b4917f 0x270a1edc3db1451 0x221c2eb48c393f2))))) (q (q (q (q (w 0x231e2a78728918b 0x23360a98c6306a9 0xc92496c6ff14b5 0x2f6418489ef805e) (w 0x2c0e40f83ca9453 0x27742eb86c70e2d 0x11dc5914b639392 0x2d3c19d4bd788f2)) (q (w 0x320e2298bd697b3 0x32360b3807f0935 0x9b2647c51d01d2 0x4845844c918fba) (w 0x47c60c89590746 0x1eec1e18161073a 0xf1c6414c939036 0x21f424d84970b46))) (q (q (w 0x18c02e8c9310aa 0x2fea641c2df03b6 0x197a649c63b08ae 0x325e2a88c95854a) (w 0x2c2264cc4db0ddd 0x1d3264dc227045a 0xa9410f4c9d8e06 0x1b641928327005e)) (q (w 0xc9a64fc7290e4a 0x2e2a514c3091452 0x7dc5664ca18242 0xcdc1d482651947) (w 0x15845614ca58756 0x114c22b83f89587 0x159c31d83f8994f 0x2b0c65385a10d52)))) (q (q (q (w 0x4843bd8777194a 0x59c0b0806300ba 0x32a636b84d2994b 0x59a655c259067d) (w 0x8ac62b4cad81ca 0x1c3d68132995f 0x32ce1848b7e9963 0xcde0b2833704d5)) (q (w 0xce40fe83011611 0x121c59d4cb584d2 0x35a59dc7050b0a 0xc2c06bc4890292) (w 0xcda65bc1010306 0x3a19bc7dd0f76 0x2742004cb9996e 0x1fbc44e8648813b))) (q (q (w 0x8a45eb84949977 0x9b413581fd0ba6 0x37c092877a997b 0x32fe0b3816501da) (w 0x330609080df02c1 0x330e031805d0ef5 0xfe2660ccc1197e 0x168c2d085190ace)) (q (w 0x1672662ccc1194e 0x15845618cc7946e 0x19b41fc4cc98a1e 0x22bc35486a70c76) (w 0x33046628ca710ee 0xc04090833a998b 0x8a411287e90ef6 0x9b413581fd03ee)))))))) (q (q (q (q (q (q (q (w 0x3336181833a9997 0x330c6654ccf8242 0x143c24a4cc3999e 0x33462b0859c9997) (w 0x163464e4cd38a1e 0x335e2868abc99ab 0x291c50789c7092d 0x33662ce887310e2)) (q (w 0xcea66dc5830801 0x7cc1954cdd8da2 0x9d46624cdf81b2 0x2f2662ccc9102a) (w 0xa1c4054ce18142 0x26c0e442878736 0x202e28c8c928737 0x9d40b38cdf04d9))) (q (q (w 0x1c3d44c939656 0x33462898cd08f53 0x329406d877b194e 0x87a66fc05d00c6) (w 0xcc1ec4ce3853e 0x48406d816099cb 0xcdc60a8be899cf 0xe4c1e1839f0746)) (q (w 0x30563dd8ce71036 0x247a674c41f19c9 0x8ac3004ceb8a9e 0x330a677c5c319db) (w 0x2e2a678cbdb0fba 0x337c0728165024a 0x201c3dc8ce7194a 0x115c2298beb1986)))) (q (q (q (w 0x33446538cf111c6 0x157408f89f699bf 0x12b2673c4cf09a6 0x33d62a78cf3822e) (w 0x12b267bc4230e49 0x162c6084cf98232 0x33ee06d87769823 0x33f62e186670bf9)) (q (w 0xcf267fc6cb0671 0x53c1cd4d018452 0x340e04380b68737 0x115c2d14d058136) (w 0x32860928ca09a0f 0x1342684ccab02c9 0x14342ae84ad0872 0x10e624085a30b42))) (q (q (w 0x2f6c4fbca0f13ed 0x168a685c87d10e2 0x1fa46534d0d8a36 0x168c37c83771a1f) (w 0x146c5b14d118e2e 0x37c5c54d138c72 0x1a9c21a85a09a2b 0xf6268bcca707f2)) (q (w 0x6ac2588421005a 0x162c26a4d19822e 0x5240a7800e9a37 0x2ee60a98bb89a3b) (w 0x347e15782b10e65 0x348622f87e11085 0x1f7e3ef889b0c8d 0xabc1568cff1a3d))))) (q (q (q (q (w 0x349600d85dc9a47 0x20a2693c2970c8d 0x34a600d83cb0ef6 0x3272695c7551635) (w 0xf9c2004d2d8772 0x1e8c5f44d2f8e0a 0xf1c44147a386f2 0x1ea407c4d318c86)) (q (w 0x1ea6020860081f3 0xac615882ad18ad 0x34ce03180ed02cd 0x125c24d83c717ad) (w 0x10c421a85fc9a6b 0x594061877a9a6f 0x34e612f81fd02ce 0x1d323d4c03f0f51))) (q (q (w 0x34ee38183b90b1a 0x349269ec5c30ba9 0xfd422f4d2583fa 0x36c2974d3f87ee) (w 0x1f945c5886501be 0x1b643924d4197d6 0x1fa444f4d438656 0x104c2ea4d459a4e)) (q (w 0x352638189789a8f 0x159c2d0842f0e61 0x353606180f89a97 0x346624081e11a31) (w 0x9a23bcc05d0ef1 0x18c3bb4d4f8032 0x34662a78d189aa3 0x31606f80c5092d)))) (q (q (q (w 0x354e0fe806304d9 0x9aa6aac7b902c1 0x9b26abc7b71596 0x352a6acc16715ee) (w 0xe7439a4d5b8d8e 0x357e2ae84d49abb 0x220a6b0c1f30bb9 0x357a6b1c4050812)) (q (w 0x1bfc3994d5f87ba 0x12bc20e85589acb 0x35a63298a569acf 0x11940e1819d0179) (w 0x53c04d84010b16 0x28423280bc833b 0x67400780830802 0x19fc1f3844e833b))) (q (q (w 0x113e2c580a108ca 0x19126b5c7551465 0x2a02322c7ef113a 0x352c38b85a30812) (w 0x334c37b851b072a 0xb3416a8acc913b 0x1a04123860e9adb 0x35c63aa8d689adf)) (q (w 0x35ce26b86db0c19 0x2c061e18b0104d5 0x7a6bac2250746 0x102c0fe80631a4a) (w 0x1de42d18b8b080a 0x1eec4428879199e 0x233c46888d317b6 0x2a04321871711aa)))))) (q (q (q (q (q (w 0x102e16682d517d2 0x1c5c661864307f1 0x20544ea89dd1656 0x102c1e188111026) (w 0xe9437b85670ac2 0x88c134440b8716 0x349623b84949987 0x1cda1d6c3ad02cd)) (q (w 0x314c1e14d77941e 0x35e63bb8d6c98a7 0x21545ed8ccf0712 0x3a4031805d1a6a) (w 0x35f66348cae9af7 0x20444fbc9d513ed 0x13341354d7f8786 0x176460682689b03))) (q (q (w 0x9a2606c5c30456 0x1c142004d83899a 0x1c5c57685d49b0b 0x1802576c643080a) (w 0x1dec1f181fd1b06 0x8ac2e18121024a 0xcfc3978cae9b07 0x5943d889d51582)) (q (w 0x20b46c14d878456 0x32d26c1cbeb07f2 0x32bc69182930e5e 0x2b045078c9304d2) (w 0x21c443a8bdb0fba 0x48411585a310fa 0x1802397cd87024a 0x170c30d8caf0866)))) (q (q (q (w 0x19943984c938456 0x180441983e29b0f 0x1eec5608cc11926 0x8ac2e1887d10e2) (w 0x358c44786009b13 0x20cc2e18d2107c6 0x34d26b1c8491a7e 0x330406f87b3148e)) (q (w 0x2ea6b1cd630ef6 0x13526c5c0c10362 0x363e08f8d8d87ba 0x184430682c5051d) (w 0x1c9432986d50e0e 0x1eec3bc4d918e52 0x1abc2ab84269b27 0xc420080850c6e))) (q (q (w 0x3c5f6860d0226 0x11cc36d8489090e 0xa4125828f09ae 0x2a5c1aa83af01b2) (w 0x5442278c1918a2 0x25dc4bc86f70a36 0x2db43af875912d6 0x2f242c9862912aa)) (q (w 0x3a042c35f060e 0x13440a9814b15fe 0x2332213c48109b6 0xbbc08e81e1010e) (w 0x93c147800d0012 0x314454b8355075e 0x21421381511832 0xc1c5e4825302aa))))) (q (q (q (q (w 0x28a4387408586be 0x18a42e486e10a06 0x12045b6875f0eb2 0x21c48f44279932) (w 0x3364177851d016e 0x6e40df80d9051e 0x2a5c4bc839d075e 0x5445228c1918a2)) (q (w 0x2142ae842712d6 0x164129830706be 0x10741ec40859792 0x4140dfc4ad095e) (w 0x78405c44278016 0xffc05084650ab2 0x233629d8adc8aaf 0x164c38885570802))) (q (q (w 0x365638387228aaf 0xbbc17486b7051e 0x2e4405084650176 0x155c4bb875f0ee2) (w 0x12b4257841d005a 0x14c213800f0232 0x120426d84d1099e 0x36443288d2e8aaf)) (q (w 0x1c5a35bc7290e4a 0x27742e7c4950b9e 0x298c40986d1148e 0xe94130825d0786) (w 0x331c4e04d2f8dee 0xe94697840b198f 0x19543064d2f8a36 0xbbc3a486d50e12)))) (q (q (q (w 0x1d6431480b30cfa 0x8ac30d8d628167 0x358e216859c8cab 0x186c6c485a30caa) (w 0x34bc4bc80b312e6 0x17403186930a36 0x321a059cbc900ca 0x35a464e8b1b058e)) (q (w 0x275e4eb8cce9a5f 0x2fac1fc8b8b1982 0x365e59d84009ad3 0x3a46bd8af31a69) (w 0x168a579c05d00c6 0x25cc30d8d890caa 0x2bcc48f8d97089e 0x15846b484030a32))) (q (q (w 0x17403186930ace 0x2bce1d28bc900ca 0x10a439486511b2d 0x147428c891f1ad2) (w 0x35ee02e80630a1a 0x206c5ed8cab0785 0x33642ce815910fa 0x2bcc655ccc91af6)) (q (w 0x1d7c6978979074a 0x155c4b580b312ee 0x25644b88bc900b2 0xf0c6678d788167) (w 0x238c40d8bdb0716 0x34822abc3a51382 0x339a579c5130a42 0x2f6c5608a0f186a))))))) (q (q (q (q (w 0x2bcc2ce887d10e2 0x8ac6be8c0f0ce2 0x185c31489730b86 0x136c67a8b91123e) (w 0xe9403286930902 0x1742ab89770ebe 0x32ac4b54af380c6 0x155c4bb875f15e6)) (q (w 0x15742c68979074a 0x18c04289590166 0x2b72042c97100ba 0x25cc3af824b1972) (w 0x9a430b861b12aa 0x2b2c5ef8aff03e6 0x36411181670f6e 0xc1c0a88a9706aa))) (q (q (w 0x2ce4b8895906be 0xd7c5ef8aff043d 0xeb61d683c295e7 0xa3c61ac6530e45) (w 0x12b456984ae9957 0x2ce04280b295a7 0xe7419f822b12e5 0x18a41f886830e9e)) (q (w 0x53c26787591722 0x47c0b287b113aa 0x339e24084db09a2 0x96c12a8d4b117d) (w 0x1b2c3678301044a 0xcec19f8ac30786 0x1ecc4e48979074a 0x20543d88a0f13aa)))) (q (q (q (w 0x47c0b2827510ea 0x25c424084db09a2 0x1b54307487599ce 0x18a43ac867d0e92) (w 0x1d2436a860c99cf 0x18a4673867d0052 0x2f6c44b4ce78eb2 0x35ee1dd8c789af3)) (q (w 0x35f62b385610fdd 0x33c43bc8d3904d1 0x35d2678c7bb0fba 0x15845f54d39859a) (w 0x238c3994d758ace 0xfe44528cf10cee 0x19de2b085671afa 0x27242ec81f71969))) (q (q (w 0x236c3678bdb0fba 0x32d639a8b2111c6 0x32845c589d702c9 0x21443a896a93af) (w 0xefc19b48758166 0x1d3c3328c57112e 0x33c6115861b073a 0x19540fe83c91819)) (q (w 0x168c2168b0105ba 0x34bc4bb851b0b3a 0x33c40cd81251b12 0x339c4b9861b0456) (w 0x678c6930eb2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(15,128450877253388956818538501),(20,127006949040225),(26,314473646385444452012183502896),(34,125730867955240634914242567),(62,756695457309204614),(63,2793753),(66,40047618294779147617190610250760396809),(69,841875999259555773766445973557),(70,127557644517529),(74,8301953676907440742550),(78,981896878684758151),(84,1720444882952634419),(88,1265558230038773780),(89,40047618294779147617190617398190014489),(90,115463853326531619990200358),(98,12544200348019135275027),(99,130869245464505973024653331),(101,8191075027140792705166),(105,100067639189659),(107,968371786755506323),(124,25389360799403214108672004),(151,1992356458997280194564),(155,7969822186296669511816),(196,8117409651884117090444),(197,107598235323386771133603881),(204,106389641590200916993515552),(205,18740379517029239962648584),(206,40047476325349842108685269787019985041),(207,1157563658807279743),(211,1589840495638200382),(218,213856219611140),(223,8412688192243149996164),(265,104465887019161),(270,11363577184513824161817),(311,1878051627853299732),(313,108311694352518),(314,3449113),(323,4575053767648745979932),(344,13208337187768912715823),(386,14905230450026009223186),(409,1153061709319880894),(411,8782540868951955669640180626825224),(422,584377824689863836486870565029),(448,140200014946457),(449,124258908332187),(461,8191322747111268819079),(470,2287612455515962114056),(472,140200551833772),(475,77380661434325732129390767),(478,1278005),(493,66498890031610683836121220),(508,224306412503116),(517,172884213692891570737574214856866229649433),(531,8412688192243150266515),(539,12618144956902162473030),(540,7140101492197315120645098816405529),(551,1085494518219399313),(581,11843381719552001630270),(584,11363577185613537116185),(590,14564368470),(608,99517144998022),(612,594278926303732231058777817224),(614,2941225),(640,2793793),(642,9371954918370892693659),(644,38386973855493775927328800),(681,2548009),(683,2576175533085369576367097936658436),(695,4649007398023202455628),(725,9335178524913900945569),(738,224307217989731),(743,7708157486397782161131526119137362),(771,4726373431238916359465472586301590),(772,116558702215221),(802,33853944789827131569438764),(810,686635085285019528042549848838307118431686501487930818564),(826,95669055627419),(827,52250896832877862904147837402177296596794099477003306811433099272),(859,77380587593332633263374551),(862,1396220891536605206),(873,1927607717301207090),(919,1109659978601952347897280806825245976872500780771378929672),(924,7748766872050519959116362566647870),(926,14563328084),(948,27808503967428858670661652),(949,12282405012),(950,216055242866692),(951,27808430166958259168346132),(952,9335011881280716570758),(953,10330415389651463372805),(954,126033542186047456325828627),(955,222652312633348),(956,10330424401798990340103),(957,224851335888900),(958,7748447747163028619411),(959,945824577910313307724025806892),(960,1531305793096949842),(961,213858904293420),(962,117656267792479),(963,1535745066797285396),(964,1139532216055480524),(965,55617266207346330241761414),(966,1855536379099578400),(967,216057927548972),(970,3252489),(971,3318025),(972,3350793),(973,3318029),(975,3318031),(976,3547409),(977,19042574141505591390339090),(978,14757656497436332810258),(980,13208337187768711176199),(981,2629943),(983,3318039),(986,139103053717710),(988,3514649),(989,3547417),(990,3186971),(991,3219739),(994,3252517),(996,3350821),(998,3252519),(1000,3350823),(1003,62870636653085369849487502),(1004,131951865233461),(1006,3547433),(1007,37480832969667857997201452),(1008,216060075294796),(1009,1013431976379195542),(1010,220458121805900),(1011,8560320698775009263749),(1012,224854020571180),(1015,222657145061452),(1016,1878068121400131634),(1017,1896082519909613618),(1019,2064437),(1022,3547445),(1023,14020088513050473963612),(1025,12416524340),(1028,117658214178902),(1029,279805884676485121273340756000),(1030,1720444885033271351),(1031,8523251547150365327510),(1037,3547457),(1038,3219805),(1040,3219781),(1041,3252549),(1042,3285317),(1043,3318085),(1046,3252551),(1047,3285319),(1048,3318087),(1050,1945622115810689074),(1051,3252585),(1052,1540278906014556182),(1053,3318097),(1054,3318109),(1055,77682782100701645718757512),(1056,29319919505397767626555414),(1059,4422080338314117699579800034803847),(1062,108312969494662),(1063,141295700902000),(1065,2535581006341135234069834351542292),(1067,2810153),(1069,4686035998007800537158),(1071,27808430166941764950343700),(1073,881506399244266231986032812052),(1075,107598382910851808959569961),(1078,16912711733),(1082,328070089212891849816106820967958956998681),(1084,3514721),(1085,1955584580685928644612),(1087,8560329705973257527465),(1089,126034501659974905484714052),(1090,3449189),(1091,3481957),(1094,7969822190145161576581),(1096,3449191),(1097,3481959),(1100,1950092727203282966),(1102,63478344985927296229721279413535227936),(1104,127006949040254),(1105,1724912745834758166),(1110,279807698323500495343442067494),(1111,3481969),(1112,140754468700371),(1115,1860053722890649650),(1116,9445872497405791477908),(1117,9445872500154570547348),(1118,9408668240540568223894),(1119,59152755433121046056936124568792580132),(1120,77380144799411771899838671),(1121,38386863152510234679238678),(1122,15680218908594258329636),(1123,1153060608667197597),(1125,7268832414440585576582),(1126,138553297952981),(1131,3137877),(1132,33854018585804027250196524),(1144,990910679572979846),(1150,72845455256526777146785932),(1165,8449599696438547349637),(1174,1720444882952609847),(1186,115153578902046347331297318),(1191,37783433354950489835978820),(1194,140753059111093),(1198,9371909852130196578344),(1225,1126024165952250003),(1229,8560320698774472663204),(1241,12618036870511105556559),(1242,84122438606985),(1243,7859258829189088985235),(1244,2892057),(1245,828761848849604741),(1246,855785096552554646),(1247,828761848581169285),(1248,1720444885033271358),(1249,1540282755446382614),(1250,114860497212369227316109380),(1251,1720444882952806462),(1252,3416421),(1253,3023205),(1254,1265563178176659478),(1255,28412966809682178847457288),(1256,9408812373322977894598),(1257,3383639),(1258,3383607),(1259,982943131572081942062671380484),(1260,18740379584583234373206036),(1261,25691961310803128658108438),(1262,3416445),(1263,37783433354953239219109920),(1264,37783433323428041827393568),(1265,923346236043640980),(1266,1445708812874547232),(1267,421971238504781358268365899946335844483076),(1268,1071984270166614182),(1269,10330568524683647590420),(1270,14093884496544566927422),(1271,828761849185083525),(1272,1153061708313116883),(1273,2810137),(1274,1265563178176757782),(1275,15237582613717973393430),(1276,12655038443398636167190),(1277,15101321420),(1278,1540282755446104086),(1279,959353042293014660),(1280,3579082725449997352992),(1281,1130524467246309524),(1282,1153061709319864540),(1283,1531274456680013844),(1284,127557644394649),(1285,815235655194001542),(1286,99516071190662),(1287,3383679),(1288,3137917),(1289,10268893316),(1290,38386863152508585411797014),(1291,10330559503190271901704),(1292,309521886228302930912586989648),(1293,140204713017564),(1294,8744711522236567945300),(1295,8302007711854148894856),(1296,14563876948),(1297,14563311640),(1298,14563876960),(1299,14563409944),(1300,1026923531727184040),(1301,77380144799411771631329440),(1302,3468402264857574031380),(1303,12416393268),(1304,1400667318371532822),(1305,140754603188444),(1306,2892119),(1307,3137889),(1308,1724931989905735712),(1309,140200551858348),(1310,140204712984792),(1311,2941271),(1312,12282405028),(1313,1148519072331514006),(1314,1148519072331612310),(1315,3416405),(1316,2892117),(1317,3137845),(1318,14093884498192760496183),(1319,1445708813008764960),(1320,3449173),(1321,1720444884026638419),(1322,140753059356825),(1323,140754603188460),(1324,837769048171552933),(1325,1720444884831944759),(1326,69822771754588833749991559),(1327,3137857),(1328,1445689568937787430),(1329,4685720720192743718944),(1330,689132662241525788),(1331,6789108968389319229576),(1332,8191061518541202309262),(1333,1860020734655873062),(1334,125350030385157),(1335,17249050750),(1336,127557845819545),(1337,117108257234996),(1338,3137905),(1339,3023207),(1340,1153060609002873052),(1341,140754468831411),(1342,127557778481204),(1343,1855536379099480096),(1344,3320765255823988736044),(1345,101167217746067),(1346,117110337872019),(1347,117110136283270),(1348,990910679707459732),(1349,115465033918152339079348286),(1350,59848580340445931772117127),(1351,139105066664108),(1352,1148536666665402521),(1353,9335025395928627650708),(1354,121510330744989),(1355,101167352160404),(1356,105015844151461),(1357,3416373),(1358,1153060609002799309),(1359,1153060609002676381),(1360,12416393256),(1361,2793781),(1362,1535756613347213332),(1363,25692699239112873404039188),(1364,25692699239113973116993556),(1365,14563876950),(1366,2924885),(1367,257522057164249056065618214932),(1368,29319845709414273399390228),(1369,8781695141206178586793),(1370,210560637861920),(1371,3514709),(1372,140204712984760),(1373,140753059094697),(1374,140754468700269),(1375,1013428677844189334),(1376,3383655),(1377,1720444883154198590),(1378,950360688727212182),(1379,77380587521269540660576461),(1380,1139532215585702045),(1381,3481897),(1382,222105241501740),(1383,314473646385444452012183240752),(1384,1153060609606819997),(1385,8043753310768959438996),(1386,5111761501465225093726588064071848),(1387,115465033918152339079282710),(1388,118207768879236),(1389,127007486173270),(1390,2064540),(1391,127008962707640),(1392,1860016886029533206),(1393,1474589),(1394,1474716),(1395,14295408773),(1396,1715922041267961924),(1397,14967038078),(1398,309521885896220999690805190733),(1399,117107988676660),(1400,15975348768584749072420),(1401,1026921332502528168),(1402,2287643989510319243286),(1403,2433305),(1404,1396185707164614694),(1405,707149264137011332),(1406,86321931657350),(1407,12282404997),(1408,31434358922440823179313160),(1409,1747442840008957956),(1410,628941247698974383220416757902),(1411,17249067104),(1412,2140029502323630850052),(1413,83023128215684),(1414,17249050736),(1415,972895731307806868),(1416,314470623997072400450039939135),(1417,10921215642752396894246),(1418,4685909891719534927910),(1419,3449175),(1420,1724930340168548422),(1421,1153061709319880926),(1422,3449143),(1423,3137847),(1424,38387896201690914952200230),(1425,3320765255821304053764),(1426,1711498158918287452),(1427,76171182117838041390874820),(1428,623994324093810174514053849224),(1429,3449129),(1430,1031425482020004013),(1431,623994323909329235074650570885),(1432,100615448477828),(1433,3689754181594427990020),(1434,100617461989524),(1435,12618144956902162448454),(1436,1475820599486753849348),(1437,139102919516317),(1438,99517816225964),(1439,1441221703438303264),(1440,9335097462319832735908),(1441,230901602975776),(1442,1396170314471628838),(1443,1396149973036736550),(1444,8191210138977971609742),(1445,139103053660317),(1446,26297272838392927807021076),(1447,13134568226422339821604),(1448,76774980719648480066453646),(1449,102816686710948),(1450,99517815898244),(1451,101167351889972),(1452,12986944728738130296861),(1453,99516339626118),(1454,1126024165750956215),(1455,1932097572764876880),(1456,79172421296209),(1457,126035128867289459990429732),(1458,3514711),(1459,2810167),(1460,828761847775674500),(1461,26297162157928486757777430),(1462,127557778972856),(1463,89464348029142593159110694),(1464,89464680070535919931039782),(1465,100617327853740),(1466,828762948898103429),(1467,1396185707164639270),(1468,69823731201487537983512728),(1469,1139534965237235890),(1470,12544222866021097578525),(1471,1126004372998078621),(1472,9445777924012505727128),(1473,1540282755446382662),(1474,13208364209916567248966),(1475,6715317451105014849557),(1476,9445818464106941382829),(1477,218254266122244),(1478,7674638264415596716168),(1479,14093884496544566927454),(1480,140753059373269),(1481,140204578291884),(1482,1474685),(1483,12544348966810663755796),(1484,14130714927699528908848),(1485,833265998501306502),(1486,1544764912113598486),(1487,3137895),(1488,140752589594808),(1489,132506722246840),(1490,132506655137976),(1491,127008962560166),(1492,8302007728900404797638),(1493,986407080080064662),(1494,1261090910939324424),(1495,12987016787982039646225),(1496,1873515038850056200),(1497,1013430327178879174),(1498,38386973855493776128655380),(1499,1531274456545517588),(1500,118209782145156),(1501,130306356584580),(1502,101167217917973),(1503,1144052860663316653),(1504,14020088513049064480837),(1505,8191210155471317213334),(1506,977398777084911701),(1507,131956697178221),(1508,79167588868105),(1509,96722920826073214243053593),(1510,1153061709118447806),(1511,1616840100485316630),(1512,127004800630824),(1513,13134635782615975370820),(1514,7010591510958058078358),(1515,3136320334185749331972),(1516,7221305374369186113955629134807062),(1517,3547447),(1518,1531305793096949828),(1519,101167352160420),(1520,2109610786955640634247433762897928),(1521,98961750958101),(1522,896317493198864519),(1523,101167217672229),(1524,217707194990636),(1525,217709342736460),(1526,37783433354950489835978772),(1527,15200680126069894455316),(1528,4612172457770383466516),(1529,42540407589477549259031706479166587036),(1530,1144046262788087982),(1531,1148538865957093533),(1532,3023201),(1533,279807093712985204193264795680),(1534,116561924366501),(1535,10920981453922841731110),(1536,38387490413869084560539692),(1537,1540314091997552710),(1538,7674638254518985392264),(1539,1860056471401062438),(1540,85767611424789),(1541,886468435123296013548869959702),(1542,257522661737762751783578664968),(1543,38386973864497125079171097),(1544,14967038156),(1545,1265564827779727392),(1546,1072087508121807341853484490777),(1547,1071984270167023782),(1548,104465887043734),(1549,9335097462319832473764),(1550,13171484235866900856880),(1551,13208422760010325221446),(1552,12581165904211053658180),(1553,140754468946029),(1554,9445746394417134698656),(1555,77380144799408473029337248),(1556,77379554463061318959366301),(1557,77379554476576516559077533),(1558,828761848245624985),(1559,138001058799764),(1560,841876607301395186338562195524),(1561,7221171720671456093303293619249220),(1562,1153060609606951085),(1563,101167217582213),(1564,1153060609606951141),(1565,8855473099851636269140),(1566,1035945576267300947),(1567,8560329705971109666951),(1568,7969952822025031950489),(1569,1153061708313157822),(1570,124806919266468),(1571,1022418282630906004),(1572,77379997225458082443272352),(1573,9408852906269715513494),(1574,8449437547608159715461),(1575,1153061709117513791),(1576,828762948898250902),(1577,4685968442362444513312),(1578,76473819184913246393303190),(1579,13208364209916567396390),(1580,828762946816958503),(1581,111225861386506744800010288),(1582,131951059410985),(1583,8117310574342186369157),(1584,1080961229026295973),(1585,6494006103054195196039),(1586,954848893111279751),(1587,7010591510958326341767),(1588,1616862092597116990),(1589,9335065929974743187604),(1590,9445746396616224669791),(1591,1071984270167023814),(1592,7969952822021810364549),(1593,7969822202790015082644),(1594,1720444885033402430),(1595,138550680191030),(1596,9445881516150320775340),(1597,138553901416550),(1598,1278077),(1599,93701196901639459355156502),(1600,238048428556320),(1601,2018371264880340726817244098636197821916807177),(1602,1130533264211607716),(1603,1153061707238981804),(1604,1153060607593136300),(1605,125355601207437),(1606,27808430103891370167140360),(1607,29319587378409656903999496),(1608,15975348768584749056008),(1609,13208332683068297371689),(1610,1080994217999302821),(1611,76473413595259146729726109),(1612,140751918506168),(1613,31131979875570177766735876),(1614,1153061709319749822),(1615,77380587534779237883355304),(1616,1787959290313760772),(1617,14905424107008606674981),(1618,19185079000202562991574155212612394991954574284829274203693076),(1619,1837530776884428881),(1620,1130522268155822230),(1621,9445872513900143394990),(1622,10330320812410021150725),(1623,108202919607636520111366185),(1624,3173083187703512612868),(1625,1126004372998103197),(1626,95043827575565519507664476005488721147789334783524870),(1627,118209647976595),(1628,968373436224159876),(1629,37480722248671019093557292),(1630,31060210451951463534278800586503368436659979100168),(1631,123622995615113317506555912),(1632,123622995615113318110593049),(1633,10921224649951181832200),(1634,29322792850096258352003859894675200696128945520665),(1635,38388006895683750760792096),(1636,4685909893919564873760),(1637,12544222869319834026052),(1638,1396149973036482579),(1639,1396149973036507155),(1640,12987079838376621506589),(1641,12987079838376621940768),(1642,1153061709319692478),(1643,140754467790941),(1644,314466089898014508338383159316),(1645,1148540514956067020),(1646,1396161518378606614),(1647,18481945484205025410398123681146042059226376781236338080063513),(1648,7674777876553801015436),(1649,1026918033095172228),(1650,125358017388709),(1651,1148550411634589793),(1652,130307430326437),(1653,139103053717532),(1654,108202698242201285109932073),(1655,108202698242202934377373737),(1656,2843673081902491881812329727357395821679288328),(1657,8117540287063797440669),(1658,9335025395928627847325),(1659,1153060609606918349),(1660,8117540287063797440645),(1661,14941993317839235235844),(1662,108203546837467972772864070),(1663,1396183508611162150),(1664,11437229051169969717255),(1665,53199119357155448965939336),(1666,53199119357155448965890183),(1667,12987016787981905797152),(1668,6288240242294397210951375544066070),(1669,13023973324872827199510),(1670,12987070831176964505632),(1671,34155733477832074415423532),(1672,63145469517483155311602866460475883552),(1673,1032479775865302696979031826468),(1674,14647097614239015157764),(1675,67798092583308796981481665444505321504),(1676,76472970774313936876707985),(1677,972895730905170070),(1678,14429642884),(1679,1720444884831576111),(1680,4132476041012858945552),(1681,14094708658021262041135),(1682,1531274456948449348),(1683,13429788193594314162225),(1684,3099395315889445421062),(1685,1148557009375576286),(1686,1153061709319749815),(1687,1153061709319905502),(1688,126035128849273411609469005),(1689,10330559509787811454981),(1690,841829755485587614731245502468),(1691,13208337187768711766095),(1692,3837170491152367091720),(1693,1153061709319692471),(1694,13134568226422474448964),(1695,1513271053555212304),(1696,2515249074903823188992562502352900),(1697,9445872497403442266260),(1698,307042983687456031321362907180),(1699,107598235323386772811522116),(1700,16980598910),(1701,115465402853049207104331808),(1702,25389360799404313821626372),(1703,89464347758918367367462917),(1704,14942047361034562379782),(1705,89464348029139843910148101),(1706,1932061834005889044),(1707,10367538570177045381128),(1708,257506036793989633953746812936),(1709,115465402853036562720612384),(1710,1720480069539807326),(1711,972895727079120967),(1712,13134824933800324931652),(1713,12986944727638350618656),(1714,1720444884026376251),(1715,5111721884059016084216892993274004),(1716,122515776721209196289145663035161146605572),(1717,140204713058524),(1718,222105241526313),(1719,8892375605650314944687),(1720,140204713058477),(1721,71939646596774211270262934),(1722,1783495277937418316),(1723,1860056472475123774),(1724,2941239),(1725,9445881516150320652460),(1726,1824027674583752780),(1727,38386863039903750380847126),(1728,13245230645675735433224),(1729,1159778963442092906604959420985408352048832520),(1730,139105066926284),(1731,1720506457818873950),(1733,7674638251220450508936),(1734,999917878961684551),(1735,999917878961037335),(1736,77380587593332633263374534),(1737,15975128088354113134599),(1738,140754468831419),(1739,1139528917050818717)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753221,get4 s2753221 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753221 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fa437f83011641 0xf241e389d71aea 0x102a4ebc19b024a 0x1bfc33b440b8a36) (w 0x159c0cd8a811b06 0x25cc32a872e8cef 0x1c9422780ed0db2 0x14640ce8d97191a)) (q (w 0x1d7c59d86770806 0x1a4c2b3840b12ee 0xb2c0cd81251992 0x323c48f81e1196e) (w 0x23b469c82d513ae 0x6761d28b0105ba 0x32d437b86ff050d 0xb544eb8c8f033a))) (q (q (w 0x48418a8d391602 0x6761d2819b024a 0x113e1e483c71ad1 0x1c5c07686431ad1) (w 0x146c37b8c8d128a 0x33240cd8125089e 0x1adc2868c8c8cab 0x2b6c6b9467781da)) (q (w 0x100c6b446b78cfe 0x1d7c33bcd970cee 0x19546478977123e 0x66c0928cc9089e) (w 0xc042ab82868cab 0x275c19c8d33191e 0xb3416a8bdb0f76 0x10bc39b8c5311c6)))) (q (q (q (w 0x1adc32a8567181e 0x67430b861b12e6 0xc540cd811f024a 0x6766788979074a) (w 0x195633f8adb0c25 0x155e66c80ed0aad 0x102e1d2851b0816 0x113c6478677123d)) (q (w 0x2a7c6cb444f8ace 0x14740748cd88cef 0x1adc33b891e8d6f 0xe94664875f089e) (w 0x21e444e444f8c52 0x204c40c8a0f13ba 0xe2c12d83c31022 0x195422789770816))) (q (q (w 0x89411489730c52 0xe940ce82230456 0x332a0ceccf112f2 0x29ac3e9425b88ee) (w 0x113e36d84d68817 0x25c2397cd7710e1 0x2cc0428875033a 0x21d61d28aea833b)) (q (w 0x2d64ea8a0f0169 0x227624084db0959 0x251606c850d12d6 0x1ec443881670b3a) (w 0x157443a8aeb016a 0x1d7c08b8adc90eb 0x16142c58b9115a6 0x136c24089730c52))))) (q (q (q (q (w 0x29ae471873693af 0x25aa56dc6650e6d 0x21443a822b13ae 0x19da43ac19d0166) (w 0x25dc48f858b0ebe 0x1674074851b0cef 0x2d43d8887102ce 0x155a05ac55d074a)) (q (w 0xe9435b86770a36 0x2bac05a82290aba 0x155e3af8a9e816b 0x2cc0ce80b510e9) (w 0x36043004085810a 0x2ce30d85c30456 0x290205ac75314ad 0x2054595826503e6))) (q (q (w 0xd541ce82230786 0xb7c30f81511832 0x5920cec35f060e 0xd5233bc26b15ee) (w 0x20541118275175a 0x256235bc3c31602 0x2144b88975033a 0x21d63a98c9c833b)) (q (w 0x7840d181bb0171 0x18e45fd8add08a2 0x275e30f82df12ee 0x170c11588970c01) (w 0xf9c48f8973182a 0x14344eb87711a32 0x464257889d005a 0x13441ee8053001e)))) (q (q (q (w 0xb7c5e48059099e 0x120421389710c3e 0x21e465249d789b6 0x283c13a8b2b115e) (w 0x205440b881901b2 0x162c5e58ad31022 0xcbc1298aeb0b0a 0x25c44ba861f05be)) (q (w 0x25ac26d89d70902 0x345464149d792ea 0x25dc28d839517d2 0xe741cf83a310ea) (w 0x2d25d6c05d00c6 0x1a8c4bb8c0f8c6e 0x89412b867b1a26 0x34d40ac833f0456))) (q (q (w 0x229c68b83f70a1e 0x9d445788791982 0x205c40c89d5148e 0xf0c4088813102a) (w 0x1740318979175a 0x2eb616f861f1016 0x94c1d28cc51795 0x25d430f82df065e)) (q (w 0x30545758bac982b 0x275e4b8897513ae 0x22743b888cd15a5 0x3c4b9811907ce) (w 0x13441ee80530166 0x120426d8427099e 0xe5468840b392e2 0x23544bb86390a36)))))) (q (q (q (q (q (w 0xe7419b887510fa 0xcde30f8d3905be 0x143c65e867b0d45 0x32fc4538d1707ee) (w 0x9d459588af10f2 0x205c40c822b148e 0xf0c5808813102a 0x202c60a8979066e)) (q (w 0x34e416f80b312d6 0x275c4ba89710c3e 0x10e466f8d4c8167 0x187c6a9896b09b6) (w 0x21e40b28167182a 0x8a413a8b2b115e 0x2c0440a88171032 0x2cc57583a51796))) (q (q (w 0x25c44ba82df0c3e 0x275c1978253062a 0x18dc28688828167 0xcde38180b50e4a) (w 0x21604280b30339 0x168a059c51b0b39 0x330c1aa419d88b2 0x1dc636c83288873)) (q (w 0x202e26b86db0c21 0x212441c51b12cd 0xe944fb408583b6 0x1834162824c919b) (w 0x9d45a149d78c22 0x2d0e40883c293ef 0x5925d6c3a51afd 0x2bd25e5c51b1826)))) (q (q (q (w 0x8ac5804c138456 0x292652484969603 0x27bc1934c158b3a 0x320e152872693df) (w 0x2c6c647c2c70d1d 0x33dc05a4ca5993a 0x32f643c859c996b 0x122e37b848b0785)) (q (w 0x175c62b82550d45 0x12240074cc1915e 0x167451b87309987 0x331637b8730946f) (w 0x2812665c0890355 0x2f2502c6510a96 0x1d2a66fc2e9013e 0xc9a678c6850776))) (q (q (w 0x2144b64cf7822e 0x1c8c1528a40810b 0x34463a9870315e6 0x1b8268ac7590dd5) (w 0x10fc3484d1789f6 0x34e60748b969a33 0xa3a6a6c2b10785 0xf62173c2ed05ce)) (q (w 0x34dc2d04d69883e 0xf8e02183e29a6f 0x35ce4448ab70929 0x291c32183c71389) (w 0x358c2d149c593ba 0xe8c11883389ac7 0x3606119833c9aff 0x2b345f487771942))))) (q (q (q (q (w 0x10bc21585fc9b07 0x133a69bcd371b13 0x3b424d4d998b06 0x22843074d9b8792) (w 0xfc2450c72b0c1a 0x18163028d9d888a 0x14fc6cfc5330801 0x368e27186ee9b43)) (q (w 0xc9a5acc1d516b1 0x1fc446d4da58212 0x199c37b80349b4f 0x36ae347874a9b53) (w 0x1bba6d6c7610ddd 0x1bdc5674daf8eb6 0x169c2d54acf8c72 0x16ae2758dac8b4f))) (q (q (w 0x1c826d8c5410965 0x22bc3504db38c96 0x238439b4db590ba 0x36e6024824e9b6f) (w 0x1cca6ddc8af0d4d 0x30fa6decb6511c2 0x13ac6d74c3f8092 0xd54024817a9b7f)) (q (w 0x370e36484b89b83 0x28d62ce8a350971 0x154162860b049d 0x371e038817e9b8b) (w 0x1bba6e4c06b001d 0x2b142694dcb8ebe 0x116c3544dcd828a 0xb8422d8bfa9b9f)))) (q (q (q (w 0x374e23a8a349ba3 0x3756268844307e1 0x5f26ebc48909a6 0x376603581e50276) (w 0x168a6edc6670e6d 0x5ea6eec6a717f2 0x28d26efc059023e 0x178c10f4de18a1a)) (q (w 0x11c0bf4de38066 0x4fc0bc4de582f2 0x6d440f83cc9bcf 0x37ae04380c09bd3) (w 0x10cc33786ff1501 0x283c25b87370e6a 0x8542f44ded93a6 0x18a43764def8c9e))) (q (q (w 0x1834014860e9be3 0x37d65b28db69be7 0x1bb26fbc5c70bd1 0x37ee3ac8df98c5a) (w 0x37f631285c70bcd 0x5340074dff8c6e 0x134a701c1471c03 0x92c5d34e058902)) (q (w 0xc1c6338c189c0f 0x37e63af8df898cf 0x1672704c051049d 0x171c6f941a7834e) (w 0x18943764e0b8c4a 0x383e33687309c1b 0x12f4708ca3f0bf9 0x385651f86009c27))))))) (q (q (q (q (q (q (w 0x1a8270bc3fb0aa9 0x13645444a7594ea 0x38662a087289513 0x126270dcb9f0e65) (w 0x54c7024e1d9842 0x38860a683549c3f 0x388e2e186190bad 0x157c712c47b1469)) (q (w 0x13dc24b4e278a22 0x4a425d44f789e2 0x38ae2e386e09c53 0x12b26aacd550ff5) (w 0x2132716c4ab0062 0x38be19683270616 0x12c2718c1db02c1 0x147424d4e339c5e))) (q (q (w 0xe944fc4e3581d2 0x15945ac4e378aca 0x1a16342874e96b3 0x38e63a782c90391) (w 0x16ea71dc9d3166d 0x83c1964e3d88da 0x390633e87489c7f 0x12c2721c57d0e9d)) (q (w 0xf542584e458bca 0x39262c0874e9c8f 0x392e341858f0e9d 0x2182726c54f0e4d) (w 0x2bc44454e4f9132 0x39463818cf095e3 0x222a568c76115a1 0x110c2694e538ffa)))) (q (q (q (w 0x136c2684e5589a2 0x39661b583269caf 0x227272dc0e91699 0x1dc0ba4e5d8a96) (w 0x1f541364e5f83ca 0x12b420e84ae9cc3 0x359e6b384ac9cc7 0x2032732c2dd0785)) (q (w 0x1baa733cb6511c2 0xe943994e698c52 0x39b631286ea9cd7 0x16f2737c7fd0639) (w 0x14c2684e7183d2 0xfa426a4e73899e 0x136c7394e75829e 0x11243484e778902))) (q (q (w 0x39e6308860d0492 0x39ee26f87650dd5 0x137c62584d51cf2 0x312e1f6861100a2) (w 0x134a73ec64b0bd1 0x272c3504e7f80a2 0x196c10d49cb8baa 0x3a0e0f185b89d03)) (q (w 0x3a1617d83a50675 0x323e3a48c8f0e99 0x225c743cbdb15f1 0x2c561158b149d13) (w 0x135a745c3a50e6d 0x42c5494e8d87d2 0x3a4624084dd1d1f 0x1ca2749c6d71ce5))))) (q (q (q (q (w 0x12142564c499892 0x36563258d949d2b 0x17aa74bc2a70cc1 0x7440b04e998b8e) (w 0x3a763f888009d37 0x106425586d70e41 0x4a47424e9f882a 0x39c62c08e709d43)) (q (w 0x1bc2751c4871ce5 0xb7c3534ea58c56 0x3aa645786a49d4f 0xcb2535cbdb14d5) (w 0x17ac5a083d70062 0x3aae1b4820f16da 0x2272756ca390e6d 0x2240604eaf8216))) (q (q (w 0x10fc35f446b88d6 0x1d547284eb18d8a 0x34be3aa8d2e9ca3 0x5ea759c3f1099d) (w 0x121c5d54eb5827e 0x3ade1b286f09757 0x134275cc39d06b1 0x90413f4ebb890e)) (q (w 0x37060a08dc09d7b 0x1bba75fc1ed02f1 0x13a43774ec18ea6 0x3b163af86ec9d87) (w 0x12aa763c05507e1 0x9041aa4ec98a82 0x3b3608883289d97 0x3732767c1e702f1)))) (q (q (q (w 0x32026e6c0490096 0xd940464c81873a 0x3b4e3148ec49da3 0x3b5610780fd0651) (w 0x17aa76bc2a30435 0x27f419e4ed9894e 0x2e4c1d98cb29db7 0xbbc1748cb3851e)) (q (w 0x13441f68cc29dbb 0x26c52e4cc389aa 0x138c75b4a5d87da 0x3b8615f86909dbf) (w 0x10da5a9c20f16a5 0xeac5404ee387be 0x13943754ee58752 0x3ba63af8a789dcf))) (q (q (w 0x28da775c5c710fd 0x1dea776c51b0dee 0x32a777c0e301ea 0xdf40c740cb8192) (w 0x3bc61d8833286fb 0x275409489fd0675 0x2f6c42a4ef393a6 0x36662438d989deb)) (q (w 0x13521bec37d0385 0x17b277bc14509c2 0x189c77545ed8cb6 0x4b468082049dd7) (w 0x2b345f487770f8a 0x3be621583e48f8b 0x3bee1d2856515ad 0x3bf63f988dd0e69)))))) (q (q (q (q (q (w 0xeb25e7cbcf0c01 0x84a1d6c06505ba 0x91c60b4eff873a 0x294e52984b8982f) (w 0xca2780c06502cd 0x8641eb4f038dbe 0x3c1e10a8c1a9e0b 0x19a784c67d0665)) (q (w 0x2972785c8a70f32 0x31a42ff4a5d80da 0x3c3600483d898d3 0x1cca6d1c36b1b45) (w 0x1bb2787c3a5163e 0x3c4e3198f118eb2 0x1bb278ac4df1b5d 0x15943984f178eb6))) (q (q (w 0x146c5034f198dee 0x3c6e22283ee940f 0x1bc0ba4f1d8c1e 0x18a40464f1f8282) (w 0x3c8e33e88a09e43 0x1bc2792c4eb0de5 0xa9c32f4f2786c6 0x14646834f29884a)) (q (w 0x3cae2768f269a0f 0x37f2796c3650b55 0x10f42df4f2f8946 0x3cce203852e9e63) (w 0x37c25bfc30d16fd 0x2a8c24b4f358eb2 0x3c8e3148f229547 0x312279bc6530e51)))) (q (q (q (w 0x13646354c498a8a 0x2e7c5c74f398902 0x3a5e2128e969e77 0x395a633c35f18cd) (w 0x1d547844e578902 0x3a7e20b8e9e9e13 0x3b5252ec14f14b9 0xdac0464ed586ce)) (q (w 0x3c7e1b08f1e9e7b 0x271267ec61919f9 0x346eb49c58a4a 0x32d63818cb49baf) (w 0xeb2576c40715d9 0x186c60643ad83ae 0x3aae3188eaa981b 0xbda19bc753066d))) (q (q (w 0x3b5217ac2f50512 0x186c65742f78616 0x109e2428426995f 0x34c265ac7531969) (w 0x14641fc4d318a4a 0x170c0c54ed58a1e 0x33ee0728cfa8317 0x1ca46a186d71c89)) (q (w 0x391608b854f0e4a 0x1ca436b8ce90961 0x153c08b87251a86 0x3cfe5e4890699d3) (w 0x1ca4794cf290355 0x30c3d48b089e83 0x99418e82af06e6 0x1f743fe8b47067a))))) (q (q (q (q (w 0xabe11582fb17b6 0x1f74157829504c9 0x102c13242af8456 0x8ac30d82b10572) (w 0x30c3bb42b1995e 0x176419e801b0f52 0x2a6c4e489d5063a 0x170c17d87d50fa6)) (q (w 0x102e115861b03f6 0x1ff415780130639 0x11e441a42af85f6 0x349c3bb83cb0df2) (w 0x22fc00b840f0d32 0xabc44585d90bae 0x102c1348265007a 0x2b343c188271136))) (q (q (w 0x8ac30d86011926 0x7ec17d82b10b86 0x11fc41a42b1995e 0x2f5c41a440b8e02) (w 0x1f7c41186fb0796 0x2c0a23fc40f17d6 0x102c41a81b508ee 0xa5c158847f0e02)) (q (w 0x17642eb840f0d32 0x32bc64982af1116 0x1804134803d04ca 0xabe2e1822b0c36) (w 0xc72205c5c5116d 0x174134447f8402 0x1d5c58d45c5845a 0x1bee3ae8e3c8d33)))) (q (q (q (w 0x1b12411c3630dd9 0x1b1632982ef85de 0x209e64581e30355 0x20d6382853d0e49) (w 0x1ca245fc6331d89 0xd7c3774b03883e 0x327c25283269927 0x38f61b586ee9a4f)) (q (w 0x274c76d4f4389d2 0x10745fe4edb93aa 0x208a7a3c5e91e8b 0x394c2ec4f498c66) (w 0x27cc4e14e53863a 0xce27a5c16113e7 0x3d3e1b98f4d86ea 0xf625a2cb450bfd))) (q (q (w 0x24ea2f1c0330bc6 0x3d464af8997195e 0x14d47a9c5450801 0xd9e1b38da49eab) (w 0x9fa6d2c1230971 0x2c8a7abc06f047e 0x12dc0918f5987be 0x21ac2b64f5b9386)) (q (w 0x18ec2ea486b8fc2 0x72c0ef818e8bab 0x145424a418f8392 0x3d763bd8de907f2) (w 0x3d7e09583030679 0x291c2928bc10929 0xad433d4f6193ba 0x6d43d380f69ec7)))))))) (q (q (q (q (q (q (q (w 0x1e9e0868dc681ef 0x371e09c80fd02f1 0x23ea7b2c73b0dc1 0x3a291c8e70a46) (w 0x116c4ba4f67826a 0x3cc679885b89ed3 0x3da7b5c7531635 0x3db6094812b025a)) (q (w 0x3dbe23385470b75 0x3dc615682b50d4d 0x218a707c6c91c1d 0xfc0984f739392) (w 0x1cda098c33b0672 0x18f45404b999732 0x103e2ec85d7081e 0x3dd637e85690e61))) (q (q (w 0xf927bbc1e90385 0x15ac5404f799066 0x118c2004f7b8ad2 0x34b27bfc4691efb) (w 0x1b6c2584f818eae 0x1684203859c9f07 0x3e1e3af86ea9f0b 0x242a7c4c6311e4d)) (q (w 0xa027c5c4db09d2 0x24227c6c06f047e 0x260a7c7c97b09c6 0x269a7c8c9850ebe) (w 0x260a7c9c66d0ce2 0x3d227cac91309d2 0x1f3c11b4f498ebe 0x3e662fa8f978eee)))) (q (q (q (w 0x3ccc7cdc7e510c9 0x348416c8a809e67 0x3e3e7c58f8e85b3 0x9e27cec9e906a9) (w 0x1864634427980ee 0x1e427cfc5c30cce 0x7ec59c41b5836a 0x1f1a3c8c31d08fe)) (q (w 0x97c00a82050eee 0x1e46077821d0f22 0x1f1e0f5807702f9 0x3e865f487cd0469) (w 0x36b27d1c56b0e6d 0x143c60a4fa589be 0x159439b4fa78abe 0x3eae0948f4a9f53))) (q (q (w 0x30c020842b1645 0x270c2cc801b078e 0x21e424b8495096e 0x23744708a47162e) (w 0x3eb62b2847511b6 0x2b0419e86cf0bfd 0x13427d8cbdb1f5f 0x6aa7d9c4890296)) (q (w 0x2c0a0d7c1a9035e 0x7ec18e4b03883a 0xa04012827a9f6b 0x3ee636c87209f6f) (w 0x3eee07780e71241 0x2f7a7dec31b0bb9 0xfb43084fbf86b6 0x30c07b4fc18486))))) (q (q (q (q (w 0x158c2af8bea9f87 0x2dce11d8b729f8b 0x3f1e1b1835706a6 0x22f61ab8b731179) (w 0x2dce086835d1899 0x3f2617d81290675 0x183a7e5c04b07dd 0x20b41f24fcd8c46)) (q (w 0x8ac5a34fcf97d6 0x3f4e37b89ec9fa3 0x58a7eac667159d 0x36343014fd78f76) (w 0x3f663208a809b1b 0xac27edcb5f1165 0x27547e883a9053a 0x27242eb87d31582))) (q (q (w 0x186c2e181fb0faa 0xd447048352853b 0x2bc657885d69c13 0x3de27eec1290979) (w 0xf746014f798ef6 0xc41eb4c0386b2 0xcf43688e289fbf 0xd361a685e89fc3)) (q (w 0x12e27f1c10702e9 0x13c0c74fe58256 0x63a7f3c00d00a6 0x63e0068051009a) (w 0x3db27f4c14502f9 0x2eb27f5c4950036 0x2eb62b281db0252 0x3fb62b28e370979)))) (q (q (q (w 0xfba7f7ccdd1c51 0x12047164ff189be 0x2b142684ff38a82 0x274c5078a8a9feb) (w 0x175c1e482029517 0x80e00c82029fef 0xe1c7fcc38d0fd1 0x3f5630c8fd49ff7)) (q (w 0x3ff617e82ff1935 0x19a7ffc77b1065 0x4b460541b5836a 0x76c1e14c0b87c2) (w 0x1be428a8716a003 0x40161dc8bcca007 0x401e0a88ac509ad 0x4ba804c13f09a9))) (q (q (w 0x15473f500b81c6 0x2dbc2668c569cff 0x27f44518736899b 0x159409483a51c6e) (w 0x3d6e1e48f5a96df 0x2c82806c63b17f5 0x38dc7f689fd0bf6 0x4a41d28b6f0aca)) (q (w 0x2b044428cc0a01f 0x170c46488cf11a2 0x404623a84949983 0x237c35183bf13d9) (w 0x18e456088931152 0x1562809c6f70cce 0x156625584af0216 0x405631e863b1501)))))) (q (q (q (q (q (w 0x20344fc89fd1145 0x27f61d288a38252 0x2c0280bcb19171d 0x13c1f84b01874a) (w 0x3f762b28fdca033 0x406e2b386710e61 0x9b280ec5151a49 0x26da80fc1f705aa)) (q (w 0x26de242830f028e 0x40860fe83c90bb1 0x12da811cca102c1 0x32c2707c42b1c1e) (w 0x149438b4cb1818a 0x409e6a88166a04b 0x40a65f482291715 0x1c5a815c2df0d51))) (q (q (w 0x329a816c6f909e2 0x40be2ce85a10a22 0x40c609181270ef5 0x40ce650866f17d1) (w 0x2e3a81ac05307dd 0x329c2d050378dee 0x40ee0948a2ca073 0x3f8281ec03d1715)) (q (w 0x3f86094803d0076 0x40fe11b878f0f95 0x2b32820c1510fc5 0x27b2821c3a70742) (w 0x11d47b04c1f983e 0x411600583d69ec3 0x2e3c823c6c70bfd 0x1d47f150498cce)))) (q (q (q (w 0x67628f819c9fc7 0x302a825c12d1715 0xae42ff4c0b8466 0x1c3d642b98566) (w 0x9c1eb41318262 0x39960ee8e648f5b 0x328a826c50d0b45 0x49c0b14ca38fde)) (q (w 0x10c135504f80ba 0x1a9a828c3e5007a 0x3e02829c435085a 0x3ffc77c4f818b02) (w 0x1dec1f084ba9fff 0x13c46925055a062 0x415e8218fa29a4b 0x351e1e38d470929))) (q (q (w 0x15ac25b84331989 0x41662bf8400998b 0x14b282dc1d700d1 0x12da82ec7e510ca) (w 0x1e64034505f9df2 0x151c0d5479987f2 0x418e8188ed4a0c3 0x1cc2832c04304d1)) (q (w 0x37a2833c7270dea 0x5c6f45069881a 0x10c400b8b32a0d7 0x270c27b84bb02c6) (w 0x11d424b8499081a 0x41be64d8bfea0db 0xc12838c5fb0e6d 0x3d841fc43058eee))))) (q (q (q (q (w 0x41ce2b4856b0dee 0x416a83ac3c10151 0x407c821505b807a 0x1a241dd8332a0ef) (w 0x25647c08978a0f3 0x95612a8c569f03 0x22da83dc38112b1 0x13d47ba83e50bf2)) (q (w 0x100227aca0f07ee 0xd7454b507d8ae6 0x2a02840c10920ff 0x376a841c3df044e) (w 0x184262cd04918b2 0x35741a950858496 0x18dc6b04d5d8dea 0x353a6b0c7291a86))) (q (q (w 0x641364d4f8026 0x10cc35050878026 0xb3c5f450898856 0x402e07a900a859f) (w 0x1cd421986fd07f1 0x7d44f3508b8e6e 0x15a4f3c1fb05f6 0xdcc39a508d8136)) (q (w 0x10cc7bc43738dfe 0x188c33e8c6e8867 0x219441283cca11f 0x1922412c40d0a5a) (w 0x14545f550918826 0xb5c16750938a4a 0x25bc2a4891e859f 0xab40da826885af)))) (q (q (q (w 0x9945c58be9059e 0x30c09742cf9936 0x2fa438088b6a12b 0x125c83484988e03) (w 0x26615b8098a0d3 0x425e6f484050b31 0x100284ccd2d12b1 0xf4832509b8142)) (q (w 0xfc01c8268a0cb 0x3b5a832d0650976 0xc5c45b402b8056 0x8ac396840a862f) (w 0x3f32205c33d0676 0x2cca76bc5c70cfa 0x1cb445b4b338036 0x3f3631185e68e5b))) (q (q (w 0x1cb4666c12b1999 0x10a4200472d8606 0x427e32c821aa13b 0x3f32850c6870801) (w 0x10c47e74fcd8b8e 0x42961d18acca147 0x2cce24b8b330929 0x17a2853c22b2145)) (q (w 0x42a6317820b0c9e 0x1d3245ec3b91179 0x4f41dc8a450db2 0xfcc1fa856ca157) (w 0x1a161dd86848adb 0x722856c5c30bad 0x29609d80a506fa 0x23b2857c03d0975))))))) (q (q (q (q (q (q (w 0x3a62858c17500ee 0xe345664e998c4e 0x3bc4a650b3870e 0x21bc2b650b5921a) (w 0x21be1dd8e388adb 0x16ea71cc6590e45 0x3cc48f50b783c6 0x249285dc9472173)) (q (w 0x239a85ec1df03ce 0x28ca85fc1df03ca 0x1772860c7570a92 0x83c74c45dd8c72) (w 0x146c292886a9d33 0x21c33a50c389e2 0x3efa33ac1ab034a 0xebc14750c5841e))) (q (q (w 0x81c7df50c7876a 0x161c2c784009f7f 0x9042c78daaa193 0x291452190ab0db2) (w 0x7745d74dab8772 0x2e1e5c38904975f 0x2c8a855cb5b11fd 0x36454b50cb8792)) (q (w 0x433e1838ecaa19b 0x3334868c2b3046d 0x10ac1fc50d39ebe 0x16846698f852062) (w 0x43562b2815701da 0x435e037813b02e9 0x1dea86cc2b5046d 0x1cca86dc0df01da)))) (q (q (q (w 0x170c6a350dd8cde 0x241a86fc9c9148e 0x2f0c14750e181de 0x19bc35150e3a18e) (w 0x38c07a8b08a1cb 0x3edc110827aa1cf 0x43ae1d78a98a1d3 0x2faa876c06f001d)) (q (w 0x8d2877c2350f9a 0x436439b42358566 0x17346f450d9968e 0x126418e840d003a) (w 0x43ce5078e6aa1e3 0x1842767c13d1d9d 0x183a78ec62b1e3a 0x2fe435350f597ea))) (q (q (w 0x2494074890ca1ef 0x43ee51f8cfca1f3 0x43f61ab82c717e9 0x21e44e190d5096d) (w 0x417286ac47516ca 0x3efc86350ff881a 0x2d6428e8a489f7f 0x3fdc24c4a4988ea)) (q (w 0x38027fbca471392 0x380654b81010226 0x38067008fbf1831 0x50606481411415) (w 0x3240a08aff0239 0x506700848f152e 0x17240678c550dc1 0x2904862811d040e))))) (q (q (q (q (w 0x2a5c5068add15fe 0x5048678355047e 0x251c7008307091e 0x282e3a98a328283) (w 0x2d9444988e12091 0x1d842764c5590ba 0x3c7e0ef8f1e9c03 0xa3c1768fcb0501)) (q (w 0x21fc1638bf5088a 0x1b741ab862b13d2 0x1bb2176c355061a 0x82c60d4fbf8c56) (w 0x5061b18140a19f 0x399e2b28e671385 0x27aa880c6810c1d 0x1fe23a849900fe))) (q (q (w 0x10b421a8db51c51 0x38a221ac86b0862 0x275463f4db59c2a 0xcb406c8bed17de) (w 0x1e1e3c38b9698ff 0x4172881c2311501 0x74442f505d878e 0x27246a3908aa20b)) (q (w 0x21cc363877b148e 0x3eb4284873501e2 0x29245ac8cc90aca 0x75428e8475074a) (w 0x159471b89c2a20f 0x1ee45b2906ca213 0x442e4008807148e 0x722682c06d1a09)))) (q (q (q (w 0x306c14742bd857a 0xa0c15d8b53188a 0x4ec50f428384fe 0x1ffa50fc00f00de) (w 0x435c5b44b5397a6 0x2f4e616820d03be 0x4b4883510d8212 0xfe4605877aa21f)) (q (w 0x443456e51119366 0x43b603a90eca21b 0x444e147830906cd 0x17a288ac397124d) (w 0x2e2c7e251179776 0x33247d68ddaa233 0x25cc28e81d5074a 0x25bc2b2891f12ea))) (q (q (w 0x13ac50f511b92b2 0x9fc121800e943f 0x44763158a7102e2 0x3f461688bf2236) (w 0xffc052511f821a 0x21cc2ce855d191e 0x1c0c24b816f148e 0x14740ea8ec10ea6)) (q (w 0x247c4b78979001e 0x22fc88e80d908ea 0x447c08680fd185a 0xcb407e810d143e) (w 0x447640d88b4943f 0xa0250fca1f12e1 0x183c78e82bf00de 0x444c1b3823d0dba)))))) (q (q (q (q (q (w 0x30cc5568c30a23f 0x1bf44d9840e955b 0x1fc44e48b170dfe 0xaac17c88db11ba) (w 0xe9488983670e6e 0x11d488d85650cce 0xd9e2e1820703e6 0x30c665a865f0169)) (q (w 0x25e2619cd730bb1 0x81c4ac83671862 0x25d42d5896f143e 0x5048868973117e) (w 0x18ac103911e86cf 0x1ccc332860e9ae7 0x28d4070910ea227 0x14740ea8a490aca))) (q (q (w 0x35cc48f896f12f2 0xd9c31586ed0ea6 0x11d425a85ab12b2 0x25c40a0910d143e) (w 0xa0e107828286cf 0x18c417bc2f721da 0x23b21b3d10d06ce 0x1f247fb427984f2)) (q (w 0x27f446d82db20e6 0x199c1d28733159e 0x25dc4ba8bc70dee 0x1f264b985c3120e) (w 0x1d944ac832d01b2 0x11d43e44a1f88ea 0x18cc19680d912b2 0x5041298a1f1576)))) (q (q (q (w 0x9ea3e4c97106ce 0x23b250fc23d05ca 0x2d340368ff783ae 0xdc12183e504fe) (w 0x44c5f5800f105a 0x149428a856b0202 0xe5c5f689fd123e 0x241c4bb8bc70dee)) (q (w 0x11d44ac832d01b2 0x2e942f883670282 0x2e8a3e4c7c90c56 0x145421a4ba38c66) (w 0x4a423a855d18fe 0x216438987f0886b 0xbe421a89c3145a 0x36470e83c7064a))) (q (q (w 0x4a42c98475065a 0x25cc4ba8bc70b86 0x25e43ad890712ee 0x25e221ac9591746) (w 0x10d431587139e2e 0xd9c0a087c912e2 0x217c06c832c886b 0x25bc094851b03b6)) (q (w 0x11d44ac890712ee 0x10d61b38141086a 0x22623e4d0db07f1 0xcc439948998d9e) (w 0x2b0450788b70bfe 0x170c3338e231102 0x41ce0218f7898ff 0x2f6c4e9833f1c52))))) (q (q (q (q (w 0x43b6094888b1102 0x2d8c886c8010675 0x17742eb84930d9e 0x11d406f80ed21da) (w 0x416c71445dd8252 0x1ee45b2816102c6 0x22245ec4b638252 0x214c1e48b63100e)) (q (w 0x17745f690930f2a 0x31fc1d289fd0ad6 0x4a412984750dee 0x424c1e38c328bbb) (w 0x3b486d8b8b07f2 0x430c24b485381be 0x302c1ef902d10a6 0x2adc4688e291386))) (q (q (w 0x222444389d31582 0x25cc2e18e231102 0x17744bc8f170c56 0x25dc4ba8129178e) (w 0x50423a8959120e 0x177621a81f306ce 0x31a5b1cfd710c1 0x17744b840c78302)) (q (w 0x302c42945dd9746 0x217c71385c31366 0x76c4b98859111e 0x1bc44ba862b1a26) (w 0x146c73389791e26 0x241c4bb896f0252 0x7cc0a0847512b2 0x12d42ee84ed086a)))) (q (q (q (w 0x10d64b88367091e 0x1776319875f0de5 0x1fe07481d100fd 0x3a448f8c2f15a1) (w 0x1cb43bd485381b2 0x1ec41f083f913aa 0x2d3442f84f10ad6 0x11d40e88fab13d6)) (q (w 0x3594881472d8252 0x199c2b48ee50bfe 0x2b4403f891e9747 0xf7c5d189790e06) (w 0x2b045078e291386 0x212c14d863b13a6 0x11d424c8aaf1c3a 0x214c2e189590252))) (q (q (w 0x18dc0f98c7e8537 0x1b6437a8729064a 0x164c48f82d715a2 0x170c23a872d0ec2) (w 0x214c3b08fbf12e6 0x21aa396c8bf12ea 0x2d3442f83df0a2e 0x4a423a81d11f56)) (q (w 0x25e43818ad1123e 0xa6c1e383c90e5a 0x25cc42988bf12ea 0x25642c987611f7e) (w 0x18f414986a28537 0x8c41d48ee5081e 0x23842ff8ddb1eea 0x272486f8893115e))))))))) (q (q (q (q (q (q (q (q (w 0x216442e8b6507be 0x199c2e189c31c26 0x25e44ba89730aca 0x25bc76085dd1d4a) (w 0x241c094829b09da 0x11d425a848f12b2 0x50621a83670282 0x25c214dc1d10785)) (q (w 0xc45dd41418282 0x31141b3c5eb0bd2 0x123c10786311c7e 0x369c6b241418282) (w 0x1cca21ac6ff0602 0x28d228bc33b0d96 0x3840ea9107025a 0x1cb62b284750a3a))) (q (q (w 0x27025d1c7531575 0xc2452c4bbb874e 0x341252cc327065a 0x3f840b24bd985d6) (w 0xf841198e149817 0xf7c4204c33a0aa 0x31fe2b184531083 0x44226d3c51b10bd)) (q (w 0x8c42ff4e158252 0x18fc7ec4e1d8cd6 0x14dc2a384009c7f 0x5060a089469ccf) (w 0x30ca610cc210929 0xda40a04c338b86 0x24623180908283 0xf0a772c9f702c9)))) (q (q (q (w 0x1a343a84fd785a6 0x3f663ad86ea8d1b 0x2f32816c3d7164d 0x152474150558e06) (w 0x35ee6bd8c86a0b7 0x1ce20a0c141128d 0x21745b2889311c2 0xf7c2b58671096e)) (q (w 0x430e3188aba8e73 0x2ab234cc6870d31 0x8045544aad8212 0x15ac01e8fcea1db) (w 0x21640b189c30976 0x502881c4750f66 0xb4c872510f8722 0x443e8878976a237))) (q (q (w 0xbb288fc6650c25 0xc5c42551218482 0x384a18bc499155e 0x24aa891c56b07be) (w 0x414c435512583da 0x1ee455b906ca24f 0x41b63fa87fb13a6 0x3c9a894c2411e39)) (q (w 0x1ecc0b1512b944e 0x3f1e8638fc6a25b 0x270c19e843120e5 0x25ca839c4750976) (w 0x1d044f4512f8c56 0x44c61208ecb06ae 0x315a6e8c1dd1ba1 0x7cc71151339c36))))) (q (q (q (q (w 0x44de5f2800ea26b 0x44c289cc0f31491 0x77c7f1513b8c56 0x44fe2468e2aa27b) (w 0x2a028a0c66d1501 0x1bc28a1c5250a2a 0x1a5c5f651458c62 0x146c23a86f71e32)) (q (w 0x291c50788730b32 0x146c23a84971096 0x37fe1e28dfe8d2f 0x168a34bc5650d2d) (w 0x31628a3c1d908b6 0x21745b2889311c2 0x2f0e1d98bc2a293 0xd8445e82891b55))) (q (q (w 0x36ae82f8598917b 0x16fa82fc3b506b1 0x534894514b88ce 0x21ae27b886aa253) (w 0x4536400850d04dd 0x3a0a8a7c6311045 0xd8c7df4e838b02 0x454e31886eca2a3)) (q (w 0x3d628aac6310dd5 0x2e7c6ed4f5987c2 0x447e1ee911e973f 0x3dd41f082b321dd) (w 0x33f46ed90492246 0x11d42e1866721be 0x2174449885904a6 0x43be4e18b6511c2)))) (q (q (q (w 0x387456681ff081d 0x1fc444987ef0dfe 0x217428c850f1392 0x270c516912310b2) (w 0x170c17d856508ea 0x1bf488851578cce 0x1fc458b889108fe 0x236c46e87fd21be)) (q (w 0x159423a8ddb11c6 0x455c09585c305f6 0x455e22d86a6a223 0xc74834801d0931) (w 0xf0a8acca9b148e 0x1f0a8adc1dd05c2 0x81428781810f7a 0x4ac3ba838d070e))) (q (q (w 0x456418e84970006 0xe3c17d8a9b148e 0x22bc7b8420588ea 0x2ddc86c8f9711be) (w 0x45763b687cb074a 0xe3c24c905d092d 0xf1c865505d948e 0x125c00e8824a197)) (q (w 0x291c1c7831d0932 0x11d419d88011536 0xf24876482585f6 0xbac172828ea1db) (w 0x212c2fd8e3aa2bf 0x3eb424a873721b2 0x191c7de4e3b88ea 0x3e5c46d82851392)))))) (q (q (q (q (q (w 0x146476a873921b2 0x94c23a8b771c76 0x227c1d2910f0e22 0x4b43b687cb1dde) (w 0x50407180f52212 0x10dc28c908a8c8f 0x291c5b288e3092a 0x11d4400880717b6)) (q (w 0x2b0c46b825a9c77 0x3bbc1d28e3b0c8e 0x191e0a09109025a 0x422c86c8b67166d) (w 0x11d41fc8fad0e72 0x270a46bc14104a6 0x293c8ad4b679c9e 0x8c43804a4f83ba))) (q (q (w 0xce41c68dab0b86 0x291c5ed89d310e6 0xce617d88551096 0x4362380c45b149d) (w 0x283c21b87370bf6 0x1db45bb87cb13a6 0x2154425820117b6 0xe9423a84991552)) (q (w 0x293e884812b025a 0x40e219cc339092d 0xe341e087e91f4e 0x31c3b64aa988ea) (w 0x11fc03487930f7e 0x126442a83870ffa 0xf1c1e48798818f 0x58c0e881d7018e)))) (q (q (q (w 0x3bc82e87b302c2 0x1b3c3658316818f 0x1e6617f90cb062f 0xfe45f4863b2235) (w 0x1ff423f877b1716 0x126442a838d070e 0x22ac09187bfa196 0x11d43cc905d018e)) (q (w 0x3bc887871104a6 0x42bc0b140c78282 0x36ae09387b310b2 0x393e24c90ff092d) (w 0x44627dec7772085 0xf2483150af9a0e 0x432e23a8499092e 0x415a88cc2d30d51))) (q (q (w 0x43fc296866d107a 0x1bf41e08734a0af 0xe3424c83c720ae 0x2d940e88a4711c2) (w 0x270c5168f4b10b2 0x3bc887871108ea 0x22ac3df50578282 0x14b23dfc79920ba)) (q (w 0xf248188869071e 0x3bc23a8499092e 0x3e8c1df86a690d3 0x274c50788af1c1e) (w 0xfcc434884b10a2 0x48c09387bf0cda 0x443c38880ef20ae 0x3bf2434c4750282))))) (q (q (q (q (w 0x125c1c690f12086 0x383e24c83c90eee 0x1fd44e984f5096d 0xf2481888331c1e) (w 0x3bc23a8499092e 0x13d637e81270246 0xe3423f8fbd0e69 0x215442587fd141e)) (q (w 0x49c09180ef09ea 0x75c22e44f58dfa 0xb4c3378c531732 0x21241c68acd2086) (w 0xc5c1e490310eee 0xfdc1fa84f505fa 0x415c091812710d2 0xc5e0a080ef08ea))) (q (q (w 0x21cc23f90630b39 0x432c42a8a470ffa 0x2b3227ac1db01de 0x1ddc1c385d32232) (w 0xe3423f821d0932 0x21dc3fe8a47115e 0x114c2d0887d10e6 0x76c077847509ea)) (q (w 0x41aa27ac1270246 0x44322e9c1270246 0x15ac2b483a520ba 0x2daa434c2fb08ea) (w 0x185277ec23307c2 0xb846e7505787de 0x238469f8b5e9b9f 0x235c6648ac303ba)))) (q (q (q (w 0xe9432383c70926 0x1ddc3e78eef1092 0x191e0a080e301ea 0x19b47d18b1f22b9) (w 0x94c2878ed5194e 0x235e3bd83a50282 0x3d643348e111365 0x11d428c850f1daa)) (q (w 0x34fe1cf90a496bf 0x20962b483a51049 0xa3c708c65914ad 0x3ac2437c86f1786) (w 0x18bc3258d9505ce 0x114c51c873085cf 0x13d436587990cda 0x3d2c09384751f4e))) (q (q (w 0x13d607781db0aca 0x1b741869101051d 0x1002317d0c706b2 0x10c487f4a3988ce) (w 0x3eac1e08b669787 0x365609482fb01de 0x3b541cf83a31ff1 0x76c2b189db10be)) (q (w 0x3e8e3b0896e9d63 0x21a44124ff9a21e 0x29ba434c129104b 0x418e7fc910f0aca) (w 0x316472f912111ed 0x238442e8893027a 0x2c3488748f796ca 0x397e1b19120961b))))))) (q (q (q (q (q (q (w 0x4f48a4906b92e6 0x25644838363096a 0x270c8878753161a 0xa7c7ab50a5a0c6) (w 0x1bc0be86e31f1a 0x1d4c25a906a9eaf 0x3bfc5cc4f8da21e 0x3c22d82e1061e)) (q (w 0x44f40ef8f1f2162 0x3d5c0074eff86c6 0x77c89e8eff01f6 0x3e34333891f1f8e) (w 0x5047fc913920c6 0x43dc5d74eff86c6 0x241a78fc45b05c2 0x1d7c4ba89591dfe))) (q (q (w 0x25e4852811f221e 0x3a1277fd10f0ea6 0x418c4e1886117b6 0x42c27abc1411dfe) (w 0x42fc1b6811f01b2 0xe948318b0d0e02 0x3d5c0a08ff92272 0x2fd47054f8d9dfe)) (q (w 0x15c17582e50442 0x15e121828104fe 0x376c888915911b5 0x9fe1d282fb08ea) (w 0x3c4b9809b00ad 0x1f1c371827f227a 0x247c47680fb00ee 0x1c0485f8f8d2162)))) (q (q (q (w 0x1d4c18a836d161a 0x47c831910f0ebe 0x44e47ab812b025a 0x3bfc1d281411ff2) (w 0x236c56d4057920e 0x1f1e48791591c16 0x443c3a9805712f1 0x412411a8dda80af)) (q (w 0x329c22987d11f9e 0x21cc21b85a11f0a 0x291c4e98ac1141e 0xe9c55442359096) (w 0x283c43e83870152 0x1ecc3d887bb22b2 0x1264834801702ce 0x365412984f5046a))) (q (q (w 0x49c58684751f4e 0x3bc0ed8f4b0246 0x5047fc906300ae 0x15e887875312f2) (w 0x8d685a905b11fd 0x16f22eec5dd12e9 0xb5c2dc47d189d6 0x289c11a90bd12de)) (q (w 0x443c18a855d0aca 0x50407980ef00ae 0x289c1b686ee846b 0x3bc02b8adb920e) (w 0x22fc4ba4b0d8282 0x29e277fd10f06da 0x191c4b882e71696 0x3d244829109025a))))) (q (q (q (q (w 0x443c77f891311fe 0x50407780f300ae 0x2562173cb0d046a 0x21845ed8e8511ee) (w 0x7ac858811f1386 0x25cc3338f1f11da 0x12d41b68fbf123e 0x3cc06c872b00ae)) (q (w 0xb9c58682350282 0x8d60a080ef120e 0x5541b68a270bb9 0x2562173c907221e) (w 0x3d244ba45dd9046 0x21a46ca464792b2 0x1c440a082e70c8e 0x3efa173d10f046a))) (q (q (w 0x23de489886986da 0x3eb2586c647221d 0x422c6c883f70a1a 0x1dec2b283dd1ef2) (w 0x2f6c47090d89b23 0x364459b886116ca 0x293c3bb83c70f9e 0x3efc1b687c721da)) (q (w 0xbec129847512e6 0x4b41d285651b2a 0x364631991090256 0x20ac76a833907f1) (w 0x1db43bd8b8b078e 0x159423a90ed149e 0x4424095812d074a 0x2ddc8388b828673)))) (q (q (q (w 0x814400885911b6 0x94c23a87390672 0x4b41d28565046a 0x2c340a082e72212) (w 0x25cc6c888f69dff 0x15945868d951dfe 0x15c887814105ce 0xd8c37742e7846a)) (q (w 0x2c36513895911ef 0x12ea6c8d12f0bb9 0x31c09383e121f6 0x15c23a914f12e2) (w 0x25642b4856b05ce 0x31e02b8d91161a 0x15c8a7831712e1 0x2c34063895905ce))) (q (q (w 0x26c54640c780ae 0x42c47f180fb001e 0x10dc03b81eb07ba 0x47c78f914911da) (w 0x13b4877891f0cce 0x208c3778971225e 0x123c4ac8363229e 0x164c1738057096a)) (q (w 0x50406391390aca 0x1efc8aa8970818f 0x4a4096812b144e 0x11d42b58569104a) (w 0x8d402b910f0e22 0xc5e063814105ce 0x41723dfd12f0dd5 0x291c8ac8e0f0dfa)))))) (q (q (q (q (q (w 0x1ce447188db0ffa 0x4b409587bf1bb6 0xc5c6ca8b67144e 0x15c887871108ea) (w 0x50417d82e7046a 0x422a18bc0c7074a 0xfdc5da87399f5a 0xce446b877b078e)) (q (w 0xdb43e390ed149e 0x4ac13f89731f7e 0x15948848d95025a 0x31c17d83a5062e) (w 0x94c23a823505ce 0x22f2063c0570282 0x164c2768979027a 0x25645868f4911ee))) (q (q (w 0x15c88784b5091e 0x3e042764235818e 0x55425a848f11ee 0x443c02b80c712b2) (w 0xdb44834235846a 0x245c43489aa84ff 0x163c3438f6a85cf 0x23fc3928b4b062f)) (q (w 0x25cc376836d0f7f 0xe3c1738703225e 0x5048878057018e 0x21a6063897885cf) (w 0xa841528dd104f1 0x1c8c618850d0c6e 0x454c38182510e4a 0x9461b68f1312ea)))) (q (q (q (w 0x163c39285510801 0x9441dd88750b0e 0x77c1b6870321ae 0x34146e888ec84a3) (w 0x30c428686370542 0x25d438187250e46 0x94408380fb001e 0x3c4c8a9891f03be)) (q (w 0x2fe42d0425186da 0x94448342798d42 0xe3c17385f110d2 0xcbc02b910f15b6) (w 0x3ac2128c141046a 0x4a46ca80ef08ea 0x13dc5e18e2885cf 0x291c5b28499092e))) (q (q (w 0xe747e48801100e 0x15741738979193a 0x9440778d95071e 0x50423a80c7046a) (w 0x15e02b910f0e22 0x28b4063c50d0e49 0x361c6f9423581de 0x3f248a6872484a3)) (q (w 0x22f656082ae90d3 0xc7472987f50792 0xbec0fd85c3053a 0x235e0fc89e6853b) (w 0x3bf247bcb9d0971 0x2a9424b49e7825a 0x1ca431b8866951b 0x16ea433c50d0926))))) (q (q (q (q (w 0x3f42552c4430876 0x2d4256dcbdb074a 0x2c363458449089a 0xb1c1648b05174d) (w 0x3d625cec691058a 0x216486f87f10dfa 0x170c23a89c31c26 0x12e408f8c589787)) (q (w 0x2fe64e98ac1141e 0x1b2c17f8f59202d 0x1bfe37f90829a0b 0x222c44087dd1179) (w 0xbec2e181fb0bae 0x32726c3c637117b 0x1d2e381874b0892 0xcb472c85e114f5))) (q (q (w 0xffc27c8c8e94f7 0x1c9453d81090aaa 0x1894381836b196a 0x2e765868b9c9b23) (w 0x179a707cf1b13ad 0x60c32c8c1b109a 0x11342248a6921c6 0x4f42e386250d16)) (q (w 0xfbc1628ba694d3 0x381a534ca690d22 0x4f4534824b21fa 0x95c2e6893c94d3) (w 0x291c0b184910932 0x2d9436987bb0ffa 0x23dc37a886110b2 0x4a417d82351386)))) (q (q (q (w 0x3c0211ac0ef08ea 0x3241aa41d983b2 0x1b3c55745cd849e 0x440c1e384989c27) (w 0x12443fd8a9b156e 0x2a6c0fd84909d63 0x4a47e488012216 0x7ec7584efd81de)) (q (w 0x3ac609480ef08ea 0x12443dd825702c5 0x270c83688f710c2 0x3bc23a812905f6) (w 0x2d8e5b189c29dff 0x3c4e1ee8223174d 0x1fa40b1840b0f61 0xcf424881f504ae))) (q (q (w 0x442c83683a90756 0x11d409482fb1dfa 0x3ac2205ceff01de 0x8d42b480ef053a) (w 0x221c43142358816 0xa7642a88510ffa 0x218a758c4f90801 0x1ca43fe89c90c6e)) (q (w 0x12e4286886110b2 0x60277ec475145a 0xbf464d47bd8f7a 0x2b0445b863d18ae) (w 0x3bfe2e1884b053a 0xfe27abcabd10c5 0x38446434f818ad2 0x3502708cc9d0776)))))))) (q (q (q (q (q (q (q (w 0x341c669805d08a6 0x11d40b28a350b42 0x21c443087bb01da 0x3e362b289c313a6) (w 0x1a3a3dec7bd103d 0x2a8c23f468f858a 0xf247bc4aa381ea 0x3efe1648b049f5b)) (q (w 0x3f8e096822911ed 0x2a8a7fcd0891f9d 0x405e07a83c91c26 0x3de41f983f70e71) (w 0x17aa1fbc0f51dde 0x184239cc5e7213e 0x4084157505d80a2 0x20144e48acb1126))) (q (q (w 0xbec0fd85c31002 0x41ae37a8b20a0c7 0x41265608a0f2091 0x73e03281cf1ab1) (w 0x272424b8cd710c5 0x1842431ca9b148e 0x28405c4cd7a1ea 0xa3c7df8610a0db)) (q (w 0x3efe186834313d2 0x212a838c65f0e4d 0x3ec624b88551f62 0x2abc1e4877b16bd) (w 0x187423a85c303f6 0x420e8458b3696bf 0x1c1c6f98681051d 0xb5a844c6530daa)))) (q (q (q (w 0x194c147509f871e 0x1c1c6b78729214b 0x427c85ec7250daa 0x554276836f0b26) (w 0x432e4a384b5091e 0x194c86bc3b3051d 0x3c2605a8f0920f2 0xe3411283731599)) (q (w 0x2d945ed88e116ee 0x2a341fb8b3710c2 0xe940fd8aa30eee 0x11d417d85651fc6) (w 0x1c921b9d1090256 0xdcc28687292112 0xd944ac8f0912f2 0x1bac8658907144e))) (q (q (w 0xdce2f889470dda 0x25c21fbc2e91719 0x420a1b9c62906e6 0x1dec3fa89d3141e) (w 0xbec23a90ed063a 0x15941d288c30256 0xdce3af83729547 0xc7235fc2bb0d7d)) (q (w 0x157c2cd4b8d8152 0x212476a83f908be 0x7640b089b32062 0x216443983c9078e) (w 0x170c4318aaf0f66 0x3bc0ed81fb0c36 0x11d448b89a51356 0x117e5bf828e83b3))))) (q (q (q (q (w 0x194c38183b91ca2 0xd04370459b816a 0x155427c84fb10ea 0x1c0c392859b196a) (w 0x123c376836503b2 0x164c3af85c90d26 0x186c80b88bc83b3 0x25c44b9895903f6)) (q (w 0x2d439286370a1a 0x11d40ec89790e06 0x22f44ac41d98ebe 0x1aac2868ef1202e) (w 0x2d439286370ca6 0x25cc4bc81fb0e06 0xd063af861712e2 0x25e4381909f0e49))) (q (q (w 0x2126512836e8b37 0x11d41a081d90b35 0x7664a3875f06e6 0xd0607781db1829) (w 0x41944e19095092d 0x22243ee89d3156e 0x15941a0888b1102 0x12d45e2459b88ea)) (q (w 0x1bb41b28b7f8dd6 0xe3443d4bc58ebe 0xa3c44082ab116e 0x194c37a87070bae) (w 0x1c946d583c90c6e 0x427c4318aaf0e52 0x7ec30d85c310f7 0x289c077897112e6)))) (q (q (q (w 0x1d7c23a86eb178a 0x236c08f8d5c978b 0x159423a88631dfa 0xed46dc50838db2) (w 0x77c109835502ea 0x1b6484180d9027a 0x241c31b83650e46 0x405c2cd83410bae)) (q (w 0x170c0fd832f08ea 0x44e448f856512e6 0x3b5477787988b37 0x274c45b90651366) (w 0x175c44588810fba 0x1ca439286370dea 0x11d42cd850d0a1e 0x166e4b985c303f6))) (q (q (w 0x3cb448380ef10f5 0x7ec2e1859b12de 0x2f1430b897112e6 0x7643af837308ea) (w 0x186c8318fd08b37 0x21ee4ac8799874a 0x1baa5e2c97112e6 0x2f12424c6ed1092)) (q (w 0x7660ec83730b36 0x1f7450790772115 0x49c81881590eee 0xf1c43e887101be) (w 0x305451a85090792 0x18dc2868c210b3a 0x159423a87230e4a 0xde43d2437383b6)))))) (q (q (q (q (q (w 0x1fc450780072116 0x3b4093903121be 0x1424439887101be 0x11d42ce8c15146a) (w 0x251a003c5650b86 0xd9427641d983b2 0x42b21bcc6ed0dd6 0xb1435f459b8c36)) (q (w 0x1e961b289068d7f 0x3bc25e2d0c91a59 0x21647ad46ab8d56 0x2abc7d381270a32) (w 0x76c7a5834110c6 0x186c0fd847501de 0x1f7c2cd4c218b86 0x2a343fc850f110e))) (q (q (w 0xe1c16782ff063a 0x2abc1e383c9071a 0x26cc30d85c303f6 0x1f5442c888f0f52) (w 0x1c4423a88631dfa 0x159461085c30c36 0x1ea451f8b36859f 0x37f23d4d0950082)) (q (w 0x1f7e31685c71e8e 0xd94316875f16fd 0x295c4bc49b39bf2 0x427a51fc75f0c96) (w 0x26ce0ec8ee91366 0x35fc7af839f0f89 0x7d40fc8bdb1fa2 0x11d424b8a8d10aa)))) (q (q (q (w 0x295a3e2c22b05f6 0x21e484b4b7f8c96 0x2ddc2b288071c76 0x3bbc5bf8979074a) (w 0x279c3e280f501c6 0x25cc4ac82fb0456 0x172c23a89b31092 0x192c77487df0a1a)) (q (w 0x764316875f091e 0x1f7e004821a83b3 0x1c9a0ecc1d9128d 0x447a424c7050a7a) (w 0x76449a49b38446 0x1aae32986aa83b3 0x1cd439883a11801 0x28ee1d98a3a93cf))) (q (q (w 0x2ff25bfca0f14b5 0x1b542f385e91606 0x18b4325875f1872 0x30863118df697fb) (w 0x26bc4d2861f0539 0x36e48508f6a9b73 0x18dc05a89789bef 0x15944b74df79bee)) (q (w 0x11d425b855d1bee 0x3eb271dc84b13a6 0xbfc20085db0852 0x221c0fd8a8d0d9e) (w 0x18dc4b8849710a2 0x28b40208979016a 0x38ec2f88df70aba 0x30526fbc475092e))))) (q (q (q (q (w 0x212c507856520ea 0x25bc71dc475092e 0x25c423a81fb151a 0xc5c4bc4df79bee) (w 0x9b401d81b49de3 0x21840ee87dd17fe 0x15940fd84b70a12 0x12e277ec61f05be)) (q (w 0x10c0208b7110ae 0x159416f8efd1ef2 0x25c44ba896f1e8f 0x38c20084291de2) (w 0x17c423a80ef01ea 0x41bc4d54df79bee 0x187c4d34ef1935e 0x2d431b85d70b36))) (q (q (w 0x2a341c386cf1de2 0x214444387dd03f6 0x3bc624b8855071a 0x405c30f861b134d) (w 0x7ec54682ff1de2 0x3d6e1b286ee9de3 0x3eb623a8ef112e1 0x38ee23a8e3b1519)) (q (w 0x2e3c8248f750dfd 0x267c30e866708ae 0x166471d81fb1342 0x283c7d68bb50aca) (w 0xe3452388731096 0x3bfa37fc475092e 0x2a3433386cb05fe 0x18740fd8ef1202e)))) (q (q (q (w 0x1bfc4cc8995132e 0x324237fc475092e 0x3744445822d036a 0x2d431b859b15e2) (w 0x170c4ba82df12f2 0x38c07a89730c36 0x257a648c1fb01de 0x18747ad80b51b0e)) (q (w 0x265c85a8a27133a 0x3d40778c911332 0x270c42b826c9923 0x3c7c1f087a9036a) (w 0x25d416f86671dfa 0x25cc30d85c30f32 0x38c07a84750aca 0x257a0dac1fb01de))) (q (q (w 0x42d451387991eb6 0x32440da8799932e 0x238c6ed41b581de 0x15941d287a995b6) (w 0x1bfc0da897095b7 0x143429e85511bee 0x18dc6dc41b583b2 0x37da37fc729196a)) (q (w 0x125c39286ff0e0a 0x187c4cc46ff88ea 0x125c0fd829d1c76 0x25c455e8c9188ea) (w 0x352439246ff8dfe 0x41947fc8b369a93 0x218c3ea88591156 0x146428789750c3e))))))) (q (q (q (q (q (q (w 0x18dc0fd85f108ea 0x41a26c3c72912de 0x236c3dd8a471a66 0x1bd41284db991c6) (w 0x361c4b842518daa 0x6d40ec86ff1a92 0x22dc17f8b5e8dff 0x166c5788881045a)) (q (w 0x26ac16f861d0b86 0x1bd438189af133a 0x11d439487250c6e 0x22de23a8ef103f6) (w 0x26be45b8a331349 0x3fe2167c2cf134d 0x236c8328b37171e 0x218c3ea88591156))) (q (q (w 0x146428782cf0c3e 0xb3e0fd84750aca 0x218c4d3c8ab0d45 0x265c16f861f0cce) (w 0x1bd464882cf1332 0x11d439487250c6e 0x18dc37a8034859f 0x199c01ac7290e4a)) (q (w 0xb7c2b2861d16bf 0xb3c4d08995133e 0x6d40ec86ff135e 0x1f744e990648dff) (w 0x3b5444588811dde 0xd43368f4710ce 0x38c07a84750aca 0x187c16f81fb01de)))) (q (q (q (w 0x19b47ed86a6806b 0x187c16f8f4708a6 0xd44b748678aca 0x17c44b889751a92) (w 0x32460da8d48935f 0x187c16f8b5f0069 0x3bc4ba87990aca 0x1bfc4d78c9112e2)) (q (w 0xa7201ac1d9036a 0x24bc30f80b50c6e 0x249a0dac38f1256 0x6d60da86ff871e) (w 0x6d44b78b7d123d 0x2df4493479988ea 0xe3c49249af932a 0x14346c34b7d9c76))) (q (q (w 0x1e644b881fb16fa 0x22da3ccc03503b2 0x6d424b89af0a1a 0x143416748b788ea) (w 0xb3e45b81fb16fa 0xb3c4ca9139124d 0xd40ec8799116e 0x25e201ac0352172)) (q (w 0x20ec22e42cfa182 0x101c032866d0f9e 0x9b43518239092e 0xa74872902b17fe) (w 0x18dc3ea88ab1b56 0xb7c23a872910c6 0x187c11a81fb0c3e 0x296c525831c846b))))) (q (q (q (q (w 0x256437a855d05f6 0x7b479687250b72 0x7ec11a8a27120e 0x164c2f8897512e2) (w 0x269a11ac2cf0a92 0x187c39488630c6e 0x25cc16f84750cce 0x25c4167854912ea)) (q (w 0xef401a81d9046a 0x241c0f68f40846b 0xa762a480ef01b2 0xa72167cc1d1c45) (w 0x247c01a823503b2 0xd649a823501e6 0xa3c348808720d9 0x203a11ac1e11a32))) (q (q (w 0x1b747df429da18e 0x13d23ccc29d218e 0x13d64ba89710c3e 0x11d417d8fe31545) (w 0x7ec71d85190aca 0x3c7c1d391409077 0x1b8c4f448638e02 0x1ac6ec8355046a)) (q (w 0x41c07d800f0496 0xa2414580870356 0xd940ef813d053a 0x218c483895911da) (w 0x14343a9838d070e 0x38ec28c850f1076 0x25d42b281fb0c3e 0xe8420740fb89ea)))) (q (q (q (w 0x274c6f688871dc6 0x341418e87f50ff2 0xb3c1e482270c7a 0x170c3338aaf099a) (w 0x159430f82df08ea 0x7ec71d850f0a32 0x3ee4ba80fb12e6 0x8d61b2813d02f9)) (q (w 0x29bc4b780fb12e1 0x22c4ce40fb8ec2 0x44e448f408b836a 0x11d407d808b12de) (w 0xd43a9876103b2 0x2ffc2a98b468117 0x42ca07dc3a3044a 0x11d47f181b58eee))) (q (q (w 0x31ca27ac0fb05f6 0x36ec42e455386ca 0x3b5465384b90cda 0x3bc23a8eef2016) (w 0x419241dc50f0aca 0x4192431c7d510b2 0x238c46e87dd162e 0x269e3379140916f)) (q (w 0xe1c36388b70e62 0x218c4e485d9071a 0x124c28c850f1076 0x7ec27a82df08ea) (w 0x3d407185650c3e 0x2f0c17e8acc9077 0x1ddc80582270c7a 0x199c1f084cd059e)))))) (q (q (w 0x13d441d88671dfa 0x38c07a84750aca 0x187c16f81fb01de 0x29bc4b889751f46) (w 0x24d401a81d90116 0xd042868d48806b 0x34cc857408b88ea 0x49c09187bb10e6)) (w 0x125c42f8855148e 0x4f588ea 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,11602029733345732779573071776071645259045435342873),(15,128450877253388956818538501),(20,127006949040225),(21,98967322140813),(26,76472970616663204598292533),(34,125730867955240634914242567),(43,92915712581717),(62,756695457309204614),(63,3210116312180875042841),(66,8412530502476195242009),(69,5192923294279448440546913375658009),(70,127557644517529),(72,68009789024702986265403524),(74,8301953676907440742550),(76,1216014784571498502),(78,981896878684758151),(82,549711271537550547573542109319),(84,1720444882952634419),(88,1265558230038773780),(89,12987070831177568526368),(90,17114833132),(98,12544200348019135275027),(99,140754468946013),(101,999887088206897294),(105,100067639189659),(107,968371786755506323),(123,15717068780756244143063044),(124,25389360799403214108672004),(125,4169419054460850004009),(151,1992356458997280194564),(152,6287759921559154487898967522721796),(155,7969822186296669511816),(160,761165517469425716),(196,8117409651884117090444),(197,107598235332395619655786537),(199,67103426624814251550908551),(204,106389641590200916993515552),(205,18740379517029239962648584),(206,12987070831176427241489),(207,1157563658807279743),(211,38387896215219308503482400),(215,1004423673719980172),(218,238716070226083844),(223,8412688192243149996164),(231,257506036793989632304479371281),(236,9335137967774550909013),(257,10773132750418941878293),(258,69288037761435769936287948907093327878),(265,104465887019161),(270,11363577184513824161817),(282,972878135564640392),(296,115461677083684204045934686),(298,886398317425758372751909134373),(301,1531277205727518788),(311,1878051627853299732),(313,108311694352518),(314,3449113),(316,279807698323500492044639010848),(319,12416524312),(321,76473118411300978417803400),(323,4575053767648745979932),(333,1441185968840482841),(334,1040432681274671254),(343,59488956659663841706005026728650768388),(344,886396201694690895436865437737),(348,13208337187768711503919),(350,8191151602079091572878),(359,279807698323500495343643394084),(363,139103052759068),(364,277325772619590373231051546670),(371,3579060210200169848857),(374,628943363319091150979375349910),(375,77380144848956864553394321),(378,131953274978448),(379,76473118411300978417803417),(386,17531416866987303042596868),(395,140204712976591),(409,1153061709319880894),(411,126039925673770570442514500),(412,21103543196642173195298950810995851284),(416,29319919527918515347955737),(422,71335183677961894102401192),(435,8560320698774942154901),(441,2854839792708194743661938828692625167936200729),(444,9445777924012505727159),(446,549711270947254737214635131022),(448,140200014946457),(449,124258908332187),(461,8191322747111268819079),(470,279245718563225617),(472,140200551833772),(475,77380661434325732129390767),(478,1278005),(493,66498890031610683836121220),(497,1468220762757849127),(507,8892267488468502978696),(508,224306412503116),(517,314466996334093260587660550169),(519,59152937982236026147248892085931458596),(531,1026939476591943827),(537,4095636590559383044100),(538,38387453497858540018556983),(539,12618144956902162473030),(540,6004048859930275429286196063535112),(551,1022439175633813654),(559,9224227821400968495261),(565,72845344589573134576918664),(575,11363649242107861958661),(581,38388006967746290587664416),(584,11363577185613537116185),(590,14564368470),(608,99517144998022),(612,594278926303732231058777817224),(614,272378244514577812723161440294),(634,18777313069429906884987083647610986516),(635,1531276106215890964),(640,2793793),(642,9371954918370892693659),(644,38386973855493775927328800),(651,115463853326540416083222550),(657,9297861653862831333392),(681,972878135564640404),(683,139104395829405),(684,5111721883152247919017177722159257),(694,1837537923642941517),(695,4649007398023202455628),(717,13134568225872583925796),(723,1139548159779528865),(725,139103321915545),(738,89464348038143194538647559),(742,4665409826089265289427260156305542),(743,7708157486397782161131526119137362),(745,30226355566146061338861577),(746,107598567378292548068548676),(750,140753058996278),(753,128106796458149),(758,8449626711987856973988),(770,131407277514886),(771,4726373431238916359465472586301590),(772,116558702215221),(791,72846340961463739788607638),(802,33853944789827131569438764),(803,139099563229238),(810,8892375605649039736918),(826,8117351106738832703633),(827,257506036793998641153001570312),(834,1153061708514443439),(838,9408965499558397722799),(839,1080995317645164711),(843,38388006967742993730805780),(844,9408979015306290381007),(853,77380661434357071835111607),(859,30575956024748621676992963420298092552),(862,1396220891536605206),(863,9445818463007429484711),(866,77380587593332631719485585),(873,1927607717301207090),(893,77077913344508114605703313),(895,125354795368501),(896,508960090515554321),(905,127558449823870),(918,2576123541720889508418066762145813),(919,1589840494832894014),(924,626467786025566774630070681732),(926,14563328084),(933,1153061709319626942),(948,27808503967428858670661652),(949,12282405012),(950,216055242866692),(951,27808430166958259168346132),(952,1130504673687797908),(953,10330415389651463372805),(954,126033542186047456325828627),(955,222652312633348),(956,10330424401798990340103),(957,224851335888900),(958,7748447747163028619411),(959,945824577910313307724025806892),(960,1531305793096949842),(961,213858904293420),(962,117656267792479),(963,309510702520422038815782387732),(964,1139532216055480524),(965,55617266207346330241761414),(966,1855536379099578400),(967,216057927548972),(968,419242000169142919526458906160229339176966),(970,3252489),(971,3318025),(972,42207694957195132044009056860709847190),(973,3318029),(975,3318031),(976,3547409),(977,19042574141505591390339090),(978,12416639000),(979,65288783476248604302254213),(980,314470925933343354736255344681),(981,2629943),(982,116561924366473),(983,3318039),(986,139103053717710),(988,3514649),(989,3547417),(990,1463719360811204635),(991,633902378470293661565908647960),(994,2089335804992483097163051640889364),(995,1416139631265289360930965899536585945709105447612583133190),(996,27203967239144241109311494),(998,3252519),(1000,9445746397715199426713),(1003,62870636653085369849487502),(1004,131951865233461),(1006,3547433),(1007,810742502202318983),(1008,216060075294796),(1009,1013431976379195542),(1010,220458121805900),(1011,8560320698775009263749),(1012,224854020571180),(1015,222657145061452),(1016,1878068121400131634),(1017,1896082519909613618),(1019,2064437),(1022,3547445),(1023,14020088513050473963612),(1025,12416524340),(1028,117658214178902),(1029,70126220933327874010955926),(1030,1720444885033271351),(1031,8523251547150365327510),(1037,3547457),(1038,3219805),(1040,3219781),(1041,140753059111081),(1042,21104009689589595030605671798556246036),(1043,68917073743751320328970388),(1046,3252551),(1047,3285319),(1048,3318087),(1050,140754468692125),(1051,3252585),(1052,1540278906014556182),(1054,3318109),(1055,77682782100701645718757512),(1056,255044968012293734397450125334),(1059,4422080338314117699579800034803847),(1060,139104060399773),(1062,108312969494662),(1063,141295700902000),(1065,76472859954220307541336085),(1067,2810153),(1069,4686035998007800537158),(1071,27808430166941764950343700),(1073,125732122554547016065908743),(1076,348491185633225512723428655155432636227604),(1077,841837311419579198601721118740),(1078,16912711733),(1079,633902378470199081026469470358),(1082,140204712902846),(1084,3514721),(1085,55010810729386642336292905),(1087,8560329705973257527465),(1089,9297978721614351212598),(1090,3449189),(1091,3481957),(1094,7969822190145161576581),(1096,3449191),(1097,3481959),(1100,1950113068638199830),(1102,120960709206164),(1104,1148548762434330850),(1105,38388006882169101574660121),(1110,279807698323500495343442067494),(1111,3481969),(1112,140754468700371),(1116,9445872497405791477908),(1117,9445872500154570547348),(1118,267426484357436292723412115460),(1119,139104395657385),(1120,77380144799411771899838671),(1121,38386863152510234679238678),(1122,15680218908594258329636),(1123,1153060608667197597),(1125,7268832414440585576582),(1126,1860056471401062422),(1131,6287861431433450082987026082316294),(1132,33854018585804027250196524),(1144,990910679572979846),(1147,28412966863738020437475350),(1150,72845455256526777146785932),(1165,8449599696438547349637),(1174,1720444882952609847),(1186,118203741798421),(1191,37783433354950489835978820),(1194,140753059111093),(1198,9371909852130196578344),(1225,1126024165952250003),(1229,8560320698774472663204),(1235,38387564236874176417710124),(1241,1044962114592628775),(1242,84122438606985),(1243,117110270566547),(1244,2892057),(1245,828761848849604741),(1246,855785096552554646),(1247,828761848581169285),(1248,1720444885033271358),(1249,1540282755446382614),(1250,1878069770868924493),(1251,1720444882952806462),(1252,3416421),(1253,279807698323500494243930701892),(1254,1265563178176659478),(1255,28412966809682178847457288),(1256,9408812373322977894598),(1257,3383639),(1258,3383607),(1259,70126220951332925597876358),(1260,18740379584583234373206036),(1261,25691961310803128658108438),(1262,3416445),(1263,37783433354953239219109920),(1264,37783433323428041827393568),(1265,923346236043640980),(1266,1445708812874547232),(1267,945824577910272770929064509484),(1268,1071984270166614182),(1269,10330568524683647590420),(1270,14093884496544566927422),(1271,101167217918085),(1272,1153061708313116883),(1273,1265563178176782358),(1274,1265563178176757782),(1275,154485544845344),(1276,12655038443398636167190),(1277,15101321420),(1278,4686035996358532849689),(1279,959353042293014660),(1280,3579082725449997352992),(1281,1130524467246309524),(1282,9445881522748665798861),(1283,12544348973408069525524),(1284,127557644394649),(1285,17114833116),(1286,99516071190662),(1287,3383679),(1288,3137917),(1289,10268893316),(1290,38386863152508585411797014),(1291,10330559503190271901704),(1292,309521886228302930912586989648),(1293,140204713017564),(1294,8744711522236567945300),(1295,70126220762169095992148113),(1296,14563876948),(1297,14563311640),(1298,14563876960),(1299,14563409944),(1300,1026923531727184040),(1301,77380144799411771631329440),(1302,3468402264857574031380),(1303,12416393268),(1304,1400667318371532822),(1305,140754603188444),(1306,29319919527919614859411478),(1307,38387896273767753061204000),(1308,1085491219885859022),(1309,17114325164),(1310,140204712984792),(1311,139104396025982),(1312,12282405028),(1313,1148519072331514006),(1314,1148519072331612310),(1315,3416405),(1316,4685909891720541347860),(1318,14093884498192760496183),(1319,172880225866910014581160223139768662556692),(1320,3449173),(1321,115465033918161135642271766),(1322,140753059356825),(1323,140754603188460),(1324,828761848916811924),(1325,1720444884831944759),(1326,1040449722765156487),(1327,3137857),(1328,1445689568937787430),(1329,4685720720192743718944),(1330,689132662241525788),(1331,6789108968389319229576),(1332,2832539045850401070140327141128449080981430425),(1333,1400689310483333182),(1334,125350030385157),(1335,17249050750),(1336,127557845819545),(1337,117108257234996),(1338,14130714927699797540944),(1339,3023207),(1340,1153060609002873052),(1341,633901773269419489874188378260),(1342,127557778481204),(1343,1855536379099480096),(1344,3320765255823988736044),(1345,101167217746067),(1346,117110337872019),(1347,117110136283270),(1348,1013430876867567764),(1349,15237582613719651237950),(1350,27808430166953311500271636),(1351,139105066664108),(1352,1148536666665402521),(1353,9335025395928627650708),(1354,121510330744989),(1355,101167352160404),(1356,105015844151461),(1357,3416373),(1358,1153060609002799309),(1359,1153060609002676381),(1360,12416393256),(1361,172880225866892682815815218067382907076614),(1362,9445746396615621009568),(1363,25692699239112873404039188),(1364,479136349937748309072006703022601604022292),(1365,14563876950),(1366,348491184294819233373088438564862252695620),(1368,29319845709414273399390228),(1369,8781695141206178586793),(1370,210560637861920),(1371,3514709),(1372,140204712984760),(1373,140753059094697),(1374,140754468700269),(1375,1013428677844189334),(1376,3383655),(1377,1720444883154198590),(1378,950360688727212182),(1379,77380587521269540660576461),(1380,1139532215585702045),(1381,3481897),(1382,222105241501740),(1383,314474553079809160784839688240),(1384,139104999973021),(1385,8043753310768959438996),(1386,5111761501465225093726588064071848),(1387,115465033918152339079282710),(1388,118207768879236),(1389,314470925933356879279032803369),(1390,2064540),(1391,127008962707640),(1392,1860016886029533206),(1393,1474589),(1394,1474716),(1395,14295408773),(1396,1715922041267961924),(1397,14967038078),(1398,37783433336941040001228877),(1399,117107988676660),(1400,267426484283635801780595769380),(1401,1026921332502528168),(1402,2287643989510319243286),(1403,2433305),(1404,1396185707164614694),(1405,707149264137011332),(1406,86321931657350),(1407,12282404997),(1408,314468205850073573737623715848),(1409,140754468577477),(1410,628941247698974383220416757902),(1411,17249067104),(1412,2140029502323630850052),(1413,83023128215684),(1414,76775608129641511350698134),(1415,972895731307806868),(1416,314470623997072400450039939135),(1417,10921215642752396894246),(1418,38387195238940657773371433),(1419,3449175),(1420,1724930340168548422),(1421,1153061709319880926),(1422,3449143),(1423,3137847),(1424,38387896201690914952200230),(1425,3320765255821304053764),(1426,1711498158918287452),(1427,76171182117838041390874820),(1428,623994324093810174514053849224),(1429,3449129),(1430,1031425482020004013),(1431,623994323909329235074650570885),(1432,100615448477828),(1433,841829453254155232924540715084),(1434,100617461989524),(1435,12618144956902162448454),(1436,1475820599486753849348),(1437,139102919516317),(1438,99517816225964),(1439,1441221703438303264),(1440,9335097462319832735908),(1441,226503556464672),(1442,886458763938104537795170590758),(1443,1396149973036736550),(1444,8191210138977971609742),(1445,139103053660317),(1446,26297272838392927807021076),(1447,13134568226422339821604),(1448,76774980719648480066453646),(1449,7708197100478707265419444872773700),(1450,99517815898244),(1451,101167351889972),(1452,12987079838376353505309),(1453,99516339626118),(1454,1126024165750956215),(1455,5192923322690312091712861531521072),(1456,79172421296209),(1457,28412966877232324765974536),(1458,3514711),(1459,28412966877252667945926678),(1460,828761847775674500),(1461,26297162157928486757777430),(1462,127557778972856),(1463,4685968444013389733913),(1464,89464680070535919931039782),(1465,8449433044008532385925),(1466,828762948898103429),(1467,1396185707164639270),(1468,69823731201487537983512728),(1469,1139534965237235890),(1471,1860056473280430135),(1472,9445777924012505727128),(1473,1540282755446382662),(1474,13208364209916567248966),(1475,6715317487940734992405),(1476,9445818464106941382829),(1477,218254266122244),(1478,945879281988037223644999745556),(1479,14093884496544566927454),(1480,140753059373269),(1481,140204578291884),(1482,1474685),(1483,12544348966810663755796),(1484,314470926191642825358326612016),(1485,833265998501306502),(1486,42207857236281118059709847476295172246),(1487,13245334264205454065726),(1488,140752589594808),(1489,1148557008771129513),(1490,132506655137976),(1491,127008962560166),(1492,8302007728900404797638),(1493,120411020517526),(1494,4685909891718528237593),(1495,1585329197751713809),(1496,1873515038850056200),(1497,1013430327178879174),(1498,38386973855493776128655380),(1499,1531274456545517588),(1500,118209782145156),(1501,1720444885033271343),(1502,101167217917973),(1503,1144052860663316653),(1504,14020088513049064480837),(1506,1153061709319602359),(1507,131956697178221),(1508,79167588868105),(1509,309514329408777521576945041416),(1510,1153061709118447806),(1511,257522661627167870579594543126),(1512,127004800630824),(1513,6789217063576938946708),(1514,7010591510958058078358),(1515,3136320334185749331972),(1516,6383334645811997974663),(1517,3547447),(1518,1531305793096949828),(1519,101167352160420),(1520,2109610786955640634247433762897928),(1521,98961750958101),(1522,896317493198864519),(1523,101167217672229),(1524,217707194990636),(1525,217709342736460),(1526,37783433354950489835978772),(1527,15200680126069894455316),(1528,4612172457770383466516),(1529,42540407589477549259031706479166587036),(1530,1144046262788087982),(1531,1148538865957093533),(1532,68625127698887795788671582521348776018),(1533,279807093712985204193264795680),(1534,139104396026068),(1535,10920981453922841731110),(1536,38387490413869084560539692),(1537,846811137941312940441556729943),(1538,7674638254518985392264),(1539,1860056471401062438),(1540,85767611424789),(1541,6937351691901245574968838457573383),(1542,31133566403654604560826376),(1543,17114833005),(1544,14967038156),(1545,31132127499066211769253910),(1546,29319919527918515347783700),(1547,8781695141208258961583),(1548,104465887043734),(1549,9335097462319832473764),(1551,7748766872050630666602952947974206),(1552,1085497268072390820),(1553,140754468946029),(1554,9445746394417134698656),(1555,77380144799408473029337248),(1556,77379554463061318959366301),(1557,77379554476576516559077533),(1558,828761848245624985),(1559,138001058799764),(1560,1148557009308385452),(1561,556719234335938809493648398090250469040132),(1562,1153060609606951085),(1563,101167217582213),(1564,1153060609606951141),(1565,8855473099851636269140),(1566,1035945576267300947),(1567,1044962122310688903),(1568,7969952822025031950489),(1569,1153061708313157822),(1570,124806919266468),(1571,1022418282630906004),(1572,9445872500154570481824),(1573,8560329705975069728903),(1574,8449437547608159715461),(1575,1153061709117513791),(1576,828762948898250902),(1577,4685968442362444513312),(1578,103670075013913113367658534),(1579,13208364209916567396390),(1580,63477898356985088577031112086896042078),(1581,111225861386506744800010288),(1582,131951059410985),(1583,8117310574342186369157),(1584,1080961229026295973),(1585,6494006103054195196039),(1586,954848893111279751),(1587,104465887043719),(1588,314470019275912684102266372134),(1589,9335065929974743187604),(1590,9445746396616224669791),(1591,1071984270167023814),(1592,7969952822021810364549),(1594,1720444885033402430),(1595,138550680191030),(1596,9445881516150320775340),(1597,138553901416550),(1598,1278077),(1599,34155954870289456265691158),(1600,238057085599776),(1601,1139548159443574949),(1602,1130533264211607716),(1603,1153061707238981804),(1604,1153060607593136300),(1605,125355601207437),(1606,27808430103891370167140360),(1607,77380661420845722727334094),(1609,140751985369269),(1610,1080994217999302821),(1611,76473413595259146729726109),(1612,140751918506168),(1613,31131979875570177766735876),(1614,1153061709319749822),(1615,77380587534779237883355304),(1616,1787959290313760772),(1617,250091091644622525645348741157),(1618,77380661434356521609445582),(1619,1837530776884428881),(1620,1130522268155822230),(1621,9445872513900143394990),(1622,10330320812410021150725),(1623,13208364209366676987945),(1624,6896247072203837765527830072967172),(1625,1148517422460141725),(1626,17114833101),(1627,118209647976595),(1628,968373436224159876),(1629,37480722248671019093557292),(1630,1932097572764876832),(1631,123622995615113317506555912),(1632,943344466148634024904693162025),(1633,8523395679932774531204),(1634,115465033918169381509677135),(1635,38388006895683750760792096),(1636,4685909893919564873760),(1637,8117490718327281189009),(1638,1396163717401862163),(1639,1396149973036507155),(1640,12987079838376621506589),(1641,12987079838376621940768),(1642,1153061709319692478),(1643,76775645027646455489609894),(1644,314466089898014508338383159316),(1645,1148540514956067020),(1646,1396161518378606614),(1647,8892267488468502978700),(1648,7674777876553801015436),(1649,1026918033095172228),(1650,125358017388709),(1651,1148550411634589793),(1652,9445872501803636400285),(1653,139103053717532),(1654,108202698242201285109932073),(1655,108202698242202934377373737),(1656,1153061709118578863),(1657,8117540287063797440669),(1658,9335025395928627847325),(1659,959367887847833757),(1660,8117540287063797440645),(1661,1823973793681547270),(1662,13208440776058035019846),(1663,1396183508611162150),(1664,11437229051169969717255),(1665,53199119357155448965939336),(1667,12987016787981436035104),(1668,6288240242294397210951375544066070),(1669,13023973324872827199510),(1670,12987070831176964505632),(1671,34155733477832074415423532),(1672,9408979013654204031144),(1673,1032479775865302696979031826468),(1674,140203907678424),(1675,1126024166489415858),(1677,972895730905170070),(1678,14429642884),(1679,1720444884831576111),(1680,4132476041012858945552),(1681,14094708658021262041135),(1682,1531276106215891012),(1683,5192923325111484595279336037564584),(1684,3099395315889445421062),(1685,1148557009375576286),(1686,1153061709319749815),(1687,140204713058526),(1688,15385147564608570695757),(1689,10330559509787811454981),(1690,841829755485587614731245502468),(1691,886471457437845056170932953120),(1692,12544348966810663755801),(1693,1153061709319692471),(1694,13134568226422474448964),(1695,222105577119788),(1696,2515249074903823188992562502352900),(1697,9445872497403442266260),(1698,307042983687456031321362907180),(1699,881516070503235683983752314957),(1701,115465402853049207104331808),(1702,886461786031288140784453672992),(1703,10920940888539839766533),(1704,14942047361034562379782),(1705,89464348029139843910148101),(1706,1391629878721429524),(1707,10367538570177045381128),(1708,257506036793989633953746812936),(1709,115465402853036562720612384),(1710,945862056898437423727169757278),(1711,972895727079120967),(1712,7221171720672784258876600706965572),(1713,1585320401323024416),(1714,1720444884026376251),(1715,623989487689483388551901184148),(1716,130307430326404),(1717,140204713058524),(1718,222105241526313),(1719,8892375605650314944687),(1720,140204713058477),(1721,571992982470412133241718022297),(1722,1783495277937418316),(1723,1860056472475123774),(1724,2941239),(1725,1153061708514443436),(1726,1824027674583752780),(1727,1396172513025081391),(1728,11437445226701466550279),(1729,51509674068472335329081600336944316420),(1730,139105066926284),(1732,13208337187768711651407),(1733,7674638251220450508936),(1734,7261652348774667755357265938145318),(1735,999917878961037335),(1736,42540468506036443133673415150337958041),(1737,15975128088354113134599),(1738,3468379745757912539161),(1739,1139528917050818717),(1740,1148538315999994054),(1741,12544240884268098854917),(1742,131407076188294),(1743,1013431426489106636),(1744,123709890928846),(1745,140751918243993),(1746,12617996332616565071891),(1747,309514329408786528776199782420),(1748,314474553079800153585719427120),(1750,139103322177720),(1751,140202833805496),(1752,9335065929974743072916),(1753,9445872513900143747292),(1754,2109625644049759195788039638269977),(1755,1927610466885681214),(1756,63638818749637803752906047344479453190),(1757,15680241429891131244592),(1758,1544804499364626494),(1759,140202833543321),(1760,65288783485265699161669767),(1761,1540298698834763798),(1762,131404995559591),(1763,65289927187903518518485139),(1764,689131017068421252),(1765,139104395919544),(1766,65289927187904617560219783),(1767,13577312604388730871825),(1768,4169450606599229636625),(1769,29319919527919615060738070),(1770,69521204589670402033369222),(1771,1035946675980648595),(1772,972878684850626695),(1773,14093884491596093440062),(1774,279807698175895011507852148768),(1775,7969822186296534294537),(1776,66796730625444760787353622),(1777,1049447026616762533),(1778,7969822190145161560199),(1779,7969961814928219381908),(1780,3689691126247949647876),(1781,62870636653085369849487496),(1783,8892375604550803300525),(1784,140753663484088),(1785,1071984270166999137),(1786,1544804498559189054),(1788,139104396026040),(1789,140203907653816),(1790,129757876101316),(1791,127008961830981),(1792,9482765983903808913560),(1793,12282159236),(1794,972895731307823254),(1795,1040457421293019271),(1796,69520245219352135872135336),(1797,130857387728993),(1798,140752992379064),(1799,591805464999363113123472277638),(1800,1153061709319807198),(1801,257522056684620191652565516308),(1802,4685909891720541560857),(1803,8265136760400524206236),(1804,1153060608667295957),(1805,1616862093402554430),(1806,108203030288100962167349295),(1807,7969961830873688367239),(1808,828762948696850567),(1809,13134590746619634556964),(1810,29319919527921814218211350),(1811,4612122917624860639254),(1812,12617964804669589348377),(1813,1126026915805282482),(1814,990910679573217413),(1815,887310293809660038),(1816,1261061223655587860),(1817,66498779337637093843304582),(1818,12544222866020157857817),(1819,12655038445049581330454),(1820,1153060609606852781),(1821,314466089824205014044804153364),(1822,140751985352857),(1823,37783101318059662709833774),(1824,9445881521099398504670),(1825,9445881514501254799550),(1826,9445872502353392214173),(1827,8449599694789078581381),(1828,1153061708313141438),(1829,1153061708514320574),(1830,1139548160517644445),(1831,6896326303388851185985661870243860),(1832,140204713058479),(1833,257522057164172478927826354196),(1834,972895731106570390),(1835,122060220833942),(1836,99517748945044),(1837,26297272838392927807053849),(1838,1139528917520588948),(1839,9371986438618401284246),(1840,15348159470078624301064),(1841,972894631594926228),(1842,1441205211233591313),(1843,123709890871453),(1844,140753663484120),(1845,1720444884832075831),(1846,140752992379096),(1847,1950087779065298964),(1848,9445881507353825247377),(1849,999917878962176135),(1850,999917878962151559),(1851,122060220833927),(1852,628946084066479763374172848263),(1853,132506722246871),(1854,9335137996365948010660),(1855,972895731106242695),(1856,71637304344289428509073540),(1857,9445881507354093748381),(1858,1396185707164639254),(1859,1950128461331185702),(1860,1616862088905768998),(1861,1720444884026638391),(1862,8191322758109539254407),(1863,9335025395928627650713),(1864,1139528917520195737),(1865,1130525566757953671),(1866,990910679572709523),(1867,138554573168781),(1868,1040457421158785193),(1869,1261023840260243476),(1870,1400686560898859058),(1871,9445872495206566863053),(1872,11437553330685045284889),(1873,999919528296767623),(1874,127008090030249),(1875,13577312605488242360361),(1876,15680241429891399680048),(1877,9335083949870944788649),(1878,38387453493361538668937248),(1879,990910129816969369),(1880,122610379243724),(1881,69521425955105635693084806),(1882,7969961814927749578888),(1883,127557845835929),(1884,824256599484973119),(1885,999919528296767638),(1886,70126220762173494038659208),(1887,68010047175511386971357332),(1888,140204712853688),(1889,140751784050841),(1890,139104396050616),(1891,126457663250599),(1892,9335065929974743187652),(1893,8523224525002509721750),(1894,7859141737249454194841),(1895,8302007711856162185364),(1896,127557644509337),(1897,139104396042424),(1898,1837521980522930254),(1899,1148550411634647206),(1900,70126147164367078200475797),(1901,15237433991081509568534),(1902,9408924944619749482641),(1903,127557778727065),(1904,1144046262788145329),(1906,2287612455515962130440),(1907,140753059455189),(1908,139104396026076),(1909,1040457421293019305),(1910,38388006954232195318456352),(1913,15237433991081979469849),(1914,2793783),(1915,8302034750497363517593),(1916,1468229559052197894),(1917,115465033918153988346667030),(1920,10330361346455935025169),(1921,950360688592978068),(1922,8449563661043385147557),(1923,9335097462319832539309),(1924,1153061709319905511),(1925,13540018245290564829188),(1926,125358017388679),(1927,1400689311288770615),(1928,140203907678392),(1929,127008961519655),(1930,140202833797304),(1931,140203303641272),(1932,14093884498193632993367),(1933,131406002446470),(1934,8523413693228685508742),(1935,4169459613798484394001),(1936,1085494518084993177),(1937,140203907670242),(1938,1153049063056670873),(1939,127557845835945),(1940,72544293960510360868069524),(1941,70125962642880394784219288),(1942,139103321907353),(1943,8707903660213745164501),(1944,9445746396616225054880),(1945,307037240588872628475169177628),(1946,140203907670200),(1947,1153060609002799277),(1948,1139534415213011092),(1949,13245334269153927553118),(1950,127557644492953),(1951,83572547723273),(1953,140751784026265),(1954,121510263562405),(1956,139104395649193),(1957,28412966877236173258014740),(1958,1396149973305188390),(1959,170428262178854),(1960,886434589627921210525738639456),(1961,1139534415615705294),(1962,139103322218702),(1963,59156893428488453847951138301866745876),(1964,31133160660864922755940356),(1965,140751985369241),(1966,56494725369673081613575009960063975428),(1967,1396163716931960851),(1968,15385147574503235821645),(1969,13503584176538181550119),(1970,9482775003198496850098),(1971,84122774061188),(1972,131947905556497),(1973,140204713033950),(1974,26296165952668867930267652),(1975,77380144799411770892746909),(1976,13577312602188096593959),(1977,1032535084037082625523725967380),(1978,1720444884026613847),(1979,8302034716959037333646),(1980,3763487110841554223108),(1981,38386900045993434027507756),(1982,1013429776953213073),(1983,123709689569425),(1984,15053115173532311601228),(1985,1022438075987951764),(1986,1585320401457225760),(1987,139104396050648),(1988,125908578394281),(1989,119311306506264),(1990,172884047721923877512957139040036181950485),(1991,119302783664152),(1992,1157541660789178452),(1993,1080990362929848399),(1994,1080983215097413656),(1995,30829305680793252013326340),(1996,274854424721399925251499933700),(1997,191870819483724),(1998,71939646596753318401589398),(1999,38387564200851427920691238),(2000,17531416839961858464342022),(2001,17249050720),(2002,139103322169528),(2003,29319808824936074953621524),(2004,14093884489946423287870),(2005,28412966877248818111520788),(2007,1022632168259496368033604354070),(2008,18278994567684829549106728632414552084),(2009,999917878961954963),(2010,11363649242107862130708),(2011,8560118009301034123397),(2012,1153060608667254963),(2013,954848886466486293),(2014,4685756745689214271492),(2016,8560329705974398263431),(2017,15717068780757343856017412),(2018,1783478785128718412),(2019,100616858050710),(2020,11437373172956055117849),(2021,117661570228361),(2022,1085497268072390852),(2023,3763541157889266212870),(2024,11437445230550093045801),(2025,14093884498193834369086),(2026,38388006967746293205024816),(2027,1441214007326662688),(2028,140203303641304),(2030,103367843486942513972305945),(2031,116561924366485),(2032,103374594950219900188172295),(2033,28412966863738020437499911),(2034,12617996332616565317651),(2035,67103426665348848495566983),(2036,65289927187904618030112904),(2037,56494056017969720086927536568496480277),(2038,4685909891719534927894),(2039,846844681832268996679970267158),(2040,1013429226996031622),(2041,9335065929974877429893),(2042,67103352950426848959185046),(2043,9663946777),(2045,27447959598),(2046,31131795439656287464644612),(2047,3763500621640436334596),(2048,1441205211233648665),(2049,1711436585126027349),(2050,1153061709118447799),(2051,8191322751510926254246),(2052,999917878962077849),(2053,25691666153874806527926278),(2054,2292169807269766144998056078475296),(2055,38387896242242555199545369),(2056,1531274456680013892),(2057,108505778346419773464436837),(2058,34156176249234388490338350),(2060,126457663250575),(2061,14093884496543895789647),(2062,1531292598890307652),(2063,10920940921525658525704),(2064,107598235323386772274356229),(2065,119996218021148796307800068),(2066,14020088513050138288205),(2067,1002816058141308189688016814086),(2068,143617668984422448746939432964),(2069,13577312604388730732585),(2070,623994323909329235074583462020),(2071,123323420671532149682978848),(2072,1842020078028251140),(2073,2576145827662472204124108460580868),(2074,117661570228375),(2075,14093884498193834369118),(2076,123323420617480157860151328),(2077,28413151353713248679698452),(2078,1787968085936906244),(2079,30829748429675369062522886),(2080,1013431976379195575),(2081,222109872152620),(2082,116561924366483),(2083,13208422760010325221414),(2085,14647106637931078631428),(2086,1585388571379499040),(2087,10330568516986596392967),(2088,807226369962101599172454383657),(2089,13577312602189103489072),(2090,1153061709319774398),(2091,71939609680763667063554182),(2092,123710025187532),(2093,9445872500154973225117),(2094,8560329705973257265287),(2095,824256600089084054),(2096,8301958159064376705164),(2099,115461750888668850079776862),(2100,841829452995864751357164568580),(2101,75864781077185156463607846),(2104,76473782543651419736080556),(2105,56830784619348350871457587738250985476),(2108,1153061709319823535),(2109,140199880499254),(2110,1148541615004565708),(2111,100617461899412),(2112,100617461932185),(2114,8560329705973257527431),(2115,10920940892388331790341),(2118,7305658333200229924999),(2119,1148550411634647238),(2120,13429788191944442880044),(2121,1783494178157273166),(2124,1153061709319749686),(2125,119860458823823),(2126,14631403599),(2127,139103052759093),(2128,1148549312122929356),(2129,3763563682484472832006),(2130,1139543212782207150),(2131,235235811099388466403981189126),(2132,1085493419445690537),(2133,6678405983748827086872),(2136,55616823422429918951276560),(2137,27112415278),(2139,9445746397716005126301),(2141,98966516178965),(2142,77380587593332633263374519),(2143,88520953921552),(2144,140204712927389),(2145,140752857768105),(2146,125906363785385),(2147,12819292332),(2148,17114587340),(2150,101167352160277),(2151,9335097462319832473769),(2152,10847144917140509089798),(2153,767611684168205080125381959686),(2154,1062190940680720776838831611925),(2155,140200551760044),(2157,1842018978516606982),(2158,14093884496544566591535),(2159,126034354081518715711144013),(2160,83568588398613),(2161,67102135280663800793243798),(2163,25691813727839492241530886),(2164,574473093789347045242760929446),(2165,105015642824869),(2169,1860056473280561207),(2171,13023910283276955811888),(2172,8264843990133075779605),(2178,27808430166940115682902036),(2179,21103604053777526852960802915498475526),(2180,4685909891720541560854),(2181,93997672215712058747043860),(2185,945856316234981845352651374654),(2186,125354795573348),(2187,70126147164364328347664516),(2190,3023169),(2193,314470019275912684101796749334),(2194,8855450553817697746972),(2195,7464238729189706391120265895051312),(2196,8523413693229625057431),(2197,1044935730206081048),(2198,1873511190358032392),(2200,636378257774015576790543966358),(2201,314473646274736963223181312038),(2202,13134824936549372452965),(2203,7342632904285098229892),(2204,4685909891720541544477),(2205,77682892790150197620842646),(2206,6789163013784072274053),(2207,619039843558363570424115511442),(2209,37782363340203724858834988),(2210,125908578402473),(2211,12987016787981905371153),(2213,77380144799410672119685280),(2216,140752992002217),(2219,111225344864159682556985361),(2220,8458012418423302814398211323740166),(2221,1441214009675595793),(2223,102266461036689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753221 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15744bc82e72131 0x1a3c199408b8116 0xee452186250b1e 0xd9409e83791a5a) (w 0x4ac0fc8f788d1f 0x2e0c5168fe3151a 0x1a3c4ac82fb0f8a 0x274c439859908a6)) (q (w 0x123c24b884b148e 0x164c2e58475096a 0x25e44838703018e 0x2d2045c9750116) (w 0x38444bc45998cb2 0x247a045c08b0aba 0x25bc4bc87c5a182 0xd40ec808b071e))) (q (q (w 0x1964863845e8117 0xe8c554445f8e4e 0xe1c40988730786 0x1dd43de83cc9077) (w 0x456424c80030256 0xe3c1c3883b148e 0x305428c8fa705f6 0x29bc04547bd88ea)) (q (w 0x241c34789588117 0x1a3e2c984b5091e 0x20ee32b85510e41 0x21bc1ce811f16cd) (w 0x77c41d90c910ea 0x1a3c17d8907123e 0x1a3e38180f301de 0x21d41638e39190d)))) (q (q (q (w 0x1c0c347855d1ed6 0x41f42dc468f92f2 0x7b441d8f3110cf 0x241c4b7891f05ae) (w 0x1a3c51389790e06 0x3cc077803503b2 0x22e49a8a6f0116 0x1cd47c987ef2085)) (q (w 0x76c6dc82510e62 0x48c1c687250dea 0x3e9c2868519024e 0x11d40ed83411e96) (w 0x235c097468f8aca 0x21540fc804117b6 0x125c71d8bb5145a 0x11d41c387250a1a))) (q (q (w 0x2d7c4b9412f8aca 0x1a3c28686170c4a 0x15942e584750682 0x4ba347c97505be) (w 0x456446d8a5b0dea 0xbec884812d0256 0x32ea097c56508ea 0x1a8c28c850f08a6)) (q (w 0x22a41c684971d4e 0x25cc3338bf91096 0xd941bc86170c4a 0x1a3c483812f12b2) (w 0x159449a897505be 0x11d425a848f0b26 0x3ef2097c5cb0e22 0x206c16f83c31a66))))) (q (q (q (q (w 0x1745b1468f8f76 0x3cfc5b14735824e 0x16ec0e48463023e 0xa3c863857f014e) (w 0x1c1c32b86590802 0x78c56887290e0a 0x5541c7891f05ae 0x172c205895912de)) (q (w 0x185c30689728817 0x40ac21f843b0cce 0x195c45784010d4a 0x1b5438284510c6e) (w 0x2b442dd872910a2 0x247c16b8e4f03c6 0xb7c4b78711071e 0x102c2ae856b0ad2))) (q (q (w 0x102e097847512ea 0x8b41f08c55096d 0x2b4448f422d8c3a 0x236c52d838f0dea) (w 0x230c7f1812b22b2 0x21be1d282fb08ea 0x21bc2ae905b0779 0x25bc4838f2d12b2)) (q (w 0x4bc2e5840b144e 0x24d40ec80350116 0x12e48218df4825f 0x3d423a900b0eee) (w 0x102e2b280ef01c6 0xe459b885704c5 0x102a42bc041007e 0x18944b98667045a)))) (q (q (q (w 0x12d4247832f06f2 0x21be2b2859308ea 0x89439b8b1f16ed 0x3f8c3bb90b30cde) (w 0xe344378959074a 0x38c07a84750632 0x21be49a89750aca 0x2e6245bcb1f1bb5)) (q (w 0x16e422883a50aba 0x16fc30e866712b2 0x25cc16f8f2d03da 0x25bc483891f05ae) (w 0x289c736893512ea 0x4bc07780f310de 0x4be045803503b2 0x114c6ac861d1f9d))) (q (q (w 0x2cdc2d085d303f2 0x218443e849920d2 0x48c1c6868f10aa 0x1cd47d38f4b0a32) (w 0x159423a81db0682 0x4244754434185be 0x305444d8ca710ee 0x1e0c3f48aa91f4e)) (q (w 0x1c4423a83a70782 0x174e1c3838d0aca 0x9ba347cb9d1c15 0x2e6462988db0b2e) (w 0xb7c30e86671bb6 0x19b476a8c1484df 0x165e2e983c10fd2 0x382a2e9c7e92071)))))) (q (q (q (q (q (w 0x23b44b981eb14d2 0x11d425a870104de 0xd944ba85650e56 0x11d41c6859684df) (w 0x9bc1d383a10aca 0x241c16f9139123e 0x9be2e589750682 0x47c0e6868f12e5)) (q (w 0x44247f187bd0f52 0x9bc4ac82fb074a 0x159449a897505be 0x1cac2e58475096a) (w 0x9be3b0896f0ec2 0x1ddc859866f0815 0xd061c680e301ea 0x382c5b286651b6d))) (q (q (w 0x8b442b89730972 0x159423a831b0682 0x942f5422d85be 0x124371800f004e) (w 0x5e41ab86dd061e 0x4f40ef821302ea 0x241c1b2822d073a 0x3bc06c832f123e)) (q (w 0x77c347422d81e6 0x44243d4811f12e6 0x247c4838959074a 0x1d8439584b5045a) (w 0x24d42b280f301de 0x1d844b7826f12ea 0x76401a808b025e 0x22e0ed8faa806b)))) (q (q (q (w 0x1d2c65a8eb10e49 0x1c0c800839d10ea 0x4be02e816481e7 0x98c136861d0471) (w 0xe9c3e790430532 0x49c0ac83c30eee 0x3b47c688190fb6 0x76c86a8bad01be)) (q (w 0x7662b282df0e22 0x31a447186cf1d0d 0xd601a8946845b 0x417a137c0091c1d) (w 0xf5c39c4341848e 0x42ca2cbc00b0817 0x1a2460b47a985a6 0x215e34389f08f7b))) (q (q (w 0x35606a85070919 0xe161868b5d070a 0x29c05182c920ad 0x29e1838b728147) (w 0x62a283c4d91fe5 0x1634697418b8c36 0xa5e14b8d4490df 0x44ea44dc6192025)) (q (w 0x1acc35548d786c6 0x29600680a48d57 0x42c2359c6871619 0x1d4c78449af86da) (w 0x28e16180a2945b 0x3572266c61b0999 0x148694a4b8db2 0x22f630d88bc800b))))) (q (q (q (q (w 0xb3a21ac3a90869 0x7ec15742cf8c32 0x29a630e8cc0855f 0x3d72546c3690659) (w 0x246b44aa997ae 0x1b7c25885e51c66 0x153c19386d90e4e 0x2e82557c117065a)) (q (w 0x39146744b0d8ec2 0x2d8e0f08bd896bf 0x3882052c3ff0149 0xc1c0078b678496) (w 0x2dce1af8a8316ea 0x25e227ac4f51829 0x2ae44bc4b7d9a22 0xd7c5be86251707))) (q (q (w 0x28b44ba4b7d806a 0x13d623a84f4945b 0x1004343858f1635 0x1d4c41a8cb50ea6) (w 0x13d60ed84f49733 0x13d447f81d50edd 0x441227ac2df08ea 0x2494486876f8252)) (q (w 0x32741ce84f512be 0x1c94286855509f2 0x1c0c23a848f196a 0x13d61b58b990ea6) (w 0x30b405a82a51861 0x21546408c9c973b 0x147460a84970aba 0x25bc5ce891f03aa)))) (q (q (q (w 0x123c27a8ec109da 0x1a4c3a98475096a 0x31c42f44f585be 0x11d409481d1173b) (w 0xdac6df4bb58e06 0x256448f8bb5120e 0x1d4c51684f515a2 0x100227ac9790e06)) (q (w 0x32d439283091a2e 0x1a243a98703051e 0x3c1c4bc88a10d0e 0x24d427a86250b8e) (w 0x400227ac03516fa 0x3241a94a2d873a 0xc9c10a811d218e 0xc1c1af8bdf15fe))) (q (q (w 0xedc1dc8e0896fb 0xede183835f0ea6 0x2ed627a803512f2 0x11d44cb81db1739) (w 0x2e7609487530e06 0x1ec464e89d50d79 0x22c71886bd8aba 0x19947b5408b8252)) (q (w 0x11d481d8fb10aba 0x31c5e1c22b0252 0x2f663a987030c36 0x2f0c30e8c391331) (w 0x1d4c115808b0e06 0x30762ae8e109787 0x2f644ca80c71785 0x1c0c5ce822b0116))))))) (q (q (q (q (q (q (w 0x1af47d54b9d8ea6 0x8ac48f81d113d6 0x4a45ce8ad112e6 0x1af64ac87530e06) (w 0x241a5cec4751829 0x2ed44bc89350d7a 0xecc65546bd89ea 0x32bc3328cf10666)) (q (w 0x125c381884b1582 0x25cc23a89710c6a 0x20642ae8cbc8667 0x37ec6c843b39c22) (w 0x24d44ac80c70666 0x1af41b58dbf1572 0x25e43a98703091e 0xcce01a84f5176a))) (q (q (w 0x1bba27ac5811c21 0x168235ec35f09da 0x21e469984371ffe 0x237447087bb162e) (w 0x2bca5dac56511c6 0x3054705850d1906 0x2ed439b8a4b0cca 0x48c4de839d17be)) (q (w 0x76c39a8f4b023e 0x15942f8835f08ea 0x2a5c5b390aa9787 0x2d9e183835f1492) (w 0x4204524ca49123d 0x2d9e5e18b6717b3 0x100447680a10195 0xb5c2d781cf023a)))) (q (q (q (w 0x16942a485350a8a 0x2bfc1938c9f03e6 0x185c4ba82df17be 0xc1c4aa86ef0d7a) (w 0x32e0aa835f1da6 0x40440b829b1249 0x92c132800f1596 0x26f41aa839d0446)) (q (w 0x2bfc19381f31c06 0x265416f861f17be 0xc1c06587611332 0x2552065c35f1da6) (w 0x123c06586251f46 0x25ba065cb67096a 0x32c0e7ca271b5a 0xd41af833316ce))) (q (q (w 0x10dc7c28f588197 0x1eec58b88791a66 0x238c46e88e1176a 0x212424686e11496) (w 0x12d42e48af3054a 0x30641ce8cc90aca 0x3408e8bdf03b6 0x2454b848f02aa)) (q (w 0x31441838355049e 0x854863429b86be 0x48c60c8bdf0536 0x76c39a8f4b023e) (w 0x241a14dc56506be 0xa6e14d85a597b2 0x173239ac549193d 0x2bcc08e8289001a))))) (q (q (q (q (w 0xc1c1af8aff064e 0x123c4b787610e6a 0x17360aa835f0536 0x2cb470190c71831) (w 0x5545be835f16ea 0xa6c0e7848f0b9a 0xccc01a835f0196 0x16ec20c8f7c8197)) (q (w 0xeb446188ed0aba 0xb5c41a81e30e52 0x25bc3b083a5123e 0x3f3a0e7c1292212) (w 0x217c1158229081a 0x15a44ea833f00fe 0x27ac7d584310f62 0x4a40e781d11cb6))) (q (q (w 0x1fe4ac83a508ea 0x73e333822d1bb5 0xbe47ac86fd1641 0x2ab472c8a6d078e) (w 0x2c54524812b0212 0xe9423a85652212 0x25c430d822b0ebe 0xdac76989731bf2)) (q (w 0x8b45138dca845b 0x1fc483836b12b2 0x8b601a83330196 0x77c47689b502e9) (w 0x1c0408f81091506 0x25bc2b291091492 0x241c1b583a50b56 0x2564116897500fe)))) (q (q (q (w 0x24d401a83330196 0x32e863835080ff 0x2e0c116c36312b1 0x186402b429b8c56) (w 0xcce323897112e6 0x8b419986311705 0x185c02b429b8536 0xa6e14d807e8667)) (q (w 0xdb425a848f1701 0x26722e6c07f0c56 0x191e3a9895705ce 0x1efa2e6c29b0b9a) (w 0x245c1c787030ea6 0x1fc1b685cd1206 0x22c2fb81408b9b 0x2d34173895712a2))) (q (q (w 0xe74434408b83b6 0x3654381855d193a 0x11d4045894d133a 0xdb42e689070c8e) (w 0x1f12045c29b00fe 0x22c4bc8947071e 0x22e03f83331706 0x1c9439487072149)) (q (w 0x123c79589588537 0x554173c333096a 0x1c1c867828e8b9b 0x1772323c45f0daa) (w 0xccc2e685dd8ec2 0x15441eb85ee8b9b 0x25c4323820b0cb2 0x3f1c4b982890c32)))))) (q (q (q (q (q (w 0x25d409e913d1cbe 0x247c323c0571e92 0xccc25a848f120e 0x44e42e6822d0e56) (w 0x44ac4af422d92b2 0x1c1c11689468e0f 0x1fc19985dd0b9a 0x20946ca422d8116)) (q (w 0x1c444a381292212 0x17441f98aa28f7f 0x4b42b28339149e 0x17dc4884339a212) (w 0x21643e38b47166e 0x15c19c82051002 0xbec1d2825308ea 0x4424095812d0aca))) (q (q (w 0x25d46ed89728ba3 0x8146fc868f11b6 0x15c0ef833912e2 0x4b42e8836d123e) (w 0x15948849139023e 0x1cac12984b50b26 0x1bca102c32f074a 0x289c13f83399f46)) (q (w 0x8b43df8333040a 0x22e4a3807f0116 0x8161998ba312f1 0x1c1c4bc85a512b1) (w 0xccc5d185dd0b9a 0x22a116c07f0116 0x2aea102c07f040a 0x4a4884896f0ec2)))) (q (q (q (w 0x18644ba427f8666 0x30b46b988bf12e6 0xda425a8a4912e2 0x241c17b83150282) (w 0xce217bc3690666 0x81413f82f7144e 0xccc0458369045a 0x3b4c4a9407f80fe)) (q (w 0xdb4792408b92a2 0x1bc40b88e00840b 0xa0c10790c3065a 0x2b2c157417186d2) (w 0x1074390422d9582 0xbde36c835884ff 0x3de219cc4452069 0x1eb22d2c66d0cce))) (q (q (w 0x83c74c82831682 0x35e430042838b8e 0x174630e82648b9b 0x2e322eec3a30fd1) (w 0x20444098a0f1536 0x7540ed88fe8e0f 0x1efe7b691088f5b 0x170c00386f506e5)) (q (w 0x25844b18ed50c36 0x3db481889691266 0x1e07481db01da 0x222428684931ac1) (w 0x159486a861b146a 0x25a4499896112c6 0xdce0ed80d908ea 0x3b448e87bf125d))))) (q (q (q (q (w 0x7644b2449381d2 0xf0a0ecc9691266 0x2064839826b0662 0x1ee44ea89d31596) (w 0x4a40b287b10f6e 0x329c80683f88663 0x17419847bf9daa 0x2daa198d0db1866)) (q (w 0x1b3e0948db50d9e 0x274c28788712071 0x1f1623a84b9146a 0x1f142b1855f0f7d) (w 0x11d430f83310f7f 0x4a406f81db01da 0x364c86d433185be 0x11d425c87c510c2))) (q (q (w 0x75c77247c58252 0x3643b547c780ca 0x209688489788ed7 0x10a4734800706e6) (w 0x155c5fe88350802 0xc54249848f0ebe 0x7640948824800f 0x13b43b58907000e)) (q (w 0xd44b784b5091e 0x2a5c01a400780fe 0x1c1b2807f01b2 0xdce1b290cc83b3) (w 0x25c41e486171559 0x11d40c88fc31d8a 0x37e43af831502aa 0x1cb2249c12d06d6)))) (q (q (q (w 0x247c4b989710c36 0x37e476989590926 0x2562249c93506d6 0x3722249c4932212) (w 0x247c0ba80111506 0x441c47690bf1f86 0x25c44ba861f0e02 0xdac18a815501b2)) (q (w 0x230c09680c3023e 0x124c4ac8565074a 0x18740e7472d926a 0x79434789730456) (w 0xe944ba870111da 0x25641d288c3023e 0x1cb449a8565096a 0xf0a249c9790926))) (q (q (w 0x124c4b7468f8326 0x1fc003803503b2 0x35c47288cb2800f 0x124e604890683b3) (w 0x784670472d83b2 0x2fec6e8845111d6 0x10040ed82df0c3e 0x3444482896112ca)) (q (w 0x143431b82a1054e 0x1c9452b8cb51862 0xa9e3a98703106a 0xa9e1538d11170d) (w 0xb7c30f83371cc1 0x244c00d80190026 0xcde0948f6d121e 0x374c2ae90a11635)))))))) (q (q (q (q (q (q (q (w 0x18d4483875303b6 0x143419b84ed0dd6 0x64441a8725196a 0xc54381848f096a) (w 0xcde39682a70ea6 0x15545fd84ef194d 0x295c65a87250c6e 0x187c3bd87530e06)) (q (w 0x244c07881d505be 0x4b4063890f11fe 0x1c0c24780c30252 0xcc449545558ea6) (w 0x1a3a198c0e9124e 0x8a41ce833f0f56 0x1efc2ae877b10ea 0x75416f861f146a))) (q (q (w 0x23fc48980f101c2 0x1c0c23a80c7121e 0xcdc2aa83310ea6 0x2e02063c72d054e) (w 0xa9e3a9848f0c5a 0x1d2c1ce83b30785 0x20d44b2840105be 0x1c0c392850d1076)) (q (w 0xeda198c1db0ea6 0xcc4482433796e6 0x1d4c35e4331866e 0x1fc1988b86866f) (w 0x163c7084331806a 0x1c0c41a883b0802 0x1d4c60e43b38ea6 0x3a43e2892a8aab)))) (q (q (q (w 0xecc2aa890703b6 0x31c15383370662 0xd403f848f096a 0x32d486440c7800e) (w 0xcde7288caa8663 0xdac51487530e06 0x295c152832c8767 0x1a3e31a9079051e)) (q (w 0x1d4c3768a290766 0x1bb453d836b01b2 0x1fc06c80c706d6 0x24d40038753006a) (w 0x1c9464b8a56818f 0x27948ad43b38e06 0x1a3235ec1dd08b6 0x5da346c58f0776))) (q (q (w 0x2c4c195472d80e2 0x23dc76d82f90fa6 0x7660ec90f88ed7 0x7641b58a29066d) (w 0x3d420ecc7530e06 0x3dac44986650d0e 0xe7419d858f100a 0x1004195874b05f2)) (q (w 0x4a441a83b3196a 0x1d4c06c890d21f2 0xcde688895f132a 0xdac3768a290d1d) (w 0x1fc06c81d9066e 0x1c01a80c70ea6 0xedc312895483b3 0xdac15343378ea6))))) (q (q (q (q (w 0x1a1c45042a79bf6 0x1daa1d9c5c70c4a 0x265c115861d0aaa 0x20d441d84010766) (w 0x11d448690f90252 0x257c3a9870301b2 0x12d4153899905be 0xdac5128ec0854f)) (q (w 0xd40ec8337054e 0x1c063893b00fe 0x15244138d42800f 0xdac2d540c78ec2) (w 0x364063849303b3 0x31e01a800700fe 0x15fc0d580910b75 0x86432b840103c6))) (q (q (w 0x20d46a18729042a 0x36424987610a92 0x31c01a800700fe 0x1e01a800703b2) (w 0x2d4201ac66f18a5 0x411c4f64091857a 0x40047798810818f 0x274c13a8c0a83b3)) (q (w 0xa9e408881513aa 0xe943398a6b1afd 0x1fc5f18906857b 0xede3af8e68866f) (w 0xd44140830d22bd 0x1a3e1998b828aab 0x1dae003833706da 0x1c1b683330dd9)))) (q (q (q (w 0x191c4ac47ab866e 0x123c25a90bb0666 0x1fc19b800706da 0x26ba323c76b0e56) (w 0x442438081df023e 0x25bc85d89750aca 0x1d7c32383a501b2 0x1c03f876b0f56)) (q (w 0xccc1024647866e 0x1c19b86470ec2 0xb9e1738006866f 0x283c09685a50e6d) (w 0x14744388a350a12 0x1a3a284cb5903aa 0xb9c483896f1c2a 0xb9e003833706d2))) (q (q (w 0x247c07880e10a11 0x18644b98a8d1ae6 0x25641d28ec512ea 0xdcc0a0856512e2) (w 0xccc4b7868f02e2 0xc5423a848f096a 0x1fc06c800706d2 0x241a070c2e7066e)) (q (w 0x1fc1998853040a 0x3843b0833706d2 0xb4c3f44007800e 0x159486a407f85b6) (w 0x3c636e835281c3 0x19941ac839d0e6d 0x47c30886130dba 0x283c59b84b907ba)))))) (q (q (q (q (q (w 0x1c920b8c56513a6 0x47c74242058daa 0x21f40fd8e6e85cf 0xef42a790bc8667) (w 0xcde4a3800712d6 0x271c3988d4b1621 0x1b2443e88e31f0a 0xcde3af833686e7)) (q (w 0x14264b58ee712dd 0x191e54d89c91ead 0x3b4a19bc629066d 0x58219bc33706de) (w 0x1c1c800468f93ea 0x48c6aa831c8e0f 0x352c3bf476b85fe 0x21f41c6831d0d96))) (q (q (w 0x1ec43dd8a9b141e 0x1c1a3bfc1fb0f66 0xe1c1c68d6d2086 0x18c3bb87ab83f6) (w 0x15943bf8167209e 0x1dfe0ed81fb0ed6 0x35643d5805d1aa1 0x1dac3bf861f05be)) (q (w 0x1dfe2b281db03f6 0x1c1c3bb83a72165 0x1742b281db0ed6 0xd4566470780c6) (w 0x48c3474035a086 0xe1c01a468f88fa 0x18c38381f50eee 0x159434782df00ba)))) (q (q (q (w 0xe3401a41f583b6 0x27340b047ab870e 0x1eae3d487aa8f7f 0x2a2a3e2ca9b1ee5) (w 0x400462988110b4a 0x25c2412c56503b6 0x33ac392477f8efe 0xde441ac38f104f)) (q (w 0xde63818593096a 0x24d43bf89790ea6 0x3b9a41dc9470be2 0x1d8428448498ec2) (w 0x20ec003850992de 0x1d4c41a896a9077 0x1dfc4bc88538e06 0x251c49a85f1000e))) (q (q (w 0x1d8463687aa8eff 0x25bc3bb81ef09ca 0x18c79f891f05ae 0x35644bc838f00ba) (w 0x7ec4ba82df0ed6 0x22266c2872490d3 0x15042df8f311d3e 0x25bc27287611187)) (q (w 0x2f12434c869039a 0x21a2475c753196a 0x214e003896b10a6 0x25c2434cc490801) (w 0x24d43bf861710a6 0xcde19b883b128e 0x1e3c3e5803b0471 0x8e61c3838d0566))))) (q (q (q (q (w 0xcde4ac8337120d 0x21f41c68f750ba5 0xe9c3d887bb141e 0x7d462981670742) (w 0x3cbc27641f58aca 0x174e1db864b1dd2 0x7d616f81db03e9 0x25e438187531069)) (q (w 0x174c4ba896b03ea 0x12d42c98e0b0cca 0x18940038509000e 0x152c2004337866e) (w 0x251c19b89348ba7 0x43dc2d04337920e 0x40c2428a928eff 0x1f2e3238bb08f1f))) (q (q (w 0x12ca41ac9b902c1 0xf543f3883b805e 0x1ea63d483c290a7 0x1c4b548f7a086) (w 0x6ec7bf80b89207 0x10f405f41bb830e 0xbb221ec0a10392 0xbb6120836311ae)) (q (w 0x12d408f8917a2a2 0x1594537915092a3 0x5843dd887d0b3a 0x254628681db12a2) (w 0x9ec7db82a50441 0x1ee440c90008443 0xa84863427b82c2 0x171c39383510442)))) (q (q (q (w 0xbb489486d50dba 0x90425a862b06c6 0x254619b895122a2 0x25444a9c62b0a11) (w 0xcde4ac8337000e 0x21224a8c76122a1 0x27a460149698c56 0x1cc41ce86650c26)) (q (w 0x15940b886c9138e 0x24820b8ca0f13a6 0x3af24cac5410a92 0x3c1a490c70412) (w 0x3de2104c14d028e 0x78c0dd4349807a 0xe4c56641bb8106 0x10541ec49978712))) (q (q (w 0x1c0c3ab87249333 0x23dc14290b2935f 0x241a47bc777050b 0x26cc5294337866e) (w 0x261a4d9cfdd1db6 0x26543158849135e 0x41524cac0071d36 0xe744b489870ec2)) (q (w 0x26543d889d51f92 0x10024b4c0070252 0x1d2c2c38995996a 0x26744d7c75310ea) (w 0x38c40038952936b 0x25e24a9c3370252 0x21924dcc1291d0a 0x10c2978ef9105e))))))) (q (q (q (q (q (q (w 0x3e142d0847b071e 0x157425c84bd0b3a 0x26d40ed89b910ea 0xcf4742839d12d2) (w 0x27544e9887d1f92 0x1c444a987b10f76 0xbec09485f1000e 0x283c4d9482f866e)) (q (w 0x21962b2812913a6 0x25aa417c82f128d 0x26bc4bc4953961a 0x27547e48e85073a) (w 0x4a44b78e310f62 0xcdc197836f12a6 0x3ca4a9c007105e 0x255c3dc87531032))) (q (q (w 0xb7c4a68bad1c62 0x17c41b7808b161a 0x1c4a48129065e 0xcdc41789531262) (w 0x3ce2018a808117 0x12045c08b120d 0x165f487770f9a 0x1c9219bc62b06dd)) (q (w 0x1bd4889482f8a9e 0x22c454949318daa 0x39c48f49498a9e 0x254e1e78400929b) (w 0x23da4b4c2470535 0x374075815d00ba 0x26ce1208170935f 0x3ac093815711ed)))) (q (q (q (w 0x17421948f781ba 0x10ce0b284bd14a6 0x3bea097c127025d 0x26cc49249b58252) (w 0x9c10449b3923a 0x3c7436e8f8306a2 0xd8c1208e03029a 0x12d44af882305da)) (q (w 0x184a176c62b1092 0x294c1ee866517a2 0x94c1768565097a 0xbb650789d30c56) (w 0xbb408f891712b1 0x25ba176c0d9096a 0xd424afc62b1092 0x59436e80590412))) (q (q (w 0x90448b81db2252 0x47c31584b506c6 0x1ec44af8959122e 0xbb604584b505da) (w 0x76c4d985650f19 0xbb4286854f124a 0x18ac04580e71092 0x15541658a2c85db)) (q (w 0x2ebc02c88ef0502 0x20443d8887102ca 0x5c408f856503b6 0x90448b8f9112fa) (w 0x256c411836312a2 0x1c38884b505da 0x139445d42ed8c56 0xc6c13645558ec2))))) (q (q (q (q (w 0x5943db8acb12a3 0x3642aa896e92bf 0x13944b749b38116 0x26bc16f895e9373) (w 0x1ee43dd881906e6 0x37407581db0866 0x159425c847b141e 0x187c4b8437393a6)) (q (w 0xdcc4afc9750867 0x294c3328e0b126a 0x283c4e985650be2 0x271e595901e86e7) (w 0x23dc3bb9043102a 0x185c312882512e2 0x56409380dd01d6 0x271c4b849cd85be))) (q (q (w 0x117c821881512be 0x209447b87770a9e 0x5c41288247123e 0x3ac07382df139a) (w 0x49c2b28a0f01ba 0xdcc49a897502b2 0x25d44d7893482e3 0x1ec440881db02ca)) (q (w 0x1ba4549437382e2 0xd0414e86df0f32 0x23e40f086750512 0x14347b488f71256) (w 0x47c0ab859d0b42 0x5c4408887106e6 0x39c39580d9096a 0x22c4ac85650b26)))) (q (q (q (w 0x209a0abc9b305da 0x15940738a0f04a2 0x167428690bc82e3 0xdbc0b8887103b6) (w 0x55c769875f0c52 0xbb404589b30aca 0x2c7c56b41579206 0x15941d28e851c6e)) (q (w 0x55c09489b302e3 0xe2401a41579206 0x251a01ac2df0726 0x120c4a9415782ae) (w 0xbb60ab897884a3 0xd221b9c703105d 0xd2625c84bb0ac6 0x3daa33ac7dd12a1))) (q (q (w 0xdcc4a647998b1e 0xbb604582ed0ea6 0xbb44c38b991241 0x22c0738157000e) (w 0x12e20abc9470117 0x55c48342ed88f6 0xdce23e8fe482af 0x209616f82e111d1)) (q (w 0x209e4128c5d127d 0x1c92417c3b505ed 0x26c05c48e985ee 0x105421f84008173) (w 0x25360968d0091ef 0x1b5c4a8c3d91d91 0x18942df87251d3e 0x15043b0810f02da)))))) (q (q (q (q (q (w 0x13a42aa8b0d1092 0x26ce1b68ea4935f 0x7224e3c4830955 0x27c21e81c10a0a) (w 0x141624186e0887b 0x1e624e6c38f1239 0x28cc3da87998d06 0x27b61b68ec293cb)) (q (w 0x1f743fe8d4f1f69 0x7ec45e859b1116 0x166e11582fb0c36 0x128c2f348bd9846) (w 0x254c3828db293eb 0x382c6fe867f0946 0x1732251c3b70c96 0x1b445b5833d0d9a))) (q (q (w 0x35e465745cd8d9e 0x3dac1ce8665067e 0x1c8a367c22b10ea 0x28a619686d9192a) (w 0x1a12516c6d70955 0x38b44a84a498b1e 0x4a42e649518a82 0x1852525c22b0b9b)) (q (w 0x293e345824907d6 0x3d6a535c0c90235 0xc5c31a4a6f89d2 0x254218bc9ed14aa) (w 0x1b5c76449ed8dae 0x38643928d6914f7 0x169a546c1191517 0x25442da85bf0dae)))) (q (q (q (w 0x38642a086510d6a 0x9b22d3c4e50dd6 0x2a324a8cc5d1e7e 0x177c53d4a938a82) (w 0x21242a08e190e4a 0x18744b945df89ca 0x15f434c4a7b92ea 0x274c1ee8fee8d33)) (q (w 0x88c3d8861313aa 0x2a8e094819b02ca 0x2ab639c83fb07ad 0x29267258a4921ad) (w 0xf0a588c5210b45 0x2c561d18b13859a 0x2cde67d868f204d 0x3502589c3a71625))) (q (q (w 0x74c4f540e581ca 0xd466887ee9683 0x1b245fc40359f0a 0x28b43924b51971e) (w 0x7f40308c0c945b 0x2d667cd852e80c3 0x39320bac06b02e9 0x32b25b3c54f1e52)) (q (w 0x18c3b94b6b80c6 0x2df623284008ee7 0x391a5b3cb67123d 0x144c6534b8188e6) (w 0x3dd25c3c5a10b3a 0x41ec4a34b8d8cce 0x265c1d18fd69733 0x4ac8254baf8fde))))) (q (q (q (q (w 0x2ec601d8b8a8257 0x1dea5dace4b0801 0x35025e1c0eb01ba 0x3e1425e842b0a26) (w 0x2c425e2c5a10b3a 0x1a45e28fc508b2 0x36c5c5876d0f26 0x20c43e740db8026)) (q (w 0x1f3e5078b508f27 0xf406d847d01f1 0x58425c84bd0026 0x10542f340db82ca) (w 0x36a588c46f0832 0x219468589f90f62 0x36e0948565074a 0x2fda4fcc3a11935))) (q (q (w 0x4ac6c04b518906 0xe7c69f8be90eee 0x2f461d28978978b 0x12f609383e10979) (w 0x265a5ecc47d1b49 0x302c5f1ce9b19f6 0x1c9c64a832a97ef 0x300e0e8891e97f3)) (q (w 0x27aa2f2c5e50655 0x22f44a34c0983a2 0x302e4b98971126a 0x251c4bc8adb12e9) (w 0x1d7c4b9896f126a 0x303652a8adb8ea6 0x30366068ed112b1 0x18d43af87031815)))) (q (q (q (w 0x15948354c1d981a 0x302c11582fb074a 0x25bc49a894712f2 0x18d43af8c1d12e6) (w 0x13a47ad8959181a 0x303660686350ebe 0xdbc55c89e50c69 0x403a60ecc0d065e)) (q (w 0x241c4bc8c0b0dea 0x303460e897312de 0x1e0c3f54adb95b6 0x3ac0da47eb85c6) (w 0xa6c3e582ab01ba 0x186c1c7891f0a9e 0x20c00747cb83b6 0x2dc0a3814d1817))) (q (q (w 0xed40f0809f087a 0x247c2a7829b05d2 0xb340da42e981ce 0x3cfc17487070ed6) (w 0x12d43e5805900c6 0x25e448381db03f6 0xf844e741b592de 0x15940da812700ba)) (q (w 0x241c0ed89e512f2 0x18f44fc41b592de 0x314c26680dd01d6 0x199c0fac1f5059e) (w 0xb7c1bc89790aca 0x25640da863512ea 0x24d44b981fb15b6 0x303448381db12e2))))))))) (q (q (q (q (q (q (q (q (w 0xb7c0fa41b592de 0x25e44ba85650cce 0x76c0da87530ebe 0x25c449a890703f6) (w 0x251c606897312de 0x21242d38634836b 0x24020dac1b50ec2 0x4a47f641f59e86)) (q (w 0x2a5c252829a85d3 0x20645d7437998a2 0x403c71b8dc2876b 0x2a0221ec5650252) (w 0x2c4c6688f850742 0x206443e8ad7203e 0x1eec4e98a0f1596 0xf7c3d887b70f72))) (q (q (w 0x74c30d89cf02ca 0x2cdc4cb45a78aca 0x21f440d87bb1626 0x348421791228e0f) (w 0x1c1c66885a11f0a 0x47c2d3805d00ca 0x25641af8c9306f2 0x27944bc8565087a)) (q (w 0x25c430d85c30d26 0x2d7c48f81d3126a 0xde64b78f43120e 0x3b6c1d187b117c5) (w 0x25e4367855d03b2 0x4a4525843d07c2 0x25544ac82df0456 0x241c1bc863512ea)))) (q (q (q (w 0x6d45af8f43123e 0x25cc4b8861b12de 0x21c401a4379926a 0x114c55787cf123e) (w 0x76c4ac877f06be 0x3cf416f8907175a 0x18d44ba85650cce 0xde43a9875f12f2)) (q (w 0x25bc4b889350c36 0x22ea1bcc1b512e6 0xde40da84e51526 0x265a0dac3790ec2) (w 0x4ac71b43799626 0x1ddc1c48be906e6 0x1594589839306f2 0x76c06d437983aa))) (q (q (w 0x36e18a81f51266 0x59401e8b6b06f1 0x4a417488110f62 0x241c4ac81d510ca) (w 0x1c38880db123e 0x29540ab895516be 0x25bc3af81b50c52 0xf44f28978807b)) (q (w 0x15740ec403d8ebe 0x1a1c3a58b1b073a 0x28cc29c854b0802 0x25d468882df12b2) (w 0xf449a890712f2 0x36e4b781b502ae 0x7d60ea81dd11cd 0x14e42a583170801))))) (q (q (q (q (w 0x2522174c03d1466 0xe3c49783178216 0x3d0c27482e912ae 0x13a418b40db81b6) (w 0x6d45728b5f02ae 0x241c5d6895885d3 0x24d418bc97505be 0x152c2528a2886f3)) (q (w 0xe263778c9f1a4e 0x3d0c1c4835f06f1 0x25bc01e80db05d2 0x31047318ce481b7) (w 0x13a41968e590dbe 0x2a1c3c542e98222 0xc1c6338351048e 0x24ca1bcc15706be))) (q (q (w 0x2fe21c4c943074a 0x1b5c36f8e4d083e 0x2abc3738cf50966 0x25e22d3c54f022e) (w 0xde41c48317862e 0x24d21bcc1b5073a 0x1dec5c34317862e 0x20644e9887917b2)) (q (w 0x4004031805d1022 0x257c2b282df0d6e 0x247c483897912ea 0xc1c1af87ad126a) (w 0x55c2d38379062e 0xba218bc753036a 0x1c47b342e986d6 0x314c0e68b6686f3)))) (q (q (q (w 0x37cc4ac8665074a 0x25e42b286e506ca 0x6444ba82df0ea6 0x42c74786db0dae) (w 0x379413946b789d2 0x12cc35b81df02fe 0x13a42a7810b0f1e 0xba449a8947077a)) (q (w 0xf406d896f062e 0x26bc0ab403d836a 0x1d8427285551526 0x16ea01ec03d036a) (w 0x235c37640db83de 0x3f620dac62b06c6 0x3b1c1ab427389be 0xc5e08c8c4c85d3))) (q (q (w 0x178415286ab0cbd 0x255452080b5196a 0x1aae2718ec08bc3 0x3fd41ce855d0e6d) (w 0x19fc63746b786ae 0x128e3af84a28e0f 0x40a23c5c0ef02c1 0x1b3425b47cb844a)) (q (w 0x1a8a216cd89085a 0xfba366c6390c3e 0xd5433f84c717ca 0x44ca432c60f0c22) (w 0x9321d5c3ab0462 0x22ee307860d00aa 0xffc23886b51f0d 0x1c1429a872107fa)))))) (q (q (q (q (q (w 0x14d42dc81e90b6a 0x1c864e48d3c8d6b 0x1e67db80790501 0x100246bcf3f1269) (w 0x15c435a48e78876 0x159c33687368d6b 0x59c00b849a9203 0x291c43e87bb01da)) (q (w 0x14ec5a8493390e6 0x59400981609287 0x8cc1f085cc8027 0xe541c58f7a9293) (w 0x333c009877a92af 0x204440a89d504ea 0x59405585a0935f 0x4a477987b110e2))) (q (q (w 0x4c5d88164939f 0x2f6c3dd8ccf067e 0x158c1fc819d10fa 0xb445f487e9139e) (w 0x389c1e183950716 0xec59149cf8252 0x158c0098165033a 0x9d443c8ccf067e)) (q (w 0x205440c89d51de6 0x4a471389cf1022 0xe541c58be88077 0x59c01c8d34939f) (w 0x9f24fccd9b02c2 0x9f610885eb004e 0x28a62e386250c19 0x272444882550bad)))) (q (q (q (w 0x199c6d488db11ba 0x95631c85c3206e 0x5e46f2837911d9 0x15476b437982fe) (w 0x14441fc4a87a11e 0xe400b8bd69527 0x5840b3849b092e 0xb441698d2095af)) (q (w 0x2a2608b8a8895b7 0x192259bc6df099d 0xc9a324c7e9113e 0x227e18a839714ca) (w 0xd5454b824b1419 0x17aa5a8c307027a 0xb1c7ce4b678c4a 0x203e1448247101e))) (q (q (w 0x2dae27587651eb5 0x2ca25d8d0cd02cd 0x149c3b44b29804e 0x2f8e04289388ed3) (w 0x39a25fcc58919b5 0x192c6104c0d8eca 0x38c07a8130983b 0x11e424b413185f6)) (q (w 0x95630d82549847 0x17f21d4c3a91ac9 0x23121f1c5ff07c6 0xb7c6ac48c58d8e) (w 0x8b43fc4c3383b6 0x1f8a116c2fb0fea 0x3f645fa47e38af2 0x31563128ba70c1e))))) (q (q (q (q (w 0x2a2a634c4170b71 0x14cc2dc4a8b8a82 0x3c02636c5710a67 0x150c5444c6f83ae) (w 0x2a9655283ee9513 0x133a545c4d91515 0x4fc55f4c7389be 0xe5469f4abf89c2)) (q (w 0x320e3a98b909903 0x1dda648c63f0e2d 0x1a4264ac0df01da 0x325e308860d058a) (w 0xf8a64dc4db095d 0x15e46394cab905a 0x32b604381a298e7 0x125c5f688c510a1))) (q (q (w 0x2fb63ad8e82918b 0x156265dc4e51b5d 0x79c052455989d2 0x15c473940a58afe) (w 0x141638485048aff 0xc9a65ecd3f0785 0x3f2407c4cc18222 0xae46a64cd1999a)) (q (w 0x178c25742b98b86 0x336e19685e39cc6 0x168a670c6ad1bf9 0xf9c3834ce58a3e) (w 0x8ac2e18af099d3 0x20ee019883a95e3 0x2de0608441016d 0x18b4220c64d0bcd)))) (q (q (q (w 0x174616f85d099d7 0x326a67acfb71c05 0xbe2408033005e 0x254a64dc2890d21) (w 0x330c26984f90886 0x112426744f98902 0x112426a4cfb8c1a 0x41744eb4d01888a)) (q (w 0x2ea61f38ba89a0b 0x30268bc3d90955 0x394a0dbc0bb036e 0x14fc8a54d198b86) (w 0x18fc7e2845c9a43 0x211433d86a30d4e 0x4144418882d114a 0x12ec11582590862))) (q (q (w 0x2f6423e8f5f0566 0x17409480f919a2 0x414c828467b80c6 0x1bca25dc4b90976) (w 0x3462422c7650c5a 0x15c475d48a583f6 0x11843b285b499a3 0x2d9e2e38b669a33)) (q (w 0x5e2693c4e314e1 0x12b2696c36509d2 0xc9a697c485020a 0xb348004d418dbe) (w 0x2c4c6be8acc9a87 0x352609c84d29a8b 0x1a7e756869f18a5 0x1f442dc84611b3d))))))) (q (q (q (q (q (q (w 0x79c2758d2113f6 0xfbc4eb49fb8eca 0x353e70d8cae9a9b 0x450a42bc75b10ad) (w 0x2b3c336838b072a 0x354630f83a505be 0x3a726aac89b19f9 0x11f61818f5f08fa)) (q (w 0x1bac37684e306dd 0x35d437e8b8e9abb 0x2e3e415882d0fc2 0x353a655ccab17d1) (w 0x225c5ed822b19fe 0x8ac0e74cff995e 0x26ca0e7c61d074a 0x2fd47ce4d4f89c6))) (q (q (w 0x3b2a6b0c4c7101e 0x34746614d6582a2 0x35a6004811a9a3b 0x2d165ed88911689) (w 0x2a2e3b085071515 0x35626b8c57b0b71 0x31ca6b9c1fd01da 0x181636b8e930c0a)) (q (w 0x17a42f5841f1651 0x186469e42118422 0x146c5ce4b298c72 0x31ce6218df2973b) (w 0x1f2a69ec0d50705 0x2d1446e4d818602 0x43a25a2c73311c6 0x2e3c1f14d878512)))) (q (q (q (w 0x36465608a0f171f 0x2a92451c5651145 0x171c514860f00aa 0x1545cd4aa58c4a) (w 0x22ea5cdc60d0c1e 0x140c3704d9397ea 0x33606480cd09a2 0x13f427c80d10dc1)) (q (w 0x120406684ad095e 0x19347e640d18b8e 0x13f641a85a289f3 0x140e6cc8ea307e1) (w 0xfba326c15109ad 0x3aea41ad08f150e 0x27c44e84a87827e 0x366621f843b1b2b))) (q (q (w 0x2a1a01dc1db0075 0x12042674a8789c6 0x283c60f4d9f89b6 0x135a60fc6671582) (w 0x34aa1a7c6df069e 0x33a2695c6830b12 0x1ac05c4ce98c46 0x171c3138fc08173)) (q (w 0x36ae1d48a809b4b 0xd526d7c3ed09a5 0x31c26dac30f0296 0x1c844554c71821e) (w 0x1a8653b86a08e43 0x395a4ffc11513fd 0x304253bce771616 0x53c6d74b0b879e))))) (q (q (q (q (w 0x35a6dcc4811b6f 0x346b440d7831a 0x2f604d80bc831b 0x28126b4c709191d) (w 0x29dc44e4a058eaa 0x36fe24084db1c5a 0x3a326e1c1ef0b6d 0xe947324dd3829e)) (q (w 0x2fc0f580929bdb 0xb1c34840938176 0x186439086a29beb 0x189c86747218cce) (w 0x10841eb46278b8e 0x4244834df7805a 0x2452700c947123e 0x10b2708c94106da))) (q (q (w 0x235c0b1442d8856 0x242c073892291af 0x10dc51140e79296 0x386658b85fb1297) (w 0x30c1ba83350609 0x125c3f9831b0032 0x11d44e1851b07c2 0x159437b8a230bfa)) (q (w 0x224458b88db148e 0x252a00cc8dd1c32 0xc64182431b8bee 0xf240618375066a) (w 0xf842ec84970fe6 0x6423a89c30a36 0x386418d8a230bfa 0x272452385650dee)))) (q (q (q (w 0x23744488b1711b6 0x64c07b40198b86 0x125406183190792 0x146c1f084970fe6) (w 0x180423a80b31386 0x2c5c46d8a471446 0x238443c88dd1122 0x146c2e740c38b86)) (q (w 0x640618a2308ea 0x277452385650dee 0xfd4295401991b6 0xd2c3be40c38a62) (w 0xd620c9c307064e 0xc161238c17058e 0x342e38f1b0c21 0xd1c19343198912))) (q (q (w 0x171c1c2431b860e 0xcd624484850dae 0xcd418d83190c1d 0xfba18cc5c7019e) (w 0x183c1ac84450296 0x1b841bf800d0c22 0xc6e2e383070632 0x26f419ac32306cd)) (q (w 0xc6c0c981050192 0xc64370838306fe 0xd9a0c9c3070b8e 0xa3c10a832b020a) (w 0x64c18385c7048e 0x17a43278df48633 0x1b8414783230e8a 0x33c182835906aa)))))) (q (q (q (q (q (w 0x11140c983070192 0x171c18c860f0c22 0xc6610a832a819f 0xc6414781470609) (w 0x33e1838193019e 0x64e10c83671899 0x2f9218dc1db1dd9 0x171c125861106be)) (q (w 0xdd6067800f060e 0x171c1ba835f0325 0x11042004193860e 0xdfc370848312a6) (w 0x182c1f7805306b2 0x35bc6f7828f060e 0xdd633f81930b8e 0x3a1c2c7e7001d))) (q (q (w 0xe161c284418432 0xdd4308852b8496 0xdd60c985c7019e 0x33c2e3852b0c1d) (w 0x12842f5452b8326 0xec437082150632 0xc141ac8bf50e8a 0xe14125861100a6)) (q (w 0x64c06783070b8e 0x64e29583750a56 0x232a182c3ed2109 0x17aa018c00f0062) (w 0x33c18380310882 0xc62e38193060a 0x3dda067c48716f5 0x1a420c9c1870aea)))) (q (q (q (w 0x17b21bac70f07fe 0x14142004441842a 0xc8c21c45058d0e 0x242a21cc30703e6) (w 0x25b2295c909000e 0x173e4b58531800e 0x176649b80071271 0x17ae79f8c5d04d5)) (q (w 0x179a018c6250061 0x3a045b345ed92a6 0x18942e389530bda 0x10942108dfc8bfb) (w 0x2fd4146870e884b 0x1df686e89568c03 0x21645b28f6111c2 0x1e4c86847e78dee))) (q (q (w 0xff42c8479387ca 0x3d1460e47f387f6 0xde2465c64b1f9a 0x4ec0ba43799446) (w 0x8645aa832682eb 0x11b406d494b865a 0x1bea5aac50d01b7 0xf9c55f46fb83de)) (q (w 0x79c275823496f7 0x4a4518833e97cb 0x1d647344a3188ea 0x30762bd9040982f) (w 0x35a543c585150d 0x1d842ef40d78622 0x177e31187068623 0x35222bfc4870afd))))) (q (q (q (q (w 0x15f442b47078912 0x31362c48d9890af 0x33ea2f0c7530bc1 0x16246ca4cfb87ce) (w 0x1e4e02187929a93 0x3152157c2fb055d 0x186c4524c558b8e 0x1f1e16e87c6914b)) (q (w 0x3cca3b5c0dd0ed5 0x186c5784d95880e 0x235e0aa88d695e3 0x1da21bcc15506f1) (w 0x18c6b9476981d2 0xb6656d82d89ae7 0x22ea01ac1d50069 0xaee360860f0576))) (q (q (w 0x1b0629b8575216d 0x40b256dc3b118f1 0x83c88b4d998012 0x25da70cc5c71d32) (w 0x1c4bf4e1b800e 0x4a451a4e339316 0x1bdc3ff4e3983b6 0x39160a1800e9c77)) (q (w 0x33ac20083eb0bbd 0x437c43545df8b8e 0x291c23a89c32216 0x21ae4038b651002) (w 0x391e2a184e517d9 0x37940bf8025001d 0x2a0c70081ed065a 0x13ac0aa839715ba)))) (q (q (q (w 0x1d844bb894706d6 0x396e1d28b449c9f 0x13ac1b58e4f0ddd 0x40c74a4e4f928e) (w 0x397e3168e7a8207 0x12e42928515214d 0x125c4a6833d1c52 0x1ec452389d513a6)) (q (w 0xbec09484750f66 0x424c69a4e6181de 0x1fec4168971156e 0x25cc24883e5174e) (w 0x8ac12b83dd0862 0xcf471484b90446 0xbec23a89d513a6 0x39840b18063209e))) (q (q (w 0x3bc094800712ee 0x95c8858f5e87cb 0x212c2488fb520d2 0x58c03183e50fea) (w 0xbec0778e61209e 0x1c4bb812908ea 0x38a485184b887cb 0x1a2465944318252)) (q (w 0xa442c0875b0e9e 0x32541d28d3f12f2 0x3dfa416c39d02c6 0x1d6c5e685bb0e12) (w 0x7bc1d289790b02 0xf944a3882d1e7e 0x10c448f88610f76 0x149428a852712de)))))))) (q (q (q (q (q (q (q (w 0x25dc23a850d0a36 0xe740948155000e 0xf0442f482d92e6 0x2e4c1488d3f192a) (w 0x1d6c3a78bcd0d12 0x11d41d289790b02 0x2534416839d0252 0xcf411589730676)) (q (w 0xe543e5482d8252 0x369c07680df129b 0x20b44b7839f03b6 0xcf4003897708ea) (w 0x1e4a416c1290676 0x4a471484b90ac6 0x39861b48ea48f27 0x291c24b80ef128e))) (q (q (w 0x11d44b9879310b2 0x55425a84ed126a 0x25dc4b7851b091e 0xe545e24793800e) (w 0x291c24b80ed01be 0x146c159847510b2 0xcec19e882d0f26 0x25bc00389770252)) (q (w 0x38a42fb80568567 0x1e4c49a84750566 0x4a419d833d105a 0x1d6c55d8b948567) (w 0xe9402b89790c2e 0x24d4159800712ee 0x15e094833b105a 0x17dc2fa8dbd1c51)))) (q (q (q (w 0x27f41d287e68567 0x14940768bf08bef 0x10c7e78f790c7e 0x2e944ba85f71c52) (w 0x15ac2b482b312e6 0x25e41d289fd067e 0x5041b486171e2e 0x4a4003897708ea)) (q (w 0xbec4a383030d96 0x3b4896404380ae 0x3f3c7bc8f6100c6 0x3d841ca8a8080af) (w 0x8a402b8e2910b2 0x15ac2b482250456 0x11d41d289fd067e 0x32041e140578252))) (q (q (w 0x4bc4f58c951ada 0x58a0a0c7bb1036 0x2532112c06301da 0x235a159c3030602) (w 0x1ee423681a501b2 0x201c3608537030e 0x1a0c115833f0802 0x2f343a48973073a)) (q (w 0x78c7b789351c82 0x21aa180c75d0b02 0x185c374833f177a 0x8ac2de8b89073a) (w 0x10a434184611c96 0x1c24791840112e6 0x3dbc18086d50db2 0x160434281e3190e))))) (q (q (q (q (w 0x4a44bc875d0b26 0x256449a83e5128e 0x3dbc3848bb48603 0xf960f190050772) (w 0x25e43ae83010b02 0xd7c1cc89468603 0x1b5436c8f231c12 0x160434290050772)) (q (w 0x30244ac43998eba 0x2e5c42a87bb0732 0x554180891f0926 0x1c4bb847512f2) (w 0x15ec6348c248603 0x10a66a88e3a8733 0x17de2a481e31ae1 0x31223c9c4df0ec2))) (q (q (w 0x3a4c75947e783c6 0xcfa416c6d707f6 0xe94159c33b0566 0xc34854828e90d7) (w 0x38f44a348d78dba 0x14ce2ba8532929b 0x16f22bacc4d0b79 0x145a4f5c5b9082e)) (q (w 0x225c4498bdb11be 0x4fc0be4517874a 0x2e5e3448b929713 0xe661cc88e71849) (w 0x19da5dac66719fd 0xaba5e2c06503ae 0x200454d8fb501d6 0x3ae40288931596)))) (q (q (q (w 0xfbc64b4bcd867a 0x30967098aa69813 0x219262dc61d18b5 0x165435248658482) (w 0xfbc0298b049903 0x2fd422280a3058e 0x275c1fd8d988147 0x42ca582c5c7192e)) (q (w 0xf241164cff81f6 0x59406f8348845b 0x4a423a82251c62 0x1e9c509434983b6) (w 0x4b45e74d5182f2 0x42454b412d87c2 0x1d6433e8c72952f 0x1c242c3874c979f))) (q (q (w 0x35c61af86f098e7 0x161426b864d1a09 0x947814585890e 0x5d2088c11118e2) (w 0xc1c1aa417583ca 0xfe46538ce498e3 0x339681785630abe 0x17fa6ccc1db1a19)) (q (w 0x27f22ffc66b044e 0x26bc6724dbd8aca 0x2bd440c822f10f2 0x76c09482d32002) (w 0xa9e09482a6845f 0x27544e988390675 0xf461e884b29073 0x255c33691431921)))))) (q (q (q (q (q (w 0x437439989c10716 0x1bdc46788dd072a 0x30a60f18c28935f 0x1c5a648cc951599) (w 0x206c6f64e09a286 0x297c5894e1391c6 0x34563168d1494bf 0x275a720c1df02fd)) (q (w 0x4042732cfcb187e 0x384c5264e6f8a36 0x20d61d988349c27 0x6d60da84c71dd5) (w 0x23f2177c64f05dd 0x2e4c5ae48fd810e 0x182c3a84b5d851e 0x41c396475189ae))) (q (q (w 0x39ce1d187828e5b 0x40626b4c3ff1ad1 0x10345e04447888e 0x360e0908d829783) (w 0x188e2e386231bdd 0x1d32636c4d918d9 0x3b641964e778e12 0x1d8c5634e81988a)) (q (w 0x118e2318e66958f 0xf42741cdaf001d 0x30bc4a343d18a7e 0x30be1818d808a7f) (w 0x3606183835d1d99 0x2292743c5831ad1 0x8b617d8fb5045a 0x2f32746c51b092d)))) (q (q (q (w 0x3ac7e84bcd8456 0x32846ba40eb85f6 0x236660088d89d1f 0x69a5cec5651739) (w 0x3a562b28a350d92 0x3aea5e6c2fb1799 0x2f6c66e4e9d8b06 0x358e6b189f899bb)) (q (w 0x702717ce2f161d 0x198a0e0c1c50896 0xf3c330444b8846 0x18942e38b670bd2) (w 0x6aa74fc21b0cc7 0x108c20f8b670646 0x36ba751ce970cc2 0xd32752c3ed1a0a))) (q (q (w 0x29e2758c6910512 0x2e6c36148cb9196 0xd322d8c5b10d87 0x19841eb85e90432) (w 0x9241f783fb164e 0x22ec307860d0512 0x14c0e442498b8e 0x2fd46fa8ff10592)) (q (w 0x189470c4661888a 0x3ace25188ca9737 0x219275ecb132165 0x18946b7836311ae) (w 0x1fdc4a348658b8e 0x37f2761c03111af 0x214c59783d50846 0x3c597c6250b8e))))) (q (q (q (q (w 0x245a763c5c71326 0x1b9c73b4917a252 0x290e1dc8a430b0e 0x12fc1a986e70e99) (w 0x2e4c1d886df0986 0x18942e387bd16ba 0x290c24387508763 0x1c240f281b109da)) (q (w 0x1a441dc85870182 0x164c2268b110802 0x6c631285c71be6 0x2ea25fc43f08dd) (w 0x171c6f984bf0362 0x2d720d8c5930c4a 0x6d46b047518f7a 0x9047c48eeb122e))) (q (q (w 0x6d631285c706c6 0xa723decdc51ac1 0x130e38c8e2b0986 0x383442685e91836) (w 0x164c56f84ed060a 0x6d4018840b0016 0x290e2e386251d86 0x290c6fe86590985)) (q (w 0x325c1fd8449069e 0x383427687bd0c22 0x171c6f9859315be 0xd3e0da8ec30c4a) (w 0x22cc43c904d0e49 0x438c3d644c38d4a 0x20945b084c3039a 0x9463081b18362)))) (q (q (q (w 0x2d9c31b86590056 0x102c6f986651bfa 0x189476181b50062 0xbcc0d844c38b8e) (w 0xb42f48c1b0c6e 0x1224261884d004e 0x135c20586e70dae 0xd2c1fd8d010892)) (q (w 0x19943088c97048e 0xc40da8ec31be6 0x18942e38305069e 0x72c27f88e8805b) (w 0xd145d586e7098a 0xd3432b8401019e 0x2fd46fa82890592 0x37cc01683e71b8a))) (q (q (w 0x6d476186250b8e 0xec2016c34f0062 0x25b40168a3d0b32 0xc476181570c4a) (w 0x6c61a58d00805b 0xb64ac802d12e9 0x306c34882171559 0x6d409e829d101e)) (q (w 0xc401683651572 0x3b0c31285c71be6 0x214c007402d92b2 0xd3438c871f1326) (w 0x120467d86910512 0x6d426d8b91060a 0x91e2e386250062 0x3b0c14ec15712d9))))))) (q (q (q (w 0x320c12343458062 0x37cc0168ed1068a 0x256476186250b8e 0xb43af8eb2805b) (w 0x38aa016c9591d86 0xc14426830f0912 0x3e22123c6250b8e 0x24604434590ca)) (q (w 0x2c9c152821b07f6 0x18942e38dfd16ce 0x130e26f896e869f 0x13fe3b084df0d69) (w 0x37f432b840112de 0x13522cccec307ce 0x39b456f873f0696 0x189430686110762))) (w 0x3b18b8e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,551308944065778174971501659423508327874564),(3,16979255381),(9,1261025489527685125),(12,7768700182563646550120300613918744),(15,128450877253388956818538501),(20,127006949040225),(21,98967322140813),(22,127008961732662),(23,118211795525765),(24,127008962437301),(26,871548175221081539509775310877),(29,37782510923154717495468049),(30,1139536064345866327),(33,93700052816123101824081945),(34,125730867955240634914242567),(43,421971239012000064357384081282689212293138),(48,31133566403654604560670725),(60,574459795310133834047684739206),(62,756695457309204614),(63,224857711657009),(66,8412530502476195242009),(69,76473081297118850762317849),(70,127557644517529),(72,76774980719650129333895310),(73,4219246330294658315468693994274948),(74,8301953676907440742550),(76,1216014784571498502),(78,981896878684758151),(81,5152326322788222405887375858786464),(82,1013423726082072711),(83,1031424932129742981),(84,1720444882952634419),(88,1265558230038773780),(89,12987070831177568526368),(90,17114833132),(91,7637744768020833730696),(92,7674566194725924208775),(94,7674638256168252833927),(97,12839492374438441811996),(98,12544200348019135275027),(99,7748766872050630666602952947908646),(101,828762948696899750),(102,68312389455026564260602003),(103,1139534965237276850),(104,571997517233665424539738333316),(105,100067639189659),(106,117661972979867),(107,118210050556051),(109,77380144799411771899355281),(112,129661980063560699528552469),(114,2515249074903823188994761794166790),(115,7896017197252722999317),(117,31133566376633007601950745),(120,1022421581367271574),(121,7563570437072225681452),(123,15717068780756244143063044),(124,25389360799403214108672004),(125,4169419054460850004009),(129,990910679572783251),(136,65289853400927223210385541),(149,1787976884513071108),(150,257522661627167870578587910151),(151,10330568516987066195975),(152,6287759928510736227634058669236230),(155,7969822186296669511816),(160,8782592869688267422987617470513177),(171,1139537711398584407),(184,4685909891718528278550),(186,828746454008995975),(196,8117409651884117090444),(197,13134545706772720951337),(198,810733705035423879),(199,67103426624814251550908551),(201,8302021207809422663822),(204,106389641590200916993515552),(205,18740379517029239962648584),(206,12987070831176427241489),(207,1157563658807279743),(211,38387896215219308503482400),(215,1004423673719980172),(216,72241287683801667469762727),(218,1080990919531356329),(219,8228184702363708260488),(221,68007870329103000978653317),(223,8412688192243149996164),(224,932349587209011350),(231,4685981958111276490793),(236,29319919505387871015403545),(250,85771571437601),(257,10773132750418941878293),(258,140754468757724),(260,70126220793698691430146184),(264,623994323909329235072704127109),(265,104465887019161),(270,11363577184513824161817),(272,586853704731351957705168593062),(274,10330559509787341668357),(278,31133566480215799031472148),(279,309519165554809379554752585753),(282,972878135564640392),(284,3763419547503643910153),(291,75566387153118902621757605),(292,41875550234859311318177533113709019304),(296,1031441426817859781),(298,38388006967746293205286953),(301,1531277205727518788),(311,591805464999363113123472277637),(313,140203303641303),(314,3449113),(316,279807698323500492044639010848),(317,29318738738110273448755220),(318,70126147164344535259332741),(319,9445872513899808006341),(321,626467786099367270520152563881),(322,14906410433264648364064),(323,4575053767648745979932),(331,37480832969660160073408558),(333,1153060609002799278),(334,1139537713680515224),(339,11843201538727830822919),(343,886454532439467932373360123908),(344,886396201694690895436865437737),(345,93696362985405604646010884),(348,108210667240147478122979360),(349,4888650045273936100151234779332776),(350,4685936917164583174191),(359,34156213174254881670037540),(363,139103052759068),(364,33853243727977340482306097),(371,1396198906136027189),(372,69520835582720337681768598),(374,1540282755714834454),(375,77380144830940816776470673),(378,131953274978448),(379,1130507972356915350),(384,72846082423288589544235033),(386,8560329705974398378119),(392,139103590686933),(395,8449568153646822473861),(396,1031423832416952468),(397,38388006954232195318456345),(408,17114833119),(409,13023856208741721776148),(410,70126147164364327542497429),(411,8597223171579614494872),(412,131406002446487),(416,1040432131183337622),(418,1085494519158726825),(420,6937277361702058558327147574140953),(422,71335183677961894102401192),(423,5152356033651396723422930847301800),(435,8560320698774942154901),(441,1540282755446136851),(442,76776087835077566113726638),(444,6789122479188066598928),(446,549711270947254737214635131022),(448,140200014946457),(449,124258908332187),(450,70126147164364877029589126),(452,1144014372185038888),(460,77379554472072916932026528),(461,8191322747111268819079),(468,1720444884026351671),(469,314473646274736963223181254703),(470,279245718563225617),(472,77077544427637189157249196),(473,140203236565199),(474,1059710829103454884411623079965),(475,139104396042456),(478,1278005),(488,8302007727800557142149),(493,66498890031610683836121220),(497,886463599641382996314285588558),(498,77380661380305079206600861),(507,8892267488468502978696),(508,224306412503116),(517,5132024103121443089840328007811204),(519,59152937982236026147248892085931458596),(530,127008962617485),(531,1026939476591943827),(532,7707630123940714529717895234437161),(534,108211478896886720404004943),(536,6936836651420926546700975831457798),(537,125351909728297),(538,4685968444562810036279),(539,12618144956902162473030),(540,6004046383445254333397158469115912),(542,4685936918815998140441),(544,8449626711987857039533),(547,15436669071),(549,1135037413527888044),(551,1022439175633813654),(559,76473782494107423305220253),(561,1013431426220269713),(565,72845344589573134576918664),(574,4501446954581060010003),(575,11363649242107861958661),(581,38388006967746290587664416),(584,11363577185613537116185),(585,85772108210197),(590,14564368470),(593,9335137995816192090209),(605,4103802676979627203144477487239463042090868758),(606,12618036868861837647879),(607,1080995317242536140),(608,99517144998022),(609,14564384864),(612,594278926303732231058777817224),(614,33249260523574189116170278),(634,1153061709319807201),(635,1531276106215890964),(636,1085494519158907076),(638,29319845686869884097708052),(639,139103322202327),(640,2793793),(641,77077507502626044578029774),(642,77077839584555616085573810),(643,1139534415213011077),(644,139103790956628),(651,1616862092596797462),(657,9297861653862831333392),(661,1139528367697231896),(664,16980295765),(665,9445746396066469290144),(671,138001058529332),(681,972878135564640404),(682,139103322153108),(683,139104395829405),(684,623989487689469876103349305497),(694,1837537923642941517),(695,4649007398023202455628),(698,633902377437149884406499500192),(703,1013430327178879111),(706,70126220951344472684806312),(715,5132024103121443089840328007811219),(716,69823915659913928260378720),(717,3984960646211910934569),(722,38387564236863727164506116),(723,77682819043730490698145949),(725,139103321915545),(728,348489191548201966848297827040197736841377),(738,89464348038143194538647559),(742,31435871731111196889497625),(743,16980295892),(744,10920981455021548027940),(745,1139532216391082190),(746,107598567378292548068548676),(748,1139528367697362984),(750,1842006886103572524),(751,8892371100950639181959),(752,140204712583349),(753,8597155632980245651604),(754,8744788123567038808212),(757,89469365773264254690205734),(758,71335183677961896652873934),(763,9445872500154570563741),(766,4685803660875844981924644397580420),(767,108203030288100962167283753),(768,76776087835077566113988807),(770,631425288949317887835567227095),(771,4726373431238916359465472586301590),(772,116558702215221),(785,1085494519158710445),(787,1139537714687090857),(791,72846340961463739788607638),(802,33853944789827131569438764),(803,8458398706495535807934369781587988),(804,37480722248663321169739820),(806,999917328870719671),(810,8892375605649039736918),(816,628946084324707156608916447392),(817,76171182113334440890826916),(826,130870057134768111030018056),(827,257506036793998641153001570312),(829,1240298252897607266446453319755598093772856215666644411521523089801225),(834,1153061708514443439),(838,140204511453359),(839,3468379716618840866835),(843,38388006967742993730805780),(844,1148557008704381135),(847,314470926191647330608160948256),(848,13245271212161739063376),(853,1148557007630303385),(857,8818584112558756855958),(858,9445872500154771898583),(859,7748415323678461416582051009650798),(862,508960090381336593),(863,9445818463007429484711),(864,1153045214363517085),(865,5192893617573409778599407530746038),(866,77380587593332631719485585),(870,111225787599531549271654441),(871,631425892784452860511542124566),(873,1927607717301207090),(893,77077913344508114605678737),(895,125354795368501),(896,508960090515554321),(899,972895730300821651),(905,127558449823870),(912,38387564223370526038982704),(918,65287897924442826694860933),(919,1589840494832894014),(922,633901773084934034738583503005),(924,626467786025566774630070681732),(926,14563328084),(933,1153061709319626942),(936,631419546256508799318075302060),(948,37782141979249549630447638),(949,3209972179399069605907),(950,216055242866692),(951,227807264501402406704572997652),(952,1130504673687797908),(953,10330415394599735599109),(954,126033542186047456325828627),(955,222652312633348),(956,10330424401798990340103),(957,224851335888900),(958,7748194943148349966007811743252542),(959,279807698175895012607363776544),(960,1531305793096949842),(961,213858904293420),(962,117656267792479),(963,309510702520422038815782387732),(964,1139532216055480524),(965,10330559516384881221654),(966,1855536379099578400),(967,1139529467276009619),(968,419242000169142919526458906160229339176966),(969,139103322169501),(970,3252489),(971,3318025),(972,140204713058511),(973,3318029),(975,3318031),(976,3547409),(977,19042574141505591390339090),(978,12416639000),(979,65288783476248604302254213),(980,14906410425564644417568),(981,14905541230838709395488),(983,3318039),(986,139103053717710),(988,3514649),(989,3547417),(991,28412966809682178847457300),(994,126034501659974902867107860),(995,279245718563242001),(996,27203967239144241109311494),(997,17531453724441157293981700),(998,3252519),(999,8377090783555639134359324038250583),(1000,9445746397715199426713),(1003,62870636653085369849487502),(1004,131951865233461),(1006,3547433),(1007,810742502202318983),(1008,216060075294796),(1009,1148541614467752086),(1010,220458121805900),(1011,9445872500154570481821),(1012,224854020571180),(1013,33852062992223840661471248),(1015,222657145061452),(1016,1878068121400131634),(1017,1144037465621446861),(1019,2064437),(1022,3547445),(1023,14020088513050473963612),(1025,12416524340),(1028,117658214178902),(1029,70126220933327874010955926),(1030,1720444885033271351),(1037,3547457),(1038,3219805),(1040,3219781),(1041,140753059111081),(1042,92368641335345),(1043,131952670801969),(1046,9261301474976778084557),(1047,1130504123529347222),(1048,3318087),(1050,1148550411634647254),(1051,3252585),(1052,15237402456538739040278),(1053,990910679572848773),(1054,3318109),(1055,77682782100701645718757512),(1056,255044968012293734397450125334),(1058,1085493419378933944),(1059,4422080338314117699579800034803847),(1060,139103792013525),(1062,108312969494662),(1063,141295700902000),(1065,70126147164368727669645445),(1067,1148544913673707727),(1069,4686035998007800537158),(1071,27808430166941764950343700),(1073,125732122554547016065908743),(1075,633902377437140877206640754848),(1076,77380587521267341637304480),(1077,93696437056108676008558596),(1078,16912711733),(1079,140204713058519),(1082,140204712902846),(1084,3514721),(1085,55010810729386642336292905),(1087,8560329705973257527465),(1089,9297978721614351212598),(1090,3449189),(1091,3481957),(1092,1153060607593398476),(1094,7969822190145161576581),(1096,3449191),(1097,3481959),(1100,1950113068638199830),(1101,13245334270803194994789),(1102,120960709206164),(1103,6789217068524472606804),(1104,1148548762434330850),(1105,38388006895679900456771609),(1106,31133566403653505653219348),(1110,279807698323500495343442067494),(1111,3481969),(1112,140754468700371),(1115,11474446833129337110590),(1116,9445872497405791477908),(1117,71939646596776408078729384),(1118,633901773896041289189075361833),(1119,139104395657385),(1120,77380144799411771899838671),(1121,9445872500154570547360),(1122,2535568626940742411793932958859284),(1123,1153060608667197597),(1125,9445872508951670333652),(1126,1860056471401062422),(1131,2064564),(1132,2576143351783574328584661903982636),(1139,119860794851527),(1141,17114833079),(1144,990910679572979846),(1147,131406270963909),(1150,72845455256526777952116878),(1152,14093884491595690663998),(1153,16980279383),(1163,1040455773099319465),(1165,8449599696438547349637),(1174,1720444882952609847),(1176,115461677083684206663426110),(1177,13023815693936053395461),(1185,140202431127709),(1186,118203741798421),(1188,3837386685925652897799),(1189,1031425481885515910),(1190,140751985123380),(1191,37783433354950489835978820),(1192,89469365773264254690205732),(1193,1031444175731146949),(1194,140753059111093),(1195,4686035996908288835630),(1198,9371909852130196578344),(1199,131956697014313),(1204,77380587593332082769060007),(1225,1126024165952250003),(1226,140204712870094),(1227,27112357917),(1228,125358352932996),(1229,8560320698774472663204),(1235,38387564236874176417710124),(1239,126941897095542867237707838),(1241,127008089907353),(1242,115465033918153988346667033),(1243,117110270566547),(1244,14564368480),(1245,828761848849604741),(1246,855785096552554646),(1247,828761848581169285),(1248,1720444885033271358),(1249,1540282755446382614),(1250,1878069770868924493),(1251,990912329042010308),(1252,3416421),(1253,279807698323500494243930701892),(1254,100066027552821),(1255,26576134190),(1256,9408812373322977894598),(1257,3383639),(1258,3383607),(1259,70126220951332925597876358),(1260,18740379584583234373206036),(1261,25691961310803128658108438),(1262,3416445),(1263,37783433354953239219109920),(1264,37783433323428041827393568),(1265,923346236043640980),(1266,1153061709319905493),(1267,945824577910272770929064509484),(1268,1071984270166614182),(1269,9445746397715736666272),(1270,76473819383094722090934476),(1271,101167217918085),(1272,1153061708313116883),(1273,1265563178176782358),(1274,71335183677961896854233301),(1275,154485544845344),(1276,6896712542192339286123809593303060),(1277,132506252386457),(1278,4686035996358532849689),(1279,117108525670534),(1280,3579082725449997352992),(1281,1130524467246309524),(1282,1148557009375371469),(1283,12544348973408069525524),(1284,127557644394649),(1285,17114833116),(1286,99516071190662),(1287,3383679),(1288,3137917),(1289,10268893316),(1290,38386863152508585411797014),(1291,10330559503190271901704),(1292,309521886228302930912586989648),(1293,140204713017564),(1294,8744711522236567945300),(1295,70126220762169095992148113),(1296,14563876948),(1297,14563311640),(1298,14563876960),(1299,14563409944),(1300,130857387729094),(1301,77380144799411771631329440),(1302,9445872497405791477956),(1303,12416393268),(1304,26297272838396777641328665),(1305,140754603188444),(1306,29319919527919614859411478),(1307,38387896273767753061204000),(1308,1085491219885859022),(1309,17114325164),(1310,140204712984792),(1311,139104396025982),(1312,12282405028),(1314,1148519072331612310),(1315,3416405),(1316,1153061708514320556),(1317,31435871731111196889522201),(1318,14093884498192760496183),(1319,1040455772629491847),(1320,3449173),(1321,115465033918161135642271766),(1322,140753059356825),(1323,140754603188460),(1324,828761848916811924),(1325,1720444884831944759),(1326,1040449722765156487),(1327,1724948479425716256),(1328,1445689568937787430),(1329,4685720720192743718944),(1330,689132662241525788),(1331,6789108968389319229576),(1332,115154353777909426801123369),(1333,6641530511650326749316),(1334,125350030385157),(1335,140751784042649),(1336,127557845819545),(1337,117108257234996),(1338,14130714927699797540944),(1339,999917329071644804),(1340,1153060609002873052),(1341,131956831232041),(1342,127557778481204),(1343,1855536379099480096),(1344,3320765255823988736044),(1345,101167217746067),(1346,117110337872019),(1347,14698602649),(1348,1013428127954018461),(1349,1139536065151557845),(1350,5192923325111779774727307115536533),(1351,139105066664108),(1352,1148536666665402521),(1353,15053106167432971141196),(1354,121510330744989),(1355,828762948898103449),(1356,105015844151461),(1357,3416373),(1358,1153060609002799309),(1359,1153060609002676381),(1360,12416393256),(1361,4827787959666002072814074915397640),(1362,633897239723808981262551138464),(1363,25692699239112873404039188),(1364,6896328780477671077391603794493444),(1365,14563876950),(1367,1139527816062607517),(1368,29319845709414273399390228),(1369,8781695141206178586793),(1370,210560637861920),(1371,3514709),(1372,140204712984760),(1373,140753059094697),(1374,140754468700269),(1375,123709488152729),(1376,3383655),(1377,1720444883154198590),(1378,950360688727212182),(1379,76473450434700799750308045),(1380,1139532215585702045),(1381,3481897),(1382,222105241501740),(1383,314474553079809160784839688240),(1384,139104999973021),(1385,8043753310768959438996),(1386,5111761501465225093726588064071848),(1387,6896712539471997906047565113270292),(1388,118207768879236),(1389,9445881516150320717996),(1390,2064540),(1391,127008962707640),(1392,1860016886029533206),(1393,1474589),(1394,1474716),(1395,14295408773),(1396,1715922041267961924),(1397,14967038078),(1398,37783433336941040001228877),(1399,117107988676660),(1400,32644797613767974040444964),(1401,1026921332502528168),(1402,2287643989510319243286),(1403,2433305),(1404,1396185707164614694),(1405,707149264137011332),(1406,86321931657350),(1407,12282404997),(1408,314468205850073573737623715848),(1409,140754468577477),(1410,42208100627672544263590092244939882664),(1411,17249067104),(1412,2140029502323630850052),(1413,1031446924644491461),(1414,139103322153144),(1415,972895731307806868),(1416,72544109497576526230200526),(1417,1441221702901375008),(1418,1441182120482775072),(1419,3449175),(1420,1724930340168548422),(1421,1153061709319880926),(1422,3449143),(1423,3137847),(1424,38387896201690914952200230),(1425,3320765255821304053764),(1426,1711498158918287452),(1427,76171182117838041390874820),(1428,13134644792563942072388),(1429,3449129),(1430,1031425482020004013),(1431,76171182113334441092489349),(1432,100615448477828),(1433,841829453254155232924540715084),(1434,100617461989524),(1435,999917878962077875),(1436,1475820599486753849348),(1437,139102919516317),(1438,99517816225964),(1439,1441221703438303264),(1440,84628386433217747979804692),(1441,226503556464672),(1442,314473646274736963220564008998),(1443,1396149973036736550),(1444,8191210138977971609742),(1445,139103053660317),(1446,26297272838392927807021076),(1447,13134568226422339821604),(1448,1040432681274744985),(1449,7708197100478707265419444872773700),(1450,77380144799411767671398493),(1451,101167351889972),(1452,37480131907821365579317276),(1453,99516339626118),(1455,1153060607123431581),(1456,79172421296209),(1457,779215654804922503),(1458,3514711),(1459,127008962543780),(1460,828761847775674500),(1461,132506252140697),(1462,127557778972856),(1463,4685968444013389733913),(1464,89464680070535919931039782),(1465,127005875413149),(1466,828762948898103429),(1467,1396185707164639270),(1468,69823731201487537983512728),(1469,1040455223410811033),(1470,1085487370991141009),(1471,1860056473280430135),(1472,8449599694784917708883),(1473,139103791677566),(1474,13208364209916567248966),(1475,123323420617480157859676189),(1476,7969961814928219381896),(1477,218254266122244),(1478,14093884491596093415511),(1479,4259929638372566421661998378183848577152434252),(1480,140753059373269),(1482,1474685),(1483,1148555909729673388),(1484,140198000640052),(1485,8523427202928861323396),(1486,38388006895679902000087060),(1487,13245334264205454065726),(1488,140752589594808),(1489,1148557008771129513),(1490,132506655137976),(1491,127008962560166),(1492,8523409190731657134287),(1493,120411020517526),(1494,4685909891718528237593),(1495,792315780617812745033412247581),(1496,84631596599101407103229960),(1497,1013430327178879174),(1498,38387564200851425773150249),(1499,1531274456545517588),(1500,118209782145156),(1501,1720444885033271343),(1502,101167217917973),(1503,1144052860663316653),(1504,1711436586065436741),(1505,1842001386330562566),(1506,31433842382079911780335633),(1507,131956697178221),(1508,79167588868105),(1509,309514329408777521576945041416),(1510,31133566345106709893292054),(1511,9408924972660920139873),(1512,17046167607),(1513,6789217063576938946708),(1514,7010591510958058078358),(1515,3136320334185749331972),(1516,1540282755445891091),(1517,3547447),(1518,1531305793096949828),(1519,101167352160420),(1520,2109610786955640634247433762897928),(1521,68916667739741308687400985),(1522,123707340300424),(1523,101167217672229),(1524,217707194990636),(1525,217709342736460),(1526,1148541614803320989),(1527,15200680126069894455316),(1528,4612172457770383466516),(1529,42540407589477549259031706479166587036),(1530,1144046262788087982),(1531,56830785060055003750207778887984947222),(1532,140202699579596),(1533,279807093712985204193264795680),(1534,139104396026068),(1535,10920981453922841731110),(1536,38387490413869084560539692),(1537,10469253145),(1538,7674638254518985392264),(1539,1860056471401062438),(1541,707145415577936006),(1542,132506655138008),(1543,17114833005),(1544,14967038156),(1545,31132127499066211769253910),(1546,29319919527918515347783700),(1547,140203907670232),(1548,104465887043734),(1549,9335097462319832473764),(1550,123709488275639),(1551,124826276857169123924820030),(1552,1085497268072390820),(1553,1531274456545263635),(1554,257522056684620191652699734036),(1555,77380144799408473029337248),(1556,9445746394416664912029),(1557,77379554476576516559077533),(1558,828761848245624985),(1559,2029371555881054167044),(1560,1148557009308385452),(1561,279805884528658940163006824456),(1562,1153060609606951085),(1563,101167217582213),(1564,1153060609606951141),(1565,8855473099851636269140),(1566,1035945576267300947),(1567,1044962122310688903),(1568,7969952822025031950489),(1569,1153061708313157822),(1570,124806919266468),(1571,1022418282630906004),(1572,9445872500154570481824),(1573,8560329705975069728903),(1574,9445881502405955821775),(1575,1153061709117513791),(1576,828762948898250902),(1577,4685968442362444513312),(1578,72544072604087828518125734),(1579,13208364209916567396390),(1580,63477898356985088577031112086896042078),(1581,111225861386506744732450857),(1582,131951059410985),(1583,8117310574342186369157),(1585,6494006103054195196039),(1586,954848893111279751),(1587,104465887043719),(1588,77379554490087315038904480),(1589,9335065929974743187604),(1590,9445746396066402181280),(1591,1261030437329993745),(1592,828762948898177174),(1593,140754602909886),(1594,1720444885033402430),(1595,138550680191030),(1596,9445881516150320775340),(1597,138553901416550),(1598,1278077),(1599,34155954870289456265691158),(1600,911158025127214133908488298544),(1602,1130533264211607716),(1603,1153061707238981804),(1604,1153060607593136300),(1605,125355601207437),(1606,27808430103891370167140360),(1607,77380661420845722727334094),(1608,25691813696313194063241222),(1609,140751985369269),(1610,1824004580007124998),(1611,76775645027646455489872070),(1612,140751918506168),(1613,1144046262788145325),(1614,1153061709319749822),(1615,77380587534779237883355304),(1616,1787959290313760772),(1617,250091091644622525645348741157),(1618,77380661434356521609445582),(1619,1837530776884428881),(1620,1130522268155822230),(1621,59485184133954048623355364925325557804),(1622,6383294111765882896529),(1623,13208364209366676987945),(1624,6896247072203837765527830072967172),(1625,1148517422460141725),(1626,17114833101),(1627,118209647976595),(1628,968373436224159876),(1629,140202833780920),(1630,14906410393677867614240),(1631,123622995615113317506555912),(1632,959367887847833753),(1633,8523395679932774531204),(1634,115465033918169381509677135),(1635,38388006895683750760792096),(1636,4685909893919564873760),(1637,8117490718327281189009),(1638,1396163717401862163),(1639,1396149973036507155),(1640,1013430327178879126),(1641,12987079838376621940768),(1642,1153061709319692478),(1643,76775645027646455489609894),(1644,314466089898014508338383159316),(1645,70427898945374173653278868),(1646,1950104272545177622),(1647,8892267488468502978700),(1648,9482711952804049363140),(1649,1026918033095172228),(1650,123323420671532149682921504),(1651,1148550411634589793),(1652,1085494519158989007),(1653,1085493419445952708),(1654,108202698242201285109932073),(1655,108202698242202934377373737),(1656,1153061709118578863),(1657,8117540287063797440669),(1658,70124486763723117422755991),(1659,959367887847833757),(1660,8117540287063797440645),(1661,70126220951342823417462991),(1662,13208440776058035019846),(1663,14905478173844239196201),(1664,1076479072627450006),(1665,53199119357155448965939336),(1666,70126220951332925597876375),(1667,12987016787981436035104),(1668,6288240242294397210951375544066070),(1669,13023973324872827199510),(1670,12987070831176964505632),(1671,34155733477832074415423532),(1672,9408979013654204031144),(1673,1032479775865302696979031826468),(1674,140203907653848),(1675,68916889258320926755881092),(1676,8892344075504718643407),(1677,972895730905170070),(1678,1040453574210543748),(1679,1720444884831576111),(1680,77380144799408472895103136),(1681,14094708658021262041135),(1682,1531276106215891012),(1683,127557778710681),(1684,3099395315889445421062),(1685,1148557009375387855),(1686,7859137222103276896404),(1687,990910679572979859),(1688,15385147564608570695757),(1689,10330559509787811454981),(1690,841829755485587614731245502468),(1691,886471457437845056170932953120),(1692,12544348966810663755801),(1693,1153061709319692471),(1694,1017931177758515355),(1695,222105577119788),(1696,116010826244244),(1697,11806353090425982885913),(1698,6490685539258469371587167560998944),(1699,881516070503235683983752314957),(1700,77380661366789332052598982),(1701,115465402853049207104331808),(1702,574474002033391397286920388742),(1703,127008022798489),(1704,65288783476248604302278801),(1705,89464348029139843910148101),(1706,4686036006804967432262),(1707,10367538570177045381128),(1708,257506036793989633953746812936),(1709,115465402853036562720612384),(1710,9445777919062555656360),(1711,972895727079120967),(1713,58492928527078490931552604244706271252),(1714,8523364137141049639081),(1715,623989487689483388551901184148),(1716,9445881515601102094555),(1717,140204713058524),(1718,222105241526313),(1719,8892375605650314944687),(1720,127557845835957),(1721,257522056684467054420552785925),(1722,1783495277937418316),(1723,1860056472475123774),(1724,2941239),(1725,1153061708514443436),(1726,1824027674583752780),(1727,1396172513025081391),(1728,959367338091905177),(1729,51509674068472335329081600336944357380),(1730,139105066926284),(1731,574473093789347045242962256038),(1732,13208337187768711651407),(1733,7674638251220450508936),(1734,7261652348774667755357265938145318),(1735,999917878961037335),(1736,562167573940008090638130521646518516695116),(1737,5152326320672602221548028760015016),(1738,37480131907821365780660252),(1739,1139528917050818717),(1740,12987070831176964505625),(1741,12544240884268098854917),(1742,131407076188294),(1743,122060220833990),(1744,123709890928846),(1745,140751918243993),(1746,1040457422433755271),(1747,309514329408786528776199782420),(1748,314474553079800153585719427120),(1749,7748194938613697393195800460640300),(1750,139103322177720),(1751,8523368657784918950023),(1752,9335065929974743072916),(1753,9445872513900143747292),(1754,968375087236694163),(1755,1040450275608510599),(1756,1040450275608535175),(1757,15680241429891131244592),(1758,4686035998007800291353),(1759,122060556394709),(1760,65288783485265699161669767),(1761,68010268698602297355378833),(1763,65289927187903518518485139),(1764,689131017068421252),(1765,139104395919544),(1766,65289927187904617560219783),(1767,13577312604388730871825),(1768,4169450606599229636625),(1769,999917328870793351),(1770,69521204589670402033369222),(1771,1035946675980648595),(1772,972878684850626695),(1773,14093884491596093440062),(1774,279807698175895011507852148768),(1775,7969822186296534294537),(1776,66796730625444760787353622),(1777,1049447026616762533),(1778,7969822190145161560199),(1779,7969961814928219381908),(1780,3689691126247949647876),(1781,62870636653085369849487496),(1782,11806488217656794357777),(1783,8892375604550803300525),(1784,140753663484088),(1785,1071984270166999137),(1786,1144046262788145343),(1787,14228693133),(1788,139104396026040),(1789,140203907653816),(1790,129757876101316),(1791,127008961830981),(1792,81917106159640),(1793,12282159236),(1794,972895731307823254),(1795,1040457421293019271),(1796,7707625171273678483983644534095916),(1797,130857387728993),(1798,140752992379064),(1799,591805464999363113123472277638),(1800,1135008819244761112),(1801,38388006895679899986894865),(1802,4685909891720541560857),(1803,8265136760400524206236),(1804,70126220964851420994281604),(1805,8322211925),(1806,108203030288100962167349295),(1807,7969961830873688367239),(1808,828762948696850567),(1809,13134590746619634556964),(1810,29319919527921814218211350),(1811,4612122917624860639254),(1812,12617964804669589348377),(1813,1126026915805282482),(1814,990910679573217413),(1815,65289927318509558388916358),(1816,1261061223655587860),(1817,1139536064413335652),(1818,12544222866020157857817),(1819,12655038445049581330454),(1820,29319919527919614859599897),(1821,14020097521898996146268),(1822,140751985352857),(1823,37783101318059662709833774),(1824,7969822188495894118536),(1825,9445881514501254799550),(1826,968358042658816132),(1827,140202833780893),(1828,1153061708313141438),(1829,1153061708514320574),(1830,1139548160517644445),(1831,15100747828),(1832,140204713058479),(1833,257522057164172478927826354196),(1834,972895731106570390),(1835,122060220833942),(1836,99517748945044),(1837,38387896273771601955577894),(1838,1139528917520588948),(1839,132506520920279),(1840,127008090005673),(1841,972894631594926228),(1842,574474002033391397286920388745),(1843,123709890871453),(1844,140753663484120),(1845,1720444884832075831),(1846,140752992379096),(1847,12544348973408069525572),(1848,9445881507353825247377),(1849,1751934893556162604),(1850,999917878962151559),(1851,1153061707239350462),(1852,628946084066479763374172848263),(1853,132506722246871),(1854,9335137996365948010660),(1855,972895731106242695),(1856,70126147123832480584868004),(1857,69823436044574056038678660),(1858,1396185707164639254),(1859,9445881515601102069975),(1860,1616862088905768998),(1861,1720444884026638391),(1862,12544348973407935283220),(1863,314466089934835922396606816260),(1864,1139528917520195737),(1865,1130525566757953671),(1866,38386973855493774584840214),(1867,138554573168781),(1868,1040457421158785193),(1869,1261023840260243476),(1870,1148538315999994006),(1871,5111761501162993580262940938141828),(1872,11437553330685045284889),(1873,41875550232383128934166716083548192925),(1874,4706091024657616154098537411707015),(1875,13577312605488242360361),(1876,15680241429891399680048),(1877,9335083949870944788649),(1878,38387453493361538668937248),(1879,990910129816969369),(1880,42207857236282629327687354801838260392),(1882,7969961814927749578888),(1883,127557845835929),(1884,824256599484973119),(1885,999919528296767638),(1886,14906410433260621733920),(1887,68010047175511386971357332),(1888,140204712853688),(1889,138553969123511),(1890,139104396050616),(1891,5111786262683936241055037400735878),(1893,8523224525002509721750),(1895,8302007711856162185364),(1896,127557644509337),(1897,139104396042424),(1898,1837521980522930254),(1902,9408924944619749482641),(1903,127557778727065),(1904,1144046262788145329),(1907,140753059455189),(1908,139104396026076),(1910,38388006954232195318456352),(1913,15237433991081979469849),(1914,2793783),(1915,8302034750497363517593),(1921,950360688592978068),(1922,8449563661043385147557),(1923,9335097462319832539309),(1925,13540018245290564829188),(1926,125358017388679),(1927,1400689311288770615),(1928,140203907678392),(1929,127008961519655),(1930,140202833797304),(1931,140203303641272),(1932,14093884498193632993367),(1935,4169459613798484394001),(1936,1085494518084993177),(1937,140203907670242),(1939,127557845835945),(1942,139103321907353),(1944,9445746396616225054880),(1946,140203907670200),(1947,1153060609002799277),(1948,1139534415213011092),(1949,13245334269153927553118),(1950,127557644492953),(1951,83572547723273),(1957,28412966877236173258014740),(1958,1396149973305188390),(1959,170428262178854),(1961,1139534415615705294),(1962,139103322218702),(1964,31133160660864922755940356),(1965,140751985369241),(1967,1396163716931960851),(1968,15385147574503235821645),(1969,13503584176538181550119),(1970,9482775003198496850098),(1971,84122774061188),(1972,131947905556497),(1973,140204713033950),(1975,77380144799411770892746909),(1976,13577312602188096593959),(1978,1720444884026613847),(1981,38386900045993434027507756),(1983,123709689569425),(1984,15053115173532311601228),(1986,1585320401457225760),(1987,139104396050648),(1989,119311306506264),(1991,119302783664152),(1994,1080983215097413656),(1995,30829305680793252013326340),(1996,274854424721399925251499933700),(1997,191870819483724),(1998,71939646596753318401589398),(1999,38387564200851427920691238),(2000,17531416839961858464342022),(2001,17249050720),(2002,139103322169528),(2004,14093884489946423287870),(2007,1022632168259496368033604354070),(2009,999917878961954963),(2010,11363649242107862130708),(2011,8560118009301034123397),(2012,1153060608667254963),(2013,954848886466486293),(2016,8560329705974398263431),(2021,117661570228361),(2023,3763541157889266212870),(2024,11437445230550093045801),(2025,14093884498193834369086),(2026,38388006967746293205024816),(2028,140203303641304),(2031,116561924366485),(2032,103374594950219900188172295),(2035,67103426665348848495566983),(2036,65289927187904618030112904),(2037,56494056017969720086927536568496480277),(2042,67103352950426848959185046),(2043,9663946777),(2045,27447959598),(2046,31131795439656287464644612),(2048,1441205211233648665),(2049,1711436585126027349),(2051,8191322751510926254246),(2052,999917878962077849),(2058,34156176249234388490338350),(2061,14093884496543895789647),(2062,1531292598890307652),(2063,10920940921525658525704),(2064,107598235323386772274356229),(2065,119996218021148796307800068),(2066,14020088513050138288205),(2069,13577312604388730732585),(2070,623994323909329235074583462020),(2073,2576145827662472204124108460580868),(2075,14093884498193834369118),(2078,1787968085936906244),(2079,30829748429675369062522886),(2081,222109872152620),(2082,116561924366483),(2083,13208422760010325221414),(2092,123710025187532),(2095,824256600089084054),(2096,8301958159064376705164),(2099,115461750888668850079776862),(2104,76473782543651419736080556),(2111,100617461899412),(2115,10920940892388331790341),(2118,7305658333200229924999),(2121,1783494178157273166),(2125,119860458823823),(2126,14631403599),(2127,139103052759093),(2137,27112415278),(2143,88520953921552),(2146,125906363785385),(2147,12819292332),(2148,17114587340),(2157,1842018978516606982),(2158,14093884496544566591535),(2159,126034354081518715711144013),(2160,83568588398613),(2163,25691813727839492241530886),(2165,105015642824869),(2169,1860056473280561207),(2180,4685909891720541560854),(2181,93997672215712058747043860),(2186,125354795573348),(2190,3023169),(2194,8855450553817697746972),(2195,7464238729189706391120265895051312),(2200,636378257774015576790543966358),(2202,13134824936549372452965),(2203,7342632904285098229892),(2207,619039843558363570424115511442),(2209,37782363340203724858834988),(2210,125908578402473),(2211,12987016787981905371153),(2216,140752992002217),(2219,111225344864159682556985361),(2221,1441214009675595793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753221 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x325c26181b115bd 0x1664308860d0762 0x171c6fe8b67054a 0x33443b341b18c4a) (w 0xf4c20043b1819e 0xa2c7d1870e8b33 0x122420f86e1069a 0x254c2cc800f07ae)) (q (w 0x39b456f83430762 0x5440d88031060a 0x18341f388a10c1e 0xec626185c70c4a) (w 0xa24654873b17e9 0x171c2f4834d048e 0x91e73680310c4a 0x91c20f8bab0801))) (q (q (w 0x5441d884c31a02 0x6c64ac802d0362 0x3b1c37080d50395 0xd0c1a38449089a) (w 0x315434883751c0e 0x356144828b17ea 0x2b7c2e3876115aa 0x91e73680310c4a)) (q (w 0xd1e4c481570ecd 0xd32123c41f048d 0xd1c3b0824701aa 0x3adc56f8e6d0b8e) (w 0x39b458380310c4a 0xd2c19c8ba681ab 0xd3a06acadf01aa 0x2cbc1fe848d0ea2)))) (q (q (q (w 0x2c31285c7164e 0xc46fe82a50436 0x1d844c4424796ce 0x2c81642a582ae) (w 0x1c3c3708ec7091a 0xfec1ff8ad50516 0x2284125834307de 0x91c06a860f0c1a)) (q (w 0x3adc7368adf054a 0x2e01886250b8e 0x39da06acbbf1c55 0x3b0c4ac42478ae6) (w 0x25ac0038988854b 0xa9414e84eb1da2 0xc431281b10016 0x2ff2005c959005a))) (q (q (w 0x192c1db8a7913ea 0x3b0c31285c70ebe 0x1c3427d8e2a805b 0x6c6606896e8063) (w 0x2e4ac802d0015 0x256400583450369 0x21fc26389168017 0x1d041a8802d8dba)) (q (w 0x3c9c12083632262 0xd5a0dac62b1046 0x9041b18351005a 0x401a016c62b1e4e) (w 0x2fd46fa84490482 0xd8c0da802d058e 0xce614e8766854b 0xc94252829f20e1))))) (q (q (q (q (w 0x13b43b3833914b2 0x1b7487583248673 0x6d41638bf510fe 0xd0e3158363005a) (w 0x18ac411876111ad 0xd8c19c8343068b 0x37d41fd8f271046 0x2fd443f86dd0daa)) (q (w 0x2c0da802d058e 0x90467a82a50c56 0x2fd443f86dd1d96 0x18ac0da802d058e) (w 0x1b74765813d06c6 0x6d41638bf510fe 0x6d6016862b06c6 0x7d448580e704f5))) (q (q (w 0xd143b3834702ae 0x1cc01083270346 0x6cc10491370046 0x208c1658147037a) (w 0x131c09e811f073a 0x18ac1b18f27005a 0x847db8b308043 0x14c315824106c6)) (q (w 0x2acc7ce89e90772 0xd8c120802d036a 0xa12010c9590c56 0xf9c6a440239afa) (w 0x1b6c682402d8d0e 0xf9c2bb8ba909aa 0x1be42af89de80a7 0x6d618a836e81cf)))) (q (q (q (w 0x241a0dec0211269 0xe543f441f59c9e 0xe445b989468413 0x16fa152cc7d12b2) (w 0x1f544a881ef1efe 0x25b432384df09fe 0x1d842c982d7123e 0x3bc4b542c783f6)) (q (w 0x55c4a382c705af 0x17da163c95f1e5a 0xb1c493898b09be 0x24d479681570ec2) (w 0x3cb4010800b120e 0x55e152897712b2 0xb1e49080071245 0x55c1af8fa50e6a))) (q (q (w 0x1d844ac80210016 0x2ec20abc2a512ee 0x10e43ed87b903a2 0x1f406480c11e7e) (w 0x16bc2d68c65023a 0xc9c5798c8b053e 0x6445ef8aff193e 0x255430b8c93060e)) (q (w 0x3e9429585d90ec2 0x55c5718f2d06be 0x25dc4ac80210016 0x2a2c4b6407d854a) (w 0xa944bb807d007a 0x3e203ec0210016 0x4c0b089c3072e 0x274c5ec887d0f76)))))) (q (q (q (q (q (w 0x3260ed859d10e2 0x38b408ecbb91d05 0x181a0abc54f0f1e 0xa965dc811d061e) (w 0x251c19cc29d0fed 0xd0e4ac835f06ca 0xf0c5ff823904d9 0x187c0fd88130faa)) (q (w 0x153c44e423985be 0xd1e3d28958868b 0x1eaa1a7c58b09ad 0x1743bb8b8b1aea) (w 0x25ac4bc8d731866 0x76c30f81fb05be 0x2d41d8c2ff06eb 0x1f147da86370c76))) (q (q (w 0x17c430f82391536 0x25d44ac835f128e 0x2c4b8834703b6 0x251c16b8021126a) (w 0x2d61a3895906be 0x187c11c8c0f0f89 0x25641af8ae485af 0x120426d815687df)) (q (w 0x10e61c7891882af 0xd0c05a815707dd 0xd7c4a387f712b2 0xa426940b592b2) (w 0x138c10983570dbe 0xa46da4157828a 0x92c56242138e0e 0x135208ec11d001e)))) (q (q (q (w 0x5142718ff50052 0x92c0dc81568497 0x514109811d111a 0x55e4ac80b509c6) (w 0x47608e84890549 0x174a0abc157120d 0x25ac2408e2d1caa 0x251a08ec6f1023a)) (q (w 0x12d43fb81b9810a 0x87208ecbab023a 0x1f1454d863b0762 0x3bc11c8ec10427) (w 0x76c4a387f703f6 0x4742478971010a 0x12d44ba89590be2 0x2c05a895f02ae))) (q (q (w 0xb5c109411d837a 0x1fdc0fd80ef0472 0x17c404281db128e 0x257c0ab84b512ea) (w 0x47426d81bd0016 0x136c4b5800b12e2 0x4764ac8151023a 0x3c644e180410b49)) (q (w 0x25aa020c565086e 0x25b43fb8007007a 0x55e0058021023a 0x6f601e8b7315b9) (w 0xc1c0428cc11215 0x242a0dec935037a 0x1d9a109c08516a2 0x2d442768c931206))))) (q (q (q (q (w 0x251c49a81bd0426 0x7cc06c88c4837b 0x18e41838a41064e 0x84e28d84750c3e) (w 0x249c487811f1d35 0x1eec5b98381148a 0x2ef41838a0710aa 0x84e4bb83070426)) (q (w 0xc1c4b58cf718f9 0x25dc49a8d110426 0x251c0de896d1a22 0x2c05a811d02ae) (w 0x25d403e89590042 0x8403e896e8043 0x3c8c33e8c428043 0x251c5b5833880fb))) (q (q (w 0x18a44b7876512aa 0x18a44b78e7b0042 0x256205ac9590042 0x131c1a0411da2a2) (w 0x35bc34086dd0c26 0xd3a0abc9690536 0x19546f9834b0db6 0x37c425a867f07ce)) (q (w 0x2d4010862912b2 0x16743688332837b 0x30d43174213982a 0x1b5436d864d0052) (w 0x54405a80210c52 0x1b14476423992b2 0x10041ce8417075a 0x194c391870505ee)))) (q (q (q (w 0x92e0a880ef0c5e 0x1b5c20086510e45 0x92c014864d0b0a 0x1434109855d0472) (w 0x24d448381db01de 0x39a426d896b12e2 0x251c6f88365023a 0x84314895912aa)) (q (w 0x55c0de80b50016 0x84734862912ee 0xa744bb411d92b2 0x18a44aa811d02af) (w 0x25640108df106ca 0x25644aa89470722 0x38b208ec0210c52 0xc1c67b41bd952a))) (q (q (w 0x1ac47db800e8427 0x843148df3060a 0xd8c6da811d016a 0x18a476f423992b2) (w 0x92e4b689590042 0x8e214ec3910371 0xd8c1208d650dba 0xa7449a423992b2)) (q (w 0x92c4b68239120e 0x25da005c0b50016 0x476010811d0ebe 0xe4408e400b8016) (w 0x164c10984ec8473 0x25641af86f1016a 0x247c54b80210c52 0x47400584b5072e))))))) (q (q (q (q (q (q (w 0x8e44a3895906be 0x8600387f68017 0x17a469e89e31e09 0x1a04356828f0bce) (w 0x1b3205ac5c71bde 0x281c4bb411d85be 0x1d843754213800e 0x3aac013883e8473)) (q (w 0x171c55d8e191d32 0x7ec72942418c4a 0x1cb46e4424b85f6 0x157c176429d82ee) (w 0xf9c2c58d9e854b 0x27244ee8b5285af 0x136c25542ed8c72 0x2b6474142f78902))) (q (q (w 0x6f60de81be860b 0x55418a808b0fed 0x6ac0d681a88667 0x340a047c54d011e) (w 0xe8c11741a98142 0x6b60ed8ce50fd2 0x4c01d8ccd1671 0x2f6c3dd81651fc2)) (q (w 0x6b443889d310fa 0x8be09481db0716 0x8bc1d180051a7d 0x274c0b280131fc2) (w 0x21f44388bdb0f76 0x4a40ed838b035a 0x2c12985f1000b 0xda479a8975072a)))) (q (q (q (w 0x251c5d18977128e 0x4e4bc862b0666 0x18ac2e382111735 0x125400d80408423) (w 0x274c5078a5106e6 0x3a020c8c9119e 0x8be1a2878f022a 0x18ac4838a0912d5)) (q (w 0x11d428d80408667 0x3982020c5650d2e 0xce61c88947144e 0x14ac4c484eb1365) (w 0x123c19c8977000e 0x2f4c56e43398666 0xe444a383971c02 0x4c21a0c71106da))) (q (q (w 0x3a145bb831d007e 0xbec1d28bdb0ffa 0x1c55589b2807f 0x4c6199834112ee) (w 0x281a1a0c38d134d 0xe4452391091fd6 0x146c23a8a4d11b6 0x164c2768e608687)) (q (w 0x4c419c8333091e 0x4c42958915172a 0x202a098c333091e 0xcce1f6814f0486) (w 0x3a1219ccd27120d 0x157408f8737163e 0xd2e1d284cf09a6 0x21d201fc03f11c5))))) (q (q (q (q (w 0xd3e2c180cf06f6 0x2ddc08f82231015 0x182c6c3436d9d0a 0x1cda1b9cbf51dc2) (w 0xfe661855d007e 0x4c60988d4f120d 0xcbc36185ad1549 0x383431285c70016)) (q (w 0x2a341b7437b9cda 0x15042aa8b0d1cda 0x1394005832f0ec2 0xc8c830902c8763) (w 0x37f42f48df70432 0x364a1f7c6250b8e 0x2c141f78ea30512 0x18942e3800b065e))) (q (q (w 0x2b3c337842887df 0x105e30f82df074a 0x10a619d8c2f067d 0x1f4221bcbd10015) (w 0x390a263c4eb18d2 0x131c20044d78d0e 0x91c26b858103ce 0x2e9a123c39d0eb6)) (q (w 0x25ba0c7cfe7031e 0x91e4838437048e 0x3ec7da822921cd 0xbec1c3838d16e2) (w 0x434193443785be 0x1c92263c6df1986 0xf9c36b84010a8a 0x1f6226bc4d509a2)))) (q (q (q (w 0x135c0b585b90a92 0xe3c8928c4882d7 0x14ae798888889f7 0x1c4c7857702d5) (w 0x14d42a084011306 0x1f620b5c4fb0a56 0x24820b5c16b03da 0x1bfc21c838f086e)) (q (w 0x204c40a8a9b1656 0x5b441285550786 0x5b60e681f103da 0x3cc4392870510d1) (w 0x10045bd82c683e3 0x14d42a28549071e 0x5ac0b688c303e2 0x253473683b70b56))) (q (q (w 0x5ae00584eb0ec2 0x330a0b6cf531465 0xc5472741f19c8a 0x25dc5ca890712de) (w 0x241c123896f02d6 0xdac5ca416b8262 0x38b407f8304848f 0x251a182c481113a)) (q (w 0xa2c18944379c5e 0x7c409c8cc28873 0x13ee09f8d1a83e3 0x10628d80411c75) (w 0x33ec4a980cd001d 0xbdc44e88531d4a 0x2c1978f8b0902 0x33631285c70262)))))) (q (q (q (q (q (w 0x1b7c45086870379 0xe542ee41bd8dba 0x14ae16f83c319ca 0x141205cc1e50171) (w 0x1ab43b38e9f0872 0x17a41eb8f3d14aa 0x4c4005832f16ce 0x382c31285c70b26)) (q (w 0x2e5221cc00d02d6 0x33848164555842a 0xdac706808d07ae 0x4c421c85550436) (w 0x382c31285c70e22 0x2cf47b2455582d6 0x5bc72c45858d12 0x34f4715837f038a))) (q (q (w 0x1fcc340828f0612 0x23424685850ece 0x86c1b58a711c1a 0x18942e385930262) (w 0x5be1fe816b1c16 0x1c3c3a28743031d 0xc4c2f6848d1c56 0x5bc145865b042a)) (q (w 0x18942e3800b065e 0x4ec006816b1c16 0x2d9a09dc3fd07f6 0x155409d816f9336) (w 0x4c4005832f1c1e 0x18942e389070e22 0x382c137816b1c16 0x2c19785c70c4a)))) (q (q (q (w 0x228209dc16b0262 0x63e005832f1c1e 0x25e209dc13b12e1 0x2c1ce83a5179e) (w 0x37ca0e2c62902d6 0x4c4005832f1c1e 0x77c48f428b82d6 0x30dc0074555872e)) (q (w 0x5fc0bc8de5026a 0x241c1c889470aaa 0x16960f28d508aab 0x3d8a2d5cbe71a25) (w 0x9b443190871e16 0xcb40f988c504ca 0x22ac81586a308a6 0x11d402085ab0faa))) (q (q (w 0x25b40b585f10a36 0x251c31c82df0016 0x241c510813b0722 0x21e41c5852a8083) (w 0x373c45a88b31036 0x5ac31c804103ba 0x25d4005896d0276 0x4ec2e5895f0aaa)) (q (w 0x2b72020c131126a 0x1c441c889470212 0x241c12389070082 0x69c28d896a8083) (w 0x3cd44bc86f70aca 0x241c0b5836b1e42 0x2e5402081c512da 0xc9c36e828a8277))))) (q (q (q (q (w 0xdac53288ef02ea 0x3cd44bc8343128e 0xe444a3836b1e42 0x25b4483800b0c52) (w 0x5ac09d81dd03aa 0x53c40540418082 0x2a442c684c68277 0x164c1b58da30ece)) (q (w 0x4fc271871102d6 0x7164838b950082 0x1040e286290671 0x28f44bb4041972a) (w 0x138c4b88625038b 0x1040e242478082 0x195c13f41c58c4a 0x2ae41b5840b0e72))) (q (q (w 0x25dc00487030ea6 0x18940e284e9031e 0x63e02081310b8e 0x716003803d12fd) (w 0x63c4d182659316 0x63e0208131048e 0x32d418480310801 0xdbc7838725051e)) (q (w 0x1c0c3a98ab90d12 0x171c3128e0b0766 0xcbc0c7890f122a 0x1040b581310016) (w 0x2aac68e896c831f 0x240e68c530aca 0x189468289d70d66 0xcbc16f89710b8e)))) (q (q (q (w 0x25e400583a50262 0x1994483816b031e 0x13ea123c4450892 0x314c4ae827f89c6) (w 0x1acc0e681e5104a 0x5ac0c78979074a 0x171c6828665120e 0x1894222800b065e)) (q (w 0x91e1238131127a 0x2ec04982a31835 0x263a049c2cb18ba 0x734629856504fe) (w 0x12400480930d66 0x18945d38d0513ae 0x26b449f89a10b8e 0x1134222843f048e))) (q (q (w 0x4c419786650cfe 0x25e400583a50082 0xfec483816b031e 0x138c2748e32848f) (w 0xa2e1f384fa84ff 0x268c13f81c51316 0x10409882471c16 0x15620e2c90702d6)) (q (w 0x17b4240871f0846 0x5ac2c980cd12a6 0x39b425a86250b8e 0xedc75840cd89c6) (w 0x10044c28657048f 0x4c42718d27019a 0x714483818f0082 0x25c470586250b8e)))))))) (q (q (q (q (q (q (q (w 0x37b447740cd82d6 0x238c20a881b0172 0x176432b8fa91bfa 0xe94020897712f6) (w 0x1994483818f12f2 0x18946a6816b1c16 0xcbc0e281310b8e 0x17f213fc4250016)) (q (w 0x100413f84e914e2 0xcbc0668d4d0012 0x71448381310016 0x3364b886250b8e) (w 0x18942e38a71048d 0xd347748c9a848f 0x325c1468fe684ff 0xdac76986911bea))) (q (q (w 0x195c6fe841d04fe 0x16446a689770802 0x1040988593065e 0x714483800b031e) (w 0x25c470586250b8e 0x195c123427f82d6 0x2b640f9803e8673 0x13e435683d30bd2)) (q (w 0x164c09883390ece 0x63c4bc800b074a 0x5ac70586650b8e 0x251c2718e6d096a) (w 0x100431289071a4e 0x7144b880cd04fe 0x9944838a87007f 0x33602081311346)))) (q (q (q (w 0x120c14683131c55 0xedc382840b0d22 0xff41ff800b065e 0x23ea0e2c6250b8e) (w 0x238c40d8ded0172 0x10e47d486af0056 0x7144c889410ece 0x1042c98e6d14e2)) (q (w 0x241c0c78979074a 0x5ac705866507fa 0x18946a68009001a 0xfc1ff80cd0b8e) (w 0xae005832f0262 0x28a05cc78518a5 0x13c04980b9039a 0x37f43258c97097e))) (q (q (w 0x13a44bb85d907ae 0x353473280090056 0x1040988593065e 0x2c0c78979074a) (w 0xfc1fe83ff120e 0x382c33286250b8e 0xc4a015c16b019a 0x1c7c14683050b2e)) (q (w 0xedc12380cf0d22 0xfc1fe83ff031e 0xcbc0b58e0b0b8e 0x189469381310016) (w 0x241c01584e31cda 0x3441eb4093819a 0x17a46fe8033109a 0x3a9404987670d5a))))) (q (q (q (q (w 0xac27184871cda 0x3342e386251c16 0x63c483803f07fa 0x164c098800b065e) (w 0x1044bb402b82d6 0x1b7c6d7807a807f 0x5ec19381eb004a 0x961b58c2d02f2)) (q (w 0x100203dce9d1329 0x1d4c74e8cb5005a 0xfc1db89748127 0x2be404989788147) (w 0x3ed407180f50f96 0x1f543e98a9b13aa 0x7ec136838d070e 0x24d44b5895f05be))) (q (q (w 0x251c02c82fb0146 0x4fc0ef802502ee 0xac2e5800b0262 0x2d82012c03f076e) (w 0x1574007859f00e2 0x1b7c18584d11b5e 0xcec08f817b064e 0x204440c89d510f2)) (q (w 0x1d4c4bc83a50786 0xe3c4a3894d06d6 0x24d416f803f0016 0x14740ea80a30262) (w 0x25ac0b58025123e 0xbec72c8946804b 0x96005802505f2 0x397429c828b0801)))) (q (q (q (w 0x9601f8025060a 0x1aa42eb84571945 0x296c49690150d8e 0x283c4e488af1586) (w 0x204c40b866f0cda 0xb7c1e18c531022 0x75448f4093874a 0x172c4af816b0126)) (q (w 0x28c01f83b70056 0x43457240b98016 0x9405c855d03e2 0x296c363840e8173) (w 0x283c4438ac31202 0x3ed42ae87f50ff2 0xbec0fd838701f6 0x424083894703e2))) (q (q (w 0x36400583a50172 0x172c4af816b004a 0x28c01f83b70056 0x3b040b4807a8147) (w 0x28c4bc8753005a 0x4c449a8025007e 0x25b4481803e804b 0xf44b6407b804a)) (q (w 0x4c401f802500f6 0x2aac012c02b0b96 0x9427489771206 0x240c4bb40258082) (w 0x9601289068057 0x66201fc2d70801 0xeec0e340419a16 0x32b4659407b813e)))))) (q (q (q (q (q (w 0x4040c1807b80f6 0xe2c1ca81ac813f 0x19ec12e8f5e8147 0x22bc1cb8e3101f2) (w 0x2f6c3dd87dd13a6 0x28c43e887110ee 0x4a4031805d00ca 0x2e643e81ac8147)) (q (w 0x28c0b287bb072a 0x10a2051c1db0716 0x21aa066cbdb2066 0x21843d88bdb044a) (w 0xe940948e291072 0x7443b440cf88ea 0xe944138af481a3 0x3e61d28e9481c7))) (q (q (w 0x1b6c24188f70c19 0x12e207dc4ad0966 0x21409485651c6e 0x20ec36f832a820f) (w 0x4c60078cf90232 0xe244ae81291429 0x12044b781071272 0x3984012832f08e6)) (q (w 0x41e00589790c4a 0x14402687f30395 0xdfc34886151cfe 0x2c0c387828d0706) (w 0xf6437083fb07fa 0x41c0df84ab0642 0x189431488f10012 0x32d456e40518dde)))) (q (q (q (w 0x6fc255811707b2 0x14431288f10012 0x23c0d7874c820f 0xf64210832b1bc6) (w 0x23e00481170966 0x24e449f80051281 0x2b7401e8be2800b 0x12044b7808f02d3)) (q (w 0x14408386d70dbe 0x18944788e61004a 0x39840b4802480a3 0x6fa083c625011f) (w 0x41c4b741699a82 0x36e40b48117020f 0x23c400480510dca 0x36dc08340518c4a))) (q (q (w 0x14436d81bf022e 0x14631288f10012 0x17aa083cdbd12ed 0x305c3db895f1596) (w 0x41c5e4897902ca 0x87c14f80bb126a 0x1340d5832b039a 0x10843088c3f0446)) (q (w 0x3ec36f86db07b2 0x23c08b81bf0966 0x25bc5f1803d0252 0x398401281550016) (w 0x36e402888f10012 0x1ab43b340fb91e2 0x3d9471585e90e32 0x1bac25683210646))))) (q (q (q (q (w 0x177a0b5c5c70de2 0x17920bbc67f12a6 0x2d9a0c1c6df0942 0x1c9a0c7c4b30646) (w 0xf3c28287670306 0x1b7c2418177031e 0x171c514816b0dae 0x14437886eb01f6)) (q (w 0x254c0c7405191e2 0x2f2449a40fb95be 0xa7c0e680bb02ca 0x4a419581ab043e) (w 0x1054025804f011e 0x1b7c25084010842 0x38a443087bb0012 0x120c07d896f17c6))) (q (q (w 0xf7447883ed07d6 0x2c730847300a2 0x23c4b7404f804a 0x13c2598117011f) (w 0xfb41f5848301f6 0x23a027c8f100a2 0x45c478805107da 0x183a047c04f095a)) (q (w 0x23c2e3862502d6 0x23c40288055009e 0x12b41918662809f 0x254c62a84830512) (w 0x171c1c283eb00aa 0x2b7c0c78c0d1a5e 0x198a028c6250472 0x12b4191832101aa)))) (q (q (q (w 0x4a4071408f95be 0xbcc0f188471012 0x23c36f84a10632 0x10fc11185b7039a) (w 0x2e9c73c83ff149e 0x25e40288c971452 0x30fc11c8fd912ee 0x2b7c0c783cf1896)) (q (w 0x2c2e38625070a 0x30347308d2f004a 0x87c1954051809e 0x325c02a8cd70512) (w 0x105461480090dca 0x1b7c36d83d907f6 0x303408b81bf0966 0x240278e6100a2))) (q (q (w 0x23e1f6861280ab 0x940aa83b115b9 0x251c02a804f1cc2 0x1564a38d2f0262) (w 0xfec42b8e2d1a2d 0x321a05dc051009e 0x106c20c82f50552 0x1004191868908d2)) (q (w 0x12ac4e384b313e2 0x14473085b51332 0x13c60680bb0eb6 0x100206ac04f0b02) (w 0x33e408c848307a2 0x13c02a80bb01aa 0x20ec7814055928e 0x31f205dccf90232))))))) (q (q (q (q (q (q (w 0x36b44bb8169022e 0x13c02880550176 0x12a466d404f928e 0x150456e4051893e) (w 0x1b6419540558a86 0x2f8c4c440bb8bc6 0x31f401e897681ab 0x2b7c4b78935010a)) (q (w 0x13c02a8e61004a 0xfc06a40e3928e 0x2b7401e85390a96 0xfe730802500aa) (w 0x17a424f831f1c55 0x171c38d871f1bfa 0xfc7368add0c4a 0xa3c18f8030807f))) (q (q (w 0x1a043568c210bda 0xc631185c70c52 0x251c027803f01c5 0xa2422582ba807f) (w 0x19fc30688bb0876 0x6fc01984ae81c7 0x1b7407dc6db0656 0xcbc730840101c6)) (q (w 0xc2071c6290016 0x38c4b78e0b0cfe 0x1543148e690de2 0x1d9c1d989528063) (w 0x171c3128e6d164e 0x1a1c07d88a081c7 0x45c3758767037a 0x3ec372805081f7)))) (q (q (q (w 0x153401880e30802 0x1542a781170a76 0x12bc36f8cf680a3 0x100407d86e500a2) (w 0x14ec2a6803101c6 0x14602a854f022e 0x163c3a489f10175 0x1004028868701f6)) (q (w 0x153408b803101c6 0x14602a854f0a76 0x2ee09481db01f1 0x9400580d512de) (w 0x1004028897905ae 0x14ec2a6803101c6 0x15401f854f022e 0x251c730804f0a1a))) (q (q (w 0xfe04289348063 0x25ba027c96f096a 0x189425a8947007e 0x14601289471cc2) (w 0xe5402ac1410171 0x76c00389770716 0x25bc05cc97512d6 0x2c02880d5126a)) (q (w 0xc44a38e61004a 0x2bdc6a940518c4a 0x449c4e140e3844a 0x274c45a84172006) (w 0x1f4c3ee89dd1a62 0x3e616f81290faa 0x10c207dc38b0f95 0x277469889d32006))))) (q (q (q (q (w 0x37c0b187b30f62 0x407c135822901f6 0x3ee09480e308ea 0x1d6c5f684631ce1) (w 0xe5458e84288263 0x4c44bc83a5135e 0x38c07c80fb1792 0x1c4bb8c7d178e)) (q (w 0x25c44ba896b05be 0x9401885f10252 0x164c31286170016 0x3284214413180a2) (w 0xe5406688d482c7 0xe9420b838b159e 0x3dfc2de40cd85be 0x2fb20b4c1ef1856))) (q (q (w 0x16d20b5c4710a8e 0x15e40b4816b1cce 0x354a016c75b005a 0x105c06688d50fba) (w 0x2c63e802d12f2 0xb7c4b58971004a 0x1f9c200402d92ea 0x1d8456886d71752)) (q (w 0x18f45a740cd89fe 0x10a450b833b04ae 0x15ec26b811f15ea 0x272459582751aa6) (w 0x2044409881513aa 0x33448f81d1167e 0x940058979074a 0x1d844ba82df12e2)))) (q (q (q (w 0x1a640b640cd89fe 0x25dc3b084ff019a 0xb64b6896b005a 0xb2066c4691b85) (w 0xc409886250c2e 0x251c730893500a2 0x924137902c80a3 0x2e44b641318b8e)) (q (w 0x24d4005802512de 0x2e64a38e610062 0x257c4b88d530565 0x26bc5828b2b163a) (w 0x33c16f812907ba 0x25d44b6896b074a 0x8e47ec897712f2 0x9401889350172))) (q (q (w 0x144005832f1cc2 0xb44b740b9928e 0x24d4012895f010a 0x341426a402d9cc2) (w 0x9c6028adc810b 0x2d9c0078e970542 0x3d9410a830b0bd2 0x171c45084cb0b0a)) (q (w 0x16645b3416987da 0x3a74661816b8432 0x2d84042816902db 0x2c44332873f1bba) (w 0xecc450851b03b6 0xcbc012876712de 0xb7c4bb86eb0016 0x171c730893512ea)))))) (q (q (q (q (q (w 0xf0c0e683ee82ef 0x2c4bc83a505be 0x47c0668094831f 0x88c160833f0bd6) (w 0x1ccc332860f1176 0x27545078b2b0af6 0x399c0c78811102a 0x1bdc1d28397123e)) (q (w 0x3f640298979160a 0x25ac378815502ee 0x171c49a897512ee 0x398401284b5005a) (w 0x3822029c00b065e 0xe5433686950716 0x283c4ee873321ba 0x247c0c788111026))) (q (q (w 0x1d9c37b83a5072e 0x24d44ba800b12f2 0x5b204ac97712d6 0x2d845e540cd8766) (w 0x33408f81691792 0x2c4439f81db010a 0x1d6c1d988a112de 0xb42e38053012a)) (q (w 0x24d44ba896b12ee 0x2c1978e61004a 0xc425a86eb0de2 0x14e05c894700a2) (w 0x35d45f5866d1d59 0x12d4018802c810b 0x2c8a016c9470172 0x333c69987791a0e)))) (q (q (q (w 0x275413a88790ace 0x204440a881918a6 0x382c66490010cca 0x25bc1d281db05be) (w 0x9449a897512d6 0xb546a240958016 0x20641d487372002 0xe943d887b9141e)) (q (w 0x25401640b983b6 0x14c3b08a3d12f2 0x398401880510dd6 0x36f44b7402d928e) (w 0x13c4a3897701aa 0x398401283b7181a 0xb4734875912f2 0x3472027c00b128e))) (q (q (w 0x382c3568c210432 0x23ca028c55d1cd2 0x9c08f8d8b0f8e 0x3aec35c86bb1bee) (w 0x8640b585e916ce 0x157467485c71a3a 0x303402883a51276 0x2c7308629004a)) (q (w 0x9e734875912f2 0x3c2918c3f036d 0x3422028c0d7035e 0x16740288cc3023e) (w 0xb745ed87bb10f2 0x1cdc62988e311c2 0x10746fb83a503b6 0xc6c4a0405187ae))))) (q (q (q (q (w 0xc8c1478051126e 0x1ab46fe8c210432 0x199435886810d5e 0xedc01381b11c16) (w 0x398401286290de2 0x2c734875912f2 0x2d2013c6230b8e 0x1ab44048c210646)) (q (w 0x943788dbd1c16 0x39a43ac89790016 0x13c01389770c52 0xb41db8031128e) (w 0x28a419a80b480a3 0x33c06883dd124a 0x26244be893b0252 0x171c013897700a2))) (q (q (w 0x1d643788979009e 0x18a460683b71cd2 0x2c7308031005a 0x38a2013c947004a) (w 0x2f6c58b833f1e26 0xe9473588e311ba 0xb600580250252 0x39ac0168cdd11c5)) (q (w 0x2c0128129074a 0x78c73381a4805b 0xc401688088063 0x19fc340828f1a7a) (w 0x25e437b86230cca 0x13b45d283351e46 0x1894013802502aa 0xdea016c9470b8e)))) (q (q (q (w 0x171c005832f0b62 0x25dc01687650c4a 0x13b45d287651196 0xb6013802502aa) (w 0xc631285c702dd 0x38ac5cb86011609 0x12340188215063e 0x383c006813107fa)) (q (w 0xcbc31285c706d2 0x1514394404f8016 0x1a2c6c240518cae 0x44fa029cc890e4a) (w 0xc7c02985350e3a 0x1441eb8b671bfa 0x34004804f1e0e 0x171c005832f1c1e))) (q (q (w 0x922027c3690c4a 0xda4373804f0b9e 0x18944a3800b065e 0x9c012815509da) (w 0x2c143308248809f 0x1d842d985a90422 0xb40278e0d1e2e 0x554005832f09da)) (q (w 0x18940138947004a 0xcea016c0270986 0xe9436886c91e1e 0x1de46998b08809f) (w 0x1eec1c58b13199e 0x1461d2881b17b6 0x3c52c820d143d 0x14e65b8a5d16b6))))))))) (q (q (q (q (q (q (q (q (w 0x12ea05ac4c3004d 0xe2c0a08861116a 0x4a486d815d1066 0x33602e82df08ea) (w 0x216418181810ee9 0x1f942188b8b0f82 0x4a429285152126 0x95c57040d188ea)) (q (w 0x3564628bef17e2 0x40ac217838b01a1 0x10c442e88af023a 0x33406a85250a2a) (w 0x3e407180fb00ba 0x4a431c861f05be 0x333c02b40cd88ea 0x39ac21a88e317b6))) (q (q (w 0x15e1d286f708ea 0x3dec01b82ab0499 0x3d841c583951f9e 0x184c111833f1002) (w 0x1bdc19785f10cca 0xf742b4856b074a 0x15c44c88e281a3 0x15e06780d11cd6)) (q (w 0x14941e38ae90ffd 0x940aa84ec819f 0x25d2068c0b5004e 0x34e449a8301019a) (w 0x21645ed8a470086 0x4a44fe89c310c2 0xe5c06640d588ea 0x1bdc1d2877c819b)))) (q (q (q (w 0x2f6c4bc89c511c6 0xda40218f171002 0x25d406689350c56 0x2c01280d5128e) (w 0xe9402b40438be2 0xda449a83010dee 0x3540218629174a 0x2c09489470be2)) (q (w 0x25da021c96d004a 0x25c402180578a62 0xb605a802d01a2 0xe741d2807d12f1) (w 0xb44b540438016 0x1a1c2c48b1a805b 0x9c4dc802c80fb 0x2d67b488f8805b))) (q (q (w 0x18ac0078243011d 0x1ec42ae8d76811f 0x16402381671016 0x11e12183ed0502) (w 0x45c5ad8fc109d9 0x3f2c1f68b68819b 0x1a2c7db86110502 0x33452c823d057e)) (q (w 0x157c2898e24819b 0x1ec40cb816081a3 0x25dc6de896c81ab 0x9c012800b09b6) (w 0x22fc4bc896b005a 0x35e4a383691e6a 0x175a071c4a30079 0x97c44080c90e2a))))) (q (q (q (q (w 0x3bcc0ec805d04c2 0x17041ce855d1546 0x19f45e78ce712e2 0x25dc4bc88351e46) (w 0x25b409480e3020e 0x2c4b584db126a 0x18a4012802d03b6 0x326013897501ae)) (q (w 0xb44a3803f0049 0x30e43408a8e807f 0xda401f8e0b0c46 0x1c4ba8ed30ebe) (w 0x35e064802d128e 0x1ccc1ca805111c5 0x38e4bc83a50dee 0x1fbc4ea8d3f0851))) (q (q (w 0x168c20287b1072a 0x218443e84950692 0x339c49f814110aa 0x4c076855d0ac6) (w 0x389c42f8e3912f2 0x4a423a8e150716 0x76c005851b0be2 0x32406b8977004a)) (q (w 0x199407140f9805a 0x24d42e38e0b1e46 0x940ed800b007e 0xb406480d712ee) (w 0x3a071c0f912ea 0x15744df8a830666 0xe9437b81a715ba 0x38c1b48f3512f2)))) (q (q (q (w 0x76c4ba862909da 0x251c01281550016 0x35c4bb851b0b26 0xb40648027091e) (w 0xe5402a80048193 0x1a4c2f881db0716 0x12d401680c90e22 0x24da002c00b004a)) (q (w 0xb406480050146 0x1600580250252 0x1424780a31269 0x94094802d0192) (w 0x940168dbd0016 0x67c00940058016 0x94002862b1576 0x1c443498593128e))) (q (q (w 0x2aea002c02d0192 0x164c3158947033e 0x1c440648693005a 0xfb439f813a80ab) (w 0x2a0c007808f0486 0x18ac55d8369137e 0x25e42c9815509da 0x1274012894700aa)) (q (w 0x2b740168027000a 0x34cc5eb40558e22 0x205413a8b330ef2 0x76c3f78d3f2002) (w 0x18fc75488768147 0x400206bcd0708ae 0x28c69f88551036 0xb7c1ca80d70fde)))))) (q (q (q (q (q (w 0x94064893503b6 0x382c33285cb0016 0x140168055007e 0x34cc86d90228147) (w 0xf344a740d78ef2 0x98c13488210d3a 0xc404b81f30f3a 0x11140228401056e)) (q (w 0x8a44eb833f07ba 0xdc000812500ba 0x171c2e5800b065e 0x24d401f8e0b0c4a) (w 0x13bc1fa800500aa 0x200405186f908ee 0x9443991470faa 0x32e2000c02d0192))) (q (q (w 0x2aa2022c4ed07da 0x3a3404bc0df01da 0x2b341d18d4281c7 0x3ee0908e3081f3) (w 0x25e2083c0f90eee 0xdc41d4828f0d12 0x7a08ec6650016 0x1e6c040810700c6)) (q (w 0x7cc1fa914701f2 0x85408e80f9192a 0x19046fe85e9078a 0x2adc46990030c6e) (w 0x236c00080e310a2 0x251c40987b310e6 0x172c00580250192 0xfc70586250b8e)))) (q (q (q (w 0x24d463e8191005a 0x11dc1fa800500aa 0x37fc80140018146 0x452389dd04b6) (w 0x15401f802d0146 0x1144eb4001800a 0x164c0aa832f006e 0x3e41d18a60803f)) (q (w 0x2e9a040c7cb159a 0xdc414782c5008a 0x3b400f8c950102 0x125424d86d108f2) (w 0x17a41e28033042a 0x55431b86411bfa 0x9424e8593128e 0x382c31285c70016))) (q (q (w 0xfc523893518fa 0xb4064800500aa 0x624007401f804e 0xdc10c8e970846) (w 0x37f45938441051e 0xf143448de916ce 0x25e406c80df01da 0x1b2437b8e8d092a)) (q (w 0x291c4ee801f0e2e 0x1c443498947004a 0x18942e385cb0192 0x1402a803f1c16) (w 0x41f98c7d005a 0x1164398d98803f 0x940008453003e 0x1cf428d802d0192))))) (q (q (q (q (w 0x60168027000a 0x40042ae839d10e9 0x24d40ed82df0b3a 0xb44a380251746) (w 0x204c00089770192 0x1a6c6d5400590e6 0x2cfc48082db05a6 0xe946698d070b46)) (q (w 0x236c439881303b6 0x94005800512f2 0xfa002c0c9005a 0x100200fc62b0c4a) (w 0x1a241478cb5069e 0x3c1c04a89790766 0x251c01f85c71c16 0x324349802d0b26))) (q (q (w 0x123c4bb8007003e 0x3a3c02740558002 0x126c24b8cd9078e 0x37cc33280cd0926) (w 0x76c1b4859302aa 0x25e400583a5005a 0x946cd89471746 0x1c00f8005148e)) (q (w 0x206013800112ee 0x14c0278493092d 0x13e0aa8d751942 0x311a051c72f0b39) (w 0x2ac42ed80d903e6 0x170422b863b078e 0x19bc4cb891e819b 0x33640278d7d00a6)))) (q (q (q (w 0x20436e80cd177a 0xe946cd86bd11da 0x9044bc897103b6 0x272402a83691746) (w 0x940058005148e 0x7c064802d128e 0x42478977000e 0x44bb800712da)) (q (w 0x1c9465a8788800b 0x1c0c276803d0766 0x25e425a859302aa 0x1439e802d0026) (w 0x25e43a98025004e 0x1cf405d800112ee 0x9c012800b000a 0x21c40cc4005805a))) (q (q (w 0x2dbc46681db175a 0x3b52009c1290aca 0x314c2b38d7501ae 0x76c1d282df0172) (w 0x24d428c8e0b0cca 0x2c009873d007e 0x3240028027004a 0xfec770401f805a)) (q (w 0x2ef410380470cbe 0x1b5436e8c450e4e 0x13044df8fc1011e 0x247c0ed83a51506) (w 0x940aa800b09da 0x1cac28686930b26 0xb439e851d0192 0xda424e8283000a))))))) (q (q (q (q (q (q (w 0x251c013801f0c56 0x26fc332808e807b 0x13b448f803d1506 0x55424e873d0a3a) (w 0xb42c98027004a 0x251c00f8369000a 0xb4012800b0026 0x282c4bc40138192)) (q (w 0x14344bb8013003f 0xb1a000c001000a 0x28cc1c78cb51592 0x1634387530002) (w 0x1600283311ed5 0xe3c65a8ac9123d 0x1274002807d1466 0x55400083150116))) (q (q (w 0x4e4bc8753004a 0x19fc2c5844f1be5 0x2cec54f840116f2 0x276c08f838f123e) (w 0x18a43af81db0086 0xc54045873d093a 0x2c000802502aa 0x59a013c4df12de)) (q (w 0x2a6c3dc82e10f22 0xb6400880714c6 0xbec405836d0446 0x48408f80ef071a) (w 0xf61d289db024a 0xaac5ed903f15f1 0x8144988cd711c6 0x2de420085510e4a)))) (q (q (q (w 0x3574129803d0052 0x1cac24e832f0be2 0x276c0928387071a 0x76c1c7891f1676) (w 0x9c4ba83a505f6 0x22c39e84df12de 0x940aa8001062a 0x1dda01fc00b0026)) (q (w 0x25c416f8cff1ae6 0x185c3158625126a 0x1cf4012800b0002 0x2541ba89708087) (w 0x1cac077849d126a 0xe944ed812112ea 0x1cf4000896f03b6 0x34d2023c00b004a))) (q (q (w 0x240439b847f1902 0x2a6c52388af0cde 0x204c40b903f141e 0xb2c59f8a631022) (w 0x1b5439386370442 0x17c44b883731be6 0x3bc1c6872b062a 0x4944ba82fb070e)) (q (w 0x40ed83a513b6 0x94c01480250016 0xb245a48078809f 0x382c66b8ee11bea) (w 0x1544023804f0b8e 0xfb437384010806 0xf401f802916f2 0x49448f8b3b0086))))) (q (q (q (q (w 0x276c1c7811f0242 0x1cf424e81db074a 0x55400083150116 0x25d4005872b004a) (w 0x137c4b78013004e 0xfe3f787aa807b 0x334c68385a108a6 0xc54045873d03b6)) (q (w 0x25d4000802502aa 0x137c4b78013004e 0x40fa021c03d0aba 0x301c59f8125055a) (w 0xa640ed8e31008f 0x283c10e8fb5125a 0x21f4438881b0ffa 0x2c17d85f10086))) (q (q (w 0xc54045873d01de 0x4c000802502aa 0xf42ae84df12de 0x76c02388cc8087) (w 0x8747da892d0532 0x1ee454d8a0f1032 0xbec2f887b30f62 0x401280ef0016)) (q (w 0xc54045873d0086 0x4c000802502aa 0xf42ae84df12de 0x382c2248c968087) (w 0x10c4b885c70c4a 0x25bc013803d098a 0x55c009872b09be 0xc5401281550e22)))) (q (q (q (w 0xb445f440138002 0x4840928ca11672 0x38c459f838702ce 0x3ed423f829903b6) (w 0x2a6c3dc8811043a 0xbec400880713aa 0x22c4c580ef0016 0x940aa8001062a)) (q (w 0x21e476a8d62804f 0x20642b38a4704ea 0x2cfc6298813102a 0x3e5c3bd82ad056a) (w 0x3a1457c8ccf024a 0x3ed423f81db074a 0x2c07782fb0be2 0x418a808b1316))) (q (q (w 0x40fa01ec02502aa 0x59c1c68d2304b2 0x76c57c8387167e 0x1f7c126404385f6) (w 0x11143458ba704e2 0x418a800b065e 0x13e77a8498808f 0x12047168db7001d)) (q (w 0xc54045896d0026 0x1e3c01281550002 0x1bba029c54f0026 0x2c19786eb066e) (w 0x418a802502aa 0x14c4b540558026 0x13a029c001077a 0x2d9c111833d078a)))))) (q (q (q (q (q (w 0x11c5d38473023e 0xbec1f38cfb1a02 0x18942e3805301de 0x2c197836f0c4e) (w 0x4c56f8001062a 0x1fd2023c02502aa 0x2a9c24886c921e6 0xf14822803103e6)) (q (w 0x1994077848f05f6 0x3b8413e800f12f2 0x382c0238c970052 0x171c3128a3d00a6) (w 0x2c197836f1b4a 0x55456f8001062a 0xc600983b7004a 0x142c507855d1d15))) (q (q (w 0x38ac24880d30fea 0x1c7c38c81f30802 0xc46fe8b670cae 0xa413e800f0912) (w 0x36940238c971dc2 0x19942e38053076e 0x189451e89791c16 0x2c1978e6d06de)) (q (w 0x4c56f8001062a 0x335a014c02502aa 0x17c4111903f0556 0xc40168b468063) (w 0x276c1c38121024a 0x263c0ed83a5071a 0x25e41b782530052 0x171c3128adf147a)))) (q (q (q (w 0x22c00582fb065e 0x4c1db8155062a 0x94029800101de 0x1ee440980428053) (w 0x1fd43fd8a9b141e 0x276c0138125007a 0x3bc2f881db074a 0x4005802900a6)) (q (w 0x123c0028979004a 0x329c042400580a6 0x29b41e38ca10ef6 0x9e09281211992) (w 0x1fd42ae86c916fd 0x80423f8d1d154e 0x2ac2008c2fb0022 0x1dec65380850a32))) (q (q (w 0x25c401380111942 0x4940908cc901de 0x25d40ed83a513b6 0x2c02a875312f2) (w 0x14c00983b70002 0x160028029004a 0x25dc0028fa300a9 0x141c88000800b)) (q (w 0x16010896a8003 0x1d6c3a686050e9d 0x2fca005c57909be 0x323c3a483fb087e) (w 0x22dc75040119ad2 0xa4c8214013874a 0x3f4c71186a31062 0x283c44288af07c6))))) (q (q (q (q (w 0x232446788d11b12 0x226c2e18e3b1432 0x1bdc30c86390cce 0x12240a484d0804b) (w 0x232422b8d90804f 0x18e430c87ff1432 0xa637b85c30cce 0x147c2ca86a1171d)) (q (w 0x170c81b901b0052 0x199c31c86f70c32 0xaf46878eac8053 0xb3a016c3a50cce) (w 0xc616d863d03fe 0x39ca01ec22b0ba1 0x254c2554043873e 0x42b98d68808f))) (q (q (w 0xa45088e3a809f 0xf241008e528053 0x1ed44a982f680a7 0x1e63648a3680ab) (w 0x16244e884451635 0x2064f7894680fb 0x3682042c231067d 0x22e2de85bf0afa)) (q (w 0x22c2308da110cd 0x8cc648408b9a42 0x2a244a3408f8462 0x2e608b8946812b) (w 0x346205dc75b1c79 0x119c56340c98aee 0x34e2c68d7a819b 0x251a06bc327128d)))) (q (q (q (w 0x30644a340e38212 0xffc2c18502820f 0x45e18589468213 0x392a08ec3651b81) (w 0x2bfc4a341318eb2 0x5261dc8c728277 0x251a0abc207128d 0xca44a3415d864a)) (q (w 0x5ae4dd894682d3 0x251a0b6c9bd128d 0xcac4a3416f86be 0x606196894682ef) (w 0x251a08dc3150235 0x4044a341138226 0x3f607e89468203 0x251a082c105128d))) (q (q (w 0x4644a3410d821a 0x62610689468233 0x251a0c7c35b128d 0xc1c4a3419786ba) (w 0x67e18489468333 0x251a0d2c20f128d 0xc5410d41ad842a 0x6c65ef8946835f)) (q (w 0x251a0dbca41128d 0x2cd44a341bd96ea 0x71e4aa8946838b 0x251a0e5cc37128d) (w 0x31044a341d18702 0x7c6628894683b3 0x251a0ffcc45128d 0xf6c4a34201996e)))))))) (q (q (q (q (w 0x81e2138946840b 0x251a106ccf7128d 0x2cb44a3420f98ce 0x8566d189468423) (w 0x251a10cca0d128d 0x3cf44a3421b9dba 0x8966e389468443 0x251a114c7a7128d)) (q (w 0x29c4a3423d96be 0x9066598946814f 0x251a121ca83128d 0x2abc4a34247a18a) (w 0x93644f89468493 0x251a12cc5e1128d 0xc54535425b9926 0x97e2d3894684bb))) (q (q (w 0x251a130ccdb128d 0x37bc4a34263950a 0x9a65ad894684cb 0x251a0c6c3150319) (w 0xc5c4a3426f9296 0x9f6638894684e3 0x251a13fc771128d 0x36044a341118222)) (q (w 0xa0e6b889468503 0x251a145d07f128d 0x16944a3428d9d02 0x27e04f89468527) (w 0x251a03dc07b128d 0x33cc4a341838306 0x2ee05d89468533 0x5424c86d10439)))) (q (q (q (w 0x44c04015802e 0x170c33383e2843b 0xa864e28a80853f 0xab611882d314c5) (w 0x35f476a89331a0d 0x3fec3bb802d0ace 0x4941c690b3070e 0xb64ed8cc90242)) (q (w 0x304a159c81b0045 0x1c4c642b585be 0xf1c17642b7843a 0x277480191431502) (w 0x120402342bb8c72 0xe2c10442bf89b2 0xb162c690088413 0xb1e2b985370df5))) (q (q (w 0x246a164c19702d9 0x10341e5410f821e 0xb5e0f18f6e8597 0x15d2061c1950185) (w 0xe945da41958af2 0x1b2c744904685b7 0xe94179cb4505db 0x2d14449904685eb)) (q (w 0xe945bb8667100a 0xc0e1158e5a8603 0x3ed40c5801b055d 0x1d644a6401b85f6) (w 0xc16071817e855f 0xc1e32781ad0bdd 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,231),(2,14227791925),(3,16979255381),(5,1148546013185368254),(8,348491517981192893463843736415967293112476),(9,314470925933343368480150691865),(10,841892317138354110433968857093),(12,7768700182563646550120300613918744),(13,7261984144513478249273217291558953),(15,16980344958),(16,5839167541),(17,792320012706817202465853055008),(18,38388006967746293205270614),(19,122060287959187),(20,314474553079777633937912463446),(21,14228095063),(22,1416251144852320883603896689402608763583856665),(23,118211795525765),(24,4169459613248996679725),(26,871548175221081539509775310877),(29,37782510923154717495468049),(30,10920981455022487576612),(31,314470925601283955808476241952),(32,21103786620222760761853058180589027350),(33,213859239911468),(34,15348254072611787112473),(35,69219120722233432773116110),(39,1153061708447359195),(40,8782597832933219837330848030654489),(41,257522057164249040121491521541),(42,9335083945472898539726),(43,14362312789),(48,31133566403654604560670725),(60,38387453493361539474415648),(61,631416521322197805518631870516),(62,77380661434343326463181007),(63,224857711657009),(64,101167016222772),(66,11437445230550092996630),(69,77380661380305078804193440),(70,127557644517529),(71,255041339906525182220868722709),(72,76774980719650129333895310),(73,2576145825548438628967520579952672),(74,1013428127953821748),(75,6896328780477671077391604264378374),(76,1216014784571498502),(78,981896878684758151),(79,77077212075463598836686900),(81,38387453493361539474243616),(82,1013423726082072711),(83,1031424930250530868),(84,1720444882952634419),(88,1265558230038773780),(89,12987070831177568526368),(90,1080943082923106385),(91,7637744768020833730696),(92,117108525670452),(93,1148541614534369332),(94,7674638256168252833927),(97,12839492374438441812001),(98,12544200348019135275027),(99,7748766872050630666602952947908646),(100,8892344074404938571983),(101,828762948696899750),(102,9335137992517187469517),(103,37783433377473435775156301),(104,3579078225696647258134),(105,1153061708514386092),(106,15200535969096148394006),(107,101167016345652),(109,77380144799411771899355281),(112,129661980063560699528552469),(113,86321931657268),(114,2515249074903823188994761794166790),(115,37782916796576830470152224),(117,31133566376633007601950745),(120,1022421581367271574),(121,7563570437072225681452),(123,15717068780756244143063044),(124,1000352269387086021770032259097),(125,10330613560679451492371),(126,84122639949876),(128,86321663205428),(129,990910679572783251),(130,117107988783156),(131,104465886789684),(132,1148544363515281623),(134,84122639835188),(135,8449599696438547390597),(136,65289853400911828973822004),(137,86321663090740),(139,12013690932),(140,117107988668468),(141,5756068780064155664437),(142,7969817696441138839687),(149,1787976884513071108),(150,257522661627167870578587910151),(151,10330568516987066195975),(152,140203907473598),(155,7969822186296669511816),(157,12282011700),(160,8782592869688267422987617470513177),(164,140754602909879),(171,95119098552372),(174,101167016476724),(177,983018085231256059342441619460),(180,828760198978109492),(181,828757449729155124),(182,855785096552300596),(183,12416639028),(184,4685909891718528278550),(186,828746454008995975),(187,97867541938228),(192,101166076821556),(193,8744788132365145251892),(196,92919806599220),(197,13134545706772720951337),(198,702645114753835061),(199,101717107875892),(201,8302021207809422663822),(202,77380661308242536896782496),(203,101717107744820),(204,12282388532),(205,18740379517029239962648584),(206,12987070831176427241489),(207,12550823988),(210,125905424130100),(211,38387896215219308503482400),(212,62568405198181712555810952),(214,125905692565556),(215,774711505958502453),(216,101167352021044),(218,833265997897203765),(219,12282265652),(220,8412152194057900466201),(221,68007870329103000978653317),(222,828762947287294004),(223,8412688192243149996164),(224,932349587209011350),(226,100616321007668),(227,140753059110964),(229,101164264759348),(231,4685981958111276490793),(232,140200014716980),(236,7969952822025031721012),(248,828762948495392820),(250,15099920408),(255,124806919127092),(256,118208037281844),(257,10773132750418941878293),(258,66498890031595289398247476),(259,1026939476591665204),(260,27448549422),(262,959367887646335028),(263,104465886666804),(264,1031425482019938356),(265,1531277205459083284),(266,140751918014516),(268,84122639843380),(269,9408924942419383951412),(270,14227914836),(272,127557644263476),(274,65289927187891973176582196),(276,65288783381669163299807284),(278,31133566480215799031472148),(279,9335025397028340605062),(282,972878135564640392),(284,139103792013528),(286,1153060607123234868),(288,1148513574035103796),(289,101165607051316),(291,125906363686964),(292,1139527816062410804),(293,257522057164172480027539349524),(294,6789203543979815764020),(296,1031441426817859781),(298,38388006967746293205286953),(300,140204712583220),(301,140751985369140),(302,5756068781163868618805),(303,77682819043730490697949236),(304,70427898945374173653008436),(305,117110337593396),(306,8892375604550803234868),(308,86321663098932),(311,1031425479670808628),(312,8449568153646620778548),(313,140203303641303),(314,3449113),(316,279807698323500492044639010848),(317,29318738738110273448755220),(318,828762947891413044),(319,1130504672546816052),(320,959367336950964276),(321,127557845835828),(322,14906410433264648364064),(323,4575053767648745979932),(325,100615582810164),(326,70126147123832480584728628),(329,7969822186296535294004),(331,37480832969660160073408558),(332,8117540287063797243956),(333,1153060609002799278),(334,534838459797035636284502196369),(335,7261909813400476285068477719035982),(336,8458074320261265653906236120612908),(338,1540284404982276118),(339,11843201538727830822919),(342,38387564200826136200339488),(343,1148550410627391540),(344,886396201694690895436865437737),(345,1072094461585313144593055129632),(346,34155954712645874571542550),(347,1139537163924963430),(348,108210667240147478122979360),(349,69288544861295081010345010651770241068),(350,4685936917164583174191),(351,69219305198682468769243342),(354,1148536666665304217),(355,9408924968811823866001),(356,855784544783220788),(357,1459217412196442116),(359,34156213174254881670037540),(363,9445818456959444689053),(364,33853243727977340482306097),(365,4685981958111746252841),(371,1396198906136027189),(372,69520835582720337681768598),(374,38387933167259749374681126),(375,77380144830940816776470673),(377,38387453524891682654838822),(378,4685968447862754172966),(379,120960709206212),(384,38387564205356124442370086),(385,38387896273771601955577897),(386,65288783381671362859958324),(387,8892375604548789968948),(392,139103590686933),(416,38387564236874176417710133),(417,38388006895679902000275484),(418,1139528917520195732),(419,12415582232),(421,534855084482612858585163948085),(435,8560320698774942154901),(444,6789122479188066598928),(446,549711270947254737214635131022),(460,77379554472072916932026528),(461,8191322747111268819079),(468,1720444884026351671),(469,314473646274736963223181254703),(470,279245718563225617),(474,1059710829103454884411623079965),(478,1278005),(498,77380661380305079206600861),(507,8892267488468502978696),(508,224306412503116),(534,108211478896886720404004943),(537,125351909728297),(538,4685968444562810036279),(539,65289927318509556174209076),(542,4685936918815998140441),(547,15436669071),(559,76473782494107423305220253),(565,72845344589573134576918664),(574,4501446954581060010003),(575,11363649242107861958661),(581,38388006967746290587664416),(584,11363577185613537116185),(585,85772108210197),(606,12618036868861837647879),(609,14564384864),(612,594278926303732231058777817224),(614,33249260523574189116170278),(634,1153061709319807201),(635,1531276106215890964),(638,29319845686869884097708052),(639,139103322202327),(640,2793793),(643,1139534415213011077),(644,139103790956628),(651,1616862092596797462),(665,9445746396066469290144),(671,138001058529332),(681,972878135564640404),(683,139104395829405),(694,1837537923642941517),(695,4649007398023202455628),(703,1013430327178879111),(717,3984960646211910934569),(738,89464348038143194538647559),(742,31435871731111196889497625),(746,107598567378292548068548676),(753,8597155632980245651604),(767,108203030288100962167283753),(772,116558702215221),(802,33853944789827131569438764),(803,8458398706495535807934369781587988),(804,37480722248663321169739820),(806,999917328870719671),(826,130870057134768111030018056),(827,257506036793998641153001570312),(834,1153061708514443439),(838,140204511453359),(839,3468379716618840866835),(847,314470926191647330608160948256),(853,1148557007630303385),(858,9445872500154771898583),(859,7748415323678461416582051009650798),(862,508960090381336593),(863,9445818463007429484711),(864,1153045214363517085),(871,631425892784452860511542124566),(873,1927607717301207090),(895,125354795368501),(896,508960090515554321),(905,127558449823870),(912,38387564223370526038982704),(926,14563328084),(933,1153061709319626942),(949,3209972179399069605907),(950,216055242866692),(951,227807264501402406704572997652),(953,10330415394599735599109),(955,222652312633348),(956,10330424401798990340103),(957,224851335888900),(959,279807698175895012607363776544),(960,1531305793096949842),(961,213858904293420),(962,117656267792479),(963,309510702520422038815782387732),(965,10330559516384881221654),(966,1855536379099578400),(967,1139529467276009619),(969,139103322169501),(970,3252489),(971,3318025),(972,140204713058511),(975,3318031),(976,3547409),(977,19042574141505591390339090),(980,14906410425564644417568),(981,14905541230838709395488),(983,3318039),(986,139103053717710),(988,3514649),(989,3547417),(991,28412966809682178847457300),(994,126034501659974902867107860),(995,279245718563242001),(996,27203967239144241109311494),(998,3252519),(999,8377090783555639134359324038250583),(1003,62870636653085369849487502),(1004,131951865233461),(1006,3547433),(1008,216060075294796),(1009,1148541614467752086),(1012,224854020571180),(1013,33852062992223840661471248),(1015,222657145061452),(1016,1878068121400131634),(1019,2064437),(1022,3547445),(1025,12416524340),(1030,1720444885033271351),(1037,3547457),(1038,3219805),(1046,9261301474976778084557),(1047,1130504123529347222),(1051,3252585),(1052,15237402456538739040278),(1054,3318109),(1056,255044968012293734397450125334),(1058,1085493419378933944),(1060,139103792013525),(1062,108312969494662),(1063,141295700902000),(1069,4686035998007800537158),(1071,27808430166941764950343700),(1078,16912711733),(1079,140204713058519),(1082,140204712902846),(1084,3514721),(1085,55010810729386642336292905),(1089,9297978721614351212598),(1094,7969822190145161576581),(1096,3449191),(1097,3481959),(1101,13245334270803194994789),(1102,120960709206164),(1105,38388006895679900456771609),(1106,31133566403653505653219348),(1110,279807698323500495343442067494),(1111,3481969),(1112,140754468700371),(1116,9445872497405791477908),(1118,633901773896041289189075361833),(1120,77380144799411771899838671),(1122,2535568626940742411793932958859284),(1123,1153060608667197597),(1126,1860056471401062422),(1132,2576143351783574328584661903982636),(1139,119860794851527),(1141,17114833079),(1150,72845455256526777952116878),(1174,1720444882952609847),(1177,13023815693936053395461),(1185,140202431127709),(1186,118203741798421),(1188,3837386685925652897799),(1190,140751985123380),(1193,1031444175731146949),(1195,4686035996908288835630),(1225,1126024165952250003),(1242,115465033918153988346667033),(1243,117110270566547),(1248,1720444885033271358),(1249,1540282755446382614),(1250,1878069770868924493),(1252,3416421),(1253,279807698323500494243930701892),(1254,100066027552821),(1255,26576134190),(1257,3383639),(1258,3383607),(1260,18740379584583234373206036),(1262,3416445),(1264,37783433323428041827393568),(1266,1153061709319905493),(1267,945824577910272770929064509484),(1269,9445746397715736666272),(1270,76473819383094722090934476),(1272,1153061708313116883),(1273,1265563178176782358),(1275,154485544845344),(1276,6896712542192339286123809593303060),(1277,132506252386457),(1278,4686035996358532849689),(1279,117108525670534),(1280,3579082725449997352992),(1281,1130524467246309524),(1282,1148557009375371469),(1285,17114833116),(1287,3383679),(1289,10268893316),(1293,140204713017564),(1294,8744711522236567945300),(1296,14563876948),(1297,14563311640),(1298,14563876960),(1299,14563409944),(1301,77380144799411771631329440),(1302,9445872497405791477956),(1303,12416393268),(1304,26297272838396777641328665),(1305,140754603188444),(1306,29319919527919614859411478),(1308,1085491219885859022),(1309,17114325164),(1310,140204712984792),(1311,139104396025982),(1314,1148519072331612310),(1315,3416405),(1316,1153061708514320556),(1317,31435871731111196889522201),(1321,115465033918161135642271766),(1323,140754603188460),(1327,1724948479425716256),(1329,4685720720192743718944),(1331,6789108968389319229576),(1332,115154353777909426801123369),(1335,140751784042649),(1337,117108257234996),(1338,14130714927699797540944),(1339,999917329071644804),(1341,131956831232041),(1342,127557778481204),(1343,1855536379099480096),(1344,3320765255823988736044),(1347,14698602649),(1352,1148536666665402521),(1353,15053106167432971141196),(1354,121510330744989),(1356,105015844151461),(1357,3416373),(1358,1153060609002799309),(1359,1153060609002676381),(1360,12416393256),(1364,6896328780477671077391603794493444),(1370,210560637861920),(1374,140754468700269),(1375,123709488152729),(1376,3383655),(1381,3481897),(1382,222105241501740),(1383,314474553079809160784839688240),(1385,8043753310768959438996),(1387,6896712539471997906047565113270292),(1389,9445881516150320717996),(1390,2064540),(1395,14295408773),(1397,14967038078),(1398,37783433336941040001228877),(1399,117107988676660),(1400,32644797613767974040444964),(1402,2287643989510319243286),(1405,707149264137011332),(1406,86321931657350),(1408,314468205850073573737623715848),(1409,140754468577477),(1413,1031446924644491461),(1414,139103322153144),(1415,972895731307806868),(1417,1441221702901375008),(1418,1441182120482775072),(1419,3449175),(1420,1724930340168548422),(1424,38387896201690914952200230),(1426,1711498158918287452),(1428,13134644792563942072388),(1432,100615448477828),(1435,999917878962077875),(1436,1475820599486753849348),(1437,139102919516317),(1439,1441221703438303264),(1440,84628386433217747979804692),(1441,226503556464672),(1445,139103053660317),(1446,26297272838392927807021076),(1450,77380144799411767671398493),(1451,101167351889972),(1452,37480131907821365579317276),(1456,79172421296209),(1457,779215654804922503),(1458,3514711),(1462,127557778972856),(1463,4685968444013389733913),(1470,1085487370991141009),(1472,8449599694784917708883),(1473,139103791677566),(1474,13208364209916567248966),(1475,123323420617480157859676189),(1476,7969961814928219381896),(1477,218254266122244),(1478,14093884491596093415511),(1480,140753059373269),(1484,140198000640052),(1486,38388006895679902000087060),(1487,13245334264205454065726),(1488,140752589594808),(1493,120411020517526),(1494,4685909891718528237593),(1495,792315780617812745033412247581),(1497,1013430327178879174),(1499,1531274456545517588),(1500,118209782145156),(1501,1720444885033271343),(1504,1711436586065436741),(1505,1842001386330562566),(1506,31433842382079911780335633),(1507,131956697178221),(1508,79167588868105),(1510,31133566345106709893292054),(1514,7010591510958058078358),(1515,3136320334185749331972),(1516,1540282755445891091),(1517,3547447),(1518,1531305793096949828),(1520,2109610786955640634247433762897928),(1522,123707340300424),(1524,217707194990636),(1525,217709342736460),(1531,56830785060055003750207778887984947222),(1532,140202699579596),(1533,279807093712985204193264795680),(1534,139104396026068),(1536,38387490413869084560539692),(1537,10469253145),(1539,1860056471401062438),(1541,707145415577936006),(1544,14967038156),(1545,31132127499066211769253910),(1546,29319919527918515347783700),(1550,123709488275639),(1551,124826276857169123924820030),(1553,1531274456545263635),(1554,257522056684620191652699734036),(1555,77380144799408473029337248),(1560,1148557009308385452),(1561,279805884528658940163006824456),(1564,1153060609606951141),(1565,8855473099851636269140),(1566,1035945576267300947),(1574,9445881502405955821775),(1575,1153061709117513791),(1577,4685968442362444513312),(1579,13208364209916567396390),(1580,63477898356985088577031112086896042078),(1581,111225861386506744732450857),(1583,8117310574342186369157),(1585,6494006103054195196039),(1586,954848893111279751),(1589,9335065929974743187604),(1590,9445746396066402181280),(1591,1261030437329993745),(1594,1720444885033402430),(1595,138550680191030),(1596,9445881516150320775340),(1597,138553901416550),(1598,1278077),(1599,34155954870289456265691158),(1602,1130533264211607716),(1606,27808430103891370167140360),(1607,77380661420845722727334094),(1610,1824004580007124998),(1612,140751918506168),(1614,1153061709319749822),(1616,1787959290313760772),(1618,77380661434356521609445582),(1619,1837530776884428881),(1621,59485184133954048623355364925325557804),(1623,13208364209366676987945),(1624,6896247072203837765527830072967172),(1626,17114833101),(1629,140202833780920),(1630,14906410393677867614240),(1631,123622995615113317506555912),(1634,115465033918169381509677135),(1635,38388006895683750760792096),(1636,4685909893919564873760),(1637,8117490718327281189009),(1638,1396163717401862163),(1639,1396149973036507155),(1640,1013430327178879126),(1641,12987079838376621940768),(1642,1153061709319692478),(1644,314466089898014508338383159316),(1647,8892267488468502978700),(1649,1026918033095172228),(1653,1085493419445952708),(1654,108202698242201285109932073),(1655,108202698242202934377373737),(1656,1153061709118578863),(1662,13208440776058035019846),(1664,1076479072627450006),(1667,12987016787981436035104),(1669,13023973324872827199510),(1670,12987070831176964505632),(1674,140203907653848),(1676,8892344075504718643407),(1679,1720444884831576111),(1680,77380144799408472895103136),(1681,14094708658021262041135),(1682,1531276106215891012),(1684,3099395315889445421062),(1685,1148557009375387855),(1686,7859137222103276896404),(1688,15385147564608570695757),(1689,10330559509787811454981),(1691,886471457437845056170932953120),(1693,1153061709319692471),(1695,222105577119788),(1699,881516070503235683983752314957),(1701,115465402853049207104331808),(1705,89464348029139843910148101),(1706,4686036006804967432262),(1707,10367538570177045381128),(1708,257506036793989633953746812936),(1709,115465402853036562720612384),(1711,972895727079120967),(1715,623989487689483388551901184148),(1717,140204713058524),(1718,222105241526313),(1721,257522056684467054420552785925),(1722,1783495277937418316),(1724,2941239),(1726,1824027674583752780),(1727,1396172513025081391),(1729,51509674068472335329081600336944357380),(1734,7261652348774667755357265938145318),(1735,999917878961037335),(1738,37480131907821365780660252),(1739,1139528917050818717),(1740,12987070831176964505625),(1741,12544240884268098854917),(1742,131407076188294),(1747,309514329408786528776199782420),(1748,314474553079800153585719427120),(1750,139103322177720),(1752,9335065929974743072916),(1753,9445872513900143747292),(1754,968375087236694163),(1757,15680241429891131244592),(1758,4686035998007800291353),(1759,122060556394709),(1765,139104395919544),(1766,65289927187904617560219783),(1768,4169450606599229636625),(1769,999917328870793351),(1770,69521204589670402033369222),(1771,1035946675980648595),(1772,972878684850626695),(1773,14093884491596093440062),(1774,279807698175895011507852148768),(1775,7969822186296534294537),(1776,66796730625444760787353622),(1778,7969822190145161560199),(1779,7969961814928219381908),(1781,62870636653085369849487496),(1782,11806488217656794357777),(1788,139104396026040),(1789,140203907653816),(1792,81917106159640),(1793,12282159236),(1794,972895731307823254),(1800,1135008819244761112),(1801,38388006895679899986894865),(1803,8265136760400524206236),(1805,8322211925),(1806,108203030288100962167349295),(1807,7969961830873688367239),(1808,828762948696850567),(1811,4612122917624860639254),(1812,12617964804669589348377),(1814,990910679573217413),(1816,1261061223655587860),(1818,12544222866020157857817),(1823,37783101318059662709833774),(1824,7969822188495894118536),(1827,140202833780893),(1828,1153061708313141438),(1830,1139548160517644445),(1831,15100747828),(1832,140204713058479),(1834,972895731106570390),(1835,122060220833942),(1839,132506520920279),(1841,972894631594926228),(1843,123709890871453),(1845,1720444884832075831),(1847,12544348973408069525572),(1850,999917878962151559),(1853,132506722246871),(1854,9335137996365948010660),(1855,972895731106242695),(1859,9445881515601102069975),(1864,1139528917520195737),(1865,1130525566757953671),(1869,1261023840260243476),(1872,11437553330685045284889),(1875,13577312605488242360361),(1878,38387453493361538668937248),(1879,990910129816969369),(1882,7969961814927749578888),(1884,824256599484973119),(1886,14906410433260621733920),(1887,68010047175511386971357332),(1888,140204712853688),(1890,139104396050616),(1895,8302007711856162185364),(1896,127557644509337),(1898,1837521980522930254),(1907,140753059455189),(1910,38388006954232195318456352),(1913,15237433991081979469849),(1915,8302034750497363517593),(1926,125358017388679),(1928,140203907678392),(1930,140202833797304),(1935,4169459613798484394001),(1947,1153060609002799277),(1948,1139534415213011092),(1949,13245334269153927553118),(1951,83572547723273),(1957,28412966877236173258014740),(1958,1396149973305188390),(1959,170428262178854),(1962,139103322218702),(1964,31133160660864922755940356),(1965,140751985369241),(1967,1396163716931960851),(1968,15385147574503235821645),(1971,84122774061188),(1976,13577312602188096593959),(1978,1720444884026613847),(1981,38386900045993434027507756),(1983,123709689569425),(1984,15053115173532311601228),(1986,1585320401457225760),(1987,139104396050648),(1991,119302783664152),(1994,1080983215097413656),(1996,274854424721399925251499933700),(1997,191870819483724),(1999,38387564200851427920691238),(2000,17531416839961858464342022),(2002,139103322169528),(2007,1022632168259496368033604354070),(2009,999917878961954963),(2010,11363649242107862130708),(2012,1153060608667254963),(2013,954848886466486293),(2023,3763541157889266212870),(2024,11437445230550093045801),(2025,14093884498193834369086),(2026,38388006967746293205024816),(2028,140203303641304),(2031,116561924366485),(2036,65289927187904618030112904),(2043,9663946777),(2045,27447959598),(2046,31131795439656287464644612),(2048,1441205211233648665),(2062,1531292598890307652),(2064,107598235323386772274356229),(2066,14020088513050138288205),(2078,1787968085936906244),(2081,222109872152620),(2083,13208422760010325221414),(2092,123710025187532),(2095,824256600089084054),(2099,115461750888668850079776862),(2118,7305658333200229924999),(2125,119860458823823),(2126,14631403599),(2127,139103052759093),(2137,27112415278),(2143,88520953921552),(2147,12819292332),(2148,17114587340),(2157,1842018978516606982),(2158,14093884496544566591535),(2159,126034354081518715711144013),(2160,83568588398613),(2181,93997672215712058747043860),(2186,125354795573348),(2190,3023169),(2202,13134824936549372452965),(2203,7342632904285098229892),(2209,37782363340203724858834988),(2210,125908578402473),(2211,12987016787981905371153),(2219,111225344864159682556985361),(2221,1441214009675595793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753221 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc264e98a0f14a5 0x274c5608b85096d 0xc2e2b1866907be 0x18e03181f91865) (w 0x3e144708f7516b1 0x12e451a887116ca 0x31fc2b286670612 0x1594333830883f3)) (q (w 0x95c7fe831c8613 0xc4e690840084af 0x332a18ac1ad02ed 0x1f402a43178a9a) (w 0xa3c0d681b680ab 0xfc218cc16f03e2 0xc6e26f8bb30afe 0x133c2da882d11cd))) (q (q (w 0xffc18d431d8dae 0xd0c70d431b8002 0xc865ee8176863f 0x1dba191c0d902ed) (w 0x386c293847501d2 0x329470b8a0a81d3 0xc9600087531d0e 0x180a193c5451539)) (q (w 0x2c0c4f643299b1e 0xcae2a08a2d0e4a 0x3af2196cf3b19f9 0x3a198c7730eee) (w 0x1ce49a807300da 0x9160a9824520bd 0x199c5608a0f018d 0x91e1238934818f)))) (q (q (q (w 0x1f4a199c88312b5 0x56c28b4335818e 0x1f742e2833082b7 0x22d219bc81b0f76) (w 0xb7c753877f0566 0x114c2ca803e8567 0x187428c850f0566 0x305201fc66703b6)) (q (w 0x9d456b407980f2 0x8c4098815148e 0x377422b845300f2 0xce653a87328567) (w 0xcee1078b31020d 0xbec15683a50059 0x69449a402d83b6 0xab636f80d6834b))) (q (q (w 0xcf607e811702d1 0x247a05acb610169 0x33b21a1c96b0a3a 0xab426943499af2) (w 0x12e0a1817b0096 0x902156ce6f1c35 0xd361fb821b1bd6 0x24d21a7d1451269)) (q (w 0xf7c8a1406f80de 0x409c8dd686b7 0x2c4c7fd413989c6 0xd7e0b78cba86bb) (w 0x4f40cc804906a9 0x2892024cbe5032e 0x12410c8ecf0b26 0x3802024c96f032e))))) (q (q (q (q (w 0x12414581d502aa 0x72c0dd81a28093 0x76c47940838106 0x774486413d91ca) (w 0x2a64631419783ae 0x404043800f036e 0xd5486383af0226 0x7340cc810716ae)) (q (w 0x4060248197027a 0x404701811301ad 0x44c04141018332 0x20e08081cd1c06) (w 0x4f67fb8049120d 0x90c00740838106 0x65e0b690c702d6 0x2d8c3eb8ce302b9))) (q (q (w 0x3dfc0b690c70422 0x65c004809b0326 0x6640808083027a 0x1244838c03039a) (w 0x20e5ec8b8a8093 0x4072024c16f0091 0x944ba4101878a 0x1d8c193413d92e6)) (q (w 0x12ac2a7811a82db 0x1d6c027411b895e 0x64e2c58e74809f 0x386a0cbc85b1c35) (w 0x13ac05d41a3973a 0x6ee0008c8e8177 0x8f20e5cf611c35 0x18742ff421184be)))) (q (q (q (w 0x97e1cb8e1a8433 0x932145c75709e9 0x19cc1d5424d8722 0x4b6119812c864f) (w 0x39a029c0f500a5 0x7ac14e40e78a22 0x1ee0f0807a81eb 0x5213dc1db04f5)) (q (w 0x186414f401581da 0xa7e55086f2853b 0x24d21aac6331269 0x55c49a42eb85d6) (w 0xda6318893482af 0x24d21b1c3631269 0xb9449a42f185e2 0x1de03b893485cb))) (q (q (w 0x24d203ac0751269 0x62449a406d80da 0xd861b089348313 0x24d20c7c18f1269) (w 0x82c49a423b8476 0x9de13b89348417 0x24d211fc23f1269 0x94c127436b9006)) (q (w 0x87e129821e849f 0x18d20d7c253035d 0x94c0da436d84a6 0x7e670d81f8836b) (w 0x94e2718aa10de1 0xcc218fc397063d 0xdbe40987b3025e 0x38a468684051eb1)))))) (q (q (q (q (q (w 0x2154430887d055a 0x369c0a080df01da 0x4a471384750716 0x1d945d0414183b6) (w 0xdc668f87ea855b 0xd5c4c9823f001d 0x9021b9c36301e2 0x44c0b5827f0d1a)) (q (w 0x3254611877682d7 0xe8c4fb8cbe84ff 0xdee3aa8a9e86eb 0x27ac613831b0801) (w 0x3221bfc4df0eca 0x1bc00740c989be 0x381472a82e88703 0x373457d42e98902))) (q (q (w 0x22340a2817d02f2 0x3ae1d280ea8707 0x1d22129c36904a5 0x163409f81bb1a02) (w 0x45608a8a76870b 0x93612686df04c1 0x3a130c14505d1 0xe2636f8485023a)) (q (w 0xa7a02ac48100a9 0x624140429f8eb2 0xa7e1aa829e8757 0xfc21d8cdd51c09) (w 0xece1fd8e63031a 0x2c3a1dbc1291799 0x88c6c643bb87aa 0x283c62c86b70aba)))) (q (q (q (w 0x3f421e5c6671582 0x357c60f43d18692 0x6021eaca0f1bb6 0x178a1ebc10d0312) (w 0xa0c53982810712 0x44dc70f800e8713 0x46401781c487b7 0x15745cf8cfc805f)) (q (w 0x7167028e5707ba 0x41c1e5839d1685 0x185c0b7804902a2 0x2ad439943e38506) (w 0x372c0da835487cf 0x3ee412243eb9f0e 0xf6420e841f0536 0x120400680090236))) (q (q (w 0x263af8f870c5a 0x93a08dc4810761 0x52c6da83530582 0xcd4135414b861e) (w 0xe22122c2df0c3a 0xda411040a7814e 0x5f40378afc8443 0xcf4007417982f2)) (q (w 0x9de037807504ee 0xb546b68d3f1e99 0xb561aa8ec48583 0xc02187c3551e21) (w 0x12f219ac61d0456 0x15dc460433d8aca 0xfb679b8ada8763 0x3212019c033035d))))) (q (q (q (q (w 0x6be32d821707a6 0x13646138c6d0625 0xc4e2999058842f 0x82c04382eb0551) (w 0x196410585e887a7 0x1bc03a800e8417 0x6c60ab81b087df 0x63c11f815304f9)) (q (w 0x63e0c781b087e3 0x133a03fc07f07f1 0x1d3c36b8e931b3a 0x34ec4ac41b18e9a) (w 0xfd61c68d8287e7 0x2721fbc3611fd1 0x3dfc05e80bf0112 0x27684d88fc8113))) (q (q (w 0xfb205ec2e122ad 0xdec20085830a7a 0xf4a1bdc7551a56 0xf1c2ea43d38cb2) (w 0xf1436e832087db 0xc12190c5ef0bd2 0x1064237430583da 0x21c06080b70552)) (q (w 0x4d41f7408785d6 0xbac0d440c182fe 0x6a6161824e826b 0x5da154c1e511d9) (w 0xd9a089c11318be 0x9a413741ff83fe 0x161c0c3807a84df 0x13602681a880f7)))) (q (q (q (w 0xb220d4c1af001d 0xdec49341af828a 0x325407d42c39346 0xb0465e40fb8eee) (w 0x29cc02584368583 0xfd471842c989ba 0x1f5a1b3c2fb1afe 0x28421f8a3b05d6)) (q (w 0xbae647874d0e92 0x21e51d8157010d 0x98626e836104c1 0x784235909b017d) (w 0x2fe178846b16fa 0x2a617c8eb90151 0x42720c2c1850381 0xa443938a810cba))) (q (q (w 0x1b64186823b051e 0xe841d3835306ae 0xfbc11a41c1873a 0x8d6271813903be) (w 0xbc68ad911d0179 0x1fa186c50d003d 0xd4e7568c5308a6 0x8c03f8dbb102d)) (q (w 0x8e1a985670b2a 0x143c00089730cce 0x76c1b0c3870a32 0xe1c1a0835286f7) (w 0xd4e1bd830c8683 0xd8c0a88b3b0381 0x143c28683530383 0x241a1a9c30d0a32))))))) (q (q (q (q (q (q (w 0x8d64ba8353046a 0x1eec07d838d1a7d 0x138c5508b8886a7 0x5203bc1df00ee) (w 0x204c6508a9b148e 0x2a043d4827b06ea 0x3b543f78beb00fe 0x3bc1c385190a1e)) (q (w 0x8a13dc1db071a 0x8e28c850f070e 0x21c431b8a0f20cd 0x159c22985a104f2) (w 0x3fec76a42798cce 0x8c1d3827906f7 0x76c28689630cce 0x159c1a040238002))) (q (q (w 0x76c28c850f04f6 0x8e011827b874a 0x23b21b0c3a506c1 0x77403bc90700ee) (w 0xc34011895906c2 0x2a02011c975046a 0x8d61c68a9f213a 0x8d205fc1e1017d)) (q (w 0xaac1c387250e0a 0x8c11ac75f0536 0x8e286850f0a32 0x225c4718d5b1a6d) (w 0x94c4b8436190fa 0x25cc13d8619120e 0x4286801f12ea 0x1bd422f427b92b2)))) (q (q (q (w 0xdec03f82ab07ce 0x14341c383410ace 0x25c40e085190a1e 0x7c4b986190cce) (w 0x8d4000827b12ea 0x143428785190046 0x7740ed80768047 0x206c14240238046)) (q (w 0x2d642978361107a 0xd5439e86ea80ef 0x70601184b50ebe 0x25aa11aca0b130d) (w 0x286c4bc40238046 0x2fe44bc427b883e 0x9ee6df82f704f6 0xe9437a837312b1))) (q (q (w 0x25c40e2832d073a 0x53c26983dd12e6 0x136c2408001079e 0x110c6cb42ab8aba) (w 0x25cc4ac86670696 0xf641b48b6d06c6 0x136c24080010556 0x38b4117897504f6)) (q (w 0x12046df82f709b6 0x8e28681c10046 0x70609f90bf02f9 0x3e1a13dc0230685) (w 0x98448e42ab86aa 0x50c0e2839d074a 0x94c07f8927001e 0x986000892909b6))))) (q (q (q (q (w 0x63612e818d0235 0xe3c49782611255 0x38b450582ab031a 0x9ec24084db113a) (w 0x8e28680230002 0x1fda12ec3690dd9 0x431c5ea40238046 0x24a4085891084c3)) (q (w 0x138c1b2838284f7 0xd2e00089728683 0xdce45286cb0659 0x6d470f83dd12e2) (w 0x136c000836d16da 0xdee1e2855d1616 0x227474889ff12ea 0x25dc00f8dbf05ee))) (q (q (w 0x25821c1c96b0a1a 0xf3e000836d1da2 0x157419a83731616 0xf7417b83c51b7e) (w 0x3fc00781431c0a 0x14342408e2d113a 0x38b40c687d909b6 0x424084db113a)) (q (w 0x18242868a0b12f2 0x8c4a2838312ee 0xd0207fc34b0722 0xc344bb4373828a) (w 0x25640ef8372861b 0xc3401f890686e7 0xfe186833506e6 0x89c3fe83611501)))) (q (q (q (w 0x35cc6ac84cd04ae 0x89e600861b03f6 0x35f43e288db0e6d 0xb346b68297077e) (w 0xe341c38c01044e 0x25d2113c61b03b6 0x3fc28e891f007e 0xfe1a583910046)) (q (w 0x26c207fc2351309 0x2a7c37083590e8e 0x269211ac8a505f2 0x17241ec82350586) (w 0x18b40da81531cfe 0xf1406c810b001e 0x38b40818b911932 0x36fc17b84db113a))) (q (q (w 0x442780ff0902 0x179a07fc1910d26 0x36cc36a8e7d0066 0x220450780a88067) (w 0x22940c581531cfe 0x15741e2800f12ce 0x136c716810301d6 0x24542408dbf05ee)) (q (w 0x241f540a9930a 0xb2c45240eb845e 0x20a4198877305fe 0x7ec0ed85c506ba) (w 0x191c3ea87b31026 0x2514054875f0c36 0xe441a5803f01fe 0x8ba081c50d0046)))))) (q (q (q (q (q (w 0x3ac48441538012 0x2a408184b51f1e 0xfc4a2850d01fe 0x2a61a580230722) (w 0x14340548eaf12d5 0x36fc58582f68153 0x1434075c9851346 0x40e26d815281ff)) (q (w 0x6d426d8df912fd 0x544417415387d6 0x28743168db30d7e 0xa6c0a9810312fe) (w 0xfc34980ff0ebe 0x2a428680230722 0x40e3168f8681ff 0x138c757898512fe))) (q (q (w 0xe4428680a901fe 0x38b40c640a9807e 0x3fe24084db113a 0x2ff44bf41538002) (w 0x3fc4c2418d82a6 0x1bfa07fc001031a 0x3ac2718f870c5a 0x54c1a140eb81fe)) (q (w 0x92c4e640ff8a1a 0xbdc44e83c501b2 0x3d6c30485c30c36 0x3fc43684e30ebe) (w 0x8c28680a901d6 0x2a601f834b0722 0x1d7c316864b0065 0x1d7c14d828912e2)))) (q (q (q (w 0x241a019c9770a1a 0x146428790e1044e 0x1a4c2868a0b12f2 0x22943688c2481d7) (w 0x25da07fc61b03f6 0x25e2019c03301d6 0x3d6c316897110f6 0x14343af8a0b1f0e)) (q (w 0x2a44bb803309c6 0x8c1c8834b007e 0xce1b682388047 0x6ea01fc31b1471) (w 0x15e42da8c4d063a 0xf52054c75b009e 0x3ae1d289d505ce 0x42cc5ed8ccf0eed))) (q (q (w 0xaf46ed823311c6 0xbec1d2830100a6 0x14b2029c6190b86 0x220485983ed107a) (w 0x170c18080eb0462 0x8c4b740eb8c32 0x8d618e8724831b 0x52a0c6c7930319)) (q (w 0x1fda006c001001a 0x4054414b831a 0x54c30440a989be 0x82c11d826082a7) (w 0x1002078c0f106ae 0x5b627f80c902da 0x15ec0a888b109a1 0x3e940da876109be))))) (q (q (q (q (w 0x6364b7850d12ee 0xfa105c527123d 0x15e405485b51a32 0x63201fc4df0eb6) (w 0x13c407540a98416 0x24a448e892700a6 0x23fa029c975071e 0xda44bc8053071e)) (q (w 0x3e9411c82ab06c6 0xfc26f800112ee 0xe44054850d12de 0x52c011850d02a6) (w 0x13fc2bd823480a7 0x21b427180010ec2 0x52c029896f0a1a 0x22460540238046))) (q (q (w 0x1002029c1ef016e 0x1d8c06686b50762 0x2a655e859a8113 0xafa05bc6670671) (w 0x32aa066c5710aee 0x115c54040eb9c3a 0x24cc09283528297 0x116c8a384fd10fa)) (q (w 0x54e07781db0d7a 0xa146838d7d0b39 0x1ee43dd881910fa 0x291c4399146831b) (w 0x4cc00180c500d2 0xe01c87970f5e 0x2a6c52380151961 0xe400182851026)))) (q (q (q (w 0x76c0c681670f16 0x10145eb400381de 0x125c24d85a3003a 0x2a6c523887d0922) (w 0x5607787b30f76 0x2a6c5238bb71f69 0x1b7c02683588073 0x11a026c4470c9a)) (q (w 0x120472a8bab0f6a 0x13602681c8808f 0x1a6392807d0f69 0x2f203ec3cb1151) (w 0x31633383cb1152 0x1f6333807d0d4d 0x33440f3837d0099 0x111c2708fb3028a))) (q (q (w 0x62c324404d9dee 0x63626d896a8267 0xa0e4d0c701e1 0x241c4b98003805a) (w 0x6344ba8001096a 0x25e426f896f0046 0x76c16f82b2805b 0x25cc333818d81de)) (q (w 0x25ac0008a7b120e 0x137c4b7897509b6 0xb6011802d12f2 0x23b448f81e105d5) (w 0x1cac0a9838f15d6 0x1d4c1f9815392ea 0xb400080230e06 0x1fdc48384db12d6)))))))) (q (q (q (q (q (q (q (w 0x28ea105c4df12de 0x8d666a8a570cb2 0xfcc077822d12e2 0x8b600089730ea6) (w 0x136c483896b0fee 0x11a016c02d0416 0x1baa105c22f029e 0x1204034423986d2)) (q (w 0x54408d40698e06 0x8ee0c9800e8237 0x42402ac75300a9 0xbdc2a683b28497) (w 0x82e10583bc84af 0x8bc4b8814f0389 0xe941c7891f0416 0x82e4ba800112e6))) (q (q (w 0x40e2839d05d1 0xd8c1a7897102a2 0x2562130c00112e6 0x82e4ba82610416) (w 0x12d4105800312d5 0x25cc483802d0046 0x8e2001c9750002 0x25dc01489710ece)) (q (w 0x8c25a89790006 0x44b98593005a 0x54c4b5400392ea 0x3b041b1806912b2) (w 0x241c00087030ea6 0xb401180030fee 0x3641bd84aa8007 0xd14117854f022a)))) (q (q (q (w 0xb4240838f123e 0x25d4001800112e6 0xa40c6896a8053 0x25cc48380230cce) (w 0x40018a7b12ea 0x154116896a8053 0x25e40848a3d06da 0x241c01680010052)) (q (w 0x652001c7f70006 0x29da014ce6703c6 0xb62838541019a 0x247a02acc1d0369) (w 0xc4b7838f0f26 0xbc40e040038fee 0x186433383a5071e 0xfdc06282a880d3))) (q (q (w 0x25bc0348959028a 0x25e401289771b5a 0xfbc55084e3096a 0x94c4b886190272) (w 0x96000897312ea 0x2a840128ec10fed 0x9600184e30046 0x1a60f38399157d)) (q (w 0x15ec0f383410099 0x3a026c1450002 0x2d840f28dd9111a 0x314026896e818b) (w 0x25640a2836500fa 0x4e42718979066a 0xb7c000897314f6 0x1d4c3fb404d92ea))))) (q (q (q (q (w 0x138c54886d7070a 0xe0018025009a 0x964398cd3044d 0x136c026c2ab0fed) (w 0x3165fe897680fb 0x45603e80cd8722 0x38146088b0b04ad 0x2db40da81511cae)) (q (w 0x18b4000848109b6 0xd9a066c0cd022a 0x21545ed87fd08fe 0x4942b3801513f2) (w 0xe944ec838719b2 0x25ac4ac80ef05f6 0x76c000897312e2 0xb541b180cd00fa))) (q (q (w 0xaaa00ac7f712f2 0x241c3fb80150986 0xfac004811a802b 0x1fdc26d80030002) (w 0xe41e380248013 0x25c44b580ef01fe 0x1a4c000871112e6 0x8c0018015019a)) (q (w 0x25e43fb800903b6 0x25bc02a82ac8013 0x240118003002a 0x3d540f48c26804b) (w 0xe626f875f02da 0x9b43ea909f0c8d 0xe479f88ed05ba 0x25ac0fd861b01de)))) (q (q (q (w 0x44b9896f12e2 0x1fdc3af8015019a 0x8c0018009004a 0x21bc3fb4009920e) (w 0x1bc2004c0030012 0x562718aa106aa 0x21b43af87b51539 0x39542008e630216)) (q (w 0x2a1c09f84e30902 0xf443638b20804b 0x1344269855d07ba 0x3d201cc22b05f6) (w 0x25fc37f88f50f02 0x2044239801b1bda 0x291c4e48acb1126 0x20144ea80391536))) (q (q (w 0xe944b98fd11002 0x4e4271800112b2 0x5431689790c2e 0x1fda00ac025027e) (w 0x5627180151f0e 0x541b28dcb0fed 0xac4493401589c6 0xe341c3838f1126)) (q (w 0x6e1d28fd1100a 0x2a1c271876500d1 0xf4200ac01512de 0xb140d883dd073a) (w 0x25c42e1861b0b1a 0xa7c68a87590002 0x25641a584e3002a 0x942718f5a804b)))))) (q (q (q (q (q (w 0xc00480150eb2 0x10344e540038046 0x265ac8d950826 0x5620684071395) (w 0x1bdc1ef856b0659 0x967cd85288047 0x9200ac4130029 0x9670d84f10aca)) (q (w 0x210a004c38f0011 0x75c22e80c3103a 0xb4c15c8f712002 0xbf462b8fa1074e) (w 0x206c3f88891115e 0x236c46e88df07c2 0x13cc5c6832d11c6 0x9400980090dfa))) (q (q (w 0x170c00a80311c36 0x114c53f40098cce 0x1d741f240138616 0x3e14694818a802b) (w 0x218443e888b067a 0x3bc0fd861b066e 0x1cc2012c1db01ba 0x1d5464e40319632)) (q (w 0x562c080148073 0x4c3e780090f19 0x1563c289788013 0x1ec2034ca6f12d5) (w 0x1dda03ec1610612 0x1a3c09387ab00c6 0x18e2b2861d00fa 0x3902061c00312d9)))) (q (q (q (w 0x47c0e440cd87de 0x3e1403b847b03f2 0x23b443883d30b3a 0x386c0c88f1f0f9e) (w 0x25642b281db0cce 0x2e040074077887a 0x47c0a681f913fe 0x1a7c1ce89b701e2)) (q (w 0x199c2a7819100ee 0x10f44ac856503b6 0x76c30c800880ef 0xda403b40098aca) (w 0x25641b1800912e2 0x261a5896f087a 0xef4004854f003d 0x264bb800312da))) (q (q (w 0x1e3c550810b0199 0x25b470d8a23120e 0x1de0018009077a 0x13a40ef80c102f1) (w 0x1dc48a8e110216 0x4ca004c3bd0012 0x4bc62d8d29071a 0x37422b83a70742)) (q (w 0x314c3d888811152 0x1594184807d0efe 0x76c16f8e1b0cce 0xd2c2a7801f0c3a) (w 0x329c4718b8c80ef 0x18c0ac8bc30cea 0x76c333877f024e 0x7c16f861d0aca))))) (q (q (q (q (w 0xef42a7834b00ee 0x25dc004800312da 0x77c2a9401f92de 0x40b8896300c7) (w 0x258c1d2870080ef 0x77c07a8d2d11da 0x26ac2b28077023e 0x13a445c878f0ea6)) (q (w 0x644000891104f6 0x1de1de854f12de 0x241c4ac810b00c5 0x1dc1de8a23066a) (w 0xc4b68e1b0012 0x1d4c45c4009803e 0x153c48389790216 0xef470d8a230012))) (q (q (w 0x25dc001896d003e 0x7e015896c8013 0x264ba80090006 0x13943b082390655) (w 0x2124188836c80c7 0x25ac4bb800100c6 0xc4b68e1b0012 0x4a44ec40098722)) (q (w 0x238c4da896e80ef 0x3a844038bdb16ca 0x153c6b5407d8186 0x26ac1c789290183) (w 0x400189a9056e 0x3cc20040cd8012 0x1d3434182910e12 0x157c2b1874f18f2)))) (q (q (q (w 0xe741cf83a30aba 0x240ed80770f7e 0x247a06ec0c30252 0x25e44bb838f0182) (w 0x3e1454040c18012 0xe4152838d0aba 0xe7c1d189d310fa 0x1ec43dd83df073a)) (q (w 0x2471880dd00ee 0xe60ed80c30252 0x1e647288b4b0535 0x25f44c380391f76) (w 0x2406680c1130a 0xe64ac839100fa 0x25ac00483551dcd 0xd8c37640398072))) (q (q (w 0xe600483550072 0xe403bc0210185 0xe43af87f68073 0x28ac20040398012) (w 0x139469085330626 0x30621e895880fb 0x25ba066c34b0186 0x25dc4b580dd961a)) (q (w 0xab44b740ef9c36 0x55401c81b5019a 0x1606180050012 0x336200895319d5) (w 0x3c64bc8dfb12e1 0x30c07883b712b1 0xe400481b5000a 0x1f2002c34b02aa))))))) (q (q (q (q (q (q (w 0x1d7c463407d83c6 0x25c448f80090c96 0x1dac323836e81e3 0x7ec30d80250a9e) (w 0x243af80f1123e 0xe3c2b281db0696 0x963fb80c30072 0x25bc31686e90655)) (q (w 0x243af80dd0a12 0x3b9a012c025091e 0xe6316896f0eca 0x964b580250fed) (w 0x15ac33883df0061 0x30c01080248063 0x963b2807c8043 0x1fda010c02112f1))) (q (q (w 0x5240988401140a 0x1401087590772 0x1603b896b0012 0x241a001c00300a9) (w 0x1340044021800a 0x249a026c0051446 0xe3c61c87250a9e 0x25e41d28b210dea)) (q (w 0x1d7c026822b05f6 0x153c00d40558012 0x1544bc85cb0152 0xc1a580090ebe) (w 0x2562001c977009a 0xc010875f00d2 0xe1c889770012 0x1fdc4ac87031179)))) (q (q (q (w 0xd2c483897106ca 0xc3ac8d150dde 0x1340028a230012 0x27ec010400392d6) (w 0x25ac001896f0012 0x1504044400380ee 0x147c549400589b2 0x158c21685a08013)) (q (w 0x5600a89588037 0x31aa00dc01b1501 0xa3a010cdb104a2 0x119447e90c7030a) (w 0x1d7c10a404d8142 0x28bc16440558006 0x60c72640698006 0x88203bc0a50006))) (q (q (w 0x1d7c4a6407d8006 0x226001848f1442 0x15944ba81cf12e5 0xc27480a68143) (w 0x22400080a112b2 0x3b044bc407d80fa 0x25b403e84e9145e 0x1dc102407d8006)) (q (w 0x36c46358a03021e 0x25bc27385410042 0x1a40018a7300fa 0xd3a010c90712ee) (w 0xaaa034c00306d6 0x1a203bc97509b6 0x4641dd407d89b6 0x296000824a8143))))) (q (q (q (q (w 0xad2016c02d1e71 0x11c4ac811f074a 0x25d44b982df07c6 0x40c052800112f2) (w 0x11e0ed800309b6 0x84023802d12dd 0xed2016c07d12ee 0x2d0427e87b90a42)) (q (w 0x91a023c1db0252 0x129c183407d8006 0x25cc060896e814b 0x1f4054c001014f) (w 0xc44016896d0042 0x71c05340c192ee 0xc44000875f0c5a 0x21c401a40c38006))) (q (q (w 0x29ec4ba80130f9e 0x5bc12481db123e 0x10f42b2800112b2 0x25bc00089730006) (w 0x8406080c30622 0x4e4bb802d12da 0xc1b583691705 0x1ed432b8a1a806b)) (q (w 0xe7443a874b2192 0x247c0e98753056a 0x25e44ba8753047a 0xc01a8a3f0252) (w 0x25e412c8958806b 0xc444b740c18006 0x30c01a89728187 0x97201ac0010182)))) (q (q (q (w 0xd2060c00306d6 0x25b44bb80210026 0x199c1814013805a 0xb636e82648043) (w 0x191201ac0030141 0x2e418a40a18812 0x8448940c38006 0x2a5206ec9051222)) (q (w 0x120414c82010476 0xd43888add0006 0xd64b6801309b6 0xc316802d0185) (w 0x33c436a80cc805b 0x250c01682411492 0xa32016c0030eb2 0xdac1b48069034a))) (q (q (w 0x42fc1bc40c38006 0x2e40018907145e 0xc709848f0322 0x150c14c40cd98fa) (w 0x253448340f18006 0xc066896f0eca 0x3cc451803881e7 0xe9401a80130186)) (q (w 0x13940538a228073 0xd4000848f0072 0x3ce06680128073 0x25bc53d8e4f01b9) (w 0x30c01a800101e6 0xc01c80130dee 0x238c7e9897481bb 0x4a4115833f17b6)))))) (q (q (q (q (q (w 0xe9400089730026 0x30c01a803901ba 0x28bc126808c8073 0xc247890714e6) (w 0xc0fa40dd8026 0x123c51180dc81e7 0x1c440168adc81bb 0xb601c89790026)) (q (w 0x329a07ac2090011 0x38fc07a8bfb0412 0xb7c63f82b50746 0x389c1c58a7b12ea) (w 0x4a4000801303b6 0xd406180dd005a 0xd64ea8fae805b 0x25e44b78e4715b9))) (q (q (w 0xe40098711005a 0xb64ac800112e6 0x29140a3820f001d 0xc0b781990772) (w 0x2d5c05290c68073 0x18b41418e03020e 0xb40b7819904e2 0xe7419d40a58006)) (q (w 0x44b989790916 0x25d416f80030092 0x2940b7819904e2 0xc016807d0026) (w 0x5bc0cc82710072 0x25ac009c003005a 0xe60ea8928805b 0xbb2010c61d0041)))) (q (q (q (w 0x199c010822b0c3a 0x29618f8e1a80fb 0xc13286dd0629 0x1af46278ddc8187) (w 0x5dc36c81dd08b6 0xb8a06ec0030a36 0x32fc11b805f0cce 0x3b543e68b8b0fda)) (q (w 0x3d3c6a58d751afa 0xa1c1bb892d0752 0xc14a851b0a32 0x168c2b080a081ff) (w 0xc82050cd4b0b3a 0xc52389dd164a 0xdc422c88d88207 0x2cfc6cc8e6b1a46))) (q (q (w 0x204c400887311b6 0x331c66485670206 0x76c1d2838b072a 0x40e00186f7034a) (w 0x42e00181e10699 0x235447180a10e2d 0x1bdc1ca805110fa 0xe5407c405183b6)) (q (w 0x1eec3bc80fb0716 0x76c43e89331036 0x38d42808bae8143 0x2ce449980171a0e) (w 0x3a6c0b38121024a 0x2eba00bc51d03b6 0x1eec40c887d1a0e 0x5e0ed80170f72))))) (q (q (q (q (w 0xb46fd80a512f1 0x28bc3168a7d12da 0x3e648389590006 0x7ac6f28229001d) (w 0x25d2087c00301c6 0x7fc0c040f981f2 0x31600980c4822b 0x1b4a028c51b00a1)) (q (w 0xe542fc83a70f46 0x331c77680df01c2 0x1bdc2b281a3032e 0x386001847503b6) (w 0xc3c28d810312f1 0xc016862d06d6 0x2f241918c8c8207 0x99417783c50dba))) (q (q (w 0x114406981ad060e 0x5043ac8d9912da 0x44b989790142 0x14428d81db0c5a) (w 0xc2e5802d0206 0x25d44ac80f9018a 0x3162718de680a3 0x34e00180130229)) (q (w 0x386c4b68253120d 0xe9411580c681f3 0xb7c1e1881112e6 0x41d280f914f6) (w 0x3e601680510d26 0x241c51786ab12f1 0x25dc70d896d01f2 0x241a07cc003005a)))) (q (q (q (w 0x1d9c052896d042a 0xc34985930e56 0x17bc52381008207 0x18fc43986691502) (w 0x37741d1839f0c6e 0x116c35e8dd10b46 0xf2080c51b072a 0xf60f9887d0fba)) (q (w 0x146c22d81010b46 0x34a080c61d05be 0xc0d2836b06d2 0x4560ba826e81a7) (w 0xc071810111da 0xc5178397123e 0x2f82080c00112e6 0xa4c0bf80b500b2))) (q (q (w 0xf406e41198006 0x1a4c05a88ed0b46 0x1b8c08a82df0a36 0x247c70081df0232) (w 0x28bc0808979072e 0x146c16f87110206 0x1a4c53d89730456 0x34c48380030002)) (q (w 0xb6016805101f2 0x247c00180e30229 0x7740ea8a2f11da 0x6ea016c003005a) (w 0xf62c681931d26 0xb64ac802d120d 0xb7c01086cb14c5 0x76c4bc80b58456))))))))) (q (q (q (q (q (q (q (q (w 0x25dc3a9823481bb 0x34c4b5805701ba 0x376028802d0026 0xb04699877901f5) (w 0x76c40988010f66 0x1741ba878281f3 0xf34554881f1052 0x34941c580ed01be)) (q (w 0x15bc07c8a4709ee 0x2cc68385a308a6 0x146c0a083950142 0x76c05a822b05be) (w 0x2ce2c683248143 0x34c4b580a101b9 0x4c01680510b96 0xb64ac800112e6))) (q (q (w 0x5a2028c00302b9 0xc06b40a18006 0x376001817681af 0x2e207cc0030301) (w 0xc07e40b98006 0x3f6001810481f7 0x45a080c0030219 0xc0cc41038006)) (q (w 0x436001819e820b 0x41a08ac003036d 0xc5ab41078006 0x46600181bc822f) (w 0x71a08dc0030275 0xc0e841318006 0x4ee00181d88267 0x8020a2c00303e1)))) (q (q (q (w 0xc29f41478006 0x54e00182068293 0x8320acc0030371 0xc107415d8006) (w 0x206001808082c3 0x86a0b3c0030429 0xc07b41698006 0x5b6001822481ef)) (q (w 0x9020b8c0031731 0xc12141758006 0x256001809482ef 0x8420bcc00304b5) (w 0xc53e417f8006 0x60e00182628303 0x2bba0c2c0031c01 0xc727418b8006))) (q (q (w 0x64e001827c831b 0xa02088c0030221 0xc14141958006 0x5be001816e832f) (w 0x28ba05dc0030175 0xc14941998006 0x38e00180e2833f 0x27a0d2c00314e5)) (q (w 0xc134409f8006 0x6d60018306835b 0xdaa0dbc0030631 0xc19d41b98006) (w 0x12e001804a8377 0x1220c4c0030311 0xc1af40498006 0x55e0018156837b))))) (q (q (q (q (w 0xaba0e0c0030711 0xc4a641c78006 0x73e00182768393 0xc120e8c00307ad) (w 0xc0c741d38006 0x7560018202831f 0xfc20b5c00302d5 0xc01741d98006)) (q (w 0x79600183aa805f 0x44a043c003010d 0xc03d41138006 0xe00181ae80f7) (w 0x25ba060c7650181 0x66442241af805a 0x241c0d7802d144a 0x15b455441eb92ea))) (q (q (w 0x3b406f90db1386 0xf7c1f08a4716ca 0x28c440088072216 0x7c61158129067e) (w 0x7a0face5f035d 0x72c04b41f98026 0xf84400910b148e 0x25e0948a31067e)) (q (w 0x25a060c0c1035d 0x25b423a80310456 0x7ac00985cb12d6 0x44b986f7074a) (w 0xc60fa81f90182 0x8c4047914310bd 0x3063428174812f 0x3040da8fdf0185)))) (q (q (q (w 0x247c2c0801305ae 0x25e4009896b01d2 0xc4316876512da 0xc60d781eb03ea) (w 0x25d2034c4df00d1 0x3e92018c9590062 0x1a40d740c38372 0x5d607981ae80d3)) (q (w 0x84122815b208d 0x8ac333861d016a 0x1a40188973074a 0xd2034c00102ea) (w 0x3a05acac10652 0x1f410e415b8206 0x841a5407d8026 0x34c03e80570dee))) (q (q (w 0x57a034c03100d2 0x2b34047877700be 0x275413a8ccf072a 0x204440a82310466) (w 0xe2c17083c315ea 0xf7c5a6405f83ae 0x11d470d808f012e 0xd6c42f407d8252)) (q (w 0x34fc03e8c950b9a 0x11d470d8949072a 0x75c1cf83a30252 0x6e438981ae80fb) (w 0x156a047c06906d2 0x9c51d80110352 0x25e2008c28b007a 0x137c014402780d2)))))) (q (q (q (q (q (w 0x4c008803f0eb6 0x13c3ad84df0002 0x15e401f80310d26 0x9c0d782730016) (w 0x34fc699827e8023 0xe543d8884b0782 0x16ec332850d006a 0x78c1ce8f7f1c92)) (q (w 0x7c44a4891f11da 0x25b409480e9178a 0x25ac115858105be 0x29ec02780690b96) (w 0x1d6c14589770d26 0x23c000801102ea 0x6bc01380130062 0x25640008973005a))) (q (q (w 0x1946ab8c6e8023 0x41c1d781b68027 0x36406b40278022 0x382014c1050346) (w 0x46c701402d8a36 0x2fa008c011004e 0x26c03681c3030e 0x25c2013c1e1029e)) (q (w 0x20400740318022 0x62405040358306 0x3f408b403d95ce 0xd8c0ec803d001e) (w 0x16c04c403d820a 0x59202dc0af015a 0x1ec42d083c30156 0xe944668d0b1022)))) (q (q (q (w 0xb44150406583b6 0x76c6cc8a0110e6 0xf0c6918f9880d3 0x206c5ed8a0f180e) (w 0x21c449980df024a 0x28c66c806510fa 0x1960ed83a50b3a 0x20dc1f38c010c41)) (q (w 0x1a422c8d7505b2 0x332437b83950716 0x1942b383a503b6 0x5dc08c800e80cb) (w 0x1b628d8cc680d3 0x206007818901f1 0x202047c1830316 0x6044834081835a))) (q (q (w 0xe94036409786aa 0x1bc40ed873d12ee 0x1b604b83550372 0x2660dc81d900d1) (w 0x1b604c806d12b1 0x2a046988aed0089 0x1162e186f7064e 0x19447680270101)) (q (w 0x51c1c58395008a 0x44bb89730a36 0xc42ae81b90d26 0x1b42b085670e7a) (w 0xd540dc86f1012e 0x35a013c09912b2 0x69c1ce8161035a 0x41a022c1050dee))))) (q (q (q (q (w 0x55c7018065a18e 0x25b2036c1150236 0x4452013cadd004e 0x146c09e40978022) (w 0x25dc00080310e7a 0x9c3b381b90dde 0x23a013c96f0e56 0x25cc1d281c5029e)) (q (w 0x136c000895900ee 0xf40dc896d0062 0x12a01ec02712da 0x2cfa025c4e301c6) (w 0x21e446f812101fe 0x145c40d8bdb0f76 0xa7444b88951126 0x146413c87e11056))) (q (q (w 0xbcc11881910a1a 0x76c66486190cce 0xfa42644077874a 0x78404d908d0122) (w 0x1dc051855d029e 0xdc4b588ed00e6 0xbcc11182f103b6 0xe944ba86190cce)) (q (w 0x5dc040804b120e 0x1cac01e80310132 0x6e4013896d05aa 0x25cc4b6809912b2) (w 0x4fc09b404b8002 0xf5445480bd11da 0x1de33386190286 0x1dc00781011d69)))) (q (q (q (w 0x4e42718031074a 0x6e44b68181039e 0x63c863800280ef 0x25d4483807712b2) (w 0x9c4b681b905aa 0x5a001c00112e6 0x19200bc3a505e2 0x5c4ac818f02a2)) (q (w 0x199c03c85610ace 0x25cc249891f0c32 0x25d40aa896b0686 0x40dc82d503b6) (w 0x25b401e80310006 0xe4b7804b004e 0x136c082802f07b5 0xf741a4833e802f))) (q (q (w 0x8ac26884cf023e 0x304c6ef8b00804f 0x45c4ac402f874a 0x23b416e81dd005e) (w 0x25c430d80e3021e 0x15409c8add0022 0x56448384e30332 0xc000897312ea)) (q (w 0x77c062402f8022 0x3194127403d81c6 0x5440c98117028a 0x1560cc803c8097) (w 0x2cdc0a781ad01b9 0xbc4b7406589aa 0x243c16d8910805f 0x402a80778022))))))) (q (q (q (q (q (q (w 0x19a02ac02f0006 0x99c81080bd0f2a 0x1f4c44088a91aea 0x88c31d80c71f3e) (w 0x7cc0c9839d059e 0x1445dc803702c2 0x5c484811900d2 0x186c3338105001a)) (q (w 0x244448282df0b86 0x1541a3803d121e 0x4401780030002 0xf6008800302b2) (w 0x156333822b05e9 0x1dc033c36d0301 0x1a600886930002 0x1a4c033c00100cd))) (q (q (w 0x1de0088003005e 0x241400680170095 0xd1c01e800100ee 0x564001802f00d2) (w 0xe4b780110006 0x25b2006c1591215 0x8fc04740038006 0x288c155401786c6)) (q (w 0x12d402b897712ea 0xcbc054402f8006 0x702017c02f0006 0xb544bb403d83ca) (w 0x63c065404b8372 0x259400bc105002e 0xbe01781b90096 0xbc4bb82d51305)))) (q (q (q (w 0x6e400184b500ae 0xd540dc86f0805f 0x243c00c89108097 0x1594406804b09d2) (w 0x6600880010006 0x244c7ca87670391 0xbc388872b0032 0xbc0018dbd091e)) (q (w 0xc052896a8033 0x256200cc0190097 0x31f40dc815d020a 0x31f2034c019005e) (w 0x15944ac8049008a 0x38203bc96b0a36 0x1c444ad89630666 0x267c016897e80f3))) (q (q (w 0x6e403b402d8022 0x64034800300ef 0x47c6f04019805e 0x12cc09d817b08e6) (w 0x1a652f8bba805f 0x25dc4ba8089120d 0x2460b781168113 0x26e001832f014d)) (q (w 0x129479b821f0229 0x2564048817915ce 0x25dc4ba80110ebe 0x400c80890136) (w 0x26e06680028113 0x7044268111005d 0x4140248195023a 0x13a40d2815312b2))))) (q (q (q (q (w 0x26c1a389070022 0x22400c80030aca 0x26e6de8958805f 0x4140b7815d18f9) (w 0x224001802f0136 0x21e41c5801a805f 0x23744708b171122 0x186c022851113ce)) (q (w 0x5bc014821d1242 0xb44f0839500d2 0x36f40ed8079072e 0x1bdc00080030aca) (w 0xd1c02480288037 0x6c4b580a512b2 0x64001802b0037 0x55c07c4019805e))) (q (q (w 0x2eb40208b6e8053 0xc2b281db0252 0x24a016c3a50032 0xbe30f82db0072) (w 0x6e40d2819f11d9 0x199c5118f1f120e 0x123c00185650c32 0xb4018834b0032)) (q (w 0x5fc0178030805b 0x1a4c001856512ee 0x4401680010032 0x288c01e8958805b) (w 0x243a017c48f120e 0x256201cc011079e 0x388201ec1a50122 0x6ec1ce8f9f0446)))) (q (q (q (w 0x4140488ae70316 0x159401e89051222 0xbc01c83470002 0x5c4ac402f8d26) (w 0x314a00bc02d0372 0x2b9c33381bb073a 0xb7c4ac809112e6 0xb401781db002e)) (q (w 0x400c80030aca 0x288c0e48906802f 0x5e44ac402d891e 0x36a41c5807e805f) (w 0x18e42b286190046 0x76c4f080e712e6 0x42b280310c72 0x1c443b3802d0dee))) (q (q (w 0x6400b872b0d26 0xac00140178006 0x5c0254019802e 0x6400b800300ee) (w 0xc00b80190036 0xb74009400392de 0x6e41aa86f28027 0x5f44468380802f)) (q (w 0x2a840f3813f02da 0x3cc001401989c2 0xb60718ebe8037 0x15242ab80c90801) (w 0x30c4bb40398636 0x23b41158012807b 0x7a40aa849312e6 0x144b5800106fe)))))) (q (q (q (q (q (w 0x6c01e80390af6 0xba002c00312ee 0xc4bb876309be 0x185c73d4005800a) (w 0x164b680050006 0x15ec1bf81e318f9 0x4092002c0050006 0x144b640138c86)) (q (w 0x17ec63a400592ea 0x27545078839067e 0x22046a389568073 0x170c19380391096) (w 0x1bdc1d281290062 0xf600289fd08ea 0x1062fa85f31461 0x238c7bd8bdb0109))) (q (q (w 0x4c0208e6b086a 0x170c01c88c9072a 0xc437b83a50252 0xf400289fd08ea) (w 0x374151821e8027 0x4405c81ab0226 0x366c7ac40398dbe 0xcfc4008a4721be)) (q (w 0x186c525822b08fa 0xf623a81290b86 0x72c4e08cc51f01 0x204c3bd89d3141e) (w 0x3b406f81271022 0xb741d687c70786 0x10670d86f708ea 0x2fa4699812f0105)))) (q (q (q (w 0x23741c587bb162e 0x386c03489c111c6 0x12e4f98164808b 0x1ddc1e480b11a65) (w 0x11d40938123192a 0x3d2c02e8c9480d3 0x4bc64a404b8096 0x450c0e5885f0f66)) (q (w 0x1a4025856b1ef6 0x11d41d383a12086 0x1470d86f7072a 0x164c077404b8062) (w 0x25ca034c1b900bb 0x25ac00089590026 0xd54098801709ca 0x14034801b0eca))) (q (q (w 0x1d9419540138006 0x2b7200bc01109ca 0x5e0018017004a 0x15a44768b550079) (w 0x2b744fe87c70aba 0x1d94000896b12e6 0x1bdc38880130006 0xe9400281290062)) (q (w 0x12d400b801f0036 0x289a00bc959000a 0x13200dc0030b26 0x684200814d19be) (w 0x36c04886c1035a 0x23b40f182d708da 0xe5c020855d123e 0x1241ca804b008a))))) (q (q (q (q (w 0x1d940bc801b0026 0x5bc156896b1c36 0x25d400280170006 0x4140b08034800b) (w 0x154002401382de 0x444b0899f002f 0x7e00b8c7a8037 0x1a4c0c0836d0031)) (q (w 0xc4b68001000a 0x87200cc9070022 0x30a00bc95b002e 0x1434989770066) (w 0x4400184df0002 0x2dc21580ea804b 0x199c2e18d551136 0xe2c00286390dee))) (q (q (w 0x41ca8973074a 0x137c0dc86f10c2e 0xc44ac80250006 0x2584010899e8067) (w 0x58a010c011000a 0xaec40087d51aa6 0x19bc3368c3b17d2 0x7c5678395012a)) (q (w 0x1c443498003074a 0x1416f838b0c3e 0xf740f98064806b 0x35542bd82cf123a) (w 0xd44b18667072e 0xcc16f80210c72 0xc26f8001000a 0x6600c80250dee)))) (q (q (q (w 0xdb4012809918f9 0x426f8019032e 0x4400286930006 0x187400d401992da) (w 0x44000899f000a 0x8603180028037 0x175c421801d0ed9 0x272422e8ccd1652)) (q (w 0x236c1708aed17b6 0x39ac7ea80b711c6 0x1bdc0018593074a 0x170c33380230c72) (w 0x640028d5507c2 0x3c436f80d6803b 0x8e00184e50172 0x31ec00ec6190039))) (q (q (w 0x31dc012c00512ee 0x840dc80010046 0x1d8419540218062 0x8e008800309ca) (w 0x150c07881e30071 0x4002861f003e 0x255a00fc00309ca 0x95453482191782)) (q (w 0x199c2e1889b0e42 0x400f803392c6 0x25dc01886390dee 0x6400282df0046) (w 0xac00c401f8042 0x379403a8f668043 0x38c0f681d3005a 0xc487802389d6)))))))) (q (q (q (q (q (q (w 0xa015c0110372 0x2442011c1b90046 0x140158023003a 0x2412015c0010042) (w 0x8e00f802b0046 0x31ec00ec01d0009 0x31dc00080210e22 0x843888023012e)) (q (w 0x3f3c7144023803e 0x437401b88dd162e 0x144ab81770102 0x15ac00e83a50dee) (w 0x33c00c89fd0ad2 0xc400e8981187a 0x40028019096a 0x8c4ac86f70372))) (q (q (w 0x247200ec01f0042 0x25c012895b04be 0x40108711003a 0x3dea00ec01f0032) (w 0xaec46d880d019e 0x2b3c1ca866f0cda 0xb7c0194021874a 0x5c70d86390dee)) (q (w 0x1400c801f0c3e 0x84000801d0036 0x386c23a86f70716 0xb7c00d861f002e) (w 0x64002801f003a 0x6402e8002802f 0x452001c01702de 0x3f4c46d89c9226a)))) (q (q (q (w 0x315c1118351073a 0x41433386191136 0x1431c801702de 0x25cc00889710006) (w 0x1d544f240038002 0x158c22a8840800b 0x16c20885da802f 0x13f43d089c903aa)) (q (w 0x67422c887d10e6 0x243cf87c30c86 0x82469f80431502 0xe8c0ed8395077e) (w 0x4a42e1803b002e 0x1f402f400983b6 0xc4bc40198252 0x341c4e288728037))) (q (q (w 0x4a477980d4803b 0x1eec4e98bf6803f 0x4a443e887117b6 0x8e15380e48043) (w 0x845c383930fd1 0x76c00f83a3073e 0x2ebc0118046803f 0x148400f85950ac6)) (q (w 0x7e0ed812901a2 0x21c401083a31de5 0x299a010c1db0b3a 0x13a40bd402381c6) (w 0x960dc896b034a 0x25b435580e315b9 0x138c0bd81b90036 0x2b72015c1b912da))))) (q (q (q (q (w 0x9401580070046 0x74450940078372 0x35a003c0070372 0x1bc007810301f6) (w 0x1e0dc800700ea 0x6e418780291861 0x5ac569400f8022 0x8e2f181bf1ace)) (q (w 0xa3c258868d1529 0x35c0ab86df021a 0x960dc814901f2 0x3a003c007120d) (w 0x3b043a98a33094a 0x3e00d81b912ee 0x4245b684810045 0x8e008800109b6))) (q (q (w 0x25aa014c2e5051d 0x2bac53b400f801e 0x164c388802315ce 0x3c3401240238006) (w 0x2e40dc808f062e 0x247c476801103c2 0x39c1c583970012 0x2f1c0ed802312da)) (q (w 0x2564000897312e2 0x6e400d830f000e 0x25ba004c011001e 0x6c0dc80091976) (w 0x1b7c6e9400992d6 0x2d2c0ab8bf900a2 0x1c946188cb50102 0x1c0c0dc830f02ee)))) (q (q (q (w 0xc92007c0110ea6 0x25dc187800f15d6 0x164c24781b912f2 0x8e001800900ae) (w 0x25d2007c00f0165 0x960dc801b061e 0x1cc043839b0101 0x23b4575814703c2)) (q (w 0x25cc5e386191ba2 0x146c2c9800112e2 0x6c18780090046 0x4400180250372) (w 0x217c63f87c88057 0x11d409480e7025a 0x25cc4b685c30c32 0xac0188639003a))) (q (q (w 0x2428d81db0002 0x31f401280070046 0x267200ec9590046 0x25dc06182d5001e) (w 0x2424781b900ae 0xa2007c003003a 0x1cc029870b026a 0x16ec04f82eb1cce)) (q (w 0x23b40f185811efe 0x25b40748019123e 0x3c543ad804f0c32 0x25e44b7897112e6) (w 0x1c00481b90002 0x3c00e80250d26 0x1e4ac80030022 0x36446281f30229)))))) (q (q (q (q (q (w 0x11d4082861901ae 0x1b400340098c72 0x241c0e38974800f 0x6600d8a23001f) (w 0x7600382dd1789 0x2df2009c3b90025 0x7840b4810b08d6 0x19dc1df819a8047)) (q (w 0x1c0ac812903b6 0x250c01140258022 0x14012805915ba 0x4a4115801d11da) (w 0x5644b8861b12b2 0x6c1a5896f0032 0x4c008800712ea 0x6cc00540058036))) (q (q (w 0x3f643ae87e3042e 0x1d74045400b89ca 0x7a400e88ec8027 0x2c4b681290026) (w 0x13941a5861b0456 0x6c4ba89710032 0x440038959000a 0x25ac00d8005037a)) (q (w 0x2e58a8006800b 0x1c4035815b01ad 0x41b6401382e6 0x1d6c1b68ee68033) (w 0x9600380110002 0x241c0cc80190119 0x1434980070022 0xa60a58bfa8033)))) (q (q (q (w 0x247c2ae801f0041 0x1a4c4bb817f0d9e 0x25cc4b881590252 0x7e00880070002) (w 0x2bc407a81f70051 0xe7c00f8bc71c4e 0x25cc63f8c130746 0xb7c34989710002)) (q (w 0x4a40ed80050036 0x44003801902b2 0x4421980068043 0x6600c896a8053) (w 0x25dc00f88eb12b1 0x6c00c800512de 0xa401089588033 0x2e4048896f000a))) (q (q (w 0x25e200cc01918fa 0x140018693004a 0x123c002c96b0032 0x32bc4e2888e8033) (w 0x389c00b86791502 0xc00380051c36 0x4ac1e48060802f 0x8245f488a7002e)) (q (w 0x7741ca800b0716 0x5e00280071c36 0x3d7c109902101ed 0x204c4ea8a471392) (w 0x8ac09680171022 0x1400384750b86 0x7e12f8004802f 0x3d7c135903d19dd))))) (q (q (q (w 0x2fa440087d5111e 0x2bc40fb81fd0576 0x8ac456866b0cd2 0x1c01486390b86) (w 0x1c16f838b000a 0x25bc0ac89068043 0x59c012c011000e 0x19c00d84b50eb2)) (q (w 0x9a014c011000e 0x1c3a789f1073a 0x12d40148024804f 0xe5c65088fe804b) (w 0x2c4e79021067e 0x2044440854717b6 0x32bc05a8401112e 0x8ac01386650d06))) (q (q (w 0x1400385790b86 0x2ec018834b12b2 0x3c540b782730c2e 0xfc1bf81cd0636) (w 0x15e400081b1073a 0x21bc4bb84df0eb6 0x41b6801b004a 0x1c00d802504e6)) (q (w 0x5040ac400b8022 0x960088005000e 0x23b4009807b0045 0x7c48f8185002e) (w 0xc430d8907001e 0x1a4c005896d12de 0x7c0070036 0x0))))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,231),(1,127),(2,84),(3,40),(4,3732416490909387098231020515418197),(5,215),(6,8412679151501206798377),(7,1085490662411264024),(8,229),(10,1148550411231404086),(12,213),(13,254),(14,468395253645361169),(16,4612194981816908308535),(18,563006584780152857),(23,17181638710),(24,100),(36,1499169),(43,14362312789),(78,596752993067486653897050923153),(96,9445881516150320627869),(116,391859900516638745),(121,1843224),(131,12752183446),(152,17181769911),(153,17114259609),(184,17114013750),(198,1843353),(203,15571026103),(204,1515673),(355,9408924968811823866001),(363,9445818456959444689053),(419,12415582232),(438,1080992019110461481),(585,85772108210197),(963,309510702520422038815782387732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2753221 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x15c007802512dd 0x44b980050016 0x1bbc0b884ec801f 0x6c3ac800b068e) (w 0xba009c019001e 0x2c009815509da 0x64007801b0eb2 0x258409989a4801f)) (q (w 0x32009c0030022 0x25d2006c0070022 0x256200bc0310042 0x5c00989750012) (w 0x6644b6896f0a36 0x14007800b00ae 0x3400b89588013 0x25bc002800b00ae))) (q (q (w 0x2c00484ed032e 0x1c000800f06da 0x44b980110032 0x36005896c8013) (w 0x272007c18d0011 0xb1c2c080c105ae 0x247c47681ef08da 0x3cc09480e9003a)) (q (w 0x8ac004876512f2 0x1400680310c36 0x32001c0070006 0xc400580570042) (w 0x25cc0018975000a 0x3cc00440038002 0x25641dc81068027 0x5e001801b023e)))) (q (q (w 0x5600480030029 0x5448f84930f0d 0x6c00b89590092 0x2c02b800f0026) (w 0x14006800308ea 0x1d6c0988958800b 0x4002836d0036 0x4400380030012)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h32 h36 h44 h58 h59 h64 h79 h100 h122 h123 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have good : Claims4 f s2753221 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R u1 Z3 1),(R u1 Z3 1)⟩,Z903,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2618 u59 59)⟩,⟨⟨(R Z271 u5 5),Z3775,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1040,(R u121 Z2093 121),Z2839⟩,⟨⟨Z491,Z3922,Z491,Z491⟩,(R u57 Z1248 57),(R u101 Z2313 101),(R u57 Z3124 57)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4117,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R u85 Z1490 85),(R u79 Z2418 79),Z3333⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z934 u81 81),(R u101 Z1938 101),(R (R Z2672 u36 36) u60 60)⟩,⟨⟨(R u79 Z335 79),Z3820,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1106 85),Z2152,(R Z2880 u64 64)⟩,⟨⟨Z515,Z3950,Z515,Z515⟩,Z1317,Z2344,(R Z3205 u122 122)⟩,⟨⟨Z715,Z4144,Z715,Z715⟩,(R u32 Z1557 32),(R (R Z2460 u44 44) u64 64),Z3399⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3680,(R u1 Z103 1),(R u1 Z103 1)⟩,Z971,(R u101 Z1988 101),Z2768⟩,⟨⟨Z405,Z3854,Z405,Z405⟩,(R u85 Z1166 85),Z2198,Z2908⟩,⟨⟨Z546,Z4032,Z546,Z546⟩,Z1368,Z2367,Z3246⟩,⟨(R u79 Z771 79),(R u32 (R u30 Z1609 30) 32),Z2488,Z3446⟩⟩,⟨⟨⟨Z153,Z3724,Z153,Z153⟩,Z1008,Z2045,(R Z2803 u117 117)⟩,⟨⟨Z466,Z3885,Z466,Z466⟩,(R u32 Z1202 32),Z2256,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4057,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1428,Z2385,(R u124 Z3302 124)⟩,⟨(R u79 Z805 79),Z1785,Z2580,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R u65 Z19 65),(R u65 Z19 65)⟩,Z921,(R u37 Z1908 37),Z2636⟩,⟨⟨Z288,Z3782,Z288,Z288⟩,(R u85 Z1060 85),(R u121 Z2106 121),Z2850⟩,⟨⟨Z497,Z3929,Z497,Z497⟩,(R u121 Z1268 121),(R u101 Z2322 101),(R u121 Z3143 121)⟩,⟨⟨Z650,Z4124,Z650,Z650⟩,(R u32 (R u30 Z1503 30) 32),Z2425,Z3339⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R u65 Z66 65),(R u65 Z66 65)⟩,Z944,Z1958,(R u124 Z2678 124)⟩,⟨⟨(R Z349 u69 69),Z3826,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1128 u94 94),Z2161,(R Z2885 u64 64)⟩,⟨⟨Z522,Z3954,Z522,Z522⟩,(R Z1338 u122 122),Z2350,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R Z722 u94 94),Z4152,(R Z722 u94 94),(R Z722 u94 94)⟩,Z1566,Z2467,Z3417⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3696,(R u65 Z117 65),(R u65 Z117 65)⟩,Z981,(R u101 Z1998 101),(R Z2778 u53 53)⟩,⟨⟨(R u65 Z434 65),Z3873,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1171 85),Z2207,(R u57 Z2924 57)⟩,⟨⟨(R u79 Z551 79),Z4039,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1373,Z2371,(R Z3258 u123 123)⟩,⟨(R u79 Z775 79),Z1732,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3496⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3749,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1013 u28 28),Z2052,Z2812⟩,⟨⟨Z472,Z3900,Z472,Z472⟩,Z1218,(R u124 Z2265 124),(R u124 Z3098 124)⟩,⟨⟨Z594,Z4064,Z594,Z594⟩,(R u124 Z1435 124),Z2394,Z3317⟩,⟨(R u79 Z812 79),Z1809,(R Z2589 u122 122),Z3525⟩⟩⟩,⟨⟨⟨⟨Z35,Z3614,Z35,Z35⟩,Z925,(R u37 Z1912 37),(R Z2644 u123 123)⟩,⟨⟨(R Z296 u69 69),Z3787,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1076,Z2126,(R Z2856 u117 117)⟩,⟨⟨Z501,Z3933,Z501,Z501⟩,(R u121 Z1280 121),Z2332,Z3158⟩,⟨⟨Z671,Z4131,Z671,Z671⟩,(R u32 (R u30 Z1513 30) 32),Z2429,Z3351⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,(R u65 Z70 65),(R u65 Z70 65)⟩,Z954,(R u37 Z1969 37),(R u124 Z2688 124)⟩,⟨⟨Z384,Z3830,Z384,Z384⟩,(R u21 Z1133 21),(R Z2168 u122 122),Z2894⟩,⟨⟨(R Z534 u15 15),Z4017,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1352,Z2355,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u79 Z755 79),Z4167,(R u79 Z755 79),(R u79 Z755 79)⟩,Z1592,Z2479,Z3432⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3712,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z988 u81 81),Z2011,Z2793⟩,⟨⟨(R u65 Z446 65),Z3877,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1190 32),(R Z2219 u123 123),(R u57 Z2928 57)⟩,⟨⟨(R u79 Z557 79),Z4043,(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1389 u123 123),Z2375,(R Z3263 u123 123)⟩,⟨(R u32 Z789 32),Z1756,Z2557,Z3506⟩⟩,⟨⟨⟨Z178,Z3758,Z178,Z178⟩,Z1017,(R Z2060 u100 100),Z2823⟩,⟨⟨Z477,Z3908,Z477,Z477⟩,Z1227,(R u37 Z2278 37),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z606,(R (R Z4106 u36 36) u100 100),Z606,Z606⟩,Z1447,Z2409,Z3321⟩,⟨Z821,(R (R Z1814 u97 97) u100 100),Z2594,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3618,(R u1 Z43 1),(R u1 Z43 1)⟩,Z929,(R u101 Z1934 101),Z2648⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3795,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u30 (R u21 Z1081 21) 30),(R (R Z2141 u44 44) u58 58),Z2863⟩,⟨⟨Z505,Z3943,Z505,Z505⟩,(R u30 Z1294 30),Z2340,Z3186⟩,⟨⟨Z698,Z4137,Z698,Z698⟩,(R u30 Z1519 30),(R (R Z2456 u44 44) u64 64),Z3359⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3665,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z962 u17 17),Z1983,Z2764⟩,⟨⟨Z401,Z3835,Z401,Z401⟩,(R u21 Z1144 21),(R (R Z2193 u44 44) u59 59),Z2899⟩,⟨⟨Z542,Z4024,Z542,Z542⟩,(R (R Z1363 u28 28) u59 59),Z2361,(R Z3237 u59 59)⟩,⟨(R u79 Z760 79),(R u79 Z1598 79),Z2484,Z3437⟩⟩,⟨⟨⟨Z141,Z3718,Z141,Z141⟩,Z995,Z2026,Z2797⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,(R u32 Z1196 32),Z2250,(R u121 Z2941 121)⟩,⟨⟨Z567,(R (R Z4053 u36 36) u100 100),Z567,Z567⟩,(R Z1393 u123 123),Z2379,(R u124 Z3295 124)⟩,⟨Z795,(R (R Z1761 u97 97) u100 100),(R Z2565 u58 58),Z3512⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3762,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1036,(R u57 Z2074 57),(R Z2830 u53 53)⟩,⟨⟨Z484,Z3914,Z484,Z484⟩,Z1235,(R u101 Z2304 101),(R u57 Z3111 57)⟩,⟨⟨Z614,(R (R Z4113 u36 36) u100 100),Z614,Z614⟩,(R u21 Z1458 21),Z2414,Z3326⟩,⟨Z897,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2606,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z904 u17 17),Z1905,(R Z2619 u59 59)⟩,⟨⟨Z284,Z3776,Z284,Z284⟩,Z1041,(R u121 Z2096 121),Z2840⟩,⟨⟨Z492,Z3923,Z492,Z492⟩,(R u57 Z1251 57),(R u101 Z2316 101),(R u121 Z3132 121)⟩,⟨⟨(R u79 Z645 79),Z4120,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u85 Z1493 85),Z2420,Z3334⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R u65 Z63 65),(R u65 Z63 65)⟩,Z936,(R u101 Z1939 101),Z2674⟩,⟨⟨(R u79 Z343 79),Z3823,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1108 85),Z2154,(R Z2881 u64 64)⟩,⟨⟨Z516,Z3951,Z516,Z516⟩,Z1328,Z2345,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R Z718 u94 94),Z4146,(R Z718 u94 94),(R Z718 u94 94)⟩,(R u32 Z1558 32),(R (R Z2461 u44 44) u64 64),Z3403⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3690,(R u1 Z104 1),(R u1 Z104 1)⟩,Z972,(R u101 Z1995 101),Z2770⟩,⟨⟨(R u1 Z408 1),Z3861,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1167 85),Z2200,Z2910⟩,⟨⟨Z547,Z4033,Z547,Z547⟩,Z1369,Z2368,Z3251⟩,⟨(R u79 Z772 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u57 Z2490 57),Z3488⟩⟩,⟨⟨⟨Z155,Z3743,Z155,Z155⟩,(R Z1010 u28 28),Z2046,(R Z2804 u117 117)⟩,⟨⟨Z469,Z3886,Z469,Z469⟩,Z1205,(R u124 Z2259 124),(R u124 Z3095 124)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4058,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u124 Z1429 124),Z2387,Z3304⟩,⟨(R u79 Z807 79),(R (R Z1787 u33 33) u36 36),Z2583,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3602,(R u65 Z21 65),(R u65 Z21 65)⟩,Z922,(R u37 Z1909 37),Z2639⟩,⟨⟨Z289,Z3783,Z289,Z289⟩,(R u85 Z1062 85),(R u121 Z2109 121),Z2851⟩,⟨⟨Z498,Z3930,Z498,Z498⟩,(R u121 Z1271 121),Z2325,(R u121 Z3144 121)⟩,⟨⟨Z651,Z4125,Z651,Z651⟩,(R u32 (R u30 Z1504 30) 32),(R u79 Z2426 79),Z3340⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,(R u65 Z67 65),(R u65 Z67 65)⟩,Z945,(R u37 Z1959 37),(R u124 Z2682 124)⟩,⟨⟨Z372,Z3827,Z372,Z372⟩,Z1129,(R Z2164 u122 122),Z2886⟩,⟨⟨Z528,Z3957,Z528,Z528⟩,(R (R Z1339 u94 94) u122 122),Z2352,Z3211⟩,⟨⟨(R Z723 u94 94),Z4153,(R Z723 u94 94),(R Z723 u94 94)⟩,Z1571,Z2471,Z3424⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3707,(R u65 Z118 65),(R u65 Z118 65)⟩,Z982,(R u101 Z1999 101),Z2790⟩,⟨⟨(R u65 Z437 65),Z3874,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1182,Z2211,(R u57 Z2925 57)⟩,⟨⟨Z554,Z4040,Z554,Z554⟩,Z1375,Z2372,(R Z3259 u123 123)⟩,⟨(R u79 Z776 79),(R (R Z1734 u33 33) u36 36),Z2541,Z3500⟩⟩,⟨⟨⟨Z172,Z3752,Z172,Z172⟩,(R Z1014 u28 28),Z2053,Z2813⟩,⟨⟨Z473,Z3902,Z473,Z473⟩,Z1220,(R u124 Z2268 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z597,(R (R Z4103 u36 36) u100 100),Z597,Z597⟩,(R u124 Z1436 124),Z2399,Z3318⟩,⟨Z814,Z1810,(R Z2591 u122 122),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3615,(R u1 Z37 1),(R u1 Z37 1)⟩,Z926,(R u37 Z1913 37),(R Z2645 u123 123)⟩,⟨⟨(R Z298 u69 69),Z3789,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1077 21),Z2135,Z2859⟩,⟨⟨Z502,Z3936,Z502,Z502⟩,(R Z1282 u81 81),Z2333,(R u30 Z3168 30)⟩,⟨⟨(R u30 Z683 30),Z4132,(R u30 Z683 30),(R u30 Z683 30)⟩,(R u32 (R u30 Z1514 30) 32),Z2435,Z3352⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R u65 Z71 65),(R u65 Z71 65)⟩,Z956,(R u37 Z1970 37),(R u124 Z2691 124)⟩,⟨⟨Z387,Z3831,Z387,Z387⟩,(R u21 Z1140 21),(R Z2169 u122 122),Z2896⟩,⟨⟨(R Z538 u15 15),Z4018,(R Z538 u15 15),(R Z538 u15 15)⟩,Z1353,Z2356,(R (R Z3233 u59 59) u64 64)⟩,⟨(R u79 Z756 79),(R u79 Z1595 79),Z2480,Z3433⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3713,(R u65 Z129 65),(R u65 Z129 65)⟩,Z989,Z2019,Z2794⟩,⟨⟨(R u65 Z449 65),Z3878,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1191 32),(R Z2220 u123 123),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z558,Z4046,Z558,Z558⟩,(R Z1390 u123 123),Z2376,(R u124 Z3291 124)⟩,⟨Z790,Z1757,Z2560,Z3508⟩⟩,⟨⟨⟨Z179,Z3759,Z179,Z179⟩,Z1020,Z2064,Z2824⟩,⟨⟨Z478,Z3909,Z478,Z478⟩,(R Z1230 u96 96),(R u37 Z2281 37),(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨Z611,(R (R Z4107 u36 36) u100 100),Z611,Z611⟩,(R u30 (R u21 Z1449 21) 30),Z2411,Z3322⟩,⟨Z883,(R u37 Z1873 37),Z2600,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3619,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z930 u81 81),(R u101 Z1935 101),Z2651⟩,⟨⟨(R u79 Z331 79),Z3810,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1083 21),(R (R Z2143 u44 44) u58 58),Z2869⟩,⟨⟨Z506,Z3944,Z506,Z506⟩,(R u30 Z1305 30),Z2341,Z3187⟩,⟨⟨Z699,Z4139,Z699,Z699⟩,(R u30 Z1525 30),(R Z2457 u44 44),Z3378⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3666,(R u1 Z91 1),(R u1 Z91 1)⟩,Z967,(R u101 Z1985 101),Z2765⟩,⟨⟨Z402,Z3837,Z402,Z402⟩,(R u85 Z1156 85),(R (R Z2194 u44 44) u59 59),Z2900⟩,⟨⟨(R u79 Z543 79),Z4025,(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R Z1364 u28 28) u59 59),Z2362,Z3239⟩,⟨(R u79 Z761 79),(R u79 Z1599 79),Z2485,Z3439⟩⟩,⟨⟨⟨Z146,Z3719,Z146,Z146⟩,Z996,Z2031,Z2798⟩,⟨⟨Z460,Z3882,Z460,Z460⟩,(R u32 Z1197 32),(R u124 Z2252 124),(R u121 Z2942 121)⟩,⟨⟨Z570,Z4054,Z570,Z570⟩,Z1422,Z2380,(R u124 Z3296 124)⟩,⟨(R u32 Z796 32),(R (R Z1762 u97 97) u100 100),(R Z2566 u58 58),Z3514⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3763,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1037,(R u57 Z2076 57),(R Z2832 u53 53)⟩,⟨⟨Z486,Z3916,Z486,Z486⟩,(R u57 Z1239 57),(R u101 Z2307 101),(R u57 Z3112 57)⟩,⟨⟨Z615,Z4114,Z615,Z615⟩,(R u85 Z1484 85),(R u79 Z2415 79),Z3327⟩,⟨Z898,(R u101 Z1889 101),Z2613,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3577,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z906 u17 17),(R u37 Z1906 37),Z2626⟩,⟨⟨Z285,Z3778,Z285,Z285⟩,(R u21 Z1044 21),(R u121 Z2100 121),Z2841⟩,⟨⟨Z495,Z3924,Z495,Z495⟩,(R Z1256 u17 17),(R u101 Z2317 101),(R u121 Z3137 121)⟩,⟨⟨(R u79 Z647 79),Z4122,(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z1496 u94 94),(R u79 Z2421 79),Z3335⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,(R u65 Z64 65),(R u65 Z64 65)⟩,Z941,(R u101 Z1941 101),(R u124 Z2675 124)⟩,⟨⟨(R u79 Z344 79),Z3824,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1109 85),Z2156,(R Z2883 u64 64)⟩,⟨⟨Z520,Z3952,Z520,Z520⟩,(R (R Z1336 u94 94) u122 122),Z2346,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R Z720 u94 94),Z4147,(R Z720 u94 94),(R Z720 u94 94)⟩,(R u32 Z1560 32),Z2462,Z3410⟩⟩,⟨⟨⟨Z113,Z3691,Z113,Z113⟩,Z979,(R u101 Z1996 101),(R Z2776 u53 53)⟩,⟨⟨(R u1 Z421 1),Z3866,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1168 85),Z2201,Z2911⟩,⟨⟨Z548,Z4034,Z548,Z548⟩,Z1370,Z2369,Z3252⟩,⟨(R u79 Z773 79),Z1712,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3491⟩⟩,⟨⟨⟨Z158,Z3746,Z158,Z158⟩,(R Z1011 u28 28),Z2047,Z2806⟩,⟨⟨Z470,Z3895,Z470,Z470⟩,Z1214,(R u124 Z2261 124),(R u124 Z3096 124)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4061,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u124 Z1430 124),Z2388,(R u124 Z3307 124)⟩,⟨(R u79 Z808 79),(R (R Z1788 u33 33) u36 36),Z2586,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3608,(R u65 Z25 65),(R u65 Z25 65)⟩,Z923,(R u37 Z1910 37),(R Z2641 u123 123)⟩,⟨⟨Z290,Z3784,Z290,Z290⟩,(R u85 Z1066 85),(R Z2112 u97 97),Z2852⟩,⟨⟨Z499,Z3931,Z499,Z499⟩,(R u121 Z1274 121),Z2329,(R u121 Z3150 121)⟩,⟨⟨(R u79 Z656 79),Z4126,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u32 (R u30 Z1511 30) 32),(R u79 Z2427 79),Z3341⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3645,(R u65 Z68 65),(R u65 Z68 65)⟩,Z946,(R u37 Z1960 37),(R u124 Z2684 124)⟩,⟨⟨Z377,Z3828,Z377,Z377⟩,(R u21 Z1130 21),(R Z2166 u122 122),Z2887⟩,⟨⟨Z532,Z3959,Z532,Z532⟩,(R (R Z1340 u94 94) u122 122),Z2353,Z3227⟩,⟨⟨(R u79 Z753 79),Z4163,(R u79 Z753 79),(R u79 Z753 79)⟩,(R Z1579 u15 15),Z2472,Z3427⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z983 u81 81),(R u101 Z2000 101),Z2791⟩,⟨⟨(R u65 Z440 65),Z3875,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1187 32),Z2214,(R u57 Z2926 57)⟩,⟨⟨(R u79 Z555 79),Z4041,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1378,Z2373,(R Z3260 u123 123)⟩,⟨Z777,(R (R Z1735 u33 33) u36 36),Z2551,Z3501⟩⟩,⟨⟨⟨Z173,Z3756,Z173,Z173⟩,(R Z1015 u28 28),Z2057,Z2814⟩,⟨⟨Z474,(R (R Z3906 u36 36) u100 100),Z474,Z474⟩,Z1221,(R Z2271 u100 100),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨Z603,(R (R Z4104 u36 36) u100 100),Z603,Z603⟩,(R u124 Z1440 124),(R Z2406 u15 15),Z3319⟩,⟨Z816,Z1811,(R Z2592 u122 122),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3616,(R u1 Z38 1),(R u1 Z38 1)⟩,Z927,(R u101 Z1932 101),(R Z2646 u123 123)⟩,⟨⟨Z300,Z3791,Z300,Z300⟩,(R u30 (R u21 Z1078 21) 30),(R (R Z2138 u44 44) u58 58),Z2860⟩,⟨⟨Z503,Z3938,Z503,Z503⟩,Z1288,Z2335,(R u30 Z3178 30)⟩,⟨⟨(R u30 Z687 30),Z4133,(R u30 Z687 30),(R u30 Z687 30)⟩,(R u32 (R u30 Z1515 30) 32),Z2437,Z3353⟩⟩,⟨⟨⟨Z87,Z3661,Z87,Z87⟩,(R Z957 u17 17),(R u37 Z1972 37),(R Z2696 u100 100)⟩,⟨⟨Z389,Z3832,Z389,Z389⟩,(R u21 Z1142 21),Z2170,Z2897⟩,⟨⟨(R u79 Z539 79),(R (R Z4022 u36 36) u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,Z1355,Z2358,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u79 Z758 79),(R u79 Z1596 79),Z2482,Z3434⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3715,(R u65 Z130 65),(R u65 Z130 65)⟩,Z990,Z2020,Z2795⟩,⟨⟨(R u65 Z450 65),Z3879,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1193 32),(R Z2221 u123 123),(R u121 Z2939 121)⟩,⟨⟨Z565,Z4048,Z565,Z565⟩,(R Z1391 u123 123),Z2377,Z3292⟩,⟨(R u32 Z793 32),Z1758,(R Z2562 u58 58),Z3509⟩⟩,⟨⟨⟨Z181,Z3760,Z181,Z181⟩,Z1021,(R u57 Z2067 57),Z2826⟩,⟨⟨Z479,Z3910,Z479,Z479⟩,(R Z1233 u96 96),(R u37 Z2284 37),Z3105⟩,⟨⟨Z612,(R (R Z4110 u36 36) u100 100),Z612,Z612⟩,(R u30 (R u21 Z1452 21) 30),(R u79 Z2412 79),Z3323⟩,⟨Z894,(R u37 Z1875 37),Z2601,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3620,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z931 u81 81),(R u101 Z1936 101),Z2654⟩,⟨⟨Z333,Z3816,Z333,Z333⟩,(R u30 (R u21 Z1085 21) 30),Z2144,Z2872⟩,⟨⟨Z507,Z3945,Z507,Z507⟩,(R (R Z1312 u28 28) u58 58),Z2342,Z3192⟩,⟨⟨Z706,Z4140,Z706,Z706⟩,Z1553,(R (R Z2458 u44 44) u64 64),Z3384⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,(R u1 Z92 1),(R u1 Z92 1)⟩,Z969,(R u101 Z1986 101),Z2766⟩,⟨⟨Z403,Z3840,Z403,Z403⟩,(R u85 Z1157 85),(R (R Z2195 u44 44) u59 59),Z2906⟩,⟨⟨(R u79 Z544 79),Z4026,(R u79 Z544 79),(R u79 Z544 79)⟩,(R (R Z1365 u28 28) u59 59),Z2365,Z3241⟩,⟨(R u79 Z762 79),(R Z1601 u96 96),Z2486,Z3441⟩⟩,⟨⟨⟨Z149,Z3721,Z149,Z149⟩,Z999,(R Z2033 u36 36),Z2799⟩,⟨⟨Z462,Z3883,Z462,Z462⟩,(R u32 Z1199 32),Z2253,(R u121 Z2943 121)⟩,⟨⟨Z576,Z4055,Z576,Z576⟩,Z1423,Z2382,Z3298⟩,⟨(R u32 Z797 32),Z1765,(R Z2567 u58 58),Z3515⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3764,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1038,(R u57 Z2080 57),Z2837⟩,⟨⟨Z488,Z3917,Z488,Z488⟩,(R u57 Z1242 57),(R u101 Z2310 101),(R u57 Z3117 57)⟩,⟨⟨Z616,Z4115,Z616,Z616⟩,(R u85 Z1487 85),Z2416,Z3328⟩,⟨Z899,(R u101 Z1891 101),(R Z2615 u59 59),Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3578,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z920,(R u37 Z1907 37),Z2630⟩,⟨⟨Z287,Z3780,Z287,Z287⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2102 121),Z2849⟩,⟨⟨Z496,(R (R Z3928 u36 36) u100 100),Z496,Z496⟩,(R u121 Z1265 121),(R u101 Z2320 101),(R u121 Z3138 121)⟩,⟨⟨(R u79 Z648 79),Z4123,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u32 (R u30 Z1501 30) 32),(R u79 Z2424 79),Z3337⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R u65 Z65 65),(R u65 Z65 65)⟩,Z943,Z1957,Z2677⟩,⟨⟨(R u79 Z346 79),Z3825,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1112 85),Z2158,(R Z2884 u64 64)⟩,⟨⟨Z521,Z3953,Z521,Z521⟩,(R (R Z1337 u94 94) u122 122),Z2348,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R Z721 u94 94),Z4150,(R Z721 u94 94),(R Z721 u94 94)⟩,(R u32 Z1562 32),Z2465,Z3412⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3694,(R u65 Z116 65),(R u65 Z116 65)⟩,Z980,(R u101 Z1997 101),(R Z2777 u53 53)⟩,⟨⟨Z429,Z3868,Z429,Z429⟩,(R u85 Z1170 85),Z2205,(R u57 Z2923 57)⟩,⟨⟨(R u79 Z550 79),(R (R Z4038 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1372,Z2370,Z3253⟩,⟨(R u79 Z774 79),Z1729,(R u121 Z2516 121),Z3495⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3747,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1012,Z2051,Z2811⟩,⟨⟨Z471,Z3896,Z471,Z471⟩,Z1215,Z2262,(R u124 Z3097 124)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4063,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1434,Z2390,(R Z3314 u96 96)⟩,⟨(R u79 Z810 79),Z1808,(R Z2588 u122 122),Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3613,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z924,(R u37 Z1911 37),(R Z2642 u123 123)⟩,⟨⟨Z293,Z3786,Z293,Z293⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2117,(R Z2855 u117 117)⟩,⟨⟨Z500,Z3932,Z500,Z500⟩,(R u121 Z1277 121),Z2330,(R Z3155 u117 117)⟩,⟨⟨(R Z669 u69 69),Z4129,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u32 (R u30 Z1512 30) 32),(R u79 Z2428 79),Z3342⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3647,(R u65 Z69 65),(R u65 Z69 65)⟩,Z953,(R u37 Z1961 37),Z2686⟩,⟨⟨Z379,Z3829,Z379,Z379⟩,(R u21 Z1131 21),(R Z2167 u122 122),Z2893⟩,⟨⟨(R Z533 u15 15),Z3960,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1341,Z2354,Z3231⟩,⟨⟨(R u79 Z754 79),Z4164,(R u79 Z754 79),(R u79 Z754 79)⟩,(R u79 Z1591 79),Z2474,Z3428⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3710,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z985 u81 81),Z2009,Z2792⟩,⟨⟨(R u65 Z441 65),Z3876,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1188,(R Z2217 u123 123),(R u57 Z2927 57)⟩,⟨⟨(R u79 Z556 79),Z4042,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1381,Z2374,(R Z3262 u123 123)⟩,⟨Z788,Z1755,Z2553,Z3505⟩⟩,⟨⟨⟨Z175,Z3757,Z175,Z175⟩,Z1016,(R Z2058 u100 100),Z2815⟩,⟨⟨Z475,Z3907,Z475,Z475⟩,Z1224,Z2276,(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨Z604,(R (R Z4105 u36 36) u100 100),Z604,Z604⟩,(R Z1441 u96 96),(R Z2408 u15 15),Z3320⟩,⟨Z818,(R (R Z1813 u97 97) u100 100),(R Z2593 u122 122),Z3557⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3617,(R u1 Z39 1),(R u1 Z39 1)⟩,Z928,(R u101 Z1933 101),Z2647⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z3792,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,(R u21 Z1080 21),(R (R Z2140 u44 44) u58 58),Z2862⟩,⟨⟨Z504,Z3939,Z504,Z504⟩,(R u30 Z1293 30),Z2336,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u30 Z690 30),Z4134,(R u30 Z690 30),(R u30 Z690 30)⟩,(R u32 (R u30 Z1516 30) 32),Z2450,Z3357⟩⟩,⟨⟨⟨Z88,Z3663,Z88,Z88⟩,(R Z959 u17 17),(R u37 Z1973 37),Z2753⟩,⟨⟨Z400,Z3833,Z400,Z400⟩,(R u21 Z1143 21),(R (R Z2191 u44 44) u59 59),Z2898⟩,⟨⟨Z541,Z4023,Z541,Z541⟩,Z1358,Z2359,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u79 Z759 79),Z1597,Z2483,Z3436⟩⟩,⟨⟨⟨Z139,Z3716,Z139,Z139⟩,Z992,Z2025,Z2796⟩,⟨⟨Z455,Z3880,Z455,Z455⟩,Z1194,(R Z2222 u123 123),(R u121 Z2940 121)⟩,⟨⟨Z566,Z4049,Z566,Z566⟩,(R Z1392 u123 123),Z2378,Z3293⟩,⟨(R u32 Z794 32),(R (R Z1760 u97 97) u100 100),(R Z2563 u58 58),Z3510⟩⟩,⟨⟨⟨Z184,Z3761,Z184,Z184⟩,Z1031,(R u57 Z2070 57),(R Z2829 u53 53)⟩,⟨⟨Z480,Z3911,Z480,Z480⟩,(R Z1234 u96 96),(R u37 Z2287 37),(R u57 Z3106 57)⟩,⟨⟨Z613,(R (R Z4112 u36 36) u100 100),Z613,Z613⟩,(R u30 (R u21 Z1456 21) 30),Z2413,Z3325⟩,⟨Z896,(R u37 Z1879 37),Z2604,Z3564⟩⟩⟩,⟨⟨⟨⟨Z61,Z3632,Z61,Z61⟩,(R Z932 u81 81),(R u101 Z1937 101),Z2660⟩,⟨⟨(R u79 Z334 79),Z3817,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1103 85),Z2148,Z2878⟩,⟨⟨Z512,(R (R Z3949 u36 36) u100 100),Z512,Z512⟩,Z1316,Z2343,Z3198⟩,⟨⟨Z712,Z4141,Z712,Z712⟩,(R u32 Z1554 32),(R Z2459 u64 64),Z3388⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3670,(R u1 Z102 1),(R u1 Z102 1)⟩,Z970,(R u101 Z1987 101),Z2767⟩,⟨⟨Z404,Z3841,Z404,Z404⟩,(R u85 Z1159 85),Z2197,Z2907⟩,⟨⟨(R u79 Z545 79),Z4030,(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R Z1366 u28 28) u59 59),Z2366,Z3245⟩,⟨(R u79 Z770 79),(R u32 (R u30 Z1608 30) 32),Z2487,Z3443⟩⟩,⟨⟨⟨Z152,Z3722,Z152,Z152⟩,Z1001,(R Z2034 u36 36),(R Z2802 u117 117)⟩,⟨⟨Z463,Z3884,Z463,Z463⟩,(R u32 Z1200 32),(R u124 Z2255 124),(R u121 Z2944 121)⟩,⟨⟨(R Z586 u28 28),Z4056,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u124 Z1424 124),Z2383,(R u124 Z3301 124)⟩,⟨(R u79 Z804 79),Z1782,Z2579,Z3517⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3774,(R Z192 u100 100),(R Z192 u100 100)⟩,Z1039,(R u57 Z2083 57),Z2838⟩,⟨⟨Z489,Z3918,Z489,Z489⟩,(R u57 Z1245 57),(R u101 Z2311 101),(R u57 Z3118 57)⟩,⟨⟨Z617,Z4116,Z617,Z617⟩,(R u85 Z1488 85),(R u79 Z2417 79),Z3331⟩,⟨Z901,(R u101 Z1895 101),(R Z2616 u59 59),Z3572⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
