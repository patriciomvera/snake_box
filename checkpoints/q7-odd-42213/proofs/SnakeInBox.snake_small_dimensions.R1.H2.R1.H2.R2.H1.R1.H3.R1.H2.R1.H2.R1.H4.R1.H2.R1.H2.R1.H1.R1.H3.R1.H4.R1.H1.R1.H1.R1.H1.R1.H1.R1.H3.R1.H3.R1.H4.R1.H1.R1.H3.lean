import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s2755148 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3309933) (lf 286725) (lf 286725)) (lf 368675) (lf 972891882211803272) (lf 59930162339885)) (node (node (lf 112710479126669) (lf 10470015004) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766673) (lf 123709085573321) (lf 16712130743)) (node (node (lf 118209782145171) (lf 116560447045686) (lf 118209782145171) (lf 118209782145171)) (lf 1548349) (lf 136904298930377) (lf 3457297)) (node (node (lf 123708011454609) (lf 14362173526) (lf 123708011454609) (lf 123708011454609)) (lf 55530505183301) (lf 6510338081) (lf 3440961))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (lf 3288703013) (lf 1794255) (lf 16040911055)) (node (node (lf 113810124955783) (lf 12080021539) (lf 113810124955783) (lf 113810124955783)) (lf 12148170899) (lf 5839167571) (lf 16980598971)) (node (node (lf 10404369013426501148690) (lf 126456722931776) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139101174472885) (lf 16980386011) (lf 3178789)) (node (node (lf 88255274414894044026257412) (lf 138553766936676) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 125907840311429) (lf 59930162274341) (lf 3539273))) (node (node (node (lf 13355786375) (lf 9663963152) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 13758931085) (lf 811091)) (node (node (lf 10403111059) (lf 105564391079976) (lf 10403111059) (lf 10403111059)) (lf 11437260579116744491030) (lf 14564368595) (lf 8523849849)) (node (node (lf 88521357582479) (lf 15436636262) (lf 88521357582479) (lf 88521357582479)) (lf 69823216705591) (lf 1008926177527169180) (lf 3260715)) (node (lf 56627600613383) (lf 118211393167559) (lf 13208364209916567371814) (lf 3408215))) (node (node (node (lf 40134926016521) (lf 10469269532) (lf 40134926016521) (lf 40134926016521)) (lf 16040452263) (lf 14966972615) (lf 1859795)) (node (node (lf 10182981059645553131524) (lf 13087703092) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 136352328237236) (lf 122609976533143) (lf 3285391)) (node (node (lf 6509830175) (lf 15772221512) (lf 6509830175) (lf 6509830175)) (lf 12953575601) (lf 69825364418639) (lf 3522869)) (node (lf 26940786663433) (lf 44535120453641) (lf 66527500738633) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3244399) (lf 1597573) (lf 1597573)) (lf 483375) (lf 876621) (lf 15906676941)) (node (node (lf 918828892453707908) (lf 105563719991326) (lf 918828892453707908) (lf 918828892453707908)) (lf 12953460905) (lf 14027448465) (lf 2039929)) (node (node (lf 819742003734659206) (lf 12214689846) (lf 819742003734659206) (lf 819742003734659206)) (lf 68723570810909) (lf 1117015867454570696) (lf 3375385)) (node (node (lf 417827) (lf 14362329174) (lf 417827) (lf 417827)) (lf 55531042086981) (lf 15101321377) (lf 3195205))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (lf 4094009381) (lf 1053962173398220994) (lf 1076488969238724782)) (node (node (lf 82208726765350394861289480) (lf 13422362659) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1482805) (lf 5839151123) (lf 8389615677)) (node (node (lf 981886983818403986) (lf 138551351017536) (lf 981886983818403986) (lf 981886983818403986)) (lf 103915996946589) (lf 16980336797) (lf 3326245)) (node (node (lf 99517413499013) (lf 138553901154406) (lf 99517413499013) (lf 99517413499013)) (lf 8412670172895966150788) (lf 13134568224772871192612) (lf 3293515))) (node (node (node (lf 11208417415) (lf 105562780467216) (lf 11208417415) (lf 11208417415)) (lf 3288719399) (lf 5436465223) (lf 2023669)) (node (node (lf 945853788618670227) (lf 116559507521576) (lf 945853788618670227) (lf 945853788618670227)) (lf 9076653868811560468630) (lf 1098997070630109380) (lf 8523817025)) (node (node (lf 7010483411371519295630) (lf 16643981379) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 96114251527134608856825886) (lf 53332690034775) (lf 3178801)) (node (lf 88859811084653856798556166) (lf 118210990497927) (lf 1108016365720846534) (lf 3359067))) (node (node (node (lf 110512261111943) (lf 105563585773596) (lf 110512261111943) (lf 110512261111943)) (lf 1450033) (lf 14966972559) (lf 16980582645)) (node (node (lf 5838659603) (lf 123157382692916) (lf 5838659603) (lf 5838659603)) (lf 4228358203) (lf 9076770979996205891734) (lf 3416479)) (node (node (lf 4362346513) (lf 117661971955796) (lf 4362346513) (lf 4362346513)) (lf 869299194305052832) (lf 123710025195735) (lf 3473719)) (node (lf 10920940888539839889416) (lf 12101532530700077023240) (lf 1925227) (lf 3391845)))) (node (node (node (node (lf 106662426886276) (lf 3482023) (lf 106662426886276) (lf 106662426886276)) (lf 1433773) (lf 745539) (lf 15906480301)) (node (node (lf 9961593105864873598982) (lf 117658348077086) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1466419) (lf 123709085556881) (lf 136905708437720)) (node (node (lf 2214780937) (lf 12214845494) (lf 2214780937) (lf 2214780937)) (lf 106115557187765) (lf 6376087579) (lf 3490073)) (node (node (lf 55528357437477) (lf 15772418144) (lf 55528357437477) (lf 55528357437477)) (lf 97926681079912863791333380) (lf 1013431976446263456) (lf 3211591))) (node (node (node (lf 4764852231) (lf 3391869) (lf 4764852231) (lf 4764852231)) (lf 90673421238059478307602444) (lf 7315497029) (lf 15973843120)) (node (node (lf 6493974569610265067656) (lf 15301640227) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1098981675319574692) (lf 14295916691) (lf 16980484285)) (node (node (lf 10537361549) (lf 14228676692) (lf 10537361549) (lf 10537361549)) (lf 7084401006900703232156) (lf 16980385997) (lf 3408169)) (node (node (lf 1026919682631073957) (lf 16912449643) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 56630687899719) (lf 1099008066820260036) (lf 3211601))) (node (node (node (lf 1122313) (lf 116557896908816) (lf 1122313) (lf 1122313)) (lf 3154436111) (lf 7449731143) (lf 2007219)) (node (node (lf 237573) (lf 126455112319016) (lf 237573) (lf 237573)) (lf 12953510057) (lf 1540282755446358086) (lf 8389402689)) (node (node (lf 8191210140627843072142) (lf 1032259) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115691372719) (lf 69825498701911) (lf 3309873)) (node (lf 127005875364007) (lf 127008023044231) (lf 1108016365720617126) (lf 3244383))) (node (node (node (lf 756683911430455428) (lf 116558702215196) (lf 756683911430455428) (lf 756683911430455428)) (lf 26941055115281) (lf 53331750412361) (lf 16980549861)) (node (node (lf 3691175943) (lf 15772057652) (lf 3691175943) (lf 3691175943)) (lf 12819341499) (lf 119311441764553) (lf 3383707)) (node (node (lf 88521357631633) (lf 14227955796) (lf 88521357631633) (lf 88521357631633)) (lf 680003) (lf 123710025097375) (lf 3277117)) (node (lf 92919941079177) (lf 114912455614601) (lf 1007723) (lf 3359079)))) (node (node (node (node (lf 303109) (lf 3506547) (lf 303109) (lf 303109)) (lf 1925295) (lf 1679555) (lf 69826438291535)) (node (node (lf 96217938927759) (lf 136350046027806) (lf 96217938927759) (lf 96217938927759)) (lf 3691405331) (lf 14027399313) (lf 8523833435)) (node (node (lf 17044376608787) (lf 116561118134336) (lf 17044376608787) (lf 17044376608787)) (lf 139100906021045) (lf 2056411) (lf 3522845)) (node (node (lf 55528894341157) (lf 126459138850916) (lf 55528894341157) (lf 55528894341157)) (lf 125908377215173) (lf 15504023779) (lf 3408201))) (node (node (node (lf 79187223900077411688054791) (lf 3441023) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12684992677) (lf 1712333) (lf 15839396016)) (node (node (lf 7674638256168252850312) (lf 16912449571) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1396149973036711974) (lf 8043744303020015894674) (lf 8523604031)) (node (node (lf 52228882882575) (lf 15033983072) (lf 52228882882575) (lf 52228882882575)) (lf 35738356211759) (lf 14295867549) (lf 3522857)) (node (node (lf 1368103) (lf 138555109113976) (lf 1368103) (lf 1368103)) (lf 56630687883271) (lf 9003074083391570215076) (lf 3473749))) (node (node (node (lf 22541129293829) (lf 136349106503696) (lf 22541129293829) (lf 22541129293829)) (lf 11879702695) (lf 14027448519) (lf 2023603)) (node (node (lf 696325) (lf 11275321384) (lf 696325) (lf 696325)) (lf 16711688373) (lf 12617996332616565440534) (lf 3195139)) (node (node (lf 18144022470673) (lf 123158724870216) (lf 18144022470673) (lf 18144022470673)) (lf 860289795624386718) (lf 69825498701855) (lf 3375413)) (node (lf 1035923583082487942) (lf 8486466157489704943750) (lf 57731273498665) (lf 3375457))) (node (node (node (lf 42333143965709) (lf 126454307012636) (lf 42333143965709) (lf 42333143965709)) (lf 106114751783057) (lf 53331750395921) (lf 16443547829)) (node (node (lf 47832447049751) (lf 105565330604086) (lf 47832447049751) (lf 47832447049751)) (lf 16845889723) (lf 136903762043081) (lf 3244303)) (node (node (lf 123705863954577) (lf 14228111444) (lf 123705863954577) (lf 123705863954577)) (lf 1728707) (lf 1004422578034032798) (lf 3244351)) (node (lf 11342749833) (lf 7969930299079227113608) (lf 2056427) (lf 3539303))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342701) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483373) (lf 647245) (lf 13429720636300764741676)) (node (node (lf 112711552868493) (lf 92369580261406) (lf 112711552868493) (lf 112711552868493)) (lf 12953460909) (lf 14027448521) (lf 16577781975)) (node (node (lf 118208171532423) (lf 117659958689846) (lf 118208171532423) (lf 118208171532423)) (lf 68723570860085) (lf 1008925627905638600) (lf 3490065)) (node (node (lf 864779649745649808) (lf 15772336214) (lf 864779649745649808) (lf 864779649745649808)) (lf 55531042054213) (lf 1585320401457250336) (lf 3522881))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (lf 4094042157) (lf 1925327) (lf 16040911023)) (node (node (lf 113811198828687) (lf 12214255651) (lf 113811198828687) (lf 113811198828687)) (lf 12550856883) (lf 6107603027) (lf 16846119099)) (node (node (lf 87421711769747) (lf 12885778496) (lf 87421711769747) (lf 87421711769747)) (lf 106115557073053) (lf 15101288605) (lf 3227941)) (node (node (lf 125905692598437) (lf 15301853284) (lf 125905692598437) (lf 125905692598437)) (lf 125908377182341) (lf 13134568226422340206660) (lf 3162443))) (node (node (node (lf 10134610055) (lf 92368640737296) (lf 10134610055) (lf 10134610055)) (lf 15906218125) (lf 1941709) (lf 811059)) (node (node (lf 12013723795) (lf 11274838056) (lf 12013723795) (lf 12013723795)) (lf 12282388647) (lf 119311307530437) (lf 8523849825)) (node (node (lf 122606352326799) (lf 876611) (lf 122606352326799) (lf 122606352326799)) (lf 34638307647519) (lf 1135030266031079580) (lf 3309867)) (node (lf 56628540203047) (lf 127007486189767) (lf 13208337187768711561254) (lf 3473751))) (node (node (node (lf 4899282953) (lf 92369446043676) (lf 4899282953) (lf 4899282953)) (lf 16040583343) (lf 16040714439) (lf 1859763)) (node (node (lf 1237015) (lf 109963242962996) (lf 1237015) (lf 1237015)) (lf 136352328237224) (lf 9076798002144061571270) (lf 3293443)) (node (node (lf 2214830097) (lf 136352864600136) (lf 2214830097) (lf 2214830097)) (lf 12953559217) (lf 69825364418591) (lf 3359031)) (node (lf 26940786647049) (lf 57729259986953) (lf 66527500738601) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (lf 876591) (lf 647235) (lf 15906676909)) (node (node (lf 17043571204103) (lf 10603749406) (lf 17043571204103) (lf 17043571204103)) (lf 11879653521) (lf 123709085556937) (lf 25233924200)) (node (node (lf 963870385950048390) (lf 15772074038) (lf 963870385950048390) (lf 963870385950048390)) (lf 95507501207548606221221916) (lf 1117015867454554312) (lf 3408153)) (node (node (lf 811043) (lf 125359358771296) (lf 811043) (lf 811043)) (lf 55530505150469) (lf 15101272273) (lf 3227973))) (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (lf 3020201997) (lf 1679437) (lf 16040960209)) (node (node (lf 82209907356971112272592904) (lf 14227767331) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 4094074917) (lf 6107586579) (lf 1711436586065690684)) (node (node (lf 1286173) (lf 12885934144) (lf 1286173) (lf 1286173)) (lf 139100905971885) (lf 15101239501) (lf 3211559)) (node (node (lf 125906229502117) (lf 15436071014) (lf 125906229502117) (lf 125906229502117)) (lf 1630279) (lf 13134568226422339960868) (lf 3342667))) (node (node (node (lf 13355901063) (lf 9664225296) (lf 13355901063) (lf 13355901063)) (lf 4228259887) (lf 6376005711) (lf 2056437)) (node (node (lf 237587) (lf 117659019165736) (lf 237587) (lf 237587)) (lf 12953510069) (lf 1761367) (lf 8523620417)) (node (node (lf 8191075032088930599054) (lf 16644595832) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 96114251522628260181950494) (lf 69825498701915) (lf 3211569)) (node (lf 88859811120685952352403462) (lf 127007083520135) (lf 1108016365720846502) (lf 3391835))) (node (node (node (lf 110510650499205) (lf 10469531676) (lf 110510650499205) (lf 110510650499205)) (lf 35737416622121) (lf 16040714383) (lf 16712114405)) (node (node (lf 2080563207) (lf 125356405981236) (lf 2080563207) (lf 2080563207)) (lf 4094124083) (lf 9076798002144061472918) (lf 3482023)) (node (node (lf 6509830161) (lf 123159530176596) (lf 6509830161) (lf 6509830161)) (lf 1597507) (lf 123710025195679) (lf 3506487)) (node (lf 10920940892388331929608) (lf 12101532530700077006856) (lf 893035) (lf 3457381)))) (node (node (node (node (lf 73733) (lf 3359091) (lf 73733) (lf 73733)) (lf 1532077) (lf 876635) (lf 139104127590573)) (node (node (lf 87420906365063) (lf 123155906297886) (lf 87420906365063) (lf 87420906365063)) (lf 3691421747) (lf 14027432081) (lf 8523849851)) (node (node (lf 270345) (lf 12885450816) (lf 270345) (lf 270345)) (lf 106115557187741) (lf 12765696389844703002650) (lf 3522841)) (node (node (lf 29139809902597) (lf 136354475212896) (lf 29139809902597) (lf 29139809902597)) (lf 97926681115943859833552900) (lf 1859683) (lf 3227975))) (node (node (node (lf 2617434119) (lf 3416479) (lf 2617434119) (lf 2617434119)) (lf 11879686309) (lf 7315496973) (lf 130857723101360)) (node (node (lf 7674566190327676371080) (lf 15435874339) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1499191) (lf 14698602707) (lf 1139548161054703804)) (node (node (lf 846764701413228684) (lf 14362001475) (lf 846764701413228684) (lf 846764701413228684)) (lf 9298023808194401632412) (lf 15101173917) (lf 3424553)) (node (node (lf 1026915284316102788) (lf 16913358972) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 47833655336967) (lf 1099008066820260004) (lf 3342673))) (node (node (node (lf 2751537159) (lf 117657408552976) (lf 2751537159) (lf 2751537159)) (lf 4228243471) (lf 5302181903) (lf 2056439)) (node (node (lf 434205) (lf 15771959336) (lf 434205) (lf 434205)) (lf 16711688375) (lf 1540282755446358038) (lf 8120967233)) (node (node (lf 8191210140077751713934) (lf 1597566) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115691372703) (lf 53332690001951) (lf 3326257)) (node (lf 127005338427527) (lf 7896134315035445444742) (lf 9076870067985174806694) (lf 3277151))) (node (node (node (lf 900812293645844612) (lf 117658213859356) (lf 900812293645844612) (lf 900812293645844612)) (lf 35737416572945) (lf 53331750412305) (lf 16980549845)) (node (node (lf 5838659591) (lf 136351522422836) (lf 5838659591) (lf 5838659591)) (lf 12685107355) (lf 136903762043093) (lf 3490055)) (node (node (lf 106113677910173) (lf 15772319828) (lf 106113677910173) (lf 106113677910173)) (lf 811075) (lf 122610245099679) (lf 3309885)) (node (lf 11879653543) (lf 119311039013061) (lf 1941739) (lf 3408231)))) (node (node (node (node (lf 565253) (lf 3539315) (lf 565253) (lf 565253)) (lf 1925307) (lf 1794253) (lf 69826438291503)) (node (node (lf 113810124972175) (lf 138549069316126) (lf 113810124972175) (lf 113810124972175)) (lf 92484965266054652776169490) (lf 15101206673) (lf 8523833403)) (node (node (lf 32437673631771) (lf 117660629778496) (lf 32437673631771) (lf 32437673631771)) (lf 139100906021021) (lf 1794203) (lf 3359007)) (node (node (lf 55528357404677) (lf 15301697636) (lf 55528357404677) (lf 55528357404677)) (lf 117111478853765) (lf 1053968771944571074) (lf 3424585))) (node (node (node (lf 9597689991) (lf 3506559) (lf 9597689991) (lf 9597689991)) (lf 11611185293) (lf 15906513101) (lf 1007715)) (node (node (lf 7674638256168252833928) (lf 1032227) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1396149973036711958) (lf 1744981) (lf 69827243532351)) (node (node (lf 86441664369572614550798358) (lf 15301640259) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356211743) (lf 16980287645) (lf 3162411)) (node (node (lf 30239724216359) (lf 16644030584) (lf 30239724216359) (lf 30239724216359)) (lf 98530627489893313900199942) (lf 1099008066820014244) (lf 3490133))) (node (node (node (lf 2751537157) (lf 138548129792016) (lf 2751537157) (lf 2751537157)) (lf 12819243183) (lf 14966989007) (lf 2056419)) (node (node (lf 696373) (lf 100067638165556) (lf 696373) (lf 696373)) (lf 16711590057) (lf 119311441748167) (lf 3227907)) (node (node (lf 53328528793629) (lf 125357748158536) (lf 53328528793629) (lf 53328528793629)) (lf 1581121) (lf 69825364451415) (lf 3391797)) (node (lf 1384489) (lf 1646665) (lf 66527500755017) (lf 3440993))) (node (node (node (lf 9887797121271134789636) (lf 10469859356) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12953460911) (lf 53331750363153) (lf 16443416757)) (node (node (lf 47832446984199) (lf 12214362166) (lf 47832446984199) (lf 47832446984199)) (lf 12550824091) (lf 123709622493385) (lf 3260687)) (node (node (lf 123708011454623) (lf 123159664394326) (lf 123708011454623) (lf 123708011454623)) (lf 1859779) (lf 1843297) (lf 3277119)) (node (lf 11879653513) (lf 936859236700815496) (lf 1941613) (lf 3178861))))) (node (node (node (node (node (lf 1106053) (lf 3162479) (lf 1106053) (lf 1106053)) (lf 876589) (lf 630851) (lf 13429788191944845393964)) (node (node (lf 95118293049477) (lf 98966650126366) (lf 95118293049477) (lf 95118293049477)) (lf 11879686289) (lf 15101206735) (lf 16577781943)) (node (node (lf 118209782210711) (lf 123157516910646) (lf 118209782210711) (lf 118209782210711)) (lf 68723839311925) (lf 1117015867454570708) (lf 3522833)) (node (node (lf 303139) (lf 136353804124246) (lf 303139) (lf 303139)) (lf 46734143692805) (lf 15101321433) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (lf 3288702989) (lf 1794243) (lf 16040714415)) (node (node (lf 927837190414786694) (lf 12885426211) (lf 927837190414786694) (lf 927837190414786694)) (lf 12282388627) (lf 5704933395) (lf 1135045110511911098)) (node (node (lf 102815008792731) (lf 15772155968) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472877) (lf 16980336853) (lf 3260709)) (node (node (lf 125906229469349) (lf 15772467302) (lf 125906229469349) (lf 125906229469349)) (lf 7822338331541218279556) (lf 13134568226422340206628) (lf 3195211))) (node (node (node (lf 11208351879) (lf 98965710602256) (lf 11208351879) (lf 11208351879)) (lf 8707709976289488437388) (lf 15906480269) (lf 679987)) (node (node (lf 12013756563) (lf 13087604776) (lf 12013756563) (lf 12013756563)) (lf 12819292327) (lf 14564368581) (lf 8523849793)) (node (node (lf 87421577519247) (lf 1925187) (lf 87421577519247) (lf 87421577519247)) (lf 69823216672815) (lf 1135026967093543068) (lf 3326251)) (node (lf 56628540137479) (lf 113812943986823) (lf 127008828350631) (lf 3490135))) (node (node (node (lf 92918464454791) (lf 98966515908636) (lf 92918464454791) (lf 92918464454791)) (lf 16040452239) (lf 13893165199) (lf 1728691)) (node (node (lf 2080563219) (lf 116560312827956) (lf 2080563219) (lf 2080563219)) (lf 136352328220840) (lf 8191327264458147414166) (lf 3326211)) (node (node (lf 4362346525) (lf 138551887888456) (lf 4362346525) (lf 4362346525)) (lf 12953559201) (lf 105785658228184424664121374) (lf 3408183)) (node (lf 10920688686960707141640) (lf 12101424440460528091144) (lf 57731139051561) (lf 3342691)))) (node (node (node (node (lf 1597575) (lf 3309935) (lf 1597575) (lf 1597575)) (lf 876603) (lf 745551) (lf 16980484301)) (node (node (lf 25840603766799) (lf 109961766567966) (lf 25840603766799) (lf 25840603766799)) (lf 12953460881) (lf 14027432137) (lf 16712130777)) (node (node (lf 270359) (lf 136351656640566) (lf 270359) (lf 270359)) (lf 95509714830349899919622172) (lf 1794139) (lf 3424537)) (node (node (lf 1351717) (lf 126458870415456) (lf 1351717) (lf 1351717)) (lf 55531042021381) (lf 15101272225) (lf 3293509))) (node (node (node (lf 4764803079) (lf 3219847) (lf 4764803079) (lf 4764803079)) (lf 7315365933) (lf 5436448837) (lf 16040960177)) (node (node (lf 82209907429028706310520840) (lf 14362001443) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 1387141674136125476) (lf 14430150867) (lf 16980599021)) (node (node (lf 4093911069) (lf 13422362691) (lf 4093911069) (lf 4093911069)) (lf 139100905971869) (lf 16980386005) (lf 3309863)) (node (node (lf 125906229436549) (lf 16643981419) (lf 125906229436549) (lf 125906229436549)) (lf 47834058006599) (lf 125909316706469) (lf 3391821))) (node (node (node (lf 13356032135) (lf 13087408144) (lf 13356032135) (lf 13356032135)) (lf 7449485359) (lf 7449747535) (lf 2007267)) (node (node (lf 434195) (lf 123156577386536) (lf 434195) (lf 434195)) (lf 12282405033) (lf 52232641470535) (lf 8389599329)) (node (node (lf 8191210140627843104918) (lf 16912449603) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405495) (lf 53332690034719) (lf 3244337)) (node (lf 127005338443943) (lf 127008023109831) (lf 1071983720075411622) (lf 3162463))) (node (node (node (lf 110512261111941) (lf 13087506460) (lf 110512261111941) (lf 110512261111941)) (lf 26941189333009) (lf 8781650092566125265038) (lf 16712114389)) (node (node (lf 3691241495) (lf 126455917625396) (lf 3691241495) (lf 3691241495)) (lf 4228341787) (lf 9076798001593970114710) (lf 3514795)) (node (node (lf 6510092321) (lf 125358553464916) (lf 6510092321) (lf 6510092321)) (lf 565315) (lf 123710025162959) (lf 3522871)) (node (lf 10920940892388331913224) (lf 114912455614661) (lf 909419) (lf 3506533)))) (node (node (node (node (lf 4630585349) (lf 3391859) (lf 4630585349) (lf 4630585349)) (lf 1925293) (lf 12175328519692063703106) (lf 9298226494919463764140)) (node (node (lf 96216999387271) (lf 126454441230366) (lf 96216999387271) (lf 96216999387271)) (lf 3959857203) (lf 15101206729) (lf 8389615707)) (node (node (lf 153933775552520) (lf 13087801408) (lf 153933775552520) (lf 153933775552520)) (lf 139101174472891) (lf 1827035) (lf 3244315)) (node (node (lf 55528894308389) (lf 138553498501216) (lf 55528894308389) (lf 55528894308389)) (lf 117111747322053) (lf 6913040483) (lf 3342663))) (node (node (node (lf 4764917767) (lf 3359103) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 12249124497688531337228) (lf 130857723101360)) (node (node (lf 7674638247921714299016) (lf 1925155) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 34638307680295) (lf 14430134419) (lf 8523735135)) (node (node (lf 1302559) (lf 14362894422) (lf 1302559) (lf 1302559)) (lf 1564735) (lf 16980385949) (lf 3457321)) (node (node (lf 1026919682362613892) (lf 1032299) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 56629748359175) (lf 1062975421309026468) (lf 3375445))) (node (node (node (lf 4899020807) (lf 123154966773776) (lf 4899020807) (lf 4899020807)) (lf 7449600047) (lf 7449862223) (lf 2023651)) (node (node (lf 696349) (lf 136350717116456) (lf 696349) (lf 696349)) (lf 16711606441) (lf 1540278906820018198) (lf 3162371)) (node (node (lf 1318945) (lf 116561655005256) (lf 1318945) (lf 1318945)) (lf 106115691307167) (lf 69825498701903) (lf 3277107)) (node (lf 127005875298439) (lf 8486430125394151096454) (lf 66527500755045) (lf 3318163))) (node (node (node (lf 24740152582149) (lf 123155772080156) (lf 24740152582149) (lf 24740152582149)) (lf 11215908654132681342992) (lf 53331750395977) (lf 16980549813)) (node (node (lf 5838921751) (lf 138550545711156) (lf 5838921751) (lf 5838921751)) (lf 16845873339) (lf 123709622509769) (lf 3244301)) (node (node (lf 123705863954589) (lf 136353669906516) (lf 123705863954589) (lf 123705863954589)) (lf 1614019) (lf 122609976598687) (lf 3162431)) (node (lf 11342766217) (lf 114912455598217) (lf 1958123) (lf 3457383)))) (node (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (lf 128655344124076) (lf 1925325) (lf 13503516619794991923246)) (node (node (lf 113811198713999) (lf 10604232734) (lf 113811198713999) (lf 113811198713999)) (lf 12282405043) (lf 8265082710607389065360) (lf 8255135803)) (node (node (lf 50029859676187) (lf 123158187999296) (lf 50029859676187) (lf 50029859676187)) (lf 106115557138605) (lf 14698569883) (lf 3490079)) (node (node (lf 55528894275589) (lf 15772450916) (lf 55528894275589) (lf 55528894275589)) (lf 125907571875973) (lf 1876069) (lf 3457353))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (lf 15906218149) (lf 1679557) (lf 1007699)) (node (node (lf 1204243) (lf 98967321215016) (lf 1204243) (lf 1204243)) (lf 1396146124410372118) (lf 5704933445) (lf 69826438225983)) (node (node (lf 86441664369572614550765582) (lf 15302418532) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 69823350956087) (lf 16980222109) (lf 3195179)) (node (node (lf 30239321546759) (lf 16912466044) (lf 30239321546759) (lf 30239321546759)) (lf 98531217785703672605851654) (lf 1892455) (lf 3539285))) (node (node (node (lf 2751602697) (lf 9664708624) (lf 2751602697) (lf 2751602697)) (lf 16040468655) (lf 16040730831) (lf 2056403)) (node (node (lf 3557007365) (lf 105565196386356) (lf 3557007365) (lf 3557007365)) (lf 16711688361) (lf 119311441649815) (lf 3252619)) (node (node (lf 2214846481) (lf 126457259802696) (lf 2214846481) (lf 2214846481)) (lf 4362592305) (lf 52232909938719) (lf 3473717)) (node (lf 26940786663461) (lf 44535120453701) (lf 66527500754985) (lf 3473761))) (node (node (node (lf 86321394720901) (lf 136349911810076) (lf 86321394720901) (lf 86321394720901)) (lf 11879702673) (lf 12396576851988690042896) (lf 16712130791)) (node (node (lf 100615985488019) (lf 13087719478) (lf 100615985488019) (lf 100615985488019)) (lf 16845856923) (lf 136904298930389) (lf 3293455)) (node (node (lf 106113677893777) (lf 125358687682646) (lf 106113677893777) (lf 106113677893777)) (lf 1613893) (lf 6510338129) (lf 3309887)) (node (lf 792726454291169416) (lf 972888033719779464) (lf 68726792429645) (lf 3195245))))) (node (node (node (node (node (lf 1204357) (lf 3211631) (lf 1204357) (lf 1204357)) (lf 385059) (lf 745549) (lf 16980484325)) (node (node (lf 918828891648401540) (lf 100066161770526) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751733905) (lf 123709085573265) (lf 16577650871)) (node (node (lf 118209782145159) (lf 125356540198966) (lf 118209782145159) (lf 118209782145159)) (lf 68723570810925) (lf 1117012018962530504) (lf 3277077)) (node (node (lf 319523) (lf 138552827412566) (lf 319523) (lf 319523)) (lf 55530236715013) (lf 15101321425) (lf 3178821))) (node (node (node (lf 13221798021) (lf 3506553) (lf 13221798021) (lf 13221798021)) (lf 7315267629) (lf 1925339) (lf 131407143362735)) (node (node (lf 44533509529617) (lf 1597475) (lf 44533509529617) (lf 44533509529617)) (lf 837769598330101906) (lf 6107619411) (lf 2072701)) (node (node (lf 120407194837147) (lf 136352327729216) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472861) (lf 14698586269) (lf 3309861)) (node (node (lf 125905424130181) (lf 136354877866086) (lf 125905424130181) (lf 125905424130181)) (lf 8412634141899923931268) (lf 13134550210374361710628) (lf 3244363))) (node (node (node (lf 13355835527) (lf 100065222246416) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 1695823) (lf 1666398938913718322)) (node (node (lf 14161240211) (lf 109962437656616) (lf 14161240211) (lf 14161240211)) (lf 12282290327) (lf 16443416773) (lf 8523817057)) (node (node (lf 122606218076303) (lf 1925315) (lf 122606218076303) (lf 122606218076303)) (lf 69823216672799) (lf 1826911) (lf 3391789)) (node (lf 88858040197222780681601030) (lf 127008023060679) (lf 131407143297191) (lf 3539287))) (node (node (node (lf 110510650499207) (lf 100066027552796) (lf 110510650499207) (lf 110510650499207)) (lf 8781505959783715618958) (lf 16040845519) (lf 9224480056518695862450)) (node (node (lf 3691175955) (lf 117659824472116) (lf 3691175955) (lf 3691175955)) (lf 1531963) (lf 9076798002144061571222) (lf 3350935)) (node (node (lf 6509830173) (lf 13422805064) (lf 6509830173) (lf 6509830173)) (lf 12953460897) (lf 105785658223678075989245982) (lf 3424567)) (node (lf 10920940892388331929636) (lf 12101532526851584983048) (lf 66527500509225) (lf 3375461)))) (node (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (lf 10994736881380318609442) (lf 876623) (lf 16980484269)) (node (node (lf 9961593105863934074886) (lf 116558836432926) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7084346957107568115856) (lf 15101206733) (lf 16712114393)) (node (node (lf 188425) (lf 138550679928886) (lf 188425) (lf 188425)) (lf 95509714816837451367415836) (lf 8255168603) (lf 3473689)) (node (node (lf 29140078370853) (lf 15033262176) (lf 29140078370853) (lf 29140078370853)) (lf 97926090784102505085681668) (lf 15101206689) (lf 3342661))) (node (node (node (lf 2617368583) (lf 3375485) (lf 2617368583) (lf 2617368583)) (lf 7315234829) (lf 7315529805) (lf 15973843152)) (node (node (lf 82209907429036952849072136) (lf 15033172003) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12685058213) (lf 14698586323) (lf 16980598973)) (node (node (lf 10478020867438799962124) (lf 14227767363) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 139100905906333) (lf 15101239453) (lf 3375401)) (node (node (lf 810742502202318980) (lf 16644923512) (lf 810742502202318980) (lf 810742502202318980)) (lf 56630151028807) (lf 130307497435301) (lf 3178833))) (node (node (node (lf 7305658333200028598407) (lf 109960827043856) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228243495) (lf 6375989319) (lf 2007251)) (node (node (lf 696339) (lf 125355600674856) (lf 696339) (lf 696339)) (lf 16711606453) (lf 52232641372183) (lf 8389599297)) (node (node (lf 8191210140627843104910) (lf 16913031292) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115691405471) (lf 53332690001999) (lf 3260721)) (node (lf 127004935774343) (lf 118211393151111) (lf 1108012517094375590) (lf 3211615))) (node (node (node (lf 110512261177481) (lf 109961632350236) (lf 110512261177481) (lf 110512261177481)) (lf 35737416605737) (lf 1712209) (lf 16712114357)) (node (node (lf 5838725143) (lf 12080472116) (lf 5838725143) (lf 5838725143)) (lf 3959840795) (lf 123709622509781) (lf 3547567)) (node (node (lf 87046201075363972919820304) (lf 126458065109076) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 581699) (lf 123710025162911) (lf 3244349)) (node (lf 11342766245) (lf 119311039013063) (lf 876643) (lf 3539301)))) (node (node (node (node (lf 106501) (lf 3473779) (lf 106501) (lf 106501)) (lf 1532079) (lf 1695949) (lf 1957999)) (node (node (lf 113809185431687) (lf 15771877406) (lf 113809185431687) (lf 113809185431687)) (lf 3959873587) (lf 123709085524113) (lf 8389615675)) (node (node (lf 1269787) (lf 109964048269376) (lf 1269787) (lf 1269787)) (lf 103916399665309) (lf 1794259) (lf 3277083)) (node (node (lf 55528088969221) (lf 15033417824) (lf 55528088969221) (lf 55528088969221)) (lf 125907840344261) (lf 106993846205060452603936802) (lf 3375433))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 14027432133) (lf 15973613744)) (node (node (lf 7674638256168252850316) (lf 16643981347) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 34638307581975) (lf 14698569875) (lf 8523735103)) (node (node (lf 52231030448159) (lf 15033172035) (lf 52231030448159) (lf 52231030448159)) (lf 35738356244535) (lf 16980287693) (lf 3506473)) (node (node (lf 1026919682631049348) (lf 1925246) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 56630687948871) (lf 1099004218327990436) (lf 3391829))) (node (node (node (lf 40134925950983) (lf 15771762704) (lf 40134925950983) (lf 40134925950983)) (lf 7449468943) (lf 6375989263) (lf 2023635)) (node (node (lf 434181) (lf 138549740404776) (lf 434181) (lf 434181)) (lf 12953493673) (lf 1540282755446259734) (lf 3187075)) (node (node (lf 2214846493) (lf 117661166649416) (lf 2214846493) (lf 2214846493)) (lf 864796144299327662) (lf 53332689936415) (lf 3309875)) (node (lf 819750800968704134) (lf 8486466154191170060422) (lf 57731273498697) (lf 3342687))) (node (node (node (lf 24740957921293) (lf 125354795368476) (lf 24740957921293) (lf 24740957921293)) (lf 11879702697) (lf 44535388905489) (lf 16443547861)) (node (node (lf 47832446984211) (lf 12080627764) (lf 47832446984211) (lf 47832446984211)) (lf 12819325083) (lf 136904298930391) (lf 3211535)) (node (node (lf 106113677910161) (lf 138552693194836) (lf 106113677910161) (lf 106113677910161)) (lf 1630403) (lf 1008928926708908190) (lf 3211583)) (node (lf 97318121808009) (lf 972891882211819716) (lf 1925347) (lf 3506535)))) (node (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (lf 1417261) (lf 1695939) (lf 13503584176538449985582)) (node (node (lf 96217938911367) (lf 11274616867) (lf 96217938911367) (lf 96217938911367)) (lf 12550840499) (lf 1728595) (lf 16980599003)) (node (node (lf 10404224882845128286226) (lf 125357211287616) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115557138589) (lf 15101288661) (lf 3211553)) (node (node (lf 88255274378863047984037892) (lf 136354743648356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125908377247941) (lf 55531981545509) (lf 3490121))) (node (node (node (lf 11208302727) (lf 85771570872336) (lf 11208302727) (lf 11208302727)) (lf 12684992653) (lf 15906480325) (lf 1007667)) (node (node (lf 188435) (lf 100066832859176) (lf 188435) (lf 188435)) (lf 1396149973036613654) (lf 186922681647172) (lf 14093884496544365527102)) (node (node (lf 88521357615247) (lf 15435874371) (lf 88521357615247) (lf 88521357615247)) (lf 34638576148511) (lf 1135030266031145164) (lf 3244331)) (node (lf 56628540153895) (lf 98531217821735768159698950) (lf 13208364209916567371846) (lf 3359063))) (node (node (node (lf 4899086345) (lf 86871887822876) (lf 4899086345) (lf 4899086345)) (lf 11745419407) (lf 14027448463) (lf 2056371)) (node (node (lf 5704687645) (lf 12080144436) (lf 5704687645) (lf 5704687645)) (lf 105565331554472) (lf 135804250415255) (lf 3260675)) (node (node (lf 4362346527) (lf 13422649416) (lf 4362346527) (lf 4362346527)) (lf 11806208975238779502624) (lf 69825364451359) (lf 3506485)) (node (lf 22542605918217) (lf 40136939708425) (lf 57731273269289) (lf 3490145))) (node (node (node (lf 95118293082253) (lf 138548935098396) (lf 95118293082253) (lf 95118293082253)) (lf 11879686313) (lf 12396644407632502292496) (lf 16712130775)) (node (node (lf 118208171532435) (lf 109963377180726) (lf 118208171532435) (lf 118208171532435)) (lf 9224227824150620029082) (lf 136903762026697) (lf 3326223)) (node (node (lf 123708011454621) (lf 126458199326806) (lf 123708011454621) (lf 123708011454621)) (lf 46734412161093) (lf 53332689952801) (lf 3350935)) (node (lf 385069) (lf 972891882211819656) (lf 68726792429613) (lf 3244397))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21f24dfc3b109a1 0x128426949c18a76 0x8e411d81329387 0x271e41987e8938b) (w 0x1c2437887bf09ad 0x272e2a989c9822a 0x1e5c4e6c8370f7d 0x170c32182bc939f)) (q (w 0x1bac37687f50ed6 0x6fc26b87c30f8a 0x1d8a375c3b10bbe 0x274e38489d1906e) (w 0x16ea418c8331061 0xae22dac5b50c9a 0x67c10783450376 0x1b5c36e87210e7e))) (q (q (w 0x67e00186d50db6 0x10a404480970169 0x134c4e68708812f 0x10a22ddc05f022a) (w 0x134a4eac5710ad6 0xa4c15d49d78c8a 0x20dc41a49d981f2 0x276e0fc82b0906b)) (q (w 0x13aa4eec1230265 0xf04272c4e50cae 0xe6c26444eb8ada 0x23d430388ea93bf) (w 0x25dc303896c93c3 0x279619086b293c7 0x279e33786751371 0x2654494817b1135)))) (q (q (q (w 0xd3c1aa821c93d3 0x27b62ca85be93d7 0x249c48b84ff1231 0x22640bd892693df) (w 0x20b43d249f19326 0x1bc4409864693e7 0x27d633686909027 0x13a4fbc67d0d21)) (q (w 0x20443e149f98792 0x169a4fec7f513f7 0x20cc3db49ff8c82 0x280e30385b09403) (w 0x13a23efc7e10fbd 0xf242724a05878e 0x1b8637086fa940f 0x262a027c1cf009d))) (q (q (w 0x12541ff46fb8baa 0x94c12882b89413 0x94e3b182b884a3 0x23d2505c67f1311) (w 0x1aca506c66f0cd2 0x28463288a0f8cbe 0x284e334867312e9 0x10543a187d50f51)) (q (w 0x19a44794a15841e 0x1b9c3a24a178cea 0x14e42144745841e 0x10dc1ff4a198a4e) (w 0x20cc3ad4a1b87fa 0x252e4a58010943b 0x287e3f588110f71 0x18ba510c8370fe1))))) (q (q (q (q (w 0x14a42144a238c0e 0x1d0e3a1820e944b 0x18ba513c4630c51 0x10f42144a29887e) (w 0x28ae2c884610a2a 0xccc200801f0561 0x441ca85370872 0x199425784b10852)) (q (w 0xa8428c86668667 0xe6c1ca80110852 0xae2199c3330992 0x20cc3984a2d867a) (w 0x208c3c04a2f8eb6 0x1bbc3e347338e66 0x16da3c0c76d09b2 0x1a8c3334a318732))) (q (q (w 0x85c50c83329467 0xb6c16781d70422 0x85e33684ff05b2 0x1e6a199c4ff0d21) (w 0x28663ed879b9046 0x1d9a51ac1f30c6d 0x1b6a3b3c8391046 0xc39f8839903a)) (q (w 0xc64195821c946f 0xc41c87a69473 0xa4c1564839882a 0x28f62a884d09477) (w 0x28fe3db88330f31 0x872520c2930571 0x2892197c31b065e 0xbdc1ab4a258a7a)))) (q (q (q (w 0x1b921abc1510296 0xa8406446e58dce 0x12fc32085a28dcf 0x290e37487b70fd2) (w 0xa8c3334a458f32 0x12fc1be85b0948f 0x292e3f087c49493 0x3040854a4d8ed6)) (q (w 0x29462fd8630949f 0x245a529c3ef0c6d 0x1a4252ac91f0706 0x18242d84a578cd6) (w 0x296e180836894b3 0x8de31b82370c5d 0x297633684f30d21 0x185252fca4d09ad))) (q (q (w 0x75a530c62f046e 0xaf2531c25903e6 0xa4c26b8a65949a 0x18da533c55101ea) (w 0x29ae1e98a6988b2 0x75c12c8a5394a6 0x29b6026837705a6 0x964537c37714a5)) (q (w 0x272a538c04d03ae 0x1f843cf49cb81de 0xfa453ac73714e7 0x29e6368892a94ef) (w 0x171c5368a7b8d86 0x29ba536c67d0d22 0x171c0268a6d03e6 0x1c4a536c67d0d22)))))) (q (q (q (q (q (w 0x1b0c4bc47138dde 0x19f45368a5d14fb 0x29b43368a7c94db 0x179453b81e894db) (w 0x29fe1c184be94ef 0xa540c0d510c9 0x94a36dc6dd0db6 0x17442e42538de2)) (q (w 0x2a0e33585b08dbb 0x29b2542c2d31221 0x12743174a6d81b6 0x2a1e237862e893b) (w 0x1852544ca3f07cd 0x2a2e31886370876 0x168a546c5e507cd 0x7ac320826914a2))) (q (q (w 0x1edc3f48737097e 0x1e643cf86e90dda 0x23dc16c8a788dd3 0x4940a6479f8d86) (w 0x1e7e536879e8fd3 0x452528c6c311b1 0x12cc5194a6d80ba 0x2a360318a8c951f)) (q (w 0x2a46471838311d5 0x7ac39cc6ef0e71 0x1bbc3b64a938f42 0x1bbe37787608edb) (w 0x83a3b0ca37041d 0x190c15c473f8e7e 0x2a5603183e6946f 0x8723d3c7a70829)))) (q (q (q (w 0xc5c10e43118622 0x1a845234a978652 0x9640f9821d03ae 0x220254cc637046e) (w 0x26dc5128a9b81aa 0x2a764de83cd06ee 0x1c2a54fc6070b65 0x1e623adc75b1066)) (q (w 0x3544344aa1938e 0x2a9606a886e9547 0x1ca553c9c70e61 0x1b2c46e4aa9803e) (w 0x1e7c54e80db1557 0x1e72556c2dd05b6 0x2ac63878aaf9022 0xa9a559c0db1501))) (q (q (w 0xa4415840c5818a 0x2ad630985b2854f 0x238a55bc0ed057d 0x2a6255cc2d901b6) (w 0x1a7c214804d0872 0xb0c33385f91577 0x171c33e866906ee 0x1a4255ec3cd0b8a)) (q (w 0x19f455e866909b6 0xb645128ab2957b 0x1340eb821906ee 0x2a8e3658aa2957f) (w 0x21a2560c6cb1181 0x2a8a561c16d02ce 0xf341bb8abf144a 0x2af402681d70432))))) (q (q (q (q (w 0x2a8e3cf8a9d155a 0x1c2a556c9d30229 0x1b540014abd9402 0x1b2c54e46d58dae) (w 0x2a7606d8a0c8daf 0xb6455fc0db11e9 0x2ada36bc6d71252 0x6544d04ac5868e)) (q (w 0x1b5a563c66b141a 0x24a236bc79f1546 0x126405c4aa385b2 0x216c06a887f02e2) (w 0x97c12c889b12ca 0x75c19d806300ba 0xb6416d892911ae 0x1f14376876b057e))) (q (q (w 0xeac48780f509aa 0x144250804d0372 0x4540b68aa28ddb 0x13543df86f10e12) (w 0xb3c48786ed01ea 0x1b5c4c384a10756 0x1cd640887348ddb 0x1bb455f47bf8e1e)) (q (w 0x2b2653284d48ddb 0x24a2565c0f50526 0xdf425f4acd8d96 0x2b460788114959f) (w 0x10a2376c79f0dd9 0x208c3864ad3824e 0x208e19d82be8e1b 0x220256aca630c6d)))) (q (q (q (w 0x23dc5128ad781be 0x1b2c56a82cf136e 0xfbc2e3804d06ee 0x19a434885030786) (w 0x12ec36b867d0dda 0xacc56a4ad98af6 0x2b6e16c892a95ab 0x2b7648d82d31205)) (q (w 0x289446e80df10d1 0x289649288f9059e 0x236a56fc0ef110d 0x289416c82d301b6) (w 0xf0c56c8ad506ee 0x19a4348850307de 0x19f425d86d70dda 0xfbe2e3804d0af6))) (q (q (w 0x1b5e48c84f314e1 0x25a4376c4ff07a5 0x1b2c4bc4a2586ee 0x29a45128a5d14e3) (w 0x1a441f785c7009a 0x294a56ac67d0cd2 0x74436b8ad50996 0x1341bb8259039a)) (q (w 0x19f434883ef0b8e 0x130433346d78cd2 0x2b56537869094a7 0x130454c4ad98996) (w 0xf4c21184c188b2 0x132c2bd83770a06 0x13fc5384ae1809a 0x1a441f785c515c2))))))) (q (q (q (q (q (q (w 0x2b8633e85c70cd2 0x116454c865d14a5 0x246449284ff07a6 0xddc0eb82c315c2) (w 0xfbc2e285c7009a 0x1b5c334867d0d22 0x19a456c4a538996 0x171c0268a5303e6)) (q (w 0x13fc4b44a538cfa 0x29c448c4ad9878e 0x7cc5378a5d15c3 0x1a441f785c7009a) (w 0x199a0f9c6690cfa 0x140c1e684db1576 0x171c2bd837712e6 0x1340eb82c30b8a))) (q (q (w 0x28944c184c08587 0x2b640f982c309e6 0x171c02686d714a6 0x19f434883ef0b8a) (w 0x19a456a41f38cd2 0x130614982bc8587 0x19a434884f30585 0x278c0ca8a768587)) (q (w 0x18c54c863108de 0x2b644b4895509b6 0x2404472897914ce 0x75c10c82c31192) (w 0xb7416c82d314c6 0x19f41d5869103e6 0x17142e3804d0372 0x7ce33486a707de)))) (q (q (q (w 0x85a161c0510229 0x13433e83770786 0x191415e42178b8a 0xe8c2db44db89aa) (w 0x1b5e33e8a5c8b8b 0xddc1e985c714d1 0x85c36b8259009a 0x18c08a42178432)) (q (w 0x85c16781d6944b 0x25da10bc04d05b6 0xfbc10b8a538f3e 0x17940f4421783e6) (w 0x1d8c15e4a69832a 0xfbc52946f18de2 0x299c48743ef83e6 0x2ac408a4763930e))) (q (q (w 0x299e0318a6894a7 0x29be465855111b1 0x54253bc1230191 0x26f2527c14f149e) (w 0x21fa3b1c1b90ec6 0x5440b88a9981a6 0x8dc4e5828f1136 0x24a4031816d0c6e)) (q (w 0xb4c16282c711ae 0x25943b182d503a2 0xf0c3cf88f5130e 0x118422c8465079a) (w 0x85c0f985c70756 0x1a4452e86ec83e7 0x7cc10bc66d06ee 0x7ce026867d07de))))) (q (q (q (q (w 0xb563f087ed0b55 0x139a1f7c8370e5d 0xbec33346ed895a 0x27cc3e742fd85fa) (w 0x13523b1c567082a 0xb06160879f949a 0x2b2a188c31d0621 0x2b2c47b431d8942)) (q (w 0x1a444bc866f0942 0xf0c2808989042e 0x85e1d5867d078e 0x19b44e5c0db12f1) (w 0x2ac633e869113e7 0x13f44c4831d12f1 0xc761d58ab109ee 0x1a4412c84f714d5))) (q (q (w 0x23dc16d866f03ae 0x244410b8377063a 0x7cc0dc804d132e 0x272a10bc67d0b8e) (w 0xc764f9869109fa 0x265c10b82cf11ee 0x2b4a10bc1f30cfa 0x27540a8814d08ca)) (q (w 0x29d41f349f386ee 0x29ae031838303d6 0x132253ac52f1101 0x190c2d24ab1895a) (w 0x3b45568ab69577 0x140a56ac33d15a7 0x135a56cc3cd0786 0x16fa571c3b10ac6)))) (q (q (q (w 0x219a572c4d50c82 0x47450a4ae781aa 0x16642e7411d8236 0x28fc1f54ae98cfa) (w 0x2bae2b684e2947f 0x2bb6259856909c5 0x1a1c08084b509d1 0x18c02e884e95df)) (q (w 0x2bce55988e495e3 0xc8c10e4af58cda 0xdf42dc43138626 0x1e26416878895ef) (w 0x1e763ce89fb09a9 0xf9a57cc8330fe5 0x12542004aa19542 0x2bf601381b295f7))) (q (q (w 0xf9a3cec79d07cd 0x29543ce49cf939e 0x172a3cec3db0942 0x1fdc2e14aff8b32) (w 0xb043e286430fc2 0x287c2d142c189aa 0x23c44ea88848f8b 0x20443fa49d591c2)) (q (w 0x1ede57c87b6943f 0x164257cc4850b21 0x15b42c84b018ade 0xfbc3f84b03890a) (w 0x22c046876087df 0x4ec09e811b0232 0x18fc35f408d82b2 0x56616a87ba8237)))))) (q (q (q (q (q (w 0x170a16ac8110fd5 0x49417f47bb8756 0x1bb627786ec8fd7 0x1fc62f385dd12b9) (w 0x25da582c6070d65 0x1042e74b078d82 0x2c2e24a86369613 0x173a372c6e50005)) (q (w 0x2c3e2cc8b0d8d06 0x2442588c06107d5 0xec41604b138d82 0x2c5e04980b8962b) (w 0x199a58cc5950b81 0x1e143c14b1b85ea 0x2c762ca85c28f07 0x27ec4e14b1f8762))) (q (q (w 0xe640d947f58fea 0xfc02280b093f7 0x18241cb85b09643 0xc9418a821c9647) (w 0x2c9e2cc85c8964b 0x2682594c65b0b71 0x6ca595c9650706 0x1a92596c0230476)) (q (w 0x17d431446a58bf2 0xf661bb83d88c53 0x166a1eac37707a9 0xddc1e9459b86f6) (w 0x12e61bc84b887a7 0xe921d4c3750751 0xdd41d343a586ea 0x13ae27a84ea874f)))) (q (q (q (w 0x18521ebc37707ad 0x17d451346158be6 0x297633f8a5c944f 0x312563c669158d) (w 0x17ac30240c585f6 0x180e2f5860285f7 0x72a0e3c187038d 0x61c0e441cb830e)) (q (w 0xa6e0c4829a8393 0xe421c9c36d0725 0xdbc1dd439186da 0xefe1b783be8777) (w 0x187a1dec36f0779 0xdb41c746058bda 0x18762f6861c871f 0x6822cbc5ef0b2d))) (q (q (w 0x19dc51841a1830a 0x28c63388ab48c3f 0x2c7a2e2c6770b89 0x3bc57145d78bae) (w 0x2b8e07c8822956b 0x27ca515c3751455 0x57c56a49f382ea 0x29ae2f28a6a95ab)) (q (w 0x25a57ac66f15e9 0x6140cf4097801a 0x1b8e3718002833f 0xa36cc6d90005) (w 0x1bcc01c40038dbe 0x1b7e39d820e8073 0x83a379c73d041d 0x1d1c118420f8e82))))) (q (q (q (q (w 0x1cee3aa829a8463 0x105214dc7570535 0x1e9420a473d8f46 0x1d1e3d484148e83) (w 0x10d220ac7ab0829 0x1f2428944358f5a 0x144e3e585128eab 0x191a2cbc7e50b2d)) (q (w 0x206c3234757902a 0x1e9640c86468f47 0x1c6a323c8170c8d 0x20dc3aa471b906e) (w 0x8c641982308eab 0x144a21ac8330869 0x20cc3ab45139066 0x1c0640887008eaf))) (q (q (w 0x1c42381c7e10e05 0x1f8438e47118fc2 0xe63f080388e3b 0x1c1238cc7850e31) (w 0x20ac3ba47058f0a 0x1e1641587cc8eeb 0x1b7a3d4c82b1009 0x20ac39e46df9056)) (q (w 0x1eae41687fc8e7b 0x1bca36cc82d0db1 0x20b43a046f3905a 0x1c8e40e87228e83) (w 0x1e4a3c5c81d0f15 0x202c3924793903a 0x1d3e405874e8e4b 0x83a001c80b0005)))) (q (q (q (w 0x1f5437e420f9016 0x1e363ea878c8dfb 0x1d1a371c7d50dc5 0x1dfc37f47478faa) (w 0x1ca63bf87288dff 0x423a9c77f0ea5 0x107c008477f928e 0xde61bc8010883f)) (q (w 0x421bac3750021 0xdac00847ad914e 0xdde1bb801086d7 0x421bdc37b0021) (w 0x109400844198832 0x1f264628010884b 0x423e5c93d0021 0x245400847cd9262))) (q (q (w 0x1f864a780108fab 0x423f2c9530021 0x23f400847fd926a 0x202e4a08010900b) (w 0x42408c9390021 0x2134008481591c2 0x464368010902f 0x10a2007c00f0851)) (q (w 0x3421440098012 0x10a60c58596801b 0x256a04bc005012d 0x10022cbc5e70bc6) (w 0x6ca40cc4950732 0x3c4a5481b803e 0x20764d78009001a 0x173a415c9c70b49)))))))) (q (q (q (q (q (q (q (w 0x1db415d482d8d0a 0x20de1a389d89067 0x17ac11384311429 0x1b6a426c5a50b4e) (w 0x134c26b84a90766 0x1e423b843490db 0x259a21ac5fd0702 0x268a453c9a30706)) (q (w 0x26f2462c9670bc2 0x23aa470c6cf0d92 0x259247ec8e30bc2 0xaea48ac9a10bc2) (w 0x1e1c1c749318522 0x12942518838926b 0x24f655d82ba9273 0x8724a0c6c31375))) (q (q (w 0x2ea140c28104f2 0x63459681ed00a2 0x39c36d494783b6 0x190c14b884c929f) (w 0x256e32e84e892a7 0x1faa55dc1bf1631 0xda414086a1053e 0x45415b81ea963f)) (q (w 0x65c14b8760965f 0x79a598c1e90572 0x322599c187030a 0xa84064c4b501fe) (w 0x242c1404b358246 0x1c4c5974847908e 0x24c41584b2f8e72 0x3c43724931821a)))) (q (q (q (w 0x45406c80cf166f 0x16c02986e49673 0x2cf60678b391677 0x1b9414b80e70575) (w 0x6440de81bb0e8a 0x2cfe0f681eb032e 0x39c5a0c2990575 0x2d0c59d8b3e9687)) (q (w 0x2cfe165890c9677 0x2d1648883531139 0xac25a3c6450575 0xc3834b49831a) (w 0x2d2e07681148e0f 0x168c2d28197071d 0x2d3e01383a6969b 0x20725a8c1bf0b85))) (q (q (w 0x15cc40e4b538a4a 0x32c3714b558aea 0x138c1e08b5296af 0x2d66256853716aa) (w 0x24006800f0fa9 0x254e0ee895296b7 0x61415e811103d1 0x1ce43b681870312)) (q (w 0x18c1c183ea8223 0x2d7e0de82bc96bb 0x26dc004800d0fc9 0x1f403580ba96c3) (w 0x2c5e0338b1680d7 0x2d8e02980eb0229 0x6140c585a51161 0x253e078894e96cb))))) (q (q (q (q (w 0xaea5b3c1070fc9 0x40c5034b6981da 0x4540688b36940f 0x13c45ac4b378196) (w 0x13b429b8b5496b3 0x258c031811501c6 0x1b6a5b5c4ad16b2 0x1dea5b6c0d9019e)) (q (w 0x1dee1748349041e 0x1c9a5b7c33506d1 0x252a5b8c1a10dc6 0x207258bc06b162e) (w 0x19ec4ef4b738a4e 0x3fc081894a96eb 0xdc41b684be96ef 0x44416588a296f3))) (q (q (w 0x27e403f8b2096f7 0x27ac03380930206 0x12640358b1f0fca 0x2cd419689b710ba) (w 0x814105827493f3 0x3ae07588389643 0x2df6158829d05c5 0x14c08a803303d1)) (q (w 0x1d2a5bfc7390e26 0x10bc13a82fb0f56 0x1fec17d4b81844e 0x89c2178b838e7a) (w 0x16c0f44b858bd6 0x1e3413a838f0492 0xbec40188010ea6 0x200611385a10862)))) (q (q (q (w 0xda25c1c5eb1705 0x6340f44b8793d6 0x9d436f87489713 0x1cf639e87ae9717) (w 0xdcc5a647af88fa 0x11f43d887890e82 0x190c0ee82b8971b 0x20a43b685a30b56)) (q (w 0x138a5c7c821138e 0xbea5c8c683078e 0x1b943c74b93844e 0x2e561b6801b071e) (w 0x2cdc5cbc53b1101 0x200c4bc89511176 0x17bc5a64b9985f6 0x1e243d58b93171a))) (q (q (w 0x139a5c6c47d0f62 0xaf25cdc4ad09e2 0x1c4c3b6811503c2 0x65c00d85aa973b) (w 0x2e7e07380f10db2 0x2d945a68643173a 0x10443c487ab1726 0x20a423e8b8d0f62)) (q (w 0x9d25c6c821138e 0x2a325d0c6d50e92 0x2c825d1c36f06da 0x159c3b187d30e9e) (w 0x2e960c682a69643 0x2e9e4e385a50eae 0x28e25d4c24704e9 0x170a5d5c5f504c2)))))) (q (q (q (q (q (w 0x3ac3b14bad8c86 0x1d8e165891081d7 0x2ebe1258249057d 0x7a25d8c24b0571) (w 0x290a5d9c187030a 0x3825dac5fd0712 0x1a0c5cd40e18e0e 0x24aa383c9671356)) (q (w 0x170a5dbc9110596 0x92458c4bb9806a 0x3c45ce4bbb849a 0x2e2c3a582970db2) (w 0x5dc4fc4bbd84ea 0x26f44b3885d1102 0x19d419082b093f3 0x2e245dfc9f91136))) (q (q (w 0xafc14880d5021e 0x2ef412582490572 0x2de45ae892b01b2 0x1ce45008a73019e) (w 0x20a441088270eda 0x2e261348bb70d16 0x16945e0c2d51049 0x22725e1c5950d16)) (q (w 0x24ac5e2c0d513f2 0x1a2c4108a430706 0x2c825e3c269044e 0x103c20484131286) (w 0x10265e388bb1712 0x242649182cb1211 0x12fc1c480cf1071 0x280406c8b6316f2)))) (q (q (q (w 0x250e41488210e26 0x21325c4c2cb1225 0x2de40f189430416 0x4543218645052e) (w 0x1c4c5ce8a01138e 0x3b434588291042 0x7745e1420b976e 0x18142038b191726)) (q (w 0x207c5108bbb0ace 0x11542df49438d16 0x1ea44a1844f1793 0x1d2c3a487ab0f0a) (w 0x207c5108bbb04ea 0x169a3c2c5950d16 0x2c8436d81970716 0x2e3a1c5c5670fa2))) (q (q (w 0xdb420287a99726 0xae407886430716 0x92c1248b43057e 0x1f4c3d5874f04ea) (w 0x20a43b685670f9e 0x2e7a1c5c821138e 0xa5c3d58b9d1726 0x104413a8b8b0e96)) (q (w 0xfa45a6474f880e 0x1e5440183bf1726 0x78c0cb86e50f1e 0x7a403188008fa3) (w 0x1f44590c5a50b4e 0xafc15c80f10c86 0x1db412582491686 0x20844e388290e72))))) (q (q (q (q (w 0x1f46345882714e6 0x101c3e884130e9d 0x20a43c2838b0822 0xe2e3458821138e) (w 0x16c2d583e91729 0x3c407386d9032e 0xa5c3d58b9d1726 0x104613a8b8b0e96)) (q (w 0x1b945ca88030f51 0x29cc0f1819707d2 0x20a43b68b43104e 0xae407886431642) (w 0x10441258249057e 0x100c205840f089e 0x1ce44e38a730716 0x20a441088270eda))) (q (q (w 0xe2e45d8bb70d16 0x1444208c12f01c1 0x484208474f8036 0x6c36d87150e9e) (w 0x190c1b98b9d01ce 0x2dfc4e385a50b56 0x1a2c41488210e32 0x8941108223176e)) (q (w 0x10241c58203044e 0x1b92112c8bb0552 0x78c0cb8115017e 0xc8418f887e8717) (w 0x104638389788813 0x1692383c2cb11f5 0x18c0f185a71002 0x2e744e381150c86)))) (q (q (q (w 0x20a441087130e72 0x82c5db80ed0d16 0x1604112854d0aae 0x1b3436388bb0afa) (w 0xcc5dc420b8da6 0x1ee03d80aa844b 0x1d3e2b38091080e 0x1d3c201845700f5)) (q (w 0x1b6c3eb86f50df2 0x3645bc80d5167a 0x17408a80e701e2 0x5c04880aa80f7) (w 0x1f3c3e986d90dc2 0xefc1f4841088af 0x1ffc40487951286 0x29cc2a386db0dca))) (q (q (w 0x20a43828457104e 0x200a370c26d0d16 0x2ac17d80910dfe 0x65c00d80170b56) (w 0x115c2b384070dc2 0x20a4382826d04e2 0x115e3458821138e 0x10144a68b990b45)) (q (w 0x1042370c36d06e6 0x113c22a83e91576 0x39c03d86e108ae 0x29cc08a80e301e2) (w 0x1c1450089c71442 0x208440f88270e26 0x22ec5db868b1052 0x9b4138805d0a8e))))))) (q (q (q (q (q (q (w 0x290c410868a80f7 0xe2438280ab0866 0x10cc414868a8867 0x36409c80e501d6) (w 0x1a2a219c05d022a 0x10cc22bc711104e 0x1bd638389128867 0x5c070807901d5)) (q (w 0x45409c80e50156 0x20a4389870516c6 0x242437a84330d16 0x1ec02e88bb0552) (w 0x4543898828802f 0x3b4055c68b00f3 0x15342ab801701cb 0x15f4105805d00f6))) (q (q (w 0x1b1c36686d30b02 0x3640678ba0802f 0x2e5c4de407b978e 0xd2449e40eb92f2) (w 0x9d410182270442 0x4e65d787790e9a 0x1d22075c16701d5 0xa5c13a83490eea)) (q (w 0xafc0f482bd0442 0x4e45b68113037a 0x3ac0868b79175e 0x1ce43b6816b0222) (w 0x190c5c085a481d7 0x4545ce8baf03c6 0x2efa088c7130eda 0x19140c684bf0706)))) (q (q (q (w 0x92415c81e90522 0x9a4495807b0496 0x2de441487390eda 0x35434588211402) (w 0x271c08880f1021e 0x1ee34588291042 0x2e4a089c42d071d 0x44c2d58139885e)) (q (w 0x1b6c37287ff0f1e 0x102c2028b8c8417 0x18c02d81e30416 0x78e3458821138e) (w 0x18fc33a8321174d 0x26f2105c6450c86 0x153636384338d9a 0x9d412582a70571))) (q (q (w 0x7740cb86db0e9a 0x2e1a0eec18d0442 0x26dc42e889d02ee 0x17bc5de821f054f) (w 0x2e042d585a50036 0xc840ee81e90492 0x9a449589bd0cea 0x3c439c876d0d8e)) (q (w 0x20844e3811101ce 0x1a2c41486d30d9a 0x10145d18b8c8aaf 0x1ec0f185570816) (w 0x39c078882714e6 0x1b1c50080eb0222 0x1a2c4148821138e 0x2d9203dc6d30d9a))))) (q (q (q (q (w 0x1b4c03d82071702 0x1a2c41089c70d9a 0x1cfc34e8ba680f7 0x26f44da86750f4e) (w 0x2c320f1c4090b3e 0x259c4d58405878e 0x6e42abc5930817 0x24ac0f181e90b4a)) (q (w 0x2aec25e8bb3138e 0x203c5c986051486 0x2cf406a86db1006 0x2ecc50080d916f2) (w 0x78e08a80e701e2 0x144a25ec5950b45 0x1b6c20a873f05da 0xe2c31d86410bde))) (q (q (w 0x16ac5c785a3032e 0x2e544de86e11732 0x2ecc07880e703c6 0x11ec2398479022a) (w 0x1ec02e827104da 0x28843ef80eb0b06 0x1c4c39c8a01138e 0x20a4410881f104e)) (q (w 0x1b343698bb70d16 0x18c0f4407b8d8e 0x78e3a5827481d7 0xbb6206840708f9) (w 0xe2e39a88250d15 0x442239c2cb1149 0x1f7c08a858300ba 0x20844138713138e)))) (q (q (q (w 0x2edc076868b1052 0x1b1c00b807b02c2 0x1b6200bc6d30d9a 0x27aa03dc0f101ce) (w 0x1ec15e41118c1e 0x2e2c13a82970e96 0x167e33d897680f7 0x21741e3849907f5)) (q (w 0x1692370c9671356 0x18c1f446f58b26 0x1bfe23883e88df3 0xfaa383c02706e9) (w 0x183c0d9474988f6 0x1dd636389a28e9f 0x2b423bccb4916fd 0x640f4478580a6))) (q (q (w 0x1eae06a88768f53 0x24007800d0f95 0x5e00b87748f97 0x1f460cb805b03d9) (w 0x7aa2cfc6750b3d 0x29cc41347d38e6a 0x87404a87e09003 0xac44d9829f0542)) (q (w 0x251c05c80bb00fe 0x5f424c828d00d6 0x144204887f10b6 0x9ec10e409580ba) (w 0x24f64928b5a9213 0x250e216842f1485 0x25e21c5c38b03d5 0xdc41c4947972e)))))) (q (q (q (q (q (w 0x128c252894308e2 0x7ac25f8b5d07ce 0x209c39c8a0114e6 0xe0c03188291042) (w 0x2c36146885c95a3 0x290c5bc85eb15a1 0x2b461c188211402 0x2c862f585ef0b45)) (q (w 0x24aa5a4c0ed0579 0x2d8e3638b5b8da6 0x167c4a3809512c9 0xaf40718410812b) (w 0x64417d8b4d0c86 0x10463fd878703ce 0x8b41178121025d 0x77c2d582fb0406))) (q (q (w 0x1b6c3fd87150822 0x14c02d80cb0daa 0x20a438c87390eda 0x2aec3458821138e) (w 0x100c2068455071e 0x1e1c40f8a210a8e 0x14c34580cb0daa 0x2c74208412180b6)) (q (w 0x8b4117812e8823 0x10440ef85ab05f6 0x159c2038511071e 0x1e1c3fd81210776) (w 0x1b6436a87910f9e 0x288404a89510196 0x1db439c8719138e 0x1a2c4148821103e)))) (q (q (q (w 0x16c2a388bb0ec6 0x43c15e412180a6 0xbec5a6812f8c86 0x8be20181e70322) (w 0x77c17dc5570b4d 0x113455d822f0372 0x288441089c70eda 0x1e1c08987fb103e)) (q (w 0x2ccc02980cb0daa 0x16c34588290e72 0x168c0ef812e845f 0x8bc23e842f0b56) (w 0x1b543d887870226 0x160c04a80cb0db2 0x271c3ef8b3312a2 0x2084413876d0e72))) (q (q (w 0x4843b1868b1052 0x25602d805300ba 0x44e15886630815 0x6e40df89bd0642) (w 0x1ce40f681eb031a 0x2543b1868b1052 0x1b342cf86c716c6 0x79c5d28b48812b)) (q (w 0x77c0df82fa8243 0x13241be81210372 0x259c4bc84ad09e2 0x271c2cf89bd0642) (w 0x8be32a85d0825f 0x1c4c39c812f0229 0x1a2c41488210eda 0x2545b1876301da))))) (q (q (q (q (w 0x2d8204ac6cd0d8e 0x25e44d58525079a 0x15d45b0412f89da 0x110c0978515113a) (w 0x197c33282a10d66 0x26f419082b10cb2 0x7ac071818d037e 0x1c4c39c811503da)) (q (w 0x167c5db868b1052 0x394488412f80c6 0x18c5b1812f0596 0x1b4c36686c7012a) (w 0x287c4124095802e 0x2c345e240e58d16 0x6fc089412f80ba 0x7b40f5818d0372))) (q (q (w 0x26f433a8321025e 0x44e34588290e72 0x12640be806b0751 0x2c3442e86e10a7a) (w 0x4840df89671102 0x17420489bd0cea 0x3b408a80d500a2 0x3645998ad10226)) (q (w 0x20a43b687130e72 0x1b3436387630d16 0x5c04a84bb16c6 0x2c3456889f880d7) (w 0x1f444de8947113a 0x1a2c414873916f6 0x5840b380170d9a 0x5e5b1806b02d6)))) (q (q (q (w 0x12240a58131016d 0x40c049800d0aea 0x26c24480b680d7 0x18841e6846c812b) (w 0x44e2ba809b0912 0x48641f853b10b5 0xdda00bc6c7002d 0x183c122412f801e)) (q (w 0x5c3ba413180fe 0xda40888638802f 0x5c2f187748223 0x9ac1378742802f) (w 0x188c0e885ca85f7 0x2400687fc8817 0x2622208c983001e 0x172200bc0170d8e))) (q (q (w 0x13a222ac4ed0cc2 0x11f634383c9020e 0x127c1d58a89097d 0x142c1c184e709ca) (w 0x12fa288c96312ea 0x14a440e45578946 0x1bdc04745678a7a 0x1b8636589ba8b3f)) (q (w 0x1c6600b8715924e 0x1dd65bb8b5509c9 0xfaa412c3ef03d5 0x26ea41fc70f155e) (w 0x2a9c0f44947802e 0x27e62ca81bf0b4e 0x2d4a544c6c3128d 0x288455d89a7079a))))))))) (q (q (q (q (q (q (q (q (w 0xfa420a87970856 0x13b443e83ab166e 0x22dc28884ad0a76 0x267c2f28949135a) (w 0x7a2568c96300c6 0x6fc55d83ef87de 0x1a0c15889a7031a 0x267c2f28ad10cb2)) (q (w 0x20e2568c96300c6 0x2abc1f583870702 0x39c0788ad10e1e 0x25244d688b701c6) (w 0x258c031899f0bca 0xaec5d7895295a3 0x271c4e882bf12a7 0x2b4408a870b0e12))) (q (q (w 0x22dc2bd86b90d6a 0x2cfc03185e51292 0x151c4a385550a96 0x2a244dc89e70642) (w 0x267c4c2871912c6 0x183c31c4b37802e 0x4460bb8110969b 0x2cdc237847b10b2)) (q (w 0xc844b189af04d2 0x226438c8a891372 0x2cde00b89470ab2 0x2cec1f583810829) (w 0x1c3c4e88735155e 0x1ad456881150e12 0x26b445b857b0d72 0x18c4cf85e51292)))) (q (q (q (w 0x152c2aa854712c6 0x261459f8b370afa 0x26e419089e7128e 0x2b4600b87191512) (w 0x63459bc1bf03d1 0x196434182b1134e 0xeac4ba889916d6 0x4541f48b5d01da)) (q (w 0x1f6c38987390f36 0x18c2f285830fc6 0x1bf4406861c8f37 0x6ec31f808f0d7e) (w 0x2b1415d802f037e 0x1c6c4e88835027a 0xd1c07681150e12 0xbc0888898805f))) (q (q (w 0x11ec2388859051a 0xb2c486879b08de 0x26e44f3832115a2 0x258c03189471512) (w 0x5c4c2899f135e 0x2ab415f402f8e32 0x1acc34f881c811f 0xda44f5860f0106)) (q (w 0xa344d789b913ce 0xc44361808382ee 0x2ec05c80990136 0x2164146849902ee) (w 0x1bf64d7805100ba 0x2e6c36d80d912e9 0x22dc07180e701e2 0xfbc2e1471b9292))))) (q (q (q (q (w 0x3c437283bb032e 0xfbe0df859501ce 0x2cea3cdc3410e85 0x274439a82bf12a6) (w 0x1c2c384870f138e 0x1e9c20a871b167a 0x20364a489ad116e 0x12fc2fd818d02b1)) (q (w 0x199424f86b30562 0x2d1c25f41598cba 0x1c2c3848a0113a2 0x13b40718953822a) (w 0x14a440e83c102b2 0x10ac1c480d510fa 0x1ae45ac8975101a 0xc8459f854b0aaa))) (q (q (w 0x5662a385591132 0x1e9c20a879307dd 0x1db410582b887df 0x1ad455d87f90fe6) (w 0xda2105c1bf0d72 0x82a406c28d02ee 0x1a0c35989a70bf6 0x279c19081590ca6)) (q (w 0x261459f86c31372 0x1d449c41599376 0x2442c980a90eae 0x6e40de82b50b9e) (w 0x1d0c138819103ca 0x1d61a086bb068a 0x2d0c0de80d90db5 0x1cd43808075057e)))) (q (q (q (w 0xa3424c811080eb 0x1c3c4e880748153 0x1bdc59e870b0e12 0x1d0420a87470e36) (w 0x25244d688b70f4e 0x1d61e386830a8e 0x1744236804514c5 0x207424186210c6e)) (q (w 0x10ac06a887d0a52 0x25d4054885900ea 0x1b0c4dc832116b2 0x17644d38683078e) (w 0x156444c86fd02b2 0xacc4dd85550a96 0x267c4d78547167e 0xbc38c8017130a))) (q (q (w 0x2aec22885c280eb 0x4460df85950bb2 0xa5c14c83430ec1 0x5660768b49057e) (w 0x6440f382270b49 0x1db439c89c702b2 0x160a0acc7f90fe6 0x12b45c8420b8892)) (q (w 0x1d3c15842b589e2 0x138c32986590d66 0x14dc292881d0782 0x2dd436189b90642) (w 0x76c33d84ad09e2 0xa7c01382b088a3 0x183c306821d0752 0x18dc31c83fb0c46)))))) (q (q (q (q (q (w 0x1e541dd454b878e 0x288459e81110b86 0x16543f187d90e26 0x1fcc2e14555837e) (w 0x16543d783bb1286 0xbb63d982ed0f2a 0x22640bb80830175 0x22dc223811102b2)) (q (w 0xc841468949135a 0x20e0df85951372 0x20c17680cf0dc9 0x269c0df85550b06) (w 0x26e44f383210a96 0x1144041c9750d86 0x25244d789ad116e 0x1d459f83db133e))) (q (q (w 0x16c0288947130a 0x126438c828d00a6 0xbc00b805d10b2 0x2ec0a080b482b3) (w 0x1401284ed0212 0x20741d484b3000e 0x18dc31c8621087e 0x1a0c1e382b507f6)) (q (w 0x12640ac85d9134e 0x14402e8859051a 0xbc59f82b3133e 0x50600b89850e32) (w 0x56608a89d31589 0x13943ba80e31132 0x14dc292881d0782 0x269c0df86c31372)))) (q (q (q (w 0x12b42788b75056a 0x1724310881c88a3 0x21f433084b30a7a 0x45407180d509da) (w 0x35443e46bb8d06 0x188440e85290dfb 0x1c0631c86370c1a 0x1a842e8862d0d65)) (q (w 0x9ec0f5821d0372 0x160a38dc2690506 0x1c6c3ed870108de 0x1aec387870d0e6a) (w 0xc844d78683078e 0x56607681588e37 0x144c3238297023d 0xfbc3f98a1f0d32))) (q (q (w 0xeec23c85c31272 0x14f440e844705da 0x1e5443e87170a52 0x36459c80d50006) (w 0x22dc08a8785019e 0x5642ca8949135a 0x3c4598411f837e 0x1adc0c88b43057e)) (q (w 0x1cd455d81e90c36 0x1c2438789d11442 0x26b445b8583023e 0x1e1208fc1bf1292) (w 0x47c3f185550e26 0x26e44f3871b134e 0x22dc22889750d86 0xbb61ed89851292))))) (q (q (q (q (w 0x1744236804503ad 0x146c306862d103a 0x1a8414f82ff0d66 0xa0c13d821d06c2) (w 0x1f6c2c1846f0e02 0x279c19086bb0e1a 0xad44ba86c31372 0x17644d38683078e)) (q (w 0x2cfc159814105da 0x26144cf89af03b6 0x1d40178719002e 0xf1c1ff4141928e) (w 0x2d4307808885db 0x15dc23384690c6a 0x14dc29d8b550a4a 0x13c45ba86c31372))) (q (q (w 0xa344c2857b095a 0x26b445b80830932 0xf6c4cf8949135e 0x261403a8141167e) (w 0x14c02d8051128e 0x216424c8719051a 0x20e017801700ba 0x26e44f383210a95)) (q (w 0x269c17684f10d86 0xa3424c80830bb2 0x26bc028805d10b2 0x1c640178947133e) (w 0x1afa041c017130a 0xaec2e8863f0c2e 0x5644e888350372 0x45444c8709068e)))) (q (q (q (w 0x2dd427480e316ee 0xf1c34184ad09e2 0x120c246881c8777 0x22640dc815887df) (w 0x18343168b550ba2 0x9ec10e86a10d66 0x14541f787010506 0x1b0c4dc89e70642)) (q (w 0x1a0c1e383bb12ea 0x1b0c4dc43bb935e 0x155223cc53708a3 0x197c08f87e30ef2) (w 0x279c190860d0d66 0x11e44ba86c31372 0x6fc0ac889916aa 0x20c1dd89a70bb2))) (q (q (w 0xf6c4cf8949116e 0xbc03a8141167e 0x251c00b89850e32 0x2cc4371879a805f) (w 0x7ac0f4826d032e 0x2dca03ac76d0e72 0x1f405b40838a72 0x1ac04d8489083e)) (q (w 0x26bc04185390a4e 0x2da041c28d166a 0x146c0a2853f0872 0x14445bb807d0266) (w 0xc7c4cf857b0d4e 0x47c2b389b8823f 0x20c14686830226 0x51651087ba8283))))))) (q (q (q (q (q (q (w 0x47c32486590561 0x4c44f5411f863e 0x63408f89b906d2 0x26bc0a089a713f2) (w 0xe0c2f2828d063e 0x267c4b1808312ea 0x2dc0a381328107 0x20c5aa80810926)) (q (w 0xa3418f896300c6 0x20424c8b168103 0x2cfc42c8b35051a 0x5ac43e89271132) (w 0x5540b3816d02c2 0x5e00b8985005e 0xe9a017c6cb12cd 0x1c040c4c9087a))) (q (q (w 0x47e35086b28107 0x2d0a098c063005d 0x4c448b414193a6 0xd740f5413180c6) (w 0x268a0a3c70f0e6a 0x183c359426d8d96 0x4221ddc21d1472 0x11e627384e30096)) (q (w 0xb3c288c6cb1221 0xdf41f3454b802e 0x4543878aaf0992 0x139c27180e30756) (w 0x19fc33784ad09e6 0x191e55e84be8aab 0x23e235dc6c31255 0x152e00b854b059e)))) (q (q (q (w 0xe9a380c00d0e0d 0x144447c47178012 0x1c6e3b687f88e33 0x253c36d81410229) (w 0x5c52e8a708283 0x24642f285548e9f 0x5c3a7891f122e 0x253c08a45558262)) (q (w 0x6443fc873f0e26 0x155c3a34775832e 0x2d7417d847108ea 0x280439a8aaf03d6) (w 0xe0c2f2870b0e1e 0xefc2388b5c8ef3 0x29ac59789f90f42 0x1e5439f835d0322))) (q (q (w 0x1e1406c8b39129e 0x17943bcc779022a 0x1e6e19c83370706 0x2c843f7835d165d) (w 0x22ec4a8879a86bb 0xe0c2f2833d06ba 0x168c09c8b5c86bb 0x1d943b489c7155e)) (q (w 0x1ffc39f82970572 0x16544fc81970282 0x23c07883830bca 0x94e129872e8273) (w 0x4e439f81eb052e 0x27e40cb81410322 0x23c07883830bca 0x7ac399835e8273))))) (q (q (q (q (w 0x4e4104826b061e 0x65c0c881410ede 0x3c41c185e513f2 0x188422a4141811e) (w 0x14f43488b6115b2 0x22744d58529166a 0x1b440a089bd1102 0x19fc33782a90af6)) (q (w 0x3b407180d50976 0xc3e1ae86cb011e 0x2e8c3cc8a0116f1 0x1e5458c83be8e67) (w 0x28845398b3907ce 0x1fbc3f387ed0e26 0xc3c20785ed1642 0x23c07883830bca))) (q (q (w 0x169a187c73306ba 0x6140c58bb3154e 0x26dc0078b6086bb 0x18841e685d0881f) (w 0x26ac29e8529081e 0x1b4436589bd1102 0x6e40df80d50cfe 0x17941c1835d061e)) (q (w 0xf3422a402f805e 0xbc136430f8c42 0x28642c1402f802e 0x212423d826d96ba) (w 0x2aea22ac5e50226 0x115449089f90eea 0xd041a286b90d6e 0x17944918913114a)))) (q (q (q (w 0x24a4294853d127a 0x115606a88690d86 0x7aa187c67f061d 0x1db439c807503ba) (w 0x64430d8abb0ff2 0xc3c49089f90272 0x23c07180e701e2 0x14a429e893d08aa)) (q (w 0x1b0c4448929065a 0x2294337892b02b2 0x247c2f289231226 0x169a03ac0d510d2) (w 0x1e442c986f30322 0x11c41d583bf0b9e 0x271c5578b5d07ce 0xadc08a870b0e1e))) (q (q (w 0x6fc0dc85e50682 0x24f209cc1bd0376 0x254c071830f0a52 0x4e436189290a7a) (w 0x1d40df89211256 0x245c52a80d510d2 0xbc48f88a51246 0x4c400b867f0aaa)) (q (w 0x297448c402f8a96 0x2a3203ac0170e9e 0x200c1df8b93148a 0x4e62f283830f2a) (w 0x1de20eec33b15a5 0x17941ae83370672 0x9bc59842b78706 0x1e843b6873903d6)))))) (q (q (q (q (q (w 0x17941ae847116ba 0x1f742c1430f8706 0x2a3409c8aaf08ea 0x1e541c183bf14d6) (w 0x2d741358a928273 0x179409c8471061e 0x4e604780f101ce 0x1c3c0cb873503d1)) (q (w 0x3c409c8b390dca 0xadc0a0808f01ce 0x17941ae80d50da2 0x11c413641398706) (w 0x11d42c141418bca 0x9ac49c84be84d7 0x1e645578a010fba 0x1e540a083bf151a))) (q (q (w 0x17941ae80d91672 0x4e40de81bf0706 0x36449c41418552 0xfac1358471097e) (w 0x1c345008aaf0fb6 0x6f40a0870b0e1e 0xe0c2f2835d0272 0xaa44b389b512a2)) (q (w 0x4e636589a30a8e 0x5062b985751279 0x2224076834712a5 0x1b0c494853d0282) (w 0x295406a88691256 0x152c01780750272 0x20942e1402f8262 0x1d62ec8595037e)))) (q (q (q (w 0x7ac098c7bf0229 0x9ae14189088273 0x2682136c6c312ed 0xb6401742b78d86) (w 0xeac276402f802e 0x1164059430f81c6 0x138c03e80210136 0x149c0a083a7127a)) (q (w 0x12b427984c9087a 0x2224424867f0cde 0x5b40aa82d91586 0x1ea1aec16b02c2) (w 0x28840f58abb049a 0x1e843cb876d0e72 0x11560b6892a80f7 0x2aea03dc1bf00f5))) (q (q (w 0x24e430b84bf0f6e 0x11d41d583b508da 0x64403d8b5d151a 0x44c49089f9032e) (w 0x24f4223809b0912 0x24a4294853d0282 0x244c4528ac30d86 0x21240b088891246)) (q (w 0xe0c2f2816b02da 0xb3c47c845500c6 0x5b448f89171232 0x5c01782d906ba) (w 0xf041e4812e805f 0x4be2568b7480f7 0xff20a0c29f0561 0x75a1aeca1b0752))))) (q (q (q (q (w 0xf262e785c904c2 0x166a22ac49907fd 0x841fb44758bee 0xea41fb454b87fe) (w 0x19fc33786908aab 0x5c017859b89f2 0x174625a8378805f 0x1c3613e8099016d)) (q (w 0x246c399c6cb1311 0x3b4448402f805e 0x5c16c802e8e9f 0xbe3ca83be802f) (w 0x24ba1dfc05f0e91 0x71415e474996f2 0x1d0c39f86e3129e 0x113422485be8edf))) (q (q (w 0x2e400e80b6889b 0x1dd607688228b7f 0x22210bc2170b95 0x7605b80b9003a) (w 0x15c43bcc4810b21 0x1ebe23083d88f37 0x6ca3d9c66d0991 0x1ede359823d0c0e)) (q (w 0x2c223ddc38307cd 0x171c0ec47bf807e 0x270a130c04d04c2 0x176c46847d981f2) (w 0xe6c4fd47db918e 0x1b543c383908fbb 0x182c0d585b28f0f 0x17240f985ca8fdb)))) (q (q (q (w 0x200e2cc85b283e7 0x13a2411c5991505 0x16640f94825895a 0x3cc37248358cfa) (w 0x1e9c20a886d01d2 0x24264fe85c290db 0x250e4e68a2115c9 0x18e20ecc25903b1)) (q (w 0x41c4124947892a 0x254e24a8590904b 0x3d426a49fb89ea 0xf9402f884a9433) (w 0xdb41b7846f0936 0x29164e8881e87cb 0x254252ac5990ccd 0x1b0c49b4a6b8d8a))) (q (q (w 0x2a4e36589129513 0xb6c08a80631185 0xdc41b78a18955b 0x2b463638950957b) (w 0x230a569c6c112a1 0x207c3454ae585ae 0x24ca58bc9cd1613 0x17842d14b2f9432)) (q (w 0xdb42fd86071276 0x12544964b3186e6 0x2cee1e185c89673 0xdae007800906d5) (w 0x2cf64a28439090a 0x2c125a9c52d125d 0xc7c0944b558ce2 0x2f042d34b5985e6)))))))) (q (q (q (q (q (q (q (w 0x179c1f34b618d16 0x6ba5b2c36d06de 0x1a0c5024b6b847a 0xdcc1b78b50940b) (w 0x2b46568893696a3 0x25325b6c3990991 0x2d445724ad395a6 0x1754345881f1442)) (q (w 0x2e8c5724b739276 0x1784345882714e6 0x13c41fe4b7b9276 0x15562a5855496ff) (w 0x2ce25c0c53b10d5 0x1b244a843e587ca 0x20ce41987c69673 0x25425c3cb391225))) (q (q (w 0x225c6c9370d96 0x10041fe84590872 0x2e462438590971f 0x2e66273846109d1) (w 0x237a5cdc33d12a1 0x2da25cec2d901a6 0x1d5c3b24b9f8526 0x2e9e06a886a9743)) (q (w 0x2d425dcc43d0991 0x5b44894b518bbe 0x2efe1e38a1a977b 0x2de43da89cd1579) (w 0x1b144a64bc1925e 0x1fdc5398a8c978b 0x2f2e07a84d8978f 0xdc41b784f7165d)))) (q (q (q (w 0xdc41b78bca965f 0x2e7e1a38b9e9797 0xdcc1b882930f49 0x13f43a447a58d26) (w 0x2cbe59787c11402 0x139a5e6c4f70d21 0x237a5e7c4e30096 0x1c743b54bd181b6)) (q (w 0x2f5606d892e97a7 0x19fc3484bd78cda 0x13e43484bd98cd2 0x116c259800c97b7) (w 0xffc50d84e909ca 0xfc024867f09f2 0x2f3633f8bcc9437 0x19b433587bf06b9))) (q (q (w 0x141e586910c9a 0x2f044994bdd8cfa 0x2ab416c8bbc9783 0x244c5ce8b80955b) (w 0x1e9415d894d067a 0x1c4c55688df0526 0x3d43e38a4b0eda 0x2f0427e8937147a)) (q (w 0x24cc1b8836f125a 0x237c16c8a928f4b 0x1acc15785b2947b 0x2d4c29a8ba6955b) (w 0x2e0602f811496a7 0x237c46181bf1595 0xdc41b782d905ba 0x2db2549c9511526))))) (q (q (q (q (w 0xf3c2764acb8cee 0x2e762f3868a96db 0x2ef6329865d179d 0x2f0609d8bd30575) (w 0x2d925e9c56f140d 0x20062f3868b1002 0x21ac500852f0e91 0x24bc50c80d50f82)) (q (w 0xdbc27a84fb1266 0x25325b2c8fb06e2 0x18e25efc6cf0a5a 0x230c5988be18512) (w 0xf961f2868b0bce 0x280455782d51042 0xf92598c92d0f72 0x27344e38aaf103e))) (q (q (w 0x24cc50c87c10f86 0xdbc598874909de 0x2d9449688fb06e2 0xf965698b391226) (w 0x2cf2400c0611001 0x178c3454b31801a 0x28045ef8748967b 0x24fa5b2c68b1042)) (q (w 0x2dec4968b73056a 0x2af44998b651226 0x207c50089cd0e92 0x16742c4868b1042) (w 0x230c16b8b8696cb 0x2d9647d8b650bc6 0x18e435986a104d5 0x1b044a686070642)))) (q (q (q (w 0x19e459c891312a2 0x25142c78b651276 0x2d96360894c8b1f 0x2c145b24b738d42) (w 0x9ec188867916e6 0x2c164a8894504d6 0x119c1b5c00d06d5 0x251431c86370886)) (q (w 0x161e2c38b050a2a 0x24b4425880115c9 0x161c2c884950936 0x47a2c3c58f07ca) (w 0x2514598411f8c0e 0x212e21c8801890a 0xdaa2c3c587170d 0x151c26889331606))) (q (q (w 0x147c295884b0b22 0x207c50089cd0e92 0xb5c4618b3d1042 0x161c49d8b391226) (w 0xdc44a2836f0b1e 0x25141b543e587ca 0x161e3b68ac486d7 0x16da2c7c4b11595)) (q (w 0xf945e847498b32 0x15b41b543e5925e 0x14b4569484b8ad2 0xf0c1fb43e587ca) (w 0x2b9606f886a95a7 0x1e0607c8781106d 0x14cc41bcba7125d 0x5fc16f4b058a56)))))) (q (q (q (q (q (w 0x2ce619e82ba9663 0x2ce2572c52315c9 0x2d9616e891301ea 0x29843108ae506d5) (w 0x19a433588df125e 0x19f4348866f0cda 0x1e044454945928a 0xdbc2b5878192a2)) (q (w 0x1e02445c54706e2 0xdbc445836b0ae2 0x212c499854706e2 0x1db45cd82be86d7) (w 0x6fc07a8bcb0f8e 0xb6c16c88c31226 0x212c499836b11be 0x2d4c5e2436b8a8e))) (q (q (w 0x1e0616c891312a2 0x237c59880d310d5 0x14b4535894c9097 0x212c16e891317aa) (w 0x1e0446f83e51292 0x251449f836b0b22 0x23ec1f28949160a 0x147c291883686d7)) (q (w 0xdac247836b1002 0x23ec1f28949165e 0xc1618282ac86d7 0x19fc1e48a1b0b9d) (w 0x2f5c34843e5878e 0x166c46f84f90cfe 0x2a4c33e893e8b37 0xdac49b88fb0d22)))) (q (q (q (w 0x166e334859b1266 0x24ba3c0c36b1719 0x166c27f82d917a2 0x2a222cdc7811226) (w 0x25323c0c95106d6 0x25422cdc7810b36 0xb6c46f829316ca 0x23ec55e87c70eda)) (q (w 0x1a443d289508f03 0x24fc49d867d0cd6 0x1e044618b511746 0x2af43e18aaf143e) (w 0x166c49688fb0996 0x24bc06d8a3c8b37 0x24dc2cd893314ba 0x2b422cdc95106d6))) (q (q (w 0xdae2cd894906d6 0x166e31c845d0c61 0x120c3c0c39907ed 0x189431847a58782) (w 0x20de25984e69003 0x16c2425c6610b61 0x193c33085b716d6 0xdbc58b84d490d7)) (q (w 0x1a1c164488b86e2 0x152c21f83a89187 0x275c15e48fb87ee 0x2400787cc9227) (w 0x1742496c973001a 0x1a0c27284e707a2 0xf44049804e8ba3 0x118c02083d8809f))))) (q (q (q (q (w 0xf4a49dc3f70802 0x24fe2e585cd0d06 0x175c1d881df07cd 0x286e3428a46928b) (w 0x28f61a083451429 0xe92523c4fd13e9 0x16cc0138a6b887a 0x2a4e30385b11513)) (q (w 0x9c0d74ad18b32 0x2c16196886895cb 0x4a2597c4b10dcd 0x122c00642f785ee) (w 0x275c15d4b318902 0x27344e880f516a3 0x196c19386b296a7 0xdc26a4b658c9a))) (q (q (w 0x207c3b689cd057a 0xef25b9c0fb1052 0x11544204b7b8892 0x170c13980510756) (w 0x1cd450f8b3303d2 0x22cc51685d90ed2 0x61c348867d1176 0x19bc0c581850312)) (q (w 0xb3c45182d9114a 0x22ea22ac2db113e 0x292c420c9c30aa2 0x22b407a82bd0ed6) (w 0x13fc27c88af1156 0xb3c45184550a02 0xc1222ac189030e 0x22ba182c1850312)))) (q (q (q (w 0xec42e14b878da2 0x3aa5c6c18b030e 0x22da075c185030e 0x13c40974b9b8d82) (w 0x13ec36688ae825f 0x2e9e1c185a69747 0x22ea5e2c6c71175 0x74457f4bcb8d82)) (q (w 0x2f462d388b095ff 0xb3c45b86c91175 0x28b445d447388e6 0x2c264e88b08945b) (w 0x2f563458a450579 0x1eb25ebc189030e 0x1eb6004800d001e 0x28b25efc65316a9))) (q (q (w 0x28b60f4872f13a2 0x22ac29a80d510c1 0x3d415e4be38a5a 0x2f9e16c88a497cb) (w 0x22ba532ca6509a5 0x228c07a8be31082 0x195c5654be988e6 0x13fc5f6c69117d7)) (q (w 0x1dac5258be91156 0x6240c380f5057a 0x228c33a84551162 0x19fc5ed445588e6) (w 0x115633a8455115a 0x22a42ef80631459 0x6240c388b308aa 0x227c16c88a5030a))))))) (q (q (q (q (q (w 0x115623988a305b6 0x14a454180090749 0x2184303853d0c42 0x20d42cc88b501aa) (w 0x28b64558be3115e 0x28b25edc1ab1461 0x22b400b8a5d09f2 0x2f8c45782db113e)) (q (w 0x19d422a867d0d22 0x13fc42088aa945b 0x292c08a80631152 0x3d415e876b0e22) (w 0x115433e8691145a 0x61c16c88a502da 0x19d423988a30312 0xb6c44f8be3115e))) (q (q (w 0x210607a8bd688ab 0x28b625684f11595 0x22dc5f18bc5115d 0x194027445588aa) (w 0x2e1c3378bcc809f 0x115445c82d9114a 0x624250875680cb 0x2b2c4584b878316)) (q (w 0x2f162ef85d91152 0xeac0288a091151 0x2f142e18bb3171a 0x291c32b867d1166) (w 0x1a4c5c388ab09fa 0x227c22a88b90316 0x287c39a876505b6 0x22b407a82bd0ed2)))) (q (q (q (w 0x61c23988a300ca 0x22e2032c8bb0312 0x19445784550da2 0x38c276406597ce) (w 0x11545e588b888e7 0x22da032c065116e 0x116449f44559796 0x1774345493f8b9a)) (q (w 0x16942fe838e970f 0x62c0c280010b4e 0x2e3623183d28003 0xc1603283051141) (w 0x2e8e4588ba31595 0x271c45587890002 0x6240c58757093e 0x149c3d640019152))) (q (q (w 0x22a23c4c8b50a72 0x1eb62f385e31746 0x81c100800103c5 0x7a402e8b3301d6) (w 0x1eb434588290e72 0x1d5c24f82d3116e 0x61c45581890316 0x2294168889f030a)) (q (w 0x2f42000ca1d060a 0x13fc3d98acb06fa 0x227a0f1c18b030a 0x78c45480eb05ba) (w 0x1da439a8841116e 0x6240c380f5057a 0x78e16e845481d7 0x22bc41a86210f11))))) (q (q (q (w 0x22dc459867d148e 0x17942f385df1162 0x22ca0f1c1e3113e 0x2b2c45885d913ee) (w 0x1eb445b866d09fe 0x1b3429788ae8403 0x80444f82dd116e 0x218407581e31152)) (q (w 0x229400088a301a6 0x6243ab849f060a 0x22ac03288a10316 0xab2000c9c7143a) (w 0x22840c281890d52 0x650e800100ca 0x22ba075c2d308a9 0x22dc34086d1148e))) (q (q (w 0x22ac07588a50d9e 0x3ac5f288a281d7 0x43b28189030e 0x3ae28086908003) (w 0x19445080db0001 0x19406d88a08003 0x34c29d8860830b 0x61445580651142)) (w 0x600080659172 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,712739),(1,14794586003383372529668),(4,1053962173398220933),(6,1053962173398220935),(7,1053962173398220947),(8,702641815212294172),(11,1026920227353051177),(14,515044718053547161499015979150),(23,15053002578593220976646),(28,129659876868988179732037639),(39,69823398943892288214016135),(50,1015843),(53,38884340974378263950077218616366997639),(58,31133566412661804285370376),(60,207260089499656),(61,70730204196258027646017668),(64,73752887684684622807498884),(65,73752887684684622807498899),(70,3189150858733221330172583010611119795462086660),(71,2287643984012358369288),(74,7637744768021773295756),(75,38884340957047103400135936313234882695),(84,76473192072181431961641105),(85,544992731664138248),(98,100067639189659),(100,968371787091099795),(112,207993875794582049011930284036),(114,24093073512),(117,1121531563521876169),(136,13208332683068297371689),(137,1040449725315408017),(141,14093884489946221756467),(142,17613853160286055090968586459025743899),(143,1139544861512794299),(144,959345893788844048),(151,968391031363379333),(152,163279624388616),(156,31433842382079912250097672),(160,1098981675722252452),(162,15237906878391454023718),(163,84930876043463644256976904),(172,4685720713594600153096),(194,696355),(207,28318010464902690997973752619012672195767316824068),(208,10773348927599370608644),(227,10846928735012546469894),(228,10847144907794660253702),(229,10847144912193109417990),(236,1035925232349929606),(238,2398324448454615752712),(249,9187586565073077551201),(261,12986944728737727963168),(263,14794766160564486242338),(267,75264709141078651300274302),(274,13208337187768711176199),(279,1071983720142520486),(280,126034501461787381667758092),(283,15973613741),(296,1396146124410445839),(297,1337603177880895526),(304,131404995559591),(309,128655813984433),(310,1135023662853529684),(320,1053948428160475281),(333,14905230450026009223186),(339,58337607564905673344139280),(346,1040453574143418569),(347,1135032458946576481),(352,2109625640725028670359478737354774),(353,153940822065174),(362,3481957),(374,8523368657784785150088),(379,981889732597473426),(381,122105418783587037975224354),(382,9076897086833086128283),(391,9076798001593969074199),(392,1053948428361834670),(393,1053948428361777309),(398,1121531562245996597),(407,1139539361270186141),(409,1121531563521777865),(427,549703412597448901392638066830),(430,68916741666347340694356100),(437,1491011),(442,108311694327940),(443,109411205955716),(444,116008275722372),(445,124804368744580),(453,4464580466589988864008),(455,11953868503918762827780),(456,11953940561512800755716),(457,11953940565911115702276),(466,954875284611965060),(467,1026932878649892996),(468,1026937276964839556),(477,76473782561669114498556078),(478,12027736546106405347334),(479,12101532540045925842961),(484,74357461319984127709347974),(489,963883583378350214),(490,1035941177416278150),(491,1035945575462789254),(492,1035945575865442438),(498,616564870247980526487073112232),(503,1117012568382709880),(514,1040455773166575782),(516,869298644079050780),(517,1108012517094252719),(519,119860593524862),(520,981902380337037398),(522,15053020595190753755202),(524,112709740839044),(527,113809252466820),(530,120406322233476),(532,1837524729771876418),(537,138546921807969),(538,126035128835749417312296977),(550,13208337187768711651407),(552,1135043454063018081),(555,18858582120),(569,9076798001593970114583),(570,15436906723),(572,609133602681357536392912289938),(574,7969961829224622252167),(590,71939794139192806723879056),(604,981902380739747986),(606,13134568226422474448964),(608,1396146124611698710),(621,103374594950228148538884118),(626,999917878962077846),(629,1013428127551529110),(648,100062068219958),(649,15385134048311459332122),(677,972891882211819653),(678,16912425057),(682,68916741666351189388239046),(683,186923084324932),(691,1139547058992291960),(707,1950128461331087391),(711,1031443076219478163),(715,1026930674324283433),(717,15839387824),(719,14462598659849064669190),(730,129757741613220),(733,28412966863747914834034705),(735,7674638256168252850309),(738,1031448573777313925),(744,8523395679932774531204),(747,13208332683068834390054),(769,1639370194458083372),(770,1648386740299874350),(778,1135037413527748780),(782,1648378493358686254),(783,1031448573777617060),(788,131407076245678),(803,154487088627780),(850,138555311210682),(861,105561505669184),(874,14351864145614343290884),(875,136904701567189),(876,14499438098204019703812),(877,14647012050793696116740),(878,79173293252617),(879,14352044302795457003554),(880,136347495702593),(881,14942159955973048942596),(882,15089733908562725355524),(883,945855437886111891),(884,6673502050495897345616100001628168),(885,31133308234815862091358230),(886,9076811516241478590614),(887,3547445),(888,1860016886029533206),(889,14499618255385133416482),(890,13135104156977221902372),(892,12101532530700077023273),(893,8412724170455587283040),(894,136349911810133),(895,99135754568059523376398344),(896,70730204155725630730969234),(897,3514641),(898,3547409),(899,108312969494662),(902,7674633752569565028492),(904,3514649),(905,3547417),(906,136352327729249),(907,70730573144651400432124101),(908,105565330874422),(909,2941239),(910,3514655),(913,3252517),(914,3285285),(916,3350821),(921,117654254436417),(922,3481897),(924,3547433),(925,14757656497436332810258),(926,12433582936723997425730),(927,14610298719827390726178),(928,14499618272979467206722),(929,14905446625006743552034),(930,15089914065743839068194),(931,14942340130748496445506),(932,1099005318040944804),(935,963857187447693335),(937,3350833),(938,15237560095721782919194),(939,1878068121400131634),(941,2531609),(944,2150098843603384418178676142686212),(945,106115019817014),(947,3137847),(950,3547447),(951,3456759802610970293228846808983953707645419524),(954,1396151622304055327),(956,8302034751047723458720),(957,2555846072693576652367855465283614),(959,129202415255684),(960,8449581680390435315910),(961,3547457),(962,1261038134985228295),(963,2028429149014349121198275170451460),(965,3252549),(966,3318085),(969,3252551),(973,8302007724501753921695),(974,37886892360031828942690908244428374024),(975,1400667318371532822),(977,1945622115810689074),(978,8449581681490282537161),(979,14610298737421724516418),(980,10920940888539839660037),(981,125354795368533),(983,1035950524204638342),(985,1121515068766961860),(987,76473782561643824523026564),(989,99135754586077220420763656),(991,1108012517093875847),(994,12581165904211053658180),(996,756685010740740136),(997,8634103167071704154212),(998,954843394345042004),(1000,10920940921525859852293),(1001,15680200863405396246536),(1002,864771401797632064),(1004,12617996332616766644255),(1005,8486403086198965608488),(1006,7859218307238809895077),(1007,3514721),(1008,1134987379439861884),(1010,80273342496894),(1012,67102393593621030745907350),(1013,75564874335441879278280861),(1014,1099004218327867565),(1016,1035937873579024425),(1018,1616843949111681046),(1022,963850593599782998),(1024,129756265054383),(1025,1099008066954502308),(1026,819735405523927094),(1029,1035908187637710950),(1030,869299194304913553),(1032,1008886589873487968),(1033,1860053722890649650),(1034,810728206269186100),(1035,657604719426961424),(1036,8449622214436684636296),(1037,1026915284316102793),(1038,1117012568181407864),(1041,1121526065091354820),(1042,74356907868130567932797063),(1045,15385071003414905503780),(1046,1040455772025577638),(1048,3416445),(1049,1544768760739938326),(1050,1121527164602982497),(1051,9076798003793396162710),(1052,2150158270771006118228631549427716),(1055,10367538587771379154952),(1059,7121280982050014674960),(1061,1099008066820137156),(1062,3969674219586581375372662935562599130225475618),(1077,8449559153044570308740),(1078,465523892125557326400555437718122615029764),(1093,544992735355494422),(1107,1026930674659663941),(1121,7932955736241568268438),(1122,1026930674659958889),(1136,16912425025),(1149,71637267500358471861739718),(1150,8412616116501197168692),(1156,12654934865557425012774),(1161,103374594981762691779313686),(1162,9298185943824139755625),(1174,981901280825409620),(1176,767596575768723276228574240801),(1178,14315051745353585434628),(1180,2150145892881844370974053398265860),(1181,72241804197143180798927044),(1182,981897982156210240),(1183,71939609680760917881831558),(1184,136347831435361),(1185,124825649627337670324174870),(1186,59489605699247644798192750719882567717),(1187,129757473218736),(1189,1116972980930379896),(1191,14647012062339642089476),(1193,1013431976446206112),(1197,9261373529272213880982),(1247,12618036868861838114889),(1248,1139547059461750812),(1249,1540282755446382614),(1250,779213455983091866),(1251,3416421),(1252,3468379737510031573000),(1253,14228111413),(1254,3383639),(1255,12654934849062871531528),(1256,3383607),(1257,2547993),(1258,8302039248048467902494),(1259,1540282755446104086),(1260,11437373172956055117855),(1261,9002857884217955917961),(1262,6936696435076882391180),(1263,9002984002601856082053),(1264,1067452076055625780),(1265,1067469668241670228),(1266,9335178535360133603509),(1267,134702322122872),(1268,9297884160865784561694),(1269,1053948428495978655),(1270,13208364209916567396422),(1271,8006751685094735937600),(1272,9150310206077084893214),(1273,579423947990079194407487381654),(1274,136905708208341),(1275,136905574113496),(1276,257522661737762751783578664968),(1277,1013431976379097248),(1278,2941271),(1279,13134550210373355077668),(1280,3416405),(1281,1139544861513105604),(1282,8523368657784919367830),(1283,8191327264457543114887),(1284,1013428676904665224),(1285,136905774579798),(1286,136905640345652),(1287,1139544861982556339),(1288,139104060145843),(1289,139104663568468),(1290,2150158270771006118241827568320546),(1291,139104663568436),(1292,1540278906820018231),(1293,75566866777478066511241399),(1294,3416373),(1295,3481959),(1296,3383655),(1297,139104194699472),(1298,1261048030589878294),(1299,131407076188334),(1300,130855844028613),(1301,70730462455180858096132256),(1302,125908511531209),(1303,2531625),(1304,1139536614974136484),(1305,74357940935341590908985522),(1306,130855843733671),(1307,1396170314471628838),(1308,1139539361270243502),(1309,1387141674270367780),(1310,21103644591356310488466181658901839906),(1311,12581147876616525348872),(1312,1396149973036736550),(1313,15385071003414905397316),(1314,3088695),(1315,136905708282069),(1316,102767697741326871419330642),(1317,3514711),(1318,2810167),(1319,549710061984640715829470675078),(1320,92367366135848),(1321,180871810433032),(1322,75566940623003906559590578),(1323,136905708314840),(1324,1099004218328064196),(1325,869299193499615293),(1326,16711868629),(1327,1400671166997774358),(1328,9298230998519091167436),(1329,100067437764742),(1330,28412966863738020437475350),(1331,10920927395334150496294),(1332,89464237222577360865640456),(1333,116561655931012),(1334,1261030437799772177),(1335,963862685744357416),(1336,116554742792257),(1337,3514697),(1338,123709353345052),(1339,7748434239113395355795),(1340,105561573007457),(1341,12885925985),(1342,116556621946964),(1343,1531279404348096585),(1344,98966516178996),(1345,1121526064957112516),(1346,136902150701110),(1347,15973843025),(1348,73753182891143744275939525),(1349,9298230998519090905260),(1350,12101519016052702871593),(1351,74357940935341591244529842),(1352,8412616116498780954676),(1353,9335151505515361239240),(1354,12101532526851584983081),(1355,1053946228801650845),(1356,138548935098421),(1357,10470015061),(1358,136905640345685),(1359,1139544861513105572),(1360,13171443683126738976776),(1361,1135044007442743360),(1362,109961632456776),(1363,2924841),(1364,900812295524917382),(1365,864790093025255476),(1366,76473782561670216896233653),(1367,3481929),(1368,1098997070764351684),(1369,12080873557),(1370,12618144960200697258015),(1371,1396149973036613663),(1372,1121506271330738248),(1373,108202919607636520111366185),(1374,188022327369783),(1375,138550545711189),(1376,864783495955488808),(1377,105563586043937),(1378,1396185707164516383),(1379,1121531005711491109),(1380,26297162157928486757777430),(1381,1031443076219551945),(1382,1135012667737473121),(1383,186930197864530),(1384,9335151506615074193608),(1385,8523368653936427344068),(1386,4685765758937125347336),(1387,85770363379765),(1388,8523404687681584226503),(1389,136901345394752),(1390,1121513960731312182),(1391,819741999438938135),(1392,116561118240852),(1393,11437373174605322436639),(1394,887308094182588581),(1395,100066027806774),(1396,1121523316177813670),(1397,74357239914028594649227462),(1398,9076811514592278274246),(1399,972895730301067411),(1400,109960826789897),(1401,116560313417780),(1402,136905640607796),(1403,9003074083391569952837),(1404,1013431976446255264),(1405,1013428676904648840),(1406,1026929028479910053),(1407,9076870067985376010415),(1408,8302007728900270194847),(1409,1013428677844263072),(1410,9334917296341484306460),(1411,1135023662853726292),(1412,20871848040),(1413,130856984846512),(1414,106114751381520),(1415,1040457422433992870),(1416,99135754491495030840434705),(1417,100063947726902),(1418,2109625640725028683870277619466262),(1419,23019331688),(1420,13208364209916567396390),(1421,74357940935336641697374386),(1422,13208337187768912887846),(1423,42041581928447505048841594153974603921),(1424,1603340298196131908),(1425,1099004218328064201),(1426,1139539361538744494),(1427,1108016365720871110),(1428,9261364533069014925476),(1429,9298185943824139460677),(1430,125355601207437),(1431,959366236768223379),(1432,8634089656273023344775),(1434,968373436358566035),(1435,89464348038150891455676424),(1436,11437553318590417354774),(1437,9076870067985174880457),(1438,206716307021865),(1439,1116998822607650870),(1440,1396149973036482579),(1441,170428463505427),(1442,869299739899117598),(1443,1396161518378606614),(1444,1396146124410372127),(1445,1261038134381240328),(1446,139102180999341),(1447,1026932878649893029),(1448,103374594981762692249214998),(1449,1860038328989499447),(1450,139105000005820),(1451,14942159955973787140100),(1452,8043649714781443809426),(1453,105561572974689),(1454,99135754586077220890550313),(1455,11437229051169969717255),(1456,4464580495730872451108),(1457,12885893217),(1458,1139540463332106397),(1459,7932924193449842868350),(1460,1396149973036711967),(1461,1067452079008948356),(1462,74357129229057803783684231),(1463,869298093987987519),(1464,2028404384168011847711556643110916),(1465,13909236889828251287559),(1466,7969952822025367494789),(1467,9150553421901131186296),(1468,22817710147),(1469,12027736547755672788998),(1470,74962403692009473789198500),(1471,7933059328929944862856),(1472,1261048029985816593),(1473,37480722203628425615786028),(1474,37480722203630075017445425),(1475,206716307038249),(1476,100617461194816),(1477,262462633281657466569179283472),(1478,1076477972109123718),(1479,70730204200759977669886085),(1480,8302034751047723122833),(1481,1639378441399271473),(1482,25390246441303525124358150),(1483,139102516133916),(1484,9076770979996205965462),(1485,136347965693987),(1486,206716306792489),(1487,1396185707164639263),(1488,1400686560898859058),(1490,1098981675318534181),(1491,107598235323386772274618404),(1492,11216408561937858002960),(1493,1139542110049312935),(1494,13208337187766832357414),(1495,1396146124343336982),(1496,11437229051170506792998),(1498,15385147564608570695757),(1499,99514258554934),(1500,1098997070630109389),(1501,13208337187768912715823),(1502,1130525566757953671),(1503,8523368657784583823496),(1504,232751467765222564116929134614),(1505,4464598511778985189412),(1507,13245217148622695071785),(1508,108202698242201286787850310),(1510,136905574064343),(1511,9076798002144061571207),(1513,8302007728899800424583),(1514,4464580470438883541014),(1516,139104932790487),(1517,1139536614974202029),(1518,1121523315305422983),(1519,139104798679228),(1520,129756332302505),(1525,1112515016539152585),(1526,9187577552925013745865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755148,get4 s2755148 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755148 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bfa0c3c4c51045 0x297445541898d0a 0x600088ad030a 0x18c431c845d0c51) (w 0x62e24d8b00830b 0x14f40f1c0270749 0x19c4100c5b30b62 0x18342478638840f)) (q (w 0x1940008b9a860b 0x19611c85b28003 0x199a000c0011175 0xbf406281270d4a) (w 0x49e1b98428818b 0x20621b9c4f517a5 0x175458e442989f6 0x1a962ea8b1888ab))) (q (q (w 0x2efa0f9c67d03e5 0x19c408f46a989f2 0x1e263438824823f 0x1e92027c103009d) (w 0x17545e147a589e2 0x20e33d80828f5b 0xeea40cc5e516b9 0x17644fc43bb8cea)) (q (w 0x21060b98b1e904b 0x1732035c17100d5 0x176455d422f845e 0x20e25880828b9b) (w 0x2662420c3271081 0x2e2a430c5dd0bc6 0x227e0008303060e 0x228600080d116ad)))) (q (q (q (w 0x1f6a380c00f0e01 0x280453f47db8fe2 0x2fc11287608fe3 0x79c156824b05d2) (w 0x1ce43778a41057a 0x40df82930eda 0x79c11182ac8ec3 0xa4c39c86ef0ec2)) (q (w 0x94c0f34761837e 0x6fc2ec8bbb04aa 0x2fc37142538b9a 0x169c15e801b044a) (w 0x1cc439789c713a2 0x1654159836b0526 0x40df85d9032a 0xdac00987608037))) (q (q (w 0x12943d140bf8566 0x2e4c371838f0d2a 0x213400a83df0862 0x2fc3f785a70b4a) (w 0x6c0f481e7005a 0x1d0c36f878d0ff6 0x170c08882b306d6 0x94c2ca81bf0bb2)) (q (w 0x17342f681950526 0x12ac3d142258002 0x24e43d144ab8d3a 0x2e0c3c58697071e) (w 0x1b7e00084310f4e 0x1e8c36a84a31269 0x89436f869d0956 0x16941ef8431044e))))) (q (q (q (q (w 0xdac05f87ef0b4e 0x17342f681110566 0x170c0f4802d03ce 0x42ca81bf0bb2) (w 0xe0c51f84be817f 0x43c341118942 0x183c142863887bf 0x12ae2a8892a8947)) (q (w 0x21a234ec1bf0579 0x247436fc0d50a6a 0x1e1e31081f28ec3 0x6fc2948921127a) (w 0x14f41488663057a 0xfec11b881a8f1b 0x8de2418ad90c42 0x181c5aa865b0b65))) (q (q (w 0x196c27c82068f47 0x19fc3038b550d22 0xcb4334891b002e 0x247429d82db1182) (w 0xfcc31747fb8a6a 0x1a4454182070c4a 0x6ac329865b043a 0x19a4303811f16aa)) (q (w 0x17344904207865a 0x1a4431782370c2e 0x230433486530d5a 0x199a40dc483123e) (w 0x12e4346823708ea 0x6cc003801f171e 0xdf440d86b30c1e 0x247c53f84bf122e)))) (q (q (q (w 0x287c3c682b1040e 0x1f043e1876d1402 0x128407a89c30f8e 0x24943fd84cb0956) (w 0xb6c460832d0cd2 0x14ec48c82cf11f2 0x14f449e8535123a 0x25142d342078a52)) (q (w 0x1ee45108aaf05aa 0x16542508a7f0f6a 0x14dc292893c846f 0x244c0dc822f0c42) (w 0xeac38489d1139a 0x1bac4e481151242 0x12ac1038ac300c6 0x246c07a852d123a))) (q (q (w 0x1a3616788f914ba 0x1e364e889cd1225 0x2b2c0d986b10561 0x212423184a30c5e) (w 0x454028805d07fe 0x120c0df878d0e12 0x19f449e8b751242 0x14dc29286570cb2)) (q (w 0x1a3448b89ef0d22 0x12ec33486891182 0x247425582071586 0x297448d80f50a5a) (w 0x12ae16d82cf11f2 0x21a425580d51231 0xbac15c4207840e 0x28dc2e044ab85d2)))))) (q (q (q (q (q (w 0x1ee6126824b0d1b 0x24144c685cd1199 0x1f2e4ce87ca8ff7 0x236240dc0e909a5) (w 0xedc41c48498bc6 0x44e184d101d2 0x1d043e785649073 0x21361d884d48e83)) (q (w 0x228e07b82990579 0x2dc2452c2210341 0x88406c80db019e 0x403181eb03d2) (w 0x2cf43c6881e9153 0x2c5c4e148ab81ea 0x22be360840e915b 0x2622458c6c1136d))) (q (q (w 0x22722acc5590aa6 0x15662ac88910aa2 0x26e2459c6c71379 0x1b044cb48b59282) (w 0x240078816916f 0x139240bc857001a 0x2bb245cc03d0082 0xafa45dc683078e)) (q (w 0x52a489c34701f2 0x1574269493582f2 0x1e541de494581de 0x27e606c86e513df) (w 0x40678115005a 0x2d0c01b89f8946f 0x286451b8137057e 0x207c3b68713139a)))) (q (q (q (w 0x128434588ad1052 0x28524fcc00101de 0x28de000855b0ac2 0x28fe077815f0229) (w 0x472046c0010119 0x436a411d8002 0xe00080028dab 0x24e236cc0010db1)) (q (w 0x437249398002 0x1b6e00086da8dcb 0x1d0a371c0010dc5 0x43a247438002) (w 0x1cfe000873e8e8b 0x83a379c0010de5 0x450a420f8002 0xbee00082fa942b))) (q (q (w 0x38255dc0011715 0x45ca40e18002 0x1dee000877a95db 0x1dba4a7c001129d) (w 0x4436476f8002 0x60008a3c90db 0x72251ec46f0c71 0x15da0e4c6e30e5a)) (q (w 0x1b6c404472d8a2a 0x25f40ca88ca9013 0x8f4119863295ff 0x2c5e33e89aa8c67) (w 0x3c004800d1021 0x1b9420a4b1d9322 0x2cce0be8368963f 0xaf45abc6430b81))))) (q (q (q (q (w 0x207c3b68b5d9442 0x181c31c4b719052 0x34c4384b8b892a 0x168a5c9c0db171f) (w 0xf542724aa19542 0xf442e74b958ba2 0x1e9a0e7c683039e 0x18725cdc54f0a92)) (q (w 0xdfc58f4ba3849a 0x196c33182fe9767 0xa4c07a82ba8cc7 0x158c07784d2977f) (w 0x2f1614488d29787 0x18ba5e5c6c11365 0x2f462f985f5092a 0x17cc2fc86710d65))) (q (q (w 0x16c40f185b297a7 0x2f5e2fb85f3083a 0x7b25f1c5e71789 0x1342e44be5832a) (w 0x2f9e2fb85f50b96 0x1e4e3d387930779 0x17cc2fc86750d65 0x2fbe33486b297d3)) (q (w 0x12725f8c1bf1481 0x108c20e85f5051a 0x17745e2449d8be6 0x2ade0df8ab6978b) (w 0x17e62f985f917dd 0x2a0c2d982d915c9 0x17dc2f982150cd6 0xfac0c68af697df)))) (q (q (q (w 0x209c39c8a7303da 0x17dc2f98b9d1052 0x2bde4d7806108f6 0x25825f9c15d0229) (w 0x14fa57bc39915ee 0x109c20e8bd717a2 0x17cc2d8453f97a6 0x2bbc3bf4bd38bee)) (q (w 0x242c20884ef0f12 0xf9c0df83ab0762 0x209c39c8a7303d6 0x108c20e868b1052) (w 0x26444b08061084e 0xdf457b83990746 0x9a41b1853f17a6 0x108c146881711a6))) (q (q (w 0x26bc5e2841d084e 0x22c44d9453f97de 0x2fbc4d7853f0ce2 0x6fc455453f933a) (w 0x1e260df81ea8eff 0x2fa44b980db11e1 0xd8c4db8bcb0a5a 0x22c63638b1c902f)) (q (w 0x108c21389b7102e 0x1adc2e64817883a 0x1cbc4e88a2117e2 0x6fc0ca81e70d6f) (w 0x8b4181874292e7 0xab42d2801b04a6 0x1cbc50e89c71442 0x26cc0ca81e70e62))))))) (q (q (q (q (q (q (w 0x17e447881bf0526 0xb4c1b182d91216 0x17642ca85e904d2 0x205c4d788d30a7e) (w 0xb4c531401b8512 0x7b451782ac84a7 0x94a29fc1950526 0x17dc2fa85cb17ce)) (q (w 0x94e00d89a50cfa 0x75c14380a5149d 0x2961b084230432 0x294022804902a1) (w 0x2962a3889702f6 0x94c4d78bd11161 0x26dc20e8423084e 0x108e07a878c883b))) (q (q (w 0x234c02f828710ad 0x26bc5f186f907d2 0x2b14052428784a6 0x20a440f876d0f1a) (w 0x242c4c180f50d16 0x17240dc86850d06 0x26944db85f7045e 0x2f8c2fa83610036)) (q (w 0x127412989af12c2 0x29607a84d68037 0x209c5398a87050d 0x2f8c2fa85f30d16) (w 0xeac12989af12c2 0x27ba00dc41d0036 0x2b942d842538dca 0x3dc26942878b66)))) (q (q (q (w 0x12c0238356883b 0x12762508a7e884f 0x3d42f4cb471431 0x207c4e688290eda) (w 0x205e04480b28bef 0x215e22a84cf057d 0x8b6114822d0b49 0x6c49286c9136d)) (q (w 0x22c63658990912f 0xb6c2fc85350661 0x1b2c36289911366 0x6c492821b042a) (w 0x86e4db8897135e 0x22c22fcc5d912e5 0x17cc2fa862f0936 0x249410c8215051e))) (q (q (w 0x6e4db821b0036 0x1db45108bad0571 0x6fc3458829103e 0x86642b877e842b) (w 0x2884414876d037e 0x3bc4e4421b903e 0x18c0f6428f82be 0x18143a2880e90af)) (q (w 0x8de2ef8236912f 0x6c2f985f50c61 0x17ce0ca82ac8037 0x2922fac04707a9) (w 0xa5415640a58aa2 0x227e44f8abb052b 0x22c623783ab0df1 0x7b2469c3830aad))))) (q (q (q (q (w 0x11fa137c19104de 0x3f453b473d8e7a 0x169a07ec4b1054a 0x11521c6c197071a) (w 0xfaa0e0c1c10772 0x6f436d48f180c6 0x3cc372490b8e7e 0xac26d492581d2)) (q (w 0x18d226dc0f5005a 0xe0c4ff49618936 0xb401b81ea92e7 0x1e544c8c3bd1307) (w 0x14c08786e509aa 0x7ac0de86d8933b 0x113c4c8899d0f22 0x286406c80cf1386))) (q (q (w 0x1e4655e84a101ea 0x249437283b909a9 0x10541c885569323 0xbbc3aa499d8f1e) (w 0xe261c484be85df 0x1b2447085351101 0x26963648755932e 0x1cec40949af81aa)) (q (w 0x170239dc5f1041a 0x2f224d9c6430c0a 0x1cec3d38839076e 0x273425080030db6) (w 0x125428248399442 0x13524dbc3fd07f6 0x260e49286e51306 0x12722f7c5ef0e75)))) (q (q (q (w 0x26ba39dc8211402 0x234c1de49af8da6 0xef63728795082a 0x364227873b04a5) (w 0xb2c494473b819e 0xb2c43449ef921e 0xc8458249ff90ce 0x18fc177829a945f)) (q (w 0x204c34c8bb685df 0x207c25082a905de 0xe2437188390d16 0xaa42508595071a) (w 0x271c500881f135e 0x3cc074868b1042 0x9240e542ef915a 0x160a124c1e903da))) (q (q (w 0x14d44828a7f16f6 0x28bc5be82cb10ce 0x28044d786890cea 0x134441387df1042) (w 0x1e5408680d5139a 0x634250881f124a 0x36436c872b0492 0x3cc177810f01d2)) (q (w 0x1a2c4148739115a 0x148c299893c8d33 0x27fc2c1891d0f2b 0x111c22486c10ec6) (w 0x1a644f78bb5077a 0x36408680030bde 0x3a407982ef01aa 0xaa425088ad09a2)))))) (q (q (q (q (q (w 0x27344108a01135e 0x1a2c41387df103e 0xef629a890485df 0x24ac165869990ce) (w 0x211c02e81ec93ff 0x1aac1b485a104d2 0x243c482831f02fe 0x24ac5a282cb10ce)) (q (w 0xa6c17582e713fe 0x143c2ad84bf1026 0x20e43718549128a 0xe341c480d5019e) (w 0xaa425085950382 0x28044148739135e 0x27344108831138e 0xbbc345881f1442))) (q (q (w 0x135401b81e88537 0x9221c6c0f300a6 0x1b6426a872b021e 0x1ce4250838d0e76) (w 0x36440f89cd1052 0x28bc5be45a1819e 0x1b0449548398cea 0x1a2441c88479252)) (q (w 0x26bc2d0818d01aa 0xa6e34582ef0536 0x14d448285511221 0x243a2d0c2cb10ce) (w 0x1b043b149ff8596 0x3542d089ff149f 0xdaa14dc2ef0536 0x25141a442ef9712)))) (q (q (q (w 0x1af420a82970eee 0xe2415e86d904aa 0x70410d85cd1322 0x2804414876d037e) (w 0x28642278a211042 0x273407a89c30942 0x33c06c868b103e 0x28dc3bb83488437)) (q (w 0x27e412583890de6 0xafc14b81eb0322 0x2dcc029838d0766 0x1db410d873b037a) (w 0x208450088290e72 0x270c2508a19089e 0x1a2c40f89cd01ea 0x5545b782be8437))) (q (q (w 0x1e443c281bd04d2 0x17341c1831f0e76 0x17b4590892310f6 0x28644e180d50436) (w 0x2884177829b01ea 0x1c4c39c89c7139a 0x20a4410881f0eda 0x86e4d784a10d16)) (q (w 0x230414dc2cb117d 0x2332177c21b135e 0x17b6265853514de 0x235c379c6c111b1) (w 0x270c06a88630bda 0x1a2c40f89cd01ea 0x24a210dc21b05de 0x14d44cb42ef8d82))))) (q (q (q (q (w 0x160c29a891c8bdb 0xec425f83df085a 0x1a2441c818d0492 0x208450088290e72) (w 0x1b6439588270fbe 0x207c4e684d106de 0x1cee43484a10d16 0x6840f581ff0395)) (q (w 0x211a3c8c249114a 0xd2c1af473b8e76 0x68410181ff0452 0x17b444041ff914a) (w 0x1cec36989a48407 0x35406c810d021e 0x3cc07480f50436 0x160c1de4229915a))) (q (q (w 0x219c25f83df085a 0x1f7c4108a010596 0x1c9c3c883b1104e 0xdbc36c872b0dc6) (w 0x134415488290e72 0x1a2c40f89cd0942 0xd2c52789ee8697 0x35406c810d021e)) (q (w 0x3a4079822906b6 0x8a610d88ad01ea 0x17bc37c844b0829 0xdb4492800307be) (w 0xd2e26780e901ea 0x7fc0f6827308fd 0x10342ad86f91256 0x3bc1a58b9b07be)))) (q (q (q (w 0x1ec43bb86db099e 0x1b8c39380030bde 0xaa407a80f30db2 0x21a429a892883ff) (w 0x1b04364835f923a 0x1b643e780ef0aca 0x15445ad43bd81e6 0x7fc2018407077a)) (q (w 0x207c10d84a1097e 0x280441487390f06 0x1a2c4138a731042 0x33c06c80d50452) (w 0x224a0ffc10f021a 0x1d8a1dec17302fe 0x128425f834b0ab6 0xd2e07980f50552))) (q (q (w 0x1b041ad85a113dd 0x103620384030aca 0xd2c20685510ec5 0x86c36c87cf03fe) (w 0x29cc4108a01103e 0x354114868b104e 0x3cc07a80cf01b2 0x20845008b7901de)) (q (w 0x22941c641ff8d16 0xd2e39489830dca 0x1c9400181a10719 0xe4e682050bde) (w 0xd7a206c2b305c5 0x1c9c3c8435f8d82 0xecc36c86e30e56 0x101c4ce80630762)))))))) (q (q (q (q (q (q (q (w 0x3541af847f8aca 0x1f5c11484d5089e 0x33c0ff888b0696 0x1ce440f89cd01b2) (w 0x208450082a91052 0x248c10d84a10d16 0x11fa1afc689081a 0x208450080030d92)) (q (w 0xd2c3eb84d5089e 0x273406c80cf1116 0x1a2c4148739103e 0x1a241af840d0942) (w 0xaa410d81ff0452 0xd7e2c081148007 0x245c1af805107f9 0x1c4c491841506fe))) (q (q (w 0xd2c26a844f0756 0x36406781ff1116 0x20a439c881f139a 0x12fc1be82a90436) (w 0x128434588211402 0x15ec28282290a92 0x12ec34484cb0006 0x1d52001c0030da6)) (q (w 0x154c2b1892b01aa 0x2682001c2290006 0xd7e43b898b0a6a 0x1ce45b98ba50719) (w 0xe3640f89cd1052 0xafc15e86bd16ad 0x10361c68253037e 0x10341658699121d)))) (q (q (q (w 0x1b04204835f0cf2 0x1db41c884070aca 0x1e3c26a844f1442 0x2734445834b0fae) (w 0xaa44148739103e 0x1a2c4108a01097e 0x14d44d8435f8942 0x263c43d86c10723)) (q (w 0x2b2203c55b082a 0x1d0c13881ed0456 0x104c2878813052e 0x6ec04884070aca) (w 0x1cac393816f0f22 0x1b8c45486f70e3e 0xecc08a81270db2 0x18c1d8837f07ba))) (q (q (w 0x1c1438984bf06be 0x113c06a88211402 0x222c1a587d709aa 0x207c4e680d9019e) (w 0xaa434588290e72 0x26ca048c35b0942 0x6fc55b82bd0686 0x22940f540ad93f2)) (q (w 0x2b43b1422b83d2 0xd2c4078a210eda 0x1ce440f89cd1116 0x128434582a91052) (w 0xc2c3558390815b 0x8144c7887b0ee6 0x1b8c2f585f1041a 0x2b41bf83b3082a))))) (q (q (q (q (w 0x2442b18945097e 0x35441088311402 0x222c1a584d5089e 0x207c4e680d9019e) (w 0xaa434588290e72 0xd22048c35b0942 0x190c14b85c104aa 0x1ddc0df82bf057a)) (q (w 0x19e41c686d904a6 0x1db420487631346 0x273426a8a211052 0x222c366835b103e) (w 0xdfc4da8414815b 0x15242a984bf015a 0xd2c00180910aa2 0x7fc44584d5089e))) (q (q (w 0x8a406a80d9019e 0x207c39c8a01139a 0x128434588291042 0xa6a001c21b0552) (w 0x14d446b409181ea 0x218c46688d90d82 0x24446086d3015b 0x235a048c00301aa)) (q (w 0x35405641ff8d82 0x2444e18a6f0006 0xc345881f139a 0x83c3b840038996) (w 0x1b0447b4091861a 0x23a429a88f4815b 0xc06d8ab3015a 0x2a4423783f6815b)))) (q (q (q (w 0x8162ab858306fa 0x434492820b0829 0x13441b780d911de 0x273441387df0942) (w 0xe24456868b103e 0x2084500859d040a 0x1a24265857b0a0a 0x22b408683ab0976)) (q (w 0x209c3ef84a109a2 0x816345881f139a 0x12fc2c1842d07bd 0x1c9c10287910762) (w 0x43c36c86e30e56 0x20a439c80d9021a 0x209c3ef88211402 0x22b407980e901ea))) (q (q (w 0x273425084d106de 0x3a606d868b103e 0xc074855111ed 0x22f2056c0db015a) (w 0xc05680e981b6 0x2b624a83f68007 0x2c7a087c2970e85 0x173a102c385075a)) (q (w 0x4c3d4420b83aa 0x4c00c81ec841b 0x83e39582488033 0x67a10dc6c905dd) (w 0x16e20cfc293031e 0x6540cf42298c26 0x92636088f4833f 0xa6e4c5853510ed)))))) (q (q (q (q (q (w 0xa52177c6070b69 0x1d8c47b42958606 0xdfc1d982048617 0xc363698996840b) (w 0x7aa1a1c5531135 0x10c4301434b80a2 0xdfe32a85b086bf 0x16c207bc0f71681)) (q (w 0x6c10e438d8b32 0x25e00d8096843b 0x27aa1c8c01b1455 0x6c54543dd8036) (w 0xcbe00d832e87bf 0xc42203c01b152d 0x6c18943118036 0x103600d89f28627))) (q (q (w 0x2c92209c01b14c1 0x6c51c447f8036 0x2600d8008899f 0xa02287c01b1081) (w 0x6c00642818036 0x3e00d800e801b 0xeea054c01b0151 0x6c03543bb8036)) (q (w 0x160600d871680d7 0x1ea135c01b04d5 0x6c1f2407b8036 0x168600d8b3087cb) (w 0x205200dc01b0e01 0xcfc3a045ed8012 0x24f219fc001142a 0x3c40245ef8f36)))) (q (q (q (w 0x3c3f045f18012 0x12042d080090c07 0x120420746998916 0x34405448b8916) (w 0x24aa37bc009001e 0x18da380c00305ae 0x36c47b47058c2e 0x217a380c7010e2f)) (q (w 0xef61de887502f6 0x3c2f6c00d0bd9 0x1c9e18086aa8e4b 0x23a4394c5351565) (w 0x1f223a0c0db0e77 0x23623aac009001e 0x16542d2476385ae 0x1dce06d88848ee3))) (q (q (w 0x180e004800d0c05 0x23a23bbc8e10e01 0x1b4c101478381b6 0x80e3bb870101aa) (w 0x169a380c3b309a9 0x3ec38047778b2a 0x233429a88628e03 0x1ea62948b1c8f23)) (q (w 0x9fe13b827f0439 0x5fc44441fd83fa 0x5ec44347b182ea 0x1f3e32887ea8f93) (w 0x24007800d0021 0x144e34a85128023 0x17c234ac00d0ea9 0xd3410e45f1801a))))) (q (q (q (q (w 0x203e36382028eab 0x2412409c6c10405 0x24ec58547c98f92 0x1d8449448158512) (w 0x1cec47a476185ae 0x203c00188130ec2 0x1cee1a887548007 0x2eca3aac6c711d1)) (q (w 0x3643724385870a 0x28041c44761819e 0x80c36480028713 0x9ac1b4400381b6) (w 0x21344fe85d68407 0x203e2ac89968baf 0x28c2409c0d510e9 0x188c2e548398346))) (q (q (w 0x211e291881c9083 0x21362c88533090a 0x2072445c9091431 0x189431a48a98ae2) (w 0x242629a86fc915b 0x2b3a12dc25b02a1 0x14cc00749259402 0x1f1425f49458a46)) (q (w 0x219419388dc8f8b 0x264611789a69307 0x1c0638083b3139d 0x4524cec9cf1431) (w 0x1b14493483f907e 0x20ae415870a934b 0x26e44d7c9091325 0x211e29988469367)))) (q (q (q (w 0x249c4e7c6c51375 0x26cc00182d713d7 0xb5c49349b38006 0xc37089b293df) (w 0x26ce28a85408dc3 0xb6c00186e113dd 0x27be16e88dc8dc3 0x27ce00188f30d8a)) (q (w 0x14cc29189450bd9 0x45e08b813a8bdb 0x1b8447a89f311ed 0x23da09dc6e10e52) (w 0x4ec47489f38d96 0x1b8447989ef0dc2 0x14c4392413b8006 0x11641ec46e18a42))) (q (q (w 0x2c7a4fcc3fd0802 0x1b144cb49fd8766 0x28c636289b89457 0x211a51cc4851039) (w 0x264a426c84d0ae2 0x123431c4a4f9282 0x4ee06d813a94c3 0x254a537c6c5122d)) (q (w 0x1b144884a778a02 0x2a2e3658994950f 0x2c7a54bc6cb1379 0x2e255ec3b9076e) (w 0x20cc4e14acf8136 0x2bde1498b389067 0x20022e9c3d30ba5 0xc6e18d832f04fe))))))) (q (q (q (q (q (q (w 0xc6c08f827f0b35 0x210410e431b8c0e 0x166e19a8a5a865f 0x7ec54f83050751) (w 0x28242a583f703f2 0x140c34841fb892a 0x296e51080be860b 0x4ca0cfc193033d)) (q (w 0x196c5aa40238046 0x2c4623d8b10960b 0x1fbc3f3873914b5 0xa4c2ca81950b4a) (w 0x2c7e10388dc94b7 0x29b2592cb8d0791 0x46c5b44a6d82d6 0x2a41b48885066a))) (q (q (w 0x18dc30b862308fe 0x29b4422828d0932 0x292c3b687131076 0x236c07a89c30f8e) (w 0xa0c31c411b8aa2 0x2a0c2d983f315ca 0xfce33486070b32 0x4ec07480db0235)) (q (w 0x2112598c2d905a6 0x1f1c0be871314da 0x3d406a89c310ca 0x2cc406d8b3991b6) (w 0x4ec16c82d301d2 0x132c25d83050aa2 0x1c12598c57b0cd2 0x21142e0828d0932)))) (q (q (q (w 0x1c2432188e314da 0x6fc3c68a650dd6 0x287c45e870581ea 0x236c07a89c30f86) (w 0x154425082d911da 0x4ec59880db05a6 0x16cc29881e29663 0x1a520f1c6071046)) (q (w 0xe12411c5310a42 0xb64474436d86da 0xe1416c8728870b 0x22f25a0c0db070b) (w 0x2cc45a04b4585b2 0x16cc1928ae49663 0x1c12572cb551506 0x23b446d80f50fea))) (q (q (w 0x19f416c85510942 0x2d1406d8b310d02 0x20ca09dc13b01b6 0xe12382c563068e) (w 0x23da09dc0db0276 0x4ee09d80db05b2 0xe1616c82d311b5 0x2c7a3fac5351535)) (q (w 0x4ee09d883381b6 0xfea46dc621045d 0x2cc6002803f0752 0x2ce42ec811b11d9) (w 0xfcc281411b8aa2 0x15ec26584bb0d22 0xfce16c866905ba 0x6fc56280a90ee5))))) (q (q (q (q (w 0x2acc19383f311da 0x1c4c53688450eda 0x3d42a889c30f8e 0x22f408d88eb070a) (w 0x12ec348850305ba 0x19a4169857b0996 0x1c5c09d80db05b2 0x23fa08dc83305b2)) (q (w 0x2d021f9c9050a02 0x36c46e47738236 0x2ce646082db1067 0x78a5a0c9170bca) (w 0x247c25d85990cd2 0x1a4448e85011682 0x1dcc334813b0236 0x24842ef8b3883c7))) (q (q (w 0x2474280891703c6 0x19a408d86910ee6 0x36c476411b8276 0x78e08d867d05b2) (w 0x3a23b9c17b1105 0x78c2ec82d905ba 0x2784572413b8276 0x19a435380db11d6)) (q (w 0xb7416c86550ca6 0xb7a09dc11b0276 0x4ec59c81db040e 0x18da08dc11b0d02) (w 0xfbc135813b8c42 0x78e34f86a1103a 0x27861b487eb04d5 0x802572c09f0439)))) (q (q (q (w 0x8062cc86710c0e 0x2a4a382c0f90e09 0x8ba549c5990ce2 0x6b42db4b3984b2) (w 0x1242e7439d873a 0x16c40d68a6a8093 0x2d1623d85829683 0xa6e14d85e30f21)) (q (w 0xe5c00d84830c71 0x16cc2d8869f04d6 0x231c54985968f23 0x23342f1898a968f) (w 0x18c424a860716af 0x188c23f4b5b8c6e 0x2dce3388a9e96df 0x2d5408f865b0f21))) (q (q (w 0x26323c8c6070ce2 0xc5413589470d8e 0x234443086070f22 0x212642489a290c3) (w 0x2dee5a38b798f22 0x178c31886071345 0x9ac23f88d90c46 0x22f25bdcb7b062a)) (q (w 0x259a5bec8eb0bc6 0x2a4c4674b7996f2 0x29ac2d84b898fb6 0x2a7c30381a714d7) (w 0x267a54fc6710b32 0x2e6e2ec8b8d8f22 0x181c5aa865b1491 0x141447d4a498ce2)))))) (q (q (q (q (q (w 0x207435985350786 0x14a429e83ef03c6 0x167426584bb0dfa 0x2e344b141e38236) (w 0x269c4b181e30236 0x78e08d80db142e 0x141619083271565 0x36c47941e383c6)) (q (w 0x9c40f34a178236 0x143c0c6874310b2 0x36437e82b10dc6 0xd1433a8949135a) (w 0xafc1dc8899066a 0x1db450f85c31226 0xa4432182970532 0x29943e387c30e5e))) (q (q (w 0x46c25089c30f1a 0x26ba287c1bf01ea 0x46c5cd850f0aa2 0x285c08d8b3f142e) (w 0x23ca287c11b1376 0x299646a80db05ae 0x46c4b1811b0a1e 0x241a0f1c50503c6)) (q (w 0x262a287c8ff0f22 0x2e6e4ac8b8d8f22 0x17740ed8b4712b9 0x238c3c88b7c92bb) (w 0x76c14d4b4783b6 0x12843638a4916fb 0x1f045008b790006 0xb2c28780f51386)))) (q (q (q (w 0x2d1c2f181db01aa 0x21ba287c00301b6 0x2e6c29a8b7d0f22 0x15445bc4a498bc6) (w 0xc0ed80d51492 0x188c5ad450f8a1e 0x25740ed886104d6 0xc2ee86c70976)) (q (w 0x21845bd89aa90c3 0x1774287831508fe 0x143e00184bb03b6 0x175447686210dc1) (w 0xa243c88b0b11d6 0x36c45e88e311d2 0x1b8628780030d8e 0x231c3c880d50535))) (q (q (w 0xa6e28786c70006 0x143e07a80ef0f91 0xa6e37082d70535 0x259a370c5d51355) (w 0x1c5a430c9a30f22 0xc5bc895d85ae 0x78e28281e30536 0x23b214dcb6f0c61)) (q (w 0x2e2406d88fd153e 0xc2f385e10bb6 0x78c1ed84bb142e 0x151c2c889928a0b) (w 0x270c0aa846f0afe 0x1e643e081151032 0x141c25087f10e16 0x18c26584bb07b6))))) (q (q (q (q (w 0x8044d3457f81ea 0x12ec1ed86eb0dfa 0x148451c420181ea 0x264c4f885310b22) (w 0x8042a385630aa2 0xf6c283857f133e 0x78c08d84cb0976 0x15fe08f826a8403)) (q (w 0x46c2828201167d 0x2e22100c11b14ca 0x179c1ed84bb05ae 0x141410080030bc2) (w 0x46c4dd420183c6 0xb5c28242018402 0xc2f385e11712 0x12ec0f183db0402))) (q (q (w 0x8061e188da83c7 0x802282c1e31065 0x24f42418621146a 0x35443485290a7a) (w 0x4ee241813a9067 0x23042ea88331241 0xc2f089170bc6 0x20ce0f1811b124e)) (q (w 0x24f431184830c5d 0x2d5408f869f043a 0xfb459c48db8c0e 0x133c311862f0c62) (w 0x2f6c2d8839711b6 0x177448b89210b32 0xfb630386750bce 0x18e45d583f503f9)))) (q (q (q (w 0x176c13b89170c62 0x2d5449084cf0632 0xbbc2d9865b0b32 0x181c1f688c1034a) (w 0x249c0018833123e 0x141433a811b03c6 0x78e32d87868237 0x8720fec6cb0235)) (q (w 0x188420743198c46 0xfd63108b3a87db 0x23a20fec1fd1375 0x1a0434885010d96) (w 0x238c16f86690236 0x46c1ad871701b6 0x1dc62ec87708a0b 0xb923c3c6250c5d))) (q (q (w 0x1416282811b06b6 0x19545aa8065050d 0x19630386710ca6 0x16ca419c16510e9) (w 0xc1246dc2870466 0x6e411743058d02 0x36c4f9811a91fb 0x285e205821c927b)) (q (w 0x18ba51ac65b0d42 0xa4c05f4a3988b2 0x29260ca89111356 0x2a0a3a0c93d0e81) (w 0x19a45aa865b1512 0x1ca4182493d8c0e 0xb7c25d86690996 0x14141ed811b06b6))))))))) (q (q (q (q (q (q (q (q (w 0x7f60fe89928a0b 0x21f2532c5350a0a 0x141453288f301be 0x299633e80ea8a0b) (w 0x452526ca4d09a5 0xbc41984a8980a6 0xcc65a9870885e3 0x12e254fc18f0559)) (q (w 0xbfc063c0c70a3a 0x7aa28ec2a31436 0x9942e9405780ae 0x22ea2e9c0a3013e) (w 0x19ac4fb48bb89ea 0x3ae33580ea9437 0x102a1cec6790739 0xdc449c440b8d0a))) (q (q (w 0x1e262ee878886e3 0x1e4a129c36f04a5 0xdbc102479386de 0x24e61b78abc840b) (w 0x1ee22e9c25f0ba5 0x176452d47b98386 0x2fe0ca80be94b7 0x141211bc383046d)) (q (w 0x19a45324abd859e 0x2cc65988a629673 0x1954556c6071559 0x4ea59dc0eb0ca6) (w 0x120c1e182011662 0x2ce4294853d163a 0x18bc12e821c9663 0x196c2418bdb0c72)))) (q (q (q (w 0x2d6e0d28b72968f 0x2fa5b7c6810d21 0x22a25bcca210e6a 0x1b2c4c948a98ad6) (w 0x87432d8bda96f7 0x974267811f16aa 0x2d044014b7d8c5e 0x2d0630386750b32)) (q (w 0x1c2238dc71b0b85 0x9640eb46f18de2 0x2e2a12cc2010276 0xee426c4b7d96fa) (w 0x1412c800889b3 0x2e96365840e9737 0x80412c803f07f5 0x120c5cd83a915b2))) (q (q (w 0x46c07a85109737 0x1446288811a9757 0x1f1415885fb141d 0x12ec1be83a9004e) (w 0x1c3c17d87d28f8b 0x1440478115066e 0xee437187c507f6 0x17642ca888b0756)) (q (w 0x26d44d589a3037e 0x2eac28886cb11b2 0x14a45d284831736 0x128425d832d0a7a) (w 0x5b406c836b0cd2 0x220217dc0cf0236 0x87219bc0d50d96 0x18bc5ed87c58c4a))))) (q (q (q (q (w 0x47c5a347d38cb6 0xbec5d28b550c0e 0xcdc196853d0a52 0x156c26942fb8236) (w 0x1dac1c48a4b1272 0x176416082bf0eca 0x2cc44c682c1837e 0x263c25084bb1316)) (q (w 0x1f4a507c11b067a 0x283c3038b55023e 0x14f42948b1d0906 0x36406780f5065a) (w 0xfcc40988cd132e 0x2b2217dc3db05f6 0xfce07a888b0c86 0xbee2828abd05f5))) (q (q (w 0x6cc00f80270801 0x2d5435982b10c1e 0x2e9432986590906 0x19a429e85290d22) (w 0x1f4e08d8337065a 0x19a45078bdf0d21 0x33c07a832d120a 0x23344cb890501b2)) (q (w 0x141455e87d31026 0x6fc2eb42fb85f6 0x259c4d189ab0baf 0x2eac28886cb11b2) (w 0x128425d893d13ee 0x46c19b832d0cd2 0x132c25d8503059e 0x262c2eb898c866f)))) (q (q (q (w 0x128425d893d13ee 0xcb407a89590cd2 0xcdc40988cd120a 0xbec2828503059e) (w 0xbee0fe84bb0996 0xbec29a8abd15cd 0x6ec14b873e866f 0x1cc415f82bb04de)) (q (w 0x1c0436d87f10eca 0x21ec43b85e50706 0x35406780f500c6 0xacc1b584a101b2) (w 0x2994552811b067a 0x35443145118cd2 0x144629a85110baf 0x21ec43b82c110f1))) (q (q (w 0x36406a80cf01ea 0x293448942c18942 0xb02380c56301f2 0x2a6c19e85d70a22) (w 0x46c17d8535066e 0x14d41678ae68583 0x14463348b3a866f 0x1f4e0df85df1629)) (q (w 0x2a943e98b4110f1 0x12ec06a80f50a22 0x175c08d833d0942 0xbec19b85351536) (w 0x23da160c2c10a0a 0x96c1ab433795ae 0xb0448482fa84b7 0xbee06a88788583)))))) (q (q (q (q (q (w 0xb0616082db0e81 0xb044d741fd83fa 0x46a0fec1fd0af6 0x231a160c1fd061a) (w 0x1b24160430d8b2e 0x233a160c1fd0236 0xc362cb830d0bc2 0xc08d86c91091)) (q (w 0x28d4556450583fa 0x19d4342859917b6 0x23642ee89aa8a23 0x1f6c24a8b7c8b2f) (w 0xc28286070a22 0x46c1ad82e305ca 0xb9616081fd0d12 0x14162f085e7119d))) (q (q (w 0x16644018239050d 0xa1e37089a28473 0x1fd2288c6fb1319 0x7f408d82c10d92) (w 0x3c004837a8237 0xc144ba42c1801a 0x22f42f288ea8dc3 0x1d0629a88708df7)) (q (w 0x14ec43a47d392d6 0x25d459c896a9117 0x26be1698900919f 0x19f45098333119d) (w 0x11fc3118636941f 0x217424c80a9051a 0x15c404d8150946b 0x1484298892c949b)))) (q (q (q (w 0x2b5e2cc861e957b 0x2c5629285371039 0x2cc629285370021 0xb2259dc52d0e81) (w 0x121c4964b418546 0x2df618a826a968f 0xcca5d2ca0f12b1 0xa3431b4bab8cfa)) (q (w 0x1ec63d88868975b 0xe7c006800f06e9 0xe044fe4bb38746 0x94a4fec3eb07d2) (w 0x1b64107402d805a 0x3ce0798a88841f 0x27da544c1691701 0x1c2408a4bb789fa))) (q (q (w 0x13542a7802c978b 0x3d456f402d89a6 0x2b7e25384d28a9f 0x290220ec4a90839) (w 0x2d7a5e4c3450376 0xa4c2f94b5f81f6 0x89651082248be7 0x181c1cc884b1595)) (q (w 0x6fc3c6484b8ce6 0x287c06e80be9797 0x2f4614987690e6a 0x2f524e0c0d31381) (w 0x2f4e14985dd037e 0x1b625eac0d310f9 0x95c30e880701ba 0x114c018863d0d7e))))) (q (q (q (q (w 0x20f409e84d709a6 0x1db408c871d1496 0x3e44ec8bc10ed6 0x2202018c293068e) (w 0x176c43040dd81a6 0x34c5cb41198baa 0x114e07c8bca84af 0x134230ec6c704ad)) (q (w 0x18744e044d18c82 0x1c565b187148c3b 0xd1c07c8a5f13b1 0x15440ad80309383) (w 0x276609d8b148063 0x114e59e8453103d 0x3e422986eb10c1 0x452229c3210ec6))) (q (q (w 0x103c100896707c2 0x6e429285370b06 0x27343c687df09ae 0x20a440f88270e26) (w 0x2f6c18c43e1967a 0x16642bf811f0c62 0x23641f089a30c0e 0x3e422989ab05ae)) (q (w 0x14ec440815b0642 0x156444e830b11ee 0xc66363861d0996 0x207c3b689cd16a1) (w 0x178c1f0c68b1052 0xc6618c871488a7 0x29b23b1cb710d15 0x20a438987df81ea)))) (q (q (q (w 0x203446c885d167a 0x297e47b832105ae 0x207c3b68a210431 0x23640df8b3d1052) (w 0x23dc52f833505ae 0x1e843898a6c8433 0x11ec03083e901ea 0xac2030c80d10ba)) (q (w 0x236403083dd0356 0xec432d865f16b6 0x8644d1886116aa 0x23dc19086730232) (w 0x28d4031896680c3 0x3d45368167022a 0x236459e88290e26 0x149429b83ec8233))) (q (q (w 0x181c2bf86310433 0x1844d581191346 0xb5c29d88810642 0x1b1c30e830b11ee) (w 0x167a030c7150632 0x1b6409e861b0c32 0x17438e883d0d7e 0x18f4254805b00a6)) (q (w 0x1c040ac876b0eda 0x3bc1a381bf156e 0x22644a48b3f0233 0x27644b1413d91aa) (w 0x45442c8063051a 0xd1c5a9870914da 0x14ec43e815b0aa6 0x4f44d38b3f01de))))))) (q (q (q (q (q (q (w 0x22640ad855311aa 0xd6209ec53b10fa 0x4f20adc2110426 0x23cc38a89bb05ae) (w 0x2b3a09ec61d00c2 0x21640288177051a 0x1c241f78a6d022a 0x6fc375878d12c6)) (q (w 0x160a18cc42101ea 0x2bc408a87130fc6 0x3d423784830912 0xeac47e878c87df) (w 0x17453689c90e12 0xfbc31b828d10b2 0x3d418c89a70c42 0x23540b382cb121a))) (q (q (w 0x26ec16b8b150aa2 0x14ec43e813d0e2a 0x18630e806111e6 0x217a09ec0d310c5) (w 0x34c43c431981a6 0x160e069886e87df 0x2f122cfc0d310cd 0x1ce4106461996a6)) (q (w 0x65452d87710fde 0x462106c1bf0bb2 0x34c440885f02c2 0xacc1b584cb0ab2) (w 0x225401888788c3b 0xc6159836b1356 0x21bc1a380630c31 0x3d40b080d31102)))) (q (q (q (w 0x2eac26585590632 0x14ec09e861d0062 0xb4c43340318ce6 0xb4c483431981a6) (w 0x14ec01883188ab3 0x2aec02c86da8063 0x2f2411383410e7e 0x29040f488a316be)) (q (w 0x17e42ec8bd1041a 0xdac14981bf0d6e 0x1bd202cc1950566 0x18c40f982d50bf6) (w 0xd8c15686230eba 0x2fa16ac30108fe 0x176450f81e900b6 0x21dc3b486b7032a))) (q (q (w 0x6fc06982bd1102 0x20aa30cc0f50526 0x4840f98a6d0b26 0xf74598880d0c42) (w 0x179435385fb0c1e 0x4863398bab10de 0x48435981e31661 0x34c43785e505aa)) (q (w 0x4863398bab032a 0x4840f1c0d310ed 0x4f407a861907de 0x14ec18c853b0526) (w 0x18c422e80088243 0xc941b181af0c72 0x16c42da865b16aa 0x149429b8691098a))))) (q (q (q (q (w 0x4f6339860700ca 0xc609e81210061 0x2eac08a806311c5 0x4645a988ed0e12) (w 0xe1407788df068e 0x1544030867302c2 0x99400e411991ee 0x2a431b832708fe)) (q (w 0x5dc14684990946 0x1c2453688450a6e 0x6fc375878d11c6 0x11fc40640a981ea) (w 0x2d1411788450c46 0x1e343f183350372 0xeac384871316a6 0x18c0b389c9022a))) (q (q (w 0x2eac29d88e310ca 0x19cc07a80a911da 0x154408c8885070a 0x18401888bd11ee) (w 0x2a656088d88063 0x1b2c29d80d310d1 0x486018811984ae 0x484132c9f311b9)) (q (w 0x294c1f440318062 0xc416e81188243 0xdfc199411980c2 0x181c0c342d58732) (w 0xc96339831993ee 0xc416e811904c9 0x190438d403180c2 0x48208ccac9057a)))) (q (q (q (w 0x18c37582658afa 0x23a1bfc0f50762 0x4620a3c115028e 0xeac08cc3f30c8a) (w 0x17442e849907fe 0xb64495814700a2 0x3d41bf896709fe 0x181c16a437f837e)) (q (w 0x177c4d1896705ab 0x184339837f0bb2 0xc429d888102ce 0x86610c822e86ff) (w 0x8641d5826509ad 0x51c38481b9139a 0x24ac03185e5022a 0xc9416c89671346))) (q (q (w 0x3d41bf89ab1756 0x22040b380610ce6 0xc210cc0310a76 0x18410c8911059e) (w 0xb64103421991b2 0x18410c86cb04cb 0xb6c01842198062 0x21d2018c0610432)) (q (w 0x23a4030c53b01a6 0x14b4192c0310433 0xfce233863486ff 0xc5423f826b1159) (w 0x265a2bec485062b 0x187648e86198d92 0x26343fd86b50efd 0xf82375c905119a)))))) (q (q (q (q (q (w 0x1bd62b180f9068e 0x224c42a83dd1019 0x25a38dc15702c6 0x21542418259051a) (w 0x144031805d12b2 0x1bac07a871b022a 0x21d446682cb120a 0x1c4c58e83210a76)) (q (w 0x1a2c40f8a211052 0x2d5c4c586c9123a 0x58c08a40978062 0x2564244806310aa) (w 0x3d431083f50c6a 0x196c16589050dd6 0xa0c30783bb0ca6 0x288404b82110426))) (q (q (w 0x1a2c414881f0e26 0x23342928537163a 0x262c5ab853b10ea 0xdfc4cb86c9123a) (w 0x87204bc0311326 0xac40d582139002 0x197c34f8537163a 0xc845aa857f023e)) (q (w 0x25c30e86070ce6 0x25e1bf80311326 0x17940cb83870b4d 0x25e296809686ff) (w 0xc921c3c0d311d1 0x264c30e809705ae 0x14dc58e40978062 0x9fc10943258a4a)))) (q (q (q (w 0x181c32d86a11072 0xa24400847e8427 0x1bae0b18b8084ff 0x25a38dc5631381) (w 0x3d408c40978a5a 0x4623b8c1bf0233 0x28fa3f1c1bf0762 0xe1a3fdcb530e12)) (q (w 0x2006018809704ca 0xe044cb80010575 0x28645468645094e 0x1884137822f0756) (w 0x27444e68735155e 0x6fc384870f131a 0x18c0a381150372 0x3d4223898f126e))) (q (q (w 0xc41c343818062 0x5941c088cd05b6 0x14ec43a8325012e 0xb3c47443818062) (w 0x20041c0890501a6 0x14ec43a898b012e 0xe0601889590062 0x2d5209ec2650279)) (q (w 0xc9409e821304fe 0x27da09ec607123a 0x51c0df898d030e 0x24140b2806301ea) (w 0x14ec43a8219059e 0x181c4ac8673119a 0xc404b8381027a 0x34c16d88e8827b))))) (q (q (q (q (w 0xc9418d814790ea 0xe040188097027a 0xaf45e8888a827b 0x23a407a8293037e) (w 0x283c4c688cd05b2 0xb4c482811b0d12 0x9a41a5418785ba 0xc94241863707fe)) (q (w 0x2c642e186170756 0xafc3b48735143e 0x165427f8997067a 0x247446680f5037e) (w 0x1a24507898d030e 0x25c09e898b0236 0x1a0419941878062 0x4f43398187120a))) (q (q (w 0x8620c3c031012e 0x25c0c3821385b6 0x181c54141878062 0x4f416a81868433) (w 0x233209ec0970ce6 0xc42f281878426 0x2632109c13d012e 0x19cc46685df0632)) (q (w 0x99418d832484cb 0x84c4c58265028e 0x51e09e80970062 0x8620c3c5d9030d) (w 0x19540c3898b0732 0x25645d28333131a 0x19cc08d813d028e 0xc604b86890062)))) (q (q (q (w 0xc204bc6290c69 0x1b1c4bc40318a5a 0x51e08d8031027b 0x1dc20c3c50313ed) (w 0xc44b688c90bca 0x2402109c3b10236 0x132c4b782130dc2 0x25ac4aa81471426)) (q (w 0x132c0c380310236 0x25ac0a389751426 0x25d416e811b0062 0xc408d896b028e) (w 0x46c018896b15c2 0x99616588e48433 0x9fe24285710b21 0x223c0bd8507157a))) (q (q (w 0x25e42f082190dea 0x25544b684cb12ea 0x2cea16ac0310236 0xc6e08d831981a6) (w 0x86416a890104ca 0x25e216ac0310236 0xe0648c834b8d92 0xc408d897505aa)) (q (w 0xe1e307863485ab 0x1f4a370c2d711c9 0xb6447287d381a6 0x20062bd80310236) (w 0xacc415c2a905bd 0xcf42b187fa9073 0x27341d585e890bf 0x6e4384822f13a2)))))))) (q (q (q (q (q (q (q (w 0x17a607a808f022a 0x1d02430c6211579 0x18c43085e902ca 0x246419e821312de) (w 0xb544aa89791002 0x864018811b1192 0xa3e2b1828e8427 0x1d0608d83190431)) (q (w 0x24043a082cf11c9 0xb5408d80310426 0x1d062bd87d28427 0xc6e18d82db11c9) (w 0xb54109811b0062 0x177c3f142138432 0x132c0c3896f0433 0xc14480811b12aa))) (q (q (w 0x25d410986710996 0xc44b588c9028e 0xb744ba41478236 0x46c018896b027a) (w 0x25ac5708147030f 0x1f8a0a3c0310236 0x46c46489550bce 0x34c13242d58062)) (q (w 0x2a4c4b782d51202 0x51c109853510e2 0xe0408d803112ea 0xb5608d803112ea) (w 0x181c49e857d1579 0xc408d81470426 0xa3c447430585aa 0x1a442c6814f00c6)))) (q (q (q (w 0xec403282f105e6 0x119c4b784cf043a 0x8d4310825d08d6 0x25e424286390c5e) (w 0x181c49e8535157a 0x2324109867112aa 0xc1448c82d5028e 0x2af211ac0310236)) (q (w 0x181c1448639090a 0x51c109811b051f 0x46c1c08031046a 0x7bc57442138062) (w 0xb5618c88e483df 0x8d4109897505b6 0x51e018811b028e 0x46c018813d12d5))) (q (q (w 0x14a4241892c827b 0x17ec43886390a7a 0x17e4106805904d2 0xd6c464814712e2) (w 0x24b202cc0310236 0x21c429e85291736 0x1644b789f701a6 0xb6447282d31202)) (q (w 0x4f4509897512f2 0xc408d814712da 0x21c406988e4827b 0xc43c883270642) (w 0x2b8409e81470236 0x61c018811b12d6 0x46c018896b15c2 0x1dfc35a85cc827b))))) (q (q (q (q (w 0xf0c050846c830f 0x61c4b7886104b2 0x207c5108abd0ae2 0x178c37a868b111e) (w 0x4f40a384951192 0xc408d897912da 0x16447240a18566 0x25d446782d912de)) (q (w 0x4f42bd81470142 0xc408d897912da 0x46c3a0813c80b3 0x16448082650062) (w 0x2e2a02cc0310236 0x51c02c879116fa 0xc41c08059827a 0x23ec31740a18236))) (q (q (w 0x17342e186170756 0x3d415f8769143e 0x6fc4bc833d092a 0x14044b785d90b2a) (w 0x51c0508975119e 0x246409e88c90af6 0x46c018896d00b2 0x25d42808b6e830f)) (q (w 0x61c48080a11426 0xc408d813d028e 0x195455680648143 0xd2c4ba80eb0ca6) (w 0x16448c80a10ce2 0x4f40a380310236 0x1b8c1a0874280b3 0x240405e8bbf0386)))) (q (q (q (w 0x1a403682d10f9a 0xdf41d583b9136e 0x28842d186a513da 0x6640ce876d138e) (w 0x1eb44148821103e 0x25c449784cb0d16 0x17542ca85fb0d12 0x185c4a386e112da)) (q (w 0x1b2448c82891616 0x51c09e805912f2 0x2af2050c11b0062 0xa24050896f0276) (w 0xc44bc86c91232 0x16409e81470236 0x28418d89748143 0x16409e80310236))) (q (q (w 0x289c32a81fa8143 0x25d446780eb0a02 0x246431782770696 0x125414786071716) (w 0x16405086710af6 0x46c0188147027a 0x1661ca8b1c8063 0x28605b823f0039)) (q (w 0x260a09ec27d0439 0xfb431b4147945e 0x35c06686e4830f 0x7ee16b88f6833b) (w 0x16c2109c39907f5 0x16c211ac43b086e 0x2ecc004800d06f6 0x149421c845d001e)))))) (q (q (q (q (q (w 0x19cc1448be10c62 0x176c4b3423f8c0e 0xec454a42599356 0x9de3b988c084cb) (w 0xfda13ec0f515ed 0x2e0a147c4010082 0x123400442f1885e 0x12a440d42f38906)) (q (w 0x3bc0ab8114860b 0x6b41d185b88637 0xe0600783768697 0x138a217c66d0665) (w 0x2c8221dc4ad09de 0x1884593446b8706 0x1a9632784e28afb 0x242a370c49f09d9))) (q (q (w 0x10a44b247418376 0x1dce4ca89771342 0x112e226844b09a1 0x35c3a0894f0579) (w 0x1f3a226c293019a 0x1340eb44d18c96 0x1f623e7c5cb0b92 0x192427347d38ac6)) (q (w 0x1f8e018896889cf 0x29cc08a830f07d1 0xc3e41488270e26 0xfa6472811b11cd) (w 0x7f64c281fd1425 0x2006428805f12a9 0xb5240dc3c109c5 0x218616582d58a5a)))) (q (q (q (w 0x18d2445c3830979 0x13d440d489588c6 0xb2c559481b8ada 0x1de2430c53510c2) (w 0x2fca3bcc4f50ada 0x1ec05648ad80ba 0x34007800906ea 0x14c434a48cf89ea)) (q (w 0x104408d892c91f7 0x116400683d491fb 0x24be58482be9217 0x2e42247c48f0e49) (w 0x192435249838ada 0x15bc0bd89fa8c93 0x26de2b781088d4b 0x13a24e0c4f50159))) (q (q (w 0xdd44e049b7936e 0xffa4e0c52100f6 0x1684006856d1172 0x13d4290807b1382) (w 0x256e329895a8b43 0x242d0c5310b41 0x1408449c1801e 0x1146018845093b3)) (q (w 0x27b6083810106e9 0x4624fdc0130229 0x169208cc1c50772 0x60405c419b8336) (w 0xee633e8b26838b 0xbda507c307153d 0x138a509c51b0a5e 0x1f92517c6590cca))))) (q (q (q (q (w 0x46c4804a358d92 0x1b2c48c4a539206 0x297e362897694b7 0x297a54ac2d31231) (w 0x25e416989190062 0x129c2ad89be94bf 0x22f437d88f0937f 0x2a7e4728a9111c6)) (q (w 0x19ac2db8b6b1505 0x2b060aa8a76955b 0x135a564c6c71295 0x1e3c1c74acf875a) (w 0x1d645bc875c95c3 0x5ec5804af78526 0x2c563dc876e9613 0x2c6633f84f709c5))) (q (q (w 0x2c8606780d90dc5 0x2c9e27786770991 0x2f3a598c4f30f65 0xc44dc4b3f8ad2) (w 0x2d4606686d8968b 0xdac07b8bbf01c1 0x25cc25f40e18566 0x23da4b9ca01138e)) (q (w 0x26f25abc9bb05b6 0x2d8e0188b5b8da2 0x265c16c8b6f9256 0x2dc6279898909fa) (w 0x1a422bec3cd0af9 0x20d25bcc66d1416 0x120c3194b7d87da 0x21725c1c01b07da)))) (q (q (q (w 0x14402e84010932 0x8cc11e81849723 0x8644b34b978422 0x13245cb87dd1737) (w 0x27d432b867d162e 0x24445bc88d90cda 0x19b44fb4b79859e 0x23dc5b88b78974b)) (q (w 0x2d5e4dd8b5712f2 0x2c5a5b8c2d31255 0x3725bcca0b0432 0x282c1994bc18a5e) (w 0xa4c0df82bd01ea 0xb4c5d589111356 0x268a199c8d90cda 0x287c06b8a4917da))) (q (q (w 0x2eac19987690e6a 0x24ac46c866d05a6 0x37429d8b5a8667 0x2f044cb83331493) (w 0x265c5248b708667 0x27d2524c9bb1782 0x259c524891116f2 0xcce4dd88d90666)) (q (w 0x265a4fac39910d5 0x2dbc4cb4a498da2 0x2f1627989891782 0x5f405d845f0161) (w 0x2e5c1f686309797 0x149c29c823d0466 0x2f3e15481b101ba 0x3d451d875b0229))))))) (q (q (q (q (w 0x26ac10c8a848eb7 0x2204293853916fa 0x2f044cb8bcf01a6 0x13fc4b384f31312) (w 0x26ec1998bc511b2 0x27d64fa8aca8667 0x10025bec573106d 0xb7449542f385e6)) (q (w 0x2f3e2978996978b 0x2f1452e898916c6 0x2cc25e2c0d31102 0x3340e44b31895a) (w 0x1d6c15e89fb09b6 0x1f923adc29301ea 0x26ea5e8c0ff0206 0x25e45ab8333178a))) (q (q (w 0x16640e788d88667 0x73e4b382590bce 0x15b42b4852b081d 0x23640d387e496af) (w 0x69e4b385e7039e 0x26f20e7ca2d12f1 0x242a11fc6cd047e 0x2f162c8851f0a56)) (q (w 0x13a428a84611765 0x13a634184ad0ba2 0x199c28c857d1765 0x69c34184e90186) (w 0x9c33b84ad04b2 0x119c27140c38b5a 0x146634185c9034f 0x16bc22d84670c5d)))) (q (w 0x25e425686770992 0x26f44f281ae8ba3 0x1c543668b97047e 0x16bc01383330d12) (w 0x25e433b84ad0992 0x69403188d893cb 0x55c47b80ab17af 0x2f6e297888101a6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2576128490155799620174094440783916),(1,66527433515093),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,981897982155915292),(11,1026920227353051177),(12,1333122667527872517),(13,981897982156251301),(14,515044718053547161499015979150),(17,6936718953624775114885),(22,56826565865771390820551685318968942596),(23,15053002578593220976646),(24,2072663),(28,129659876868988179732037639),(36,9076838540037124710535),(39,8523364128893101547655),(43,89464347903039054343880711),(44,67707889638215354966122592),(48,1139533865322020917),(50,1139546510780170408),(53,539806844418294389203784573063),(58,31133566412661804285370376),(60,207260089499656),(61,8043748802220925706372),(64,73752887684684622807498884),(65,8412688192242479177875),(70,389300641935207681905832873525591345864708),(71,2287643984012358369288),(72,307041168638452088749129302044),(74,7637744768021773295756),(75,8707899145068238733486),(80,515044718533180521813973803150),(82,12618144956902162350135),(84,105564391350312),(85,544992731664138248),(86,1013428676904665284),(95,7261835529744121302002566739337220),(97,38053532912196205194875976245557796969),(98,41875671944170399535920279178701938843),(99,117661972979867),(100,968371787091099795),(110,10470015029),(112,767549121592844646420557381636),(114,24093073512),(116,98967321485352),(117,1121531562515243209),(121,1261055727171272711),(123,1396163717401862163),(126,959367336615452819),(135,14905446623357811671084),(136,31435797944143150066507784),(137,1040449725315408017),(139,86443915016481287933517846),(140,468430991934283783),(141,16979255381),(142,2150128559605231334346751075393563),(143,139103590383803),(144,31435023117833409923301384),(147,224307217989731),(151,968391031363379333),(152,163279624388616),(156,31433842382079912250097672),(157,127007486189744),(158,102266461061265),(160,1098981675722252452),(162,15237906878391454023718),(163,1139514613868953628),(172,4685720713594600153096),(173,105015575683230),(194,129757808558254),(195,8523377661135480553598),(196,1071983720276615343),(197,8302007728897048961169),(205,107598382910851810972770309),(206,224854557499398),(207,421971238626495623837783361260723659489286),(208,10773348927599370608644),(211,74357756422862658516672710),(224,108203325431501441642864647),(226,68009752068149049088393352),(227,10846928735012546469894),(228,252559716987521837668862312452),(229,10847144912193109417990),(231,1031442525657743444),(236,1035925232349929606),(238,2398324448454615752712),(241,125354795368501),(247,9187519006128649609381),(249,1121527164602957921),(253,106114214510644),(254,1139547061610004600),(255,1134999473597915176),(256,127007486189734),(257,869299194305134752),(258,262470492369558262365773406226),(259,1139547607808778304),(261,9076838540037124972679),(262,3984960646211910934569),(263,402911604467305548626650698080924291088388),(265,8449568166842304348296),(266,36573843430019112808931369),(267,75264709141078651300274302),(268,463918595274367017),(269,138551351042169),(270,12483674284),(274,1022569606016082725675769102377),(276,76473561133181838197891236),(277,6004316231099598000573751083728900),(278,13134550210374361653293),(279,130857387475110),(280,126034501461787381667758092),(282,1099004218328096973),(283,3800484190580992712745),(284,73753182900152591254454440),(287,69218862355200565792677985),(292,1135006070667681844),(296,1396146124410445839),(297,30830486416546749686530052),(299,139102516133941),(300,1035937873914699881),(301,549703412597462412191520178318),(304,131404995559591),(306,99135754595085519187116073),(309,12953534641),(310,1135023662853529684),(311,89464348029149190027550728),(315,8301791526421677801502),(318,11437553330685716389941),(319,1013428677307007135),(320,106115355779217),(323,1035953267077488745),(327,972891882211803271),(330,1387177408666705956),(333,9335115477815639122096),(339,58337607564905673344139280),(346,1040453574143418569),(347,1135032458946576481),(352,124809201172684),(353,153940822065174),(362,139103321882708),(370,139099495915605),(374,8523368657784785150088),(375,139103590449316),(376,37480722203630075017445420),(377,8043753304170949574789),(379,981889732597473426),(381,126454307012693),(382,9076897086833086128283),(386,188022797295635),(389,106111328239668),(390,1026930677478531177),(391,62644859323837023775130256417501741064),(392,106115557138606),(393,106115557081245),(394,9335115465172194959549),(396,139103321096245),(397,1261055726500159496),(398,1121531562245996597),(402,1139533865322922080),(407,9076838540036319576230),(408,1265563178176593975),(409,90718165991508),(411,98966516514901),(415,144295676237479092629783422816950273032236),(417,9297870650066969813079),(421,73753182891143744342892677),(427,549703412597448901392638066830),(430,68916741666347340694356100),(431,1639370194458026028),(437,1491011),(438,262470492295739760873408970758),(440,32039670540121858879045636),(441,1013428127148531847),(442,108311694327940),(443,109411205955716),(444,116008275722372),(445,124804368744580),(447,13134536697924534214661),(448,8043708269824144621700),(450,136902150111284),(451,1139541561568526509),(452,1878056575655624781),(453,4464580466589988864008),(454,1099008066954502340),(455,11953868503918762827780),(456,8302007725051375820960),(457,11953940565911115702276),(462,1031448572972146821),(466,954875284611965060),(467,1026932878649892996),(468,1026937276964839556),(476,1121527164602982598),(477,1139548157161939118),(478,869283245211238428),(479,12101532540045925842961),(484,74357461319984127709347974),(489,963883583378350214),(490,1035941177416278150),(491,1035945575462789254),(492,1035945575865442438),(494,106115691282591),(495,1135037963283333292),(496,36573843389496062011432982),(498,75264155684704446714396840),(500,1139528367697461300),(502,1076487319165960318),(503,126454307012661),(505,1062972121566273712),(506,1108012517094449353),(514,1040455773166575782),(515,103915996954781),(516,869298644079050780),(517,127008761110703),(518,68009604521225754697244822),(519,119860593524862),(520,981902380337037398),(521,1135037963283595468),(522,15053020595190753755202),(524,112709740839044),(526,1540282755446136851),(527,113809252466820),(529,1860038328989442086),(530,120406322233476),(531,549705528586604144961552375943),(532,1031448024021803144),(535,136905708183753),(537,138546921807969),(538,126035128835749417312296977),(541,9076811516241478590662),(549,886468435123296013549608493126),(550,8052884167513039545321917522477097),(552,1116962534630105175),(553,299612018352387029025778114582),(554,13208413748962578186278),(555,18858582120),(565,13134563722822712729673),(569,9076798001593970114583),(570,15436906723),(572,609133602681357536392912289938),(574,7969961829224622252167),(575,139101174472878),(581,1013429776953188478),(583,8302016732800855998516),(590,1531279404482338889),(593,139102180974737),(597,1396149423549374502),(604,981902380739747986),(606,13134568226422474448964),(608,1396146124611698710),(615,139100905971886),(616,9039760383413524357277),(620,103366958029716177836752903),(621,12618969110134265028615),(626,999917878962077846),(627,9039904513996642467990),(628,571997517122980455397268308100),(629,1013428127551529110),(642,1026913082138239049),(647,7121262956101197553687),(648,8486529217774857560160),(649,15385147559110341443610),(652,69823804983961882663182534),(654,41543324348218522390642658449754120375),(671,257522055762161382530610438152),(677,972891882211819653),(678,16912425057),(679,100066162040855),(682,68916741666351189388239046),(683,186923084324932),(684,1121521664493649974),(691,1139547058992291960),(702,1108012517295841487),(703,1139536612759666865),(704,8412697195593711812805),(705,109961632350261),(707,1950128461331087391),(711,1031443076219478163),(715,1035920281728655465),(717,869291495843684413),(719,100066027552821),(720,9335065929424181543044),(730,129757741613220),(733,28412966863747914834034705),(735,7674638256168252850309),(738,1031448573777313925),(742,13208364209366676987945),(744,567043943577109509053227188308),(745,609136323133382041685091147919),(747,92369446412328),(756,71939609054679745840807944),(758,1013423177936904244),(759,4564081967968275707289125445165120),(760,981897982156128310),(761,11363649245956488470569),(762,1035941177416278159),(763,1697904892972613687),(764,38387195256937462955900969),(769,1135026966690889852),(770,1648386740299874350),(778,1135037413527748780),(780,123153423269953),(782,123158188204128),(783,1031448573777617060),(788,131407076245678),(793,130855843766437),(803,154487088627780),(804,1103503968993730758),(817,1022421581635739802),(838,886458763938104537795170590758),(842,981897982156013608),(844,9298172442926567202940),(846,11437445226701466705942),(850,1013428127148810399),(852,9187518998432538239112),(859,89767428043307229095829545),(861,105561505669184),(874,1751936540138848260),(875,136904701567189),(876,1769950938648330244),(877,1787965337157812228),(878,79173293252617),(879,1139534413668458560),(880,9076798001593164415059),(881,1823994134176776196),(882,1842008532686258180),(883,945855437886111891),(884,6673502050495897345616100001628168),(885,1261048029784490001),(886,9076811516241478590614),(887,3547445),(888,1265541735216627734),(889,92367366332456),(890,4686017987457581506591),(891,1035947774888738918),(892,12101532530700077023273),(893,8412526037910505988148),(894,136349911810133),(895,99135754568059523376398344),(896,4685864852973475381279),(897,3514641),(898,4685864854622742921247),(899,108312969494662),(902,7674633752569565028492),(904,3514649),(905,3547417),(906,16644571233),(907,12080627797),(908,105565330874422),(909,4685864846376405737503),(910,3514655),(913,3252517),(914,981897982156111924),(915,1711471770639220844),(916,139103321882709),(918,123160269275294),(921,117654254436417),(922,3481897),(924,3547433),(925,106115691372716),(926,262472305868950137102397882384),(927,1783483730447679532),(928,2150098843603716459575852614696964),(929,1819512527466643500),(930,1842030525603495980),(931,14942340130748496445506),(932,1099005318040944804),(935,963857187447693335),(937,3350833),(938,1008905281101307956),(939,1878068121400131634),(941,31243054494587022496321099830799565768092876570656),(944,224855832674310),(945,36574064795469738422878230),(947,3137847),(950,3547447),(951,421967749342159459622661963987299036446724),(952,3837386685926659776553),(953,76167344708611022822998088),(954,1396151622304055327),(955,13134550211474074664996),(956,1013428127551529120),(957,311992928795602618697247981598),(959,36573806527536961952342057),(960,8449581680390435315910),(961,123157382692949),(962,1261038134985228295),(963,129756332417199),(964,89464975227449398050234376),(965,3252549),(966,15237433991081509568534),(968,1139536613296578748),(969,262474119257666047147497807878),(970,1013423178742210624),(973,8302007724501753921695),(974,37886892360031828942690908244428374024),(975,1400667318371532822),(977,1139544861512794276),(978,1031442526463713481),(979,14610298737421724516418),(980,9335061420876953264224),(981,125354795368533),(982,544994935452770340),(983,1035950524204638342),(984,8301899612812734611484),(985,1121515068766961860),(987,76473782561643824523026564),(988,108210298305266000844955695),(989,99135754586077220420763656),(991,1108012517093875847),(994,131405532577964),(996,7121262956101197283358),(997,1026940575633997924),(998,954843394345042004),(999,74357719596934550942761128),(1000,10920940921525859852293),(1001,12618144951404469870623),(1002,864771401797632064),(1004,12617996332616766644255),(1005,1035937876733272169),(1006,7859218307238809895077),(1007,10330613578273650974737),(1008,1134987379439861884),(1009,139102583947348),(1010,80273342496894),(1012,67102393593621030745907350),(1013,75564874335441879278280861),(1014,1099004218327867565),(1016,1878056575655624777),(1018,139103321440341),(1021,28412966787180675398361096),(1022,963850593599782998),(1024,954873081829687305),(1025,1099008066954502308),(1026,819735405523927094),(1028,1652857348336697348),(1029,1035908187637710950),(1030,869299194304913553),(1031,1008923974879395935),(1032,1008886589873487968),(1033,123155772080213),(1034,4665511347147453021144332090482857),(1035,4219246329085289787507094672441476),(1036,12101519022650443767849),(1037,9076811512392852299977),(1038,1117012568181407864),(1041,1139534414608662568),(1042,31133566403654604560826376),(1045,105565331456053),(1046,1040455772025577638),(1048,3416445),(1049,1008892084880941089),(1050,1121527164602982497),(1051,9076798003793396162710),(1052,105564391006261),(1055,31435023117832310411673608),(1056,1108012517094187174),(1059,1117016416471720056),(1060,1026913082473914473),(1061,1139536614303375561),(1062,74961702823805669243854968),(1067,10920940906132697063460),(1071,4685864843627626487816),(1072,139103321989303),(1077,8449559153044570308740),(1078,56826646987983072070380302455825514500),(1093,107598382910852910686052425),(1098,1062963875161890992),(1099,38085258972469627871150124),(1103,51177813401382350662789591059287801872),(1104,222655534047238),(1105,1396163716931960851),(1106,10773348927599706152964),(1107,1026930674659663941),(1108,9150598493085333971064),(1109,36573732709031619284246566),(1110,1261030437732663313),(1111,981897982155661433),(1112,12102005474083973177385),(1113,138546787590241),(1114,138555109081185),(1115,123153691910240),(1116,999917878961578119),(1117,1040455223679312073),(1121,7932955736241568268438),(1122,1026930674659958889),(1127,8302016736099391078601),(1129,1531279404750774345),(1133,73753182891143742128267432),(1136,16912425025),(1144,12101532530700077006889),(1149,9335065931073784709160),(1150,9335034403677772824780),(1156,1139547060267057237),(1157,8486484173537817460935),(1161,11437553330685045162015),(1162,9298185943824139755625),(1170,229261395533906),(1174,981901280825409620),(1175,4464580474287509782550),(1176,767596575768723276228574240801),(1178,68010268423848631332905102),(1180,262474421489161483201370275844),(1181,72241804197143180798927044),(1182,9335174023512558469308),(1183,71939609680760917881831558),(1184,136347831435361),(1185,124825649627337670324174870),(1186,123708883837075),(1187,129757473218736),(1189,1116972980930379896),(1191,1787965339640979460),(1193,1013431976446206112),(1197,1130522268155822230),(1198,106114214510677),(1200,1071986468787191953),(1209,126034354072502719557959716),(1217,8302007728900203085969),(1224,9150657026134043983974),(1230,257517825333530544712203034632),(1234,1116998269227999352),(1239,1121512868400496694),(1241,1008928926306238620),(1243,40878324964733532166222064296324644998),(1247,12618144960200965808201),(1248,76472860107361394691244233),(1249,1540282755446382614),(1250,779213455983091866),(1251,3416421),(1252,3468379737510031573000),(1253,14228111413),(1254,3383639),(1255,136347831435329),(1256,3383607),(1257,2547993),(1258,8302039248048467902494),(1259,1540282755446104086),(1260,819742003734659205),(1261,9002857884217955917961),(1262,6936696435076882391180),(1263,9002984002601856082053),(1264,619028357324096065914090545309),(1265,1067469668241670228),(1266,5071171922549962015655267247333460),(1267,134702322122872),(1268,9297884160865784561694),(1269,136352327770232),(1270,968382234062151812),(1271,1121495274603675700),(1272,9150310206077084893214),(1273,98962556592180),(1274,69218973125754596407705732),(1275,136905574113496),(1276,69521204585161854402232454),(1277,153933775552517),(1278,29961965646353279914391515904291907012083186728964),(1279,1135013221117165622),(1280,3416405),(1281,1139544861513105604),(1282,8523368657784919367830),(1283,8191327264457543114887),(1284,1013428676904665224),(1285,136905774579798),(1286,136905640345652),(1287,11363757328498919055401),(1288,139104060145843),(1289,1013427026965782674),(1290,262470492037476332793191841836),(1291,9076838540036319666348),(1292,1540278906820018231),(1293,136904701681880),(1294,3416373),(1295,3481959),(1296,3383655),(1297,139104194699472),(1298,1261048030589878294),(1299,131407076188334),(1300,130855844028613),(1301,123153691705409),(1302,125908511531209),(1303,999917878962077875),(1304,1135043454063018049),(1305,74357940935341590908985522),(1306,657599221734514753),(1307,2576128491667288936085707345477676),(1308,130857723093191),(1309,1387141674270367780),(1310,15839133777),(1311,1261055728781877256),(1312,1396149973036736550),(1313,15385071003414905397316),(1314,3088695),(1315,136905708282069),(1316,123153759051841),(1317,3514711),(1318,68009715161141307633746065),(1319,136354475253880),(1320,92367366135848),(1321,1139528367697477686),(1322,75566940623003906559590578),(1323,136905708314840),(1324,1099004218328064196),(1325,954868682642432084),(1326,16711868629),(1327,1121512867729432660),(1328,129756131041456),(1329,100067437764742),(1330,1121530463137833161),(1331,10920927395334150496294),(1332,89464237222577360865640456),(1333,73753182891143744275939460),(1334,1261061224729329681),(1335,900825487114215496),(1336,116554742792257),(1337,3514697),(1338,123709353345052),(1339,1121520017173192864),(1340,105561573007457),(1341,12885925985),(1342,116556621946964),(1343,1531279404348096585),(1344,98966516178996),(1345,1121526064957112516),(1346,136902150701110),(1347,100063947268150),(1348,1261048032200409105),(1349,1135030259923517505),(1350,12101519016052702871593),(1351,74357940935341591244529842),(1352,8412616116498780954676),(1353,1139537714687410376),(1354,1121512867729408064),(1355,138546787393601),(1356,138548935098421),(1357,10470015061),(1358,136905640345685),(1359,812157582365247800342429171764),(1360,267426484283635815526437519368),(1361,1135044007442743360),(1362,109961632456776),(1363,2924841),(1364,900812295524917382),(1365,864790093025255476),(1366,75264081897717705106325636),(1367,3481929),(1368,1098997070764351684),(1369,12080873557),(1370,12618144960200697258015),(1371,11437445230550092947487),(1372,1121506271330738248),(1373,32038895664264827462058000),(1374,1139534415011627092),(1375,138550545711189),(1376,1121520017173192737),(1377,105563586043937),(1378,1396185707164516383),(1379,1121531005711491109),(1380,9150242659781672165473),(1381,1031443076219551945),(1382,1135012667737473121),(1383,12617996332616364138518),(1384,9335151506615074193608),(1385,8523368653936427344068),(1386,4685765758937125347336),(1387,1040457422299799716),(1388,8523404687681584226503),(1389,136901345394752),(1390,1121513960731312182),(1391,1540282755714834454),(1392,15052921508301967499268),(1393,11437373174605322436639),(1394,837764099362381959),(1395,100066027806774),(1396,1121523316177813670),(1397,74357239914028594649227462),(1398,3099395317541934088198),(1399,972895730301067411),(1400,109960826789897),(1401,116560313417780),(1402,136905640607796),(1403,93393320049403090404974596),(1404,1013431976446255264),(1405,1013428676904648840),(1406,1026929028479910053),(1407,8412679160296561352741),(1408,8302007728900270194847),(1409,1013428677844263072),(1410,139103590703292),(1411,1135023662853726292),(1412,8302007728900270465183),(1413,130856984846512),(1414,106114751381520),(1415,1040457422433992870),(1416,99135754568056224505733137),(1417,100063947726902),(1418,32704555895081730669069113375939151433695290867716),(1419,136905774579814),(1420,9187491980683735875782),(1421,74357940935336641697374386),(1422,1008926177124515936),(1423,1139547607807819828),(1424,222656809418758),(1425,1099004218328064201),(1426,4990064567660894311008860789604486),(1427,8449622213886928896196),(1428,9261364533069014925476),(1429,9298185943824139460677),(1430,125355601207437),(1431,959366236768223379),(1432,136903627808964),(1433,7121298999746992775313),(1434,968373436358566035),(1435,89464348038150891455676424),(1436,1139547610426384585),(1437,139103321096220),(1438,206716307021865),(1439,74357239927539943622721671),(1440,9076653871010919268502),(1441,170428463505427),(1442,136347764326487),(1443,68010121088617062100770900),(1444,1396146124410372127),(1445,1261038134381240328),(1446,139102180999341),(1447,1026932878649893029),(1448,1769950940997140484),(1449,1860038328989499447),(1450,139105000005820),(1451,1013432526135009406),(1452,8043649714781443809426),(1453,138546921611329),(1454,1022632168259496368033604354070),(1455,11437373169107428777991),(1456,4464580495730872451108),(1457,69275742822465),(1458,1139540463332106397),(1459,7932924193449842868350),(1460,1396149973036711967),(1461,1067452079008948356),(1462,74357129229057803783684231),(1463,105561572778071),(1464,136901479612480),(1465,139103590695076),(1466,7969952822025367494789),(1467,9150553421901131186296),(1468,9187591007089449164841),(1469,1117015861414002753),(1470,9076784491345179041942),(1471,7933059328929944862856),(1472,1261048029985816593),(1473,571994192134191598205521928318),(1474,37480722203630075017445425),(1475,206716307038249),(1476,626461740326296295193935904808),(1477,1139536614907257008),(1478,76472823137299957770125408),(1479,116558702215221),(1480,7969898771128223342601),(1481,14228357173),(1482,549710667369995835210221011076),(1483,15436456101),(1484,9076770979996205965462),(1485,7379265139667557081129),(1486,206716306792489),(1487,1396185707164639263),(1488,1400686560898859058),(1489,1648378493358686257),(1490,136904701575381),(1491,107598235323386772274618404),(1492,11216408561937858002960),(1493,1121530463137734857),(1494,130855843930257),(1495,1396146124343336982),(1496,11437229051170506792998),(1497,1031444175731146949),(1498,15385147564608570695757),(1499,1121530463137833173),(1500,1098997070630109389),(1501,13208337187768912715823),(1502,1130525566757953671),(1503,1396163717401862197),(1504,123709353345077),(1505,1540300897388216351),(1506,569520428339955512702639071392),(1507,13245217148622695071785),(1508,11437553313092724973609),(1509,62569032400989367489888392),(1510,136905574064343),(1511,117108525482080),(1512,968361341193584766),(1513,4464575966839457521686),(1514,136349911810101),(1515,8449424028009694306313),(1516,139104932790487),(1517,38053715448916368062472465101770448918),(1518,1121523315305422983),(1522,89464348029142593159110664),(1525,1112515016539152585),(1528,11437445230550093045801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755148 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1744271865313c9 0x2f6c4cb85ad0a32 0x38c0138bd1113a 0x259c33b84c90186) (w 0x25e419984ad039e 0x16b636689968a33 0x259c06180e317b6 0x2f4444e8333039e)) (q (w 0x19dc25684c9004e 0x118c51c45d192f2 0x26f42928bb30a32 0x12b426485af0ba2) (w 0x256a28cc9790cee 0x15fc359863908b2 0x6bc29283211766 0x1b345cb823f137a))) (q (q (w 0x16bc33b86890e2a 0x139211fc02709d2 0xcca274c46308ce 0x12b42648519047e) (w 0x23da11fc9790cee 0x29cc06983e717ae 0x22041d5868b104e 0x265c5ab852f09ca)) (q (w 0xdf40618519047e 0x25e433b84ad0992 0x30e19981cf12ce 0x23da0e7c063166d) (w 0xc84193823f81ba 0xa2c42b88d88a33 0x131406145d184d2 0x181c219495b92f2)))) (q (q (q (w 0xccc06184ef132e 0xcc08a49e592f2 0x14645aa403380aa 0x1a2438a86cd137a) (w 0x30c27789970666 0x27942d8865b12f2 0x30e4bc895b0cee 0x2d9a28cc0630155)) (q (w 0x1241e4495b8202 0x18c0988a688093 0x4c45bf89668263 0x7c00b816111ee) (w 0x4144ad8707113a 0x1240dc81d50202 0x23644d184cb0b9e 0x22082c68301c6))) (q (q (w 0x24ac29c85271796 0x5ac0b6888110ba 0x259c03180ab02ce 0x9c11984c909e2) (w 0x5c0da81b1003e 0x2cb446c84ad0996 0x2796071864d1092 0x220429c85270011)) (q (w 0x18c0da80ab02ce 0xf1c1e68967002e 0x236426589e5020a 0x2baa082c0e31092) (w 0x224f2c683079a 0x2bae2958a398a3e 0x14ac59bc51f081d 0x265c27789e516af))))) (q (q (q (q (w 0x2ea082c4ad020a 0x14402e885d0302 0x122c1be882505c6 0x8cc28f80810992) (w 0x6d40d989110cf6 0x12b4344818d12b6 0x26ac46c8b2d1346 0x18ca082c4ef020a)) (q (w 0x19240d8845908c6 0x2bac264856d0cf6 0x12b42778105004e 0x1b3412b89bc820b) (w 0x4144cb81b191ee 0x122e26580168467 0x4144cb88d90466 0x236424581b0820b))) (q (q (w 0x6c64bc83330186 0x2bac264856d09cd 0x1322119c4ef095a 0x8cc0da848b8cf6) (w 0x6a119c4ef095a 0x2ee4040851f09d6 0x8cc01381b50cf6 0x4140d8899709de)) (q (w 0x30c4bc84ad0666 0x6c62ca8b60820b 0x6d601384c70101 0x1494119c433132d) (w 0xa1c0d844338a3e 0x6c64d1818d1356 0x119c1ff81f1045d 0x6c0d882b508b6)))) (q (q (q (w 0x6d41ca843300f6 0x6e013837d095a 0x2d244d581b90b9d 0x169c32185930b2a) (w 0x20a4410876d138e 0x1374488889d0d16 0xdf44f68bd109be 0x72405e87e48363)) (q (w 0x27ec019824f07a2 0x3b45a48b6909da 0x254444e857702c2 0xce4d58683132e) (w 0x4fc0bb8b2f05c1 0x1442e880b50176 0xefc42e83ab07ce 0x2d40a180ba817b))) (q (q (w 0x4fc0f885ce827f 0x1f9405e84ed0516 0x26ac3418033009e 0x190c2c9859510ba) (w 0x271c53985a7077e 0x209c3b687130e72 0xacc34588291042 0x76c2568689031a)) (q (w 0xce4cb802706fa 0x244434482d10e29 0x110421b81b10066 0xe9c4cb84170836) (w 0x13c42778967118a 0x9c4d1818d0036 0x414061833312f2 0x34c24588f68037)))))) (q (q (q (q (q (w 0x2d5a019c17f1102 0x24ac4cb80331606 0x6c25686cf0d9a 0x1322019c9790666) (w 0x12b401989bd0ce6 0x24aa00dc9790036 0x3c4055403391c2 0xb5c11f404f80aa)) (q (w 0x1b3438a89bd0a76 0x1a2400d84ef132e 0x6e4bc8333020a 0x20b205ec4fb0b59) (w 0x14bc2d640c38b32 0x2f0447b41059102 0xc44de86cd132e 0xccc4bc82cb1312))) (q (q (w 0x12c4245413f8036 0x26f418481048287 0x2bac4cb41058062 0xc44de813b0d9a) (w 0x251c4cb41b18512 0x6c40db823d0d9a 0x26f446282870512 0x41451d41b18062)) (q (w 0xc2453a41058dde 0x6de49f8636836b 0x72418980290c46 0x34c06680d71102) (w 0x5541b481b912a2 0xaf419a824f0eb6 0x1d7c4e88711177e 0x16640da8a3b0eb2)))) (q (q (q (w 0x25444b382590bb6 0xa4c07a8031137a 0x6d40fc8428836b 0x4143e386cd132e) (w 0xc44de818d0512 0x41647b81b103b6 0xdc055813709ad 0x1dec3b781c909b6)) (q (w 0x33406b83070606 0x2efc15e8a3b049e 0x207c3b686ef139a 0xa4c082868b1052) (w 0x26d40ed82d711ee 0xc44de818d12a2 0x262407a835b12f2 0xccc09f89110036))) (q (q (w 0x4de1818740820b 0x28ec50780cd01ae 0xa4c3b686ef057a 0xe3400f8b6a8363) (w 0x265c1cc84290cee 0x1a2c36689671092 0x26ac0d88829173a 0x25444da88f717a6)) (q (w 0x3d401889bd031a 0xf0c59b41b191b2 0xe642d880ad0c12 0x265c4b3859909f6) (w 0x1b342cb85e71092 0x236401889bd0d16 0x15ac2c841b58cf6 0xf0c0aa889d081e))))) (q (q (q (q (w 0x2e4405681150636 0x14bc27d84951102 0xc44de86cd132e 0xf2c03383fa83e3) (w 0x7c630481f080cf 0x259c2cc83990b62 0x3d42cb85e71092 0x20a4389867b11b2)) (q (w 0x122a0fcc1b1036a 0x26f405ec4b1017a 0x8fe1cc89890062 0x2ebc02d88090c09) (w 0x228c0f381e90ec6 0x3d43b881bf076e 0x19e24c806685c3 0xb844d581f10719))) (q (q (w 0xe6411f87e50052 0x3d40c68951035a 0x2b20f8c67b1312 0x2174536899709f6) (w 0x1e4a033c3cb00ce 0x8fe26984d5089e 0x2e0c32085fd0a1a 0xdf41ca85a70b56)) (q (w 0x1401481b300ce 0xf6c46c818d136a 0x8fa033c5bd1346 0x19042fe850d16be) (w 0x169c2d58b830c86 0x6341be87dd072a 0x1f9211fc5bd07b6 0xc44de81a9017a)))) (q (q (q (w 0x5dc40784d6817b 0x100405d83ab09f6 0x2174586849907f6 0x13ec57d43039312) (w 0x7c1818a6d132e 0x19c11f80bd0366 0x3d401889bd136a 0x7c459689a3138e)) (q (w 0x208440f89cd03f2 0x20a43b687130e72 0x23644c481b1036a 0x26ac0e082e080cf) (w 0x25440f889a300ce 0x1c4c3b688d9031a 0x207c51088290e72 0x26240fc81b1036a))) (q (q (w 0x29b45e7888080cf 0x259c46c80bd8dd6 0x7c625784c88383 0x126c2498509081e) (w 0x2c605880bb08be 0x142420784af0101 0x2dc244849b0926 0x2cb400f8aa90076)) (q (w 0x2c42498b4e8077 0x70442e803b0176 0x23c201dc67b165a 0x2c61be85af147a) (w 0x7064c480310465 0x70428f849b030d 0x19ec1c6860910ba 0x55401d80b1017a))))))) (q (q (q (q (q (q (w 0x215c4d580ab04d2 0x19c4b3821900c6 0x236407a8689031a 0x29cc41487390e26) (w 0x7e40d881b5104e 0x4fc48881051312 0xee199801b12f2 0xca033c5e710ad)) (q (w 0x6c4c480310076 0x10b41c9401b8666 0x2c62b488368077 0x2b205ec66b0e91) (w 0x1e4449e4105878e 0x61e27c8bd8827f 0x166458b82170771 0x6d63088a608363))) (q (q (w 0x70620b84210a85 0x1ee03d83c10011 0x23720fcc6c511ed 0x14b41f442178d8a) (w 0x8fe01888f48467 0xa6445184a91741 0xc0e11f88e685c3 0xc0a184c5290e49)) (q (w 0xc0e47188f5030e 0x2f62199c9f313dd 0x2acc472839389e6 0xe9e47a823f11ce) (w 0x6e42d18aa703d5 0x8bc2fd859304d2 0xede31781f30c6e 0xc26310853d0611)))) (q (q (q (w 0x1e641db846f153d 0x17ec5508a430756 0x2a440f9859316ca 0xc2447288eb0df6) (w 0x51c1ed853b127a 0x237403183a70256 0x22f418188f513e6 0xc9c09f41f38666)) (q (w 0x23d429d88f5074e 0x4fe47b8aab074e 0x2c442378bad1089 0x239454888bd153e) (w 0x173430b86e907b6 0x2a4403181bf0bbe 0x23ac45e88e507b6 0x2a7c2388b848613))) (q (q (w 0x29cc0f585571116 0x1fdc39c8a01138e 0x6fc18487f90fe6 0x23b42ef88df070a) (w 0x23941ed8a9103e6 0x18c09f88eb09e6 0x22f4181823f11ce 0x23dc36588dd0666)) (q (w 0x15d429e87248613 0x170a1dbc52909ca 0xefe2ca85df178e 0x1d440718a6d04e9) (w 0x22145dd8b21076e 0x1ce45108ac503d6 0x1e843cb876d0e26 0x20940c885df11be))))) (q (q (q (q (w 0xefc1da83ab00c6 0x161c44243b7837e 0x183c2d183dd0fde 0x69c39243e98bf6) (w 0x1acc29486350cba 0x5f4146836907d2 0x2a7c588846f108a 0x2a441df83ab076e)) (q (w 0x14f41c288e5037e 0x27cc46e81470a76 0x4fc47585950612 0x4ac0f988ed0bbe) (w 0x19fc19988bd074e 0x283447a823f11ce 0x4fe18183db11ee 0x2f620a3c485091d))) (q (q (w 0x23a447a81a789ee 0x23a447a8233027e 0x55c0ac413f827e 0x8ce58185ec83e7) (w 0x7e609f81f911b9 0x221411fc1571695 0x19fc05881471612 0x22140c58844828f)) (q (w 0x4540aa815702c6 0x8ca0a3c14701c6 0x14ac579418b82fe 0x8ce581818b0e4a) (w 0x12cc58c88b10b21 0x2392119c2330ad2 0xc0e4fb866d01aa 0x23b455b834711ed)))) (q (q (q (w 0x8cc0bd88850606 0x1c3c557870913a2 0x18c0c58865028e 0x7e41c282dd117a) (w 0x13dc33f8a56828f 0x23940c58ab283f3 0x62e27b8bcd0cda 0x8ce1fb843d0aa9)) (q (w 0x12541c287710756 0x23ac45e85d90a02 0x238c10c83848607 0xb74181c8bd0606) (w 0x239c476866d0cd6 0x2b2c47243098316 0x2b143b58a4b1386 0x2752199c0f50ac6))) (q (q (w 0x22140bd8a771646 0x195428083850666 0x238c0df80eb0cae 0x22f418483850432) (w 0xb740c588e711da 0xc0e18188e68613 0x22144ea817b14ed 0x17343fc876d1226)) (q (w 0xc0c29584130c2e 0x238c18488eb092a 0x22f41c281bf0432 0x1a9c0c588e705ba) (w 0x18a20c5c8ed027e 0xda2181c62f04f6 0xa5c3a043098626 0xe9e16e88bc8667)))))) (q (q (q (q (q (w 0x1bc21dbc66d1755 0x19143c280f1037a 0x100607a838487d3 0x23dc47986c3027d) (w 0xc0e18186388837 0xc4c191862307bd 0x172c0268a628647 0x29dc47144338b92)) (q (w 0x2bd42998a7f13aa 0x128450d89f711d6 0x23944e187c11402 0xcca227c67d148e) (w 0xf7415d82bf043e 0x17ec355445f866a 0x117c1b483010472 0x33c06c8a7f11d6))) (q (q (w 0xb741c2868f117a 0x20c4227850111c6 0x1f1c3e0876d1402 0x1a4c47788df1386) (w 0x4fc52388e50942 0x23cc47b818b0cfa 0x100409a841b11d2 0xe14479423991e6)) (q (w 0x166416e8a9e8803 0x18dc2e5846f092a 0x2b1435f81b90c2e 0x2abc41d8401068e) (w 0x1f1c3e18a4b0eda 0x8e444280ef1386 0x4fc52388e50d26 0x23cc47b818b0cfa)))) (q (q (q (w 0x1c9211cc41b11d2 0x14cc29184018c42 0x49418986630866 0x22b44428ab3069e) (w 0x3d44e187c70e26 0x19f452388e50566 0x2114135827b0316 0x22f420d88e9051a)) (q (w 0x23dc47982390512 0x2a0211cc8f3070a 0x291c472823902fe 0x106c474818b0cfa) (w 0x51a11cc8f311ee 0x19341f288e30df6 0x286c16e82d313ee 0x106c474818b09ee))) (q (q (w 0x3120a3c8f311ee 0x100420940c7818e 0x11bc55985330a46 0x18c47585e50222) (w 0x29dc471813f0d4e 0x151c2b1888502f6 0x23940a388e70472 0x23dc0c5867d148e)) (q (w 0xe9c20d88e911e6 0xeac02443a791e6 0x273422f8a19029a 0x3d43de87b50eda) (w 0xf74085840c8803 0xa44e280070792 0xdf41b680bd155a 0x33c06c8401097e))))) (q (q (q (q (w 0xb4c16e85990942 0x31c0bd85330cfa 0xe1416988bd1566 0xe9c335859905ba) (w 0x29dc52388e311ca 0x156c2b0888502f6 0x239c11c85470ac6 0x23a40c5867d028e)) (q (w 0x4fc35388f70836 0xa647788df11e6 0x31e343834d1681 0x51e13d847f0afd) (w 0x15f2099c1250265 0x18241c6418b8d06 0xdb648584e48473 0xa609f8029042d))) (q (q (w 0x19fc27984ad09c5 0xe16305838c842f 0x9e40bb80990141 0x2861468b328133) (w 0x9e606c8371097d 0x84e03483c50425 0x9221b8c28d12c1 0x9cc03a43a78a5a)) (q (w 0xa6344802880eb 0x1006014875511e5 0xe92206c16b1701 0x2d4220dc0250882) (w 0x1124225444181ae 0x113e06988728897 0x541c7447191ce 0x122e5f580ea802b)))) (q (q (q (w 0x123e34283cb0415 0x124e33c85990fd9 0x180c10e84b71465 0x126634283f50816) (w 0x1262163c2c70dcd 0x1f8433c829d0c12 0x124c2cc848f073a 0x62413182c88933)) (q (w 0xf4a254c68503a2 0x118c263c00f1646 0x2c33c8599105a 0x3a26dc4b7096a) (w 0x16cc21f83a507ea 0x1a1428e82af0b6e 0x197400386790b32 0x12de25b84b50962))) (q (q (w 0x12dc16284db0b95 0x131a25bc5990d0a 0x172c16484630202 0xbe4351800b105a) (w 0x166414e84b70cce 0xbf416386790d0a 0x19e42cc8685096e 0x7443f6821c858f)) (q (w 0xbf616386790b32 0x6ac2d982410561 0xbf419784b78cf2 0xa742cc8685058e) (w 0x87425c8b1a858f 0xf4c30584210562 0x140d6839d0b66 0x181c53542fd8cf2)))))))) (q (q (q (q (q (q (q (w 0xcbe2cc8679091e 0xcbc3e682e50ff9 0x25e2166c2cd058e 0x1b1446c42e58d82) (w 0x131e36087e4865f 0x136e36286c31239 0x62431383d31059 0xe7415884cf03a2)) (q (w 0x16641668005035a 0xdda166c679053a 0x17240c481d505fa 0xa742cc86850b96) (w 0x166425b4189858e 0x145c25c42fd853a 0x12c16482f90cce 0x166434281d5105a))) (q (q (w 0x12de1638679053a 0xb3c25cc6c11295 0x12dc3f284dd8fc2 0xbf410e82cd058e) (w 0x199c28b8008859b 0xe8415882f50c42 0x87416681ad0b6e 0x19e414e85990d0a)) (q (w 0xf4a166c2fd0312 0x20b40258377073a 0xb340e886270952 0x624163829d0b32) (w 0xb3633c87ec8313 0x12bc5d98a590019 0x12c16482f90cce 0x19e414e85c707a6)))) (q (q (q (w 0x166420582cd043a 0x12e31086850312 0x6b400d84b90fc1 0x17141ba42c983aa) (w 0xb3c16442cd8b6e 0x75416684bb0c0e 0x19e4163804b0b9e 0x16c434281890b32)) (q (w 0x173c0ea82cd0e0e 0xb1c33c85990096 0xb32025c6850312 0x17240ea8377035a) (w 0xb1c33c85990b96 0x20420eac6850312 0x12641fb84fb0d86 0xddc2d886070c56))) (q (q (w 0xe741cc8ad70036 0x12ec0ea804b091e 0xb1c33c85990312 0x1a141e8820a8097) (w 0xe8431080088313 0x181c26e41d586ea 0x16c40d6841907da 0x87454781d50b6e)) (q (w 0x173c2e481d105fa 0xb1c33c829d0d0a 0x7562cc804b0312 0xe840048a8f142d) (w 0xbf41bb81ad0b6e 0xb1c33c829d0d0a 0x7541e685990312 0xcac158404b8096))))) (q (q (q (q (w 0x8a20c4c6790356 0x2d20eac6790356 0x16c205ac09b090e 0x2612105c6771766) (w 0x1a52114c9750236 0xe641c2429d8a56 0x6044c142c78cee 0x27ec01b80e08593)) (q (w 0x1db407a85f7057e 0x2952070c8290e26 0x14ac40e42cd8cee 0x1e7c15f42f58a3e) (w 0x75a17cc4a101ea 0x11b4342804504be 0x53a0ebc5c9045e 0x19a40fe425f824a))) (q (q (w 0xbf633489f683fb 0xc92195c52d1579 0x16f40d843258a5a 0xe163658b628363) (w 0xd2a1d0c1791499 0x19f42e4434b8cf2 0x12662598b3e891f 0x412254c4ff0f01)) (q (w 0x12b4593410589ea 0x12de2f087ba8967 0x2fa132c5df04c9 0x177c0e740bf8526) (w 0x12e61c18972839f 0x26a226ec6790561 0x268226fc9650bb6 0xca273c9a90baa)))) (q (q (q (w 0x46c16b85098436 0x36c08d82488a2f 0x15a628b87168a3b 0x145e2b485170a39) (w 0x2c2a2b4c04b0a39 0x216c2bbc617051a 0x1c2441d88ad0d7e 0x270c31f8b531496)) (q (w 0x158c38283471252 0x15f607a811b0d92 0x18842b883c303ad 0xe5c11c457f892a) (w 0x16ae06a887e8b0f 0x180c08d85ad8a46 0x226c2bf86790b0e 0x243c28e85990afa))) (q (q (w 0x46c28b88d70ad2 0x22b4586451d8d82 0x1c4c571892b1616 0x1f6407c87c70eda) (w 0x24440dc8547113a 0x8040eb857f11b2 0x12541f6840f0786 0x3e628e85170b32)) (q (w 0x19e419bc533066d 0x3e628e80f90b0e 0x1a141fa8337081d 0x14742cc80f90096) (w 0x148c28e8a9a8097 0x1b044d5404b8096 0x2afc16b821a81f3 0xc2ee88d7066f)))))) (q (q (q (q (q (w 0x46c02589a90236 0x24aa28bc11b137a 0x165c28b86cf12ba 0x145c360804b0006) (w 0x139c36082868097 0xa1e001804b0236 0x145e4d085e311ad 0x7ea28eca290825)) (q (w 0xfb4291888101be 0xa2431c8b0b0886 0x21240198287092a 0xce02580030236) (w 0x7ee24a84430c71 0x12c28b821b0512 0x46c01986c10006 0x15a42d686028ad3))) (q (q (w 0x86c28b82890276 0xc08d80330d82 0x11b2019c2870096 0x179c46b404b890a) (w 0x257446c421b92ca 0x1b0449589670bce 0xcc001811b11c2 0x26f419b821a850f)) (q (w 0xcc001811b050e 0x96436084de8007 0x22ec1cb88ce8067 0x156212cc1050316) (w 0x3c43b0428781ea 0x1543b04337822a 0x2d640a04055866e 0x50633d851f0252)))) (q (q (q (w 0x249c48c80031235 0xe5e5d881e6866f 0xba617582e90575 0x2bda175cb2916a9) (w 0x1adc51d81e90026 0x258a009c195037e 0x11b648b80031572 0x235a26fc4391601)) (q (w 0x36c4bb45598062 0x15f65638bcc8ad3 0x25dc34489e7157d 0x34c297887e8aff) (w 0xb6c47a89770b2f 0x235c16d8abf11ae 0xcec03187fa8b5b 0x16c64fb89a88b5f))) (q (q (w 0x21fa2e1c5e517c9 0x15c40b286030a66 0x1c2444d81150ad6 0x3d40318b530b5e) (w 0x16b42a389bd067a 0x5960b2887e8ad7 0x25dc33682190b61 0x28344fb45af8b5a)) (q (w 0x36c2d682191352 0x74c1ab45af8b5e 0xf240248ae90126 0x5540b483ab10b6) (w 0x1c4452581151432 0x19f407a835b0566 0x55421343578b32 0x1f1c38981151082))))) (q (q (q (q (w 0xeac2318a1907a6 0xafc0dc8ae90b96 0x132c2cc83570ed6 0x3d419e835b0566) (w 0xd5e42f889b0cfa 0x64439889c7174d 0x190c14b874104de 0x9be2f282bb057e)) (q (w 0x33c13787f10ec9 0x26a41ab89a101b2 0x3d410c80630942 0xcf42d784fd12ee) (w 0x16b40ed894d1362 0x26f4137c56b07b6 0x109e295860286af 0x19b45e6456b8a3e))) (q (q (w 0x9bc52e89868b5f 0x185c209426f937a 0x17162ce85b18b9a 0x287c2e2848b1341) (w 0x6fc29582bf0ed2 0x12544de89a9067a 0x13f433680f513ee 0x9be2d6826f12ca)) (q (w 0x9bc245cbcd130d 0x5a409c426f8cda 0x9bc2bf413980ba 0x151c56081148aff) (w 0x292c1ff89c300a2 0xbe43b583ab0e22 0xcf40df80f5057e 0x12544de89a9130e)))) (q (q (q (w 0x14042bf89f7179a 0x15fe13789770b5a 0x15fc4b283570915 0x9be1378977153a) (w 0x15bc58484df06d9 0x3b4058889b13d2 0xd5e494857b01c6 0x1da439a857d039d)) (q (w 0x23d41498357057a 0x261c33f84f705b2 0x9bc49483db0432 0xd5e2d681bf0b7a) (w 0x1da402d8a1f017d 0x65435b82bd03d2 0x23d44d082930bb2 0xdb616c80eb137a))) (q (q (w 0x287c39a80d7017d 0xb6409f40bf8ed2 0x15f605f82bc8917 0x6fc137836d1251) (w 0xdb61ab89650b5a 0x24a415e82930915 0x15fe2d681bf04de 0x268455f8acb12ed)) (q (w 0x15fc16c88f5017e 0x24a42d6836d0cae 0xd5c4b2850104de 0x2c434c8b0886db) (w 0x3b44c3889b0cfe 0x14041b680e301ea 0x9bc494835712ca 0xdb62b4848a86af))))))) (q (q (q (q (q (q (w 0x122c06d8ba512ed 0xd5c4d4826f1252 0xd5c27e836c86af 0x4fa137c26f1252) (w 0x36c137890f059e 0xb3c2cb88f4827f 0x9bc487813f12ee 0x9be1d184b2827f)) (q (w 0xd5e005858f07ad 0x34c3f0839d11e9 0x1984301887f078a 0xd5c565851f0a5e) (w 0xc4bb84fb0a56 0x16f44c3813f1372 0x135c35e89bc86af 0x207c2fb89cd1286))) (q (q (w 0xeac1ab84e70d16 0x4fc4dc80f50b7a 0xd1c44d4357930e 0xc28f897686db) (w 0x28221ebc13f1372 0x16440aa80ab00a2 0xc4bb84fb01ea 0x4fc4dc85bd09ce)) (q (w 0x119c30144b3892a 0x12cc1fb83950a3a 0x25dc27d849507ae 0xe5609f89b90006) (w 0xe6428f869907ed 0x25dc27d8357072a 0x261c09f89b90006 0xe5607a892e86af)))) (q (q (q (w 0xf5e09f80031371 0xf5c4ca86c71371 0x139e36389948967 0x2a2a259c4b31379) (w 0x12cc55f8aa307ae 0x11c13343d7937a 0x2652023c1d3045e 0x15fe12c81d39166)) (q (w 0x12540e94597930e 0x12bc16645ad8436 0x87430182a30d46 0x1664342840b07ea) (w 0xa8e33b8587058e 0x147c27d8ad30c05 0x161c2d688b3132a 0xf5c4bb86770732))) (q (q (w 0x17744d4821b0a2e 0x17744d4859711ae 0x86e46b85170436 0x12cc4c3825909cd) (w 0x26f434482a312ee 0x1e3439781e88547 0x6e41fd854700a2 0x804241862103ae)) (q (w 0x180c28f84e683af 0x161c0c680f503ae 0x25dc33b8ad70732 0x243c2bf898707ae) (w 0x86c46b89bd0546 0x147c0e941d78b32 0x25dc33b85870c06 0xf1c1e1898707ae))))) (q (q (q (q (w 0x14d443941d783ae 0x2ebc05382748547 0x6f40f581e90442 0x1b6c4a7875300aa) (w 0x2a3422487a7082a 0x2ed453988d31032 0x1db438987391402 0x2cf44148821104e)) (q (w 0xb644c282cb1206 0x5c4bd8535130e 0x17942ce89811266 0x33c06c80630706) (w 0x35443980db11ce 0x1b144c440559236 0xa8e06a82a2858f 0x5c4bd82c7130e))) (q (q (w 0x1542ce80db11ce 0xbe3b0802e80ab 0x90e12184450c29 0x1bfa166c0f315d9) (w 0xa1409e43fb875a 0xa601488f6827b 0x1984435801f0c3d 0x111633b8802850b)) (q (w 0x912259c5e70df1 0x3bc26b44e78836 0x100620088f68a2f 0x23dc12488e50e52) (w 0x23dc1d3802911e6 0xa6200802911e6 0x17e02f815d0155 0xe5a124c4650be9)))) (q (q (q (w 0xe5e0dd876d0e72 0x104218ac3150d65 0xc4401443a78a62 0x2adc5228b868623) (w 0x104606d89688803 0x261c29682a312d1 0x262436386c112f6 0xb5e16b80288547)) (q (w 0x8c2232c4951029 0x8b40c8827100ee 0xe9a03bc9c70bfe 0xc8401442318a42) (w 0x15602a896884e3 0x6040bb83431329 0x169421882cc82ef 0xa5c15e42cd8b4e))) (q (q (w 0x154c0df83950692 0x3d4269802d0aa2 0x108c3be84cd00b6 0xc86450876d139a) (w 0xc821a1c0f50a31 0x954414881f0196 0xe543b1868b0156 0x3d44a681bf0ee2)) (q (w 0x9564ca81670686 0x190415e81df0599 0x3b402e80aa859b 0x3d4055432190b6) (w 0x1e3c201838e8693 0x190437282530b4e 0x134c20e84d703be 0x18c07a88ab0efe)))))) (q (q (q (q (q (w 0xf720efc05b00a6 0xa3442d42538926 0x21fc29781d2871f 0x1440318772872b) (w 0x158c36380ab08a6 0xe9e4de834701da 0x147c2958b030c05 0x28b400b440389de)) (q (w 0xd5c12a441d8996 0x261c10c811912ca 0x289420e89648233 0x100c4ca425588ae) (w 0xd5e44d80ed04aa 0x55c1ab83a7130d 0x86c46b84bb1136 0x15aa1abc39513fe))) (q (q (w 0x151c2c843a78f36 0x273442d81df092e 0x208440f805d138e 0x75c4d08b3d0156) (w 0x235c4a684bb09f6 0x2592201c0f50436 0x261c07a84030a32 0x86c1ca81191352)) (q (w 0x100e1ad88d713fe 0x42c596803d0165 0xe840a780c10282 0x1db406580d108be) (w 0x26c44d08b3d1052 0x4ac46b82b3129a 0x15c44c389ff01ea 0x216c1ab809b090e)))) (q (q (q (w 0x2ce1ca840302c6 0x6ac0d6803d102d 0x53c06081410216 0x121c2b884170742) (w 0xacc05982530136 0x4644d483570256 0xd6c46b89ff0436 0xe54201816310b6)) (q (w 0x191416640b38ad6 0x1c4c4e389cd005a 0x207c02d80cb0eda 0x2cf405588291042) (w 0xd0c4b281d71342 0x26a4059899502ce 0x12ec4c3811901ea 0x27fc10d88d706b6))) (q (q (w 0x28b4124402d872a 0x284c2c78bc480b7 0x1a0c02d81510296 0x15bc27786ed09ca) (w 0x40c13787e080b7 0x2d202dc05b01fe 0x58c3c4885b04d2 0x279405587391352)) (q (w 0x942c080631052 0x259459e851f0042 0x1f840978ab11772 0x19ec07180ff0206) (w 0x864d084ef095a 0x26a40df80e508a9 0x1bb427286830756 0x15bc02d89a10042))))) (q (q (q (q (w 0xd5c01681d309de 0xe544ff821b11ae 0x27a40c083208043 0xd6c2658017132a) (w 0x5dc0ef402582aa 0x1744e389cd10b6 0x2cf40558821103e 0x26840aa894d01ea)) (q (w 0xb40128986805b 0x86c34540258976 0x840aa805d00f2 0x9544ca402d91ae) (w 0x554016885b0302 0xb646b821b0042 0xb407688b313d1 0xb64ff802106b6))) (q (q (w 0x26a40eb834312c9 0x9401689870232 0x86c1ca802102aa 0x8646b89ff06b6) (w 0x8601082d91371 0x247a012c6c31345 0xc44ab402d8d8a 0x1e614c833280b7)) (q (w 0x2ce4c383d712ed 0xf2205ac2d90051 0x29941e3864d05a6 0x19fc28082dd17ba) (w 0x39602e8aba8183 0x2ca085c1bf0af9 0x25e44b486c30062 0x2fc4d1411981b6)))) (q (q (q (w 0x3d40df861f057a 0x26ac46c801b0526 0x50625d89111312 0x52e36180311341) (w 0x26a20bbc4ff1595 0x74e43c853b0d86 0x5dc0a580d3017e 0x52e2178657076e)) (q (w 0x1a720e9c0d303a5 0xa1c149814b8296 0x5dc1db89071332 0x52a0ebc42f0cae) (w 0x227a0a5c29301ea 0x1bbc53681ed141e 0x243a0efc7130e72 0xc4487421b8d86))) (q (q (w 0x5040a586c30493 0x4641db842f0caa 0x74c05a82dd05a6 0xedc21786550282) (w 0x2d416e82d30232 0x74e36185588297 0xb4c1db81410296 0xb7408c842f0caa)) (q (w 0x166c009414b816a 0x176405f8a4104d2 0x2b744bf81bf0bf2 0x5dc0a5897d1196) (w 0x10bc32a86570282 0xb741ad8119076e 0x3920a5c0b505a6 0x17ac1138bc90956))))))))) (q (q (q (q (q (q (q (q (w 0x1adc05f801303d2 0x6542ec820d0bf2 0x192c4f04013837e 0x4c15b40e58ca2) (w 0x2fc210dc21b06b6 0x86c4e54227817e 0x13e452b8a5d030e 0x26aa10dc2d30cfe)) (q (w 0x61c10d89a90d86 0x13e4348864d07ca 0x86e16e82d30cfe 0x86c129ca5111ad) (w 0x2d416e814b030e 0xd5430581848297 0xc8a0c2c36107ba 0x29744ab421b86c6))) (q (q (w 0x18b446d425592aa 0x52c361896684df 0x297406d8954850f 0x2594018829992ae) (w 0x52e0a580b5050e 0x19b44b783e512d1 0x19fc4bf42878c9a 0xa1e14389f70d22)) (q (w 0xade4648a5d1195 0xe443d7804115f5 0x19540a04041892a 0xb741db842f14ba) (w 0x2d415989cb12ce 0x2acc48042cd950a 0xc86154852b0a66 0x240416a84a90825)))) (q (q (q (w 0x17c4233846101b6 0x125453b85150642 0x52c16982a9120a 0x4c37b42d5816a) (w 0x147423386950f96 0x14b402083f70952 0x140424a8515076e 0x45c17f432194ee)) (q (w 0x194c32c871d02ba 0x9ac075876b10a2 0x2e7c1b0828d06c6 0x223c31b8413068e) (w 0x36c496879b08ce 0x140424a85150a8e 0x155208bc0f514ee 0x2ce4348804100ca))) (q (q (w 0xd6c190811703fa 0x140416e82a90d12 0x2e4a020ca77092a 0x10429580658a66) (w 0xaa429984708083 0x45c1908410822f 0x10616e835b0082 0x8cc181844300f5)) (q (w 0x1de40fc80c114ba 0x125453b85150082 0xf944c640418a02 0x1a444c5864d0026) (w 0x23341ad867f14ae 0x45e06d896a8183 0x262c52b865702ee 0xa4c0df82bd017e))))) (q (q (q (q (w 0x45a05fc0f5119a 0x25ec05f898d076e 0x13fc08b40bf8182 0xb4c16a8041017e) (w 0xb3405a814b05ba 0x34c297886e8083 0x1044ac846d12aa 0xa641ad80b50296)) (q (w 0x160a020c041016a 0x1f7c12a40c182fe 0x2e7c4b3414b81b6 0x213c0a5870913a2) (w 0x52e069886f02fa 0x52c44681730b05 0xb4c47f80c112b2 0x30602082dd118e))) (q (q (w 0x2b720a5c20d07dd 0x61c1ad814b0062 0x262c0eb897c8297 0xedc23a81410296) (w 0x52e29d82d3030e 0x52c46681d3056d 0x50435985fb0a5a 0x10bc1b284750ca6)) (q (w 0x61c06d87e3076e 0x1e420a5c2d30cd2 0x29f20a5c14b06ca 0x45c217817d81b6) (w 0x13e405980eb085e 0x74e335842f0d22 0x36c4b5817f171d 0x5dc059817d03af)))) (q (q (q (w 0x5de0e986570cfe 0x466020811903ad 0x104060814b02ed 0x74e0bf859e82ef) (w 0x243c0e9817d1209 0xd6c00989ca82fb 0xa1a012c02503a7 0x132c01281d781b6)) (q (w 0x5fc0f1402589f2 0x940eb81d31316 0x5f42b484f90996 0x104060814b0232) (w 0x37c431402582ee 0x232412988cd02fe 0x104060814b004a 0x2fc482402585a6))) (q (q (w 0x219c0098878817f 0x2fa06fc87710c6 0x2fe06f817f0d86 0x26844d48013121d) (w 0xd6c05f40df91ae 0xedc23a814109fe 0x37c06982d314ba 0x297416984750282)) (q (w 0x52c0bb8025076e 0xb74060804106b6 0xa4c0854025816a 0x2fe1e283f68083) (w 0xfe2060c2cb0051 0x1852026c04d007e 0xf1c2a540df8886 0x15b421d85448217)))))) (q (q (q (q (q (w 0x50622186348233 0x2c0c0a5c5330011 0x21c20bbc17f0a46 0x5f601480d31566) (w 0x5dc0fd80090a3e 0x4620e9c2cb09ea 0x46620b84210782 0x164406384e10a95)) (q (w 0x74c1b3826b03b2 0x46408582d1000a 0x1a1c24a84f502ee 0xa0c0da40c790c2) (w 0xa8c00182e48217 0x14ac03280c08233 0x2b61e180ac80cb 0x118c2c883670c6d))) (q (q (w 0x2b400284950f5e 0x152c27d839b1472 0x1642056c49509f6 0x46405941778a2a) (w 0x25e20dac8610233 0x6d20e9c9890006 0x1960638065015a 0x2b6439800310e1)) (q (w 0x2202063c8af0c05 0x34c01441d78d82 0x14bc0eb82cb03c7 0x21fc4ff81e283f7) (w 0x14bc43082b303f6 0x131c3f041e3836a 0x2bbc058807a83f7 0x2c634384f50202)))) (q (q (q (w 0x41c24c84eb0019 0x7ea0fec68709ea 0x78c0fe88610162 0x10f402641e380ca) (w 0x199408384951186 0x25a026c4f508fa 0x1cec1a8826b0c22 0x12540268097869a)) (q (w 0x105c04b404d882e 0x7641308140812f 0x13d404b88c315de 0x10641528101092a) (w 0x13616885bd009a 0x25e43080f91351 0x19941ba803f1185 0x281408282ed15de))) (q (q (w 0x42c39d8097078e 0x106201fc4f5092a 0x13401f81070202 0x13629581b4807f) (w 0x13204bc28d0389 0xfe03281e3007e 0x1364b286c112cd 0xa201fc03f10c2)) (q (w 0x51c31c40658776 0xc415141018c0e 0x41e1548782820b 0x2362085c03112f5) (w 0x25f20a0c8cd0d8e 0x19ac56841b58062 0x7662198636838b 0x18e20f1c6c511f1))))) (q (q (q (q (w 0x236c01383a5086e 0x7120fdc66b1506 0x24a20fec4f909e6 0x4fc4ca420d8d86) (w 0x95608d897a84a7 0x2462130c6c51395 0x1b144bc428781b6 0xa9600b80288533)) (q (w 0x259444d81611449 0xc451582528597 0x25ec52e8116859b 0x2414169891d059a) (w 0xb563628252859b 0xb34172c2cf0051 0x148c0a542cd920a 0xbb652f89688297))) (q (q (w 0xa217fc6c5050d 0x36c176430381b6 0xa433e831c85db 0xc0a18ec911059e) (w 0xc8e0f1832185b2 0x294c09f8901063a 0xcce166867d148e 0x2f343348323027d)) (q (w 0x291c480831d0666 0x1f3218ec67d059a 0xc4208432381b6 0x19f452382ec8667) (w 0xbb616682cf0052 0xa1a1a1c79510d1 0x13dc5ec813f04c2 0xa433e8a4705da)))) (q (q (q (w 0xc7416982cd059e 0xc7648886c305db 0xc8438c42498492 0x92448184f31202) (w 0xbb418e890f05fa 0xb4c36882868493 0x19b412482cf0052 0x19b4334856905da)) (q (w 0xc7612482cf0052 0xd3612482cf0605 0xd46294853d1259 0xa1c176834d14e1) (w 0xc7416989f709e6 0xb3e12482cf0052 0x2b7202dc05b12c9 0xbb401889890d96))) (q (q (w 0xb4c1678acd063b 0xc744de82ed0492 0xbb436182cf859e 0x92416982ed14f2) (w 0xf341174249859e 0xb6c01442cf8c42 0xc7616d830285db 0x6c21a6c66f13ed)) (q (w 0xdf4453823907da 0x140c2918239897e 0x1f04500866f0976 0x3d425084d51536) (w 0xd5e1a682491312 0xd5c1b1c5011491 0x26241a6811b07ae 0x46c1b183d686af))))))) (q (q (q (q (q (q (w 0x128411c43639312 0x12a11cc66f1312 0x103c1f6885d0136 0x1ef438985331512) (w 0x14342ae8239113a 0x12ec28183ab01ea 0xd8c4b38a9b0a8e 0x2624124834d06ae)) (q (w 0x8143238a3e8097 0x1d843eb804b0aca 0x26d4159836b019e 0x236403182490942) (w 0x259c1d983ad063a 0xd8c281857b1312 0x12e1a684bb06ae 0x12fc11c850d0409))) (q (q (w 0x270c3e08a01019e 0xd5c1b189670096 0x262425089b501ea 0xc0c56d8249069a) (w 0x141d28aac8097 0x8e632689f6840b 0xa43378bcd0095 0x24f45ad430381b6)) (q (w 0x6c425d8623080e 0xa402584cb002e 0x2b6c181899701b6 0x236200bc0db0052) (w 0x5e54d8017063a 0xacc18e823907c9 0x12c00b84f90492 0x12e1ed8024802f)))) (q (q (q (w 0xac20d8c2410c29 0xedc4bc42418542 0x152456f4303802e 0x188c41a83de863b) (w 0xe5c0ef43578422 0x13145d241df8526 0x16ea1b1c01712f2 0x21742a484a702d6)) (q (w 0x104c237848913fa 0x149c29c840f07da 0x35c0ef87a107f6 0x34c4de8881019a) (w 0x18c07a81950062 0x291c0148989132e 0x23642f282d914ba 0xdac33e835b05ba))) (q (q (w 0x25e44da82490566 0x2f44d1830312ce 0x5ae00b801b06c6 0x26240efc385132d) (w 0x19f452e8a470607 0x5ac495801712f2 0x5ae567886c802f 0x3ee07d83b309ad)) (q (w 0x5a1b1c6c5002d 0x9bc21943918d86 0x162c0ec426f8b32 0x166412482b30cfa) (w 0x9544b541d99436 0xe563368bb684ab 0xdac15d8079057d 0x1b1448e43978566))))) (q (q (q (q (w 0xd361a680288737 0xacc1b58307026d 0x6d60da89a0826f 0xc1e0a5894506ed) (w 0xff21dbc0f50e9d 0xde21ddc3cb0f7e 0x1544be43c58012 0xf2e239808e80ab)) (q (w 0x8bc2e481b90cc2 0x92419e801687bf 0xcae310832a87cb 0xfb6018836304a5) (w 0x24644b584f712d2 0x11dc20a43ef869a 0x270c3e9855b02de 0x1c4c4e68111022a))) (q (q (w 0x1d843de87b50e3e 0xeb41d9849d0db2 0x1e7406a80d9019e 0xacc1b5891f0bca) (w 0x446031892301ea 0x76431080d50685 0x140448b80170222 0x9241b1891d1182)) (q (w 0xfbc01482db069a 0x247427b891a8223 0xd0e02a895682df 0xd34088836302dd) (w 0x14040e283428223 0xf7a0b7c97b1196 0x44c2ba885502d2 0xb3c0dc8ad51126)))) (q (q (q (w 0x14a458e8ad90c42 0x18c06a88750a7a 0x13dc27c88cd12b2 0x81c1f2801702de) (w 0xb6c08882530062 0xd3401482490cfa 0xfb44bd411187de 0x44427e891d09e6)) (q (w 0x44601482d9069a 0x44401482070419 0xf12089c0b5002e 0x1b2c0894169801a) (w 0x2592088c111002e 0x2592089c0b309f2 0x25ea089c11309fe 0xc4353805b0a02))) (q (q (w 0x94365891680b7 0x13dc27c8959002e 0x1b2c012891a82df 0xc400b816f00b6) (w 0xc429d847080b7 0x15ec28181110552 0x10420b7c05b07b6 0xc40b7897b09fa)) (q (w 0x7160fe816f8222 0x24b42c986210865 0x8b4294817306d2 0x24444783350a7a) (w 0x34c0be83010956 0x17cc5e48b9f1482 0x1cbc50e89c713a2 0xb7c534835b0e62)))))) (q (q (q (q (q (w 0xacc0ed80630bca 0x2464b886a70552 0x24415b82dd14b5 0x44401882490cfa) (w 0x25b427b896b00b6 0x16e0b784f3038a 0x6e4167835102f9 0x13cc08882a900b6)) (q (w 0x16e08880db02de 0x5a048c0db0221 0x43415e405b80b6 0xa4c534872f13a2) (w 0x16c17e416f80c6 0x16c53d80b280b7 0xb745ee83c8838b 0x7f633e82490566))) (q (q (w 0x81e00283a90775 0x81c1e481f50b9d 0xacc50d89f70cda 0xe6a15bc67d0492) (w 0xb3e02d80b3038a 0x281427185730211 0x1c0048017059e 0x11740fe82b706ba)) (q (w 0x924159848f0aaa 0x27dc33682070c9e 0x5a0fec67d1436 0x81e02d80b309b6) (w 0x24620e2c35b0389 0xf6c06d81c5004a 0x7f408883c7022e 0x71611c89f70cda)))) (q (q (q (w 0x81c20281f50d51 0x7144fb864d0cda 0xaa412482b305be 0x7161ed80250222) (w 0xa1c02d8363027d 0x12c5d28111038a 0x14041c881168097 0x16c025811309fe)) (q (w 0x245a025c11107b6 0x34c0884113804a 0x44402d8568838b 0x23220fac3910dae) (w 0x7ec2d941fd85ba 0x19ac02581110552 0x1b5c4b541fb8b32 0x14cc49642078122))) (q (q (w 0x14bc5e6864f13ca 0x21c211cc4f70a46 0x81c27b8239174a 0x7160e281f50122) (w 0xe5402a82dd1195 0x7d602581c512ae 0x7ec59286090409 0x166416e81fb83b2)) (q (w 0xacc33e839503ea 0x12c08882a90492 0xd8c4c341f5838a 0x7140fa891b00b6) (w 0x16c1c8898683eb 0x7160e281f512f6 0x1cfa0fac52f10d1 0x6ec159836b089a))))) (q (q (q (q (w 0xa4c07a89d1057a 0x4c60b78130840b 0x226c16589d3173d 0x149c3108602840f) (w 0x5ac1d5842b045e 0x108c18e80a50372 0x3d4159836b139a 0x154426580b31362)) (q (w 0x1fc04a8602814b 0x203429383dd0a72 0x216c14683570626 0x5cc052870914da) (w 0x35c069887f040e 0x1b2c49482dd11ae 0x94c4b280b3002e 0x132c025805b0222))) (q (q (w 0x1fe12481c501ea 0x36c4b840a58d86 0x44433e898f148e 0xf4c0f780bc82d7) (w 0x188420d82430126 0x18dc31c80bb0172 0x2324400828b0936 0x714265804b00b6)) (q (w 0x18c028867d148e 0xaa40be817501b6 0x24e33e8a470222 0x9a44e8845f06d1) (w 0x17942f9853f0eb2 0xacc1b5896d0436 0xacc2cc81fa83df 0x12c08882a90492)))) (q (q (q (w 0x19f452381c50996 0x7bc09b816e83f7 0xb7446481fb12da 0x24c08a86c51232) (w 0x33406b817d02ea 0x16c08882a901b6 0x2940b5824901ea 0x291c0e2807f002e)) (q (w 0x283c10240938cfa 0x7f448c417d8526 0x9f41a0817d01b6 0x1c2450e89d1177e) (w 0x44452380930e16 0x5c052816b0492 0x24e0e2867d00fe 0xda40a785d30625))) (q (q (w 0x182c26183dd018a 0x2f42cc826f088a 0xab42f9818d1316 0x92414982a90566) (w 0x19b44fb811100b6 0x714265867d0096 0x5c05282dd119a 0x2c7431087ce829f)) (q (w 0x16641b4853906aa 0x5bc0f2898b04d2 0xc0415581370a4e 0x33446680630566) (w 0x1140a4416f81ae 0xf7457480490792 0x130c30583ab018a 0x2f4222859909ae)))))))) (q (q (q (q (q (q (w 0x53c0c6898b0a8e 0x4540b782ad0be6 0x287439a87111496 0xacc3b287690ed6) (w 0x27dc33e805b0552 0x21d4048896b0cda 0x233403180d3077a 0x136c14980f505ba)) (q (w 0x71403f816b0126 0x29409a82490222 0x21041844045802e 0x14fa024c59904de) (w 0xda4066813704d2 0x262c10d85e501ae 0xaf419a81b90092 0x21d41de8045177e))) (q (q (w 0xb74466806301a6 0x2444b5866d09b6 0xa4c15482b30126 0x92407a805b0222) (w 0x5c052816b026a 0x1160e2867d00fe 0x114024c02514dd 0x11600b807f0096)) (q (w 0x16e446870512a9 0x6e416e81311191 0x185c0ec822f12da 0x1db41d5883d0d7e) (w 0x2e7c1a385630e36 0x1a4c17f80f5111e 0x291c149804b00b6 0x1fc00b80450cfa)))) (q (q (q (w 0x36c1248111038a 0x170c4c5405b8222 0x185c40383b91746 0x20f403186bf0882) (w 0xecc1d688cd0e6a 0xb743b4876d0756 0x2e7c1a385630e36 0x16f4361889309b6)) (q (w 0x71408882b306d6 0x1fc00b86930492 0x12c024805b008a 0x251a00bc01700fe) (w 0x289c12e82110c2a 0x11624a85550826 0x15ec362852d04a5 0x12e09e85be8093))) (q (q (w 0x122a02dc31f0051 0x235c29d886301a6 0x1fc19088c880ff 0x1fe46c88cd0d86) (w 0x1a52048c2d901d1 0x9dc28f852b04fe 0xa72049c35b1106 0x232c0bf85231606)) (q (w 0x292c0698ab510c6 0x13f40498b9f0ed6 0x22fc01480911192 0x5c46882d305b2) (w 0x1fe03f88d9004a 0x24633f84ad1035 0xc7c14f834f0fd5 0x17e076805e8127))))) (q (q (q (q (w 0x236446586c10ab1 0x7fa052c07f11aa 0x1fc46a88d91046 0xffc45c8070817b) (w 0xb242b683c10a96 0x125405284f5017a 0x1f6c0c5830c814b 0x2e42df8072817b)) (q (w 0x1fc19788c080e7 0x31658188fa8173 0x2e60d380b911ad 0x232c018832f11ad) (w 0x2e605c807f1182 0x2e446a86c911b1 0x181c5d9838c81d3 0x2f45c481118cee))) (q (q (w 0x115c2f085050fb6 0x218c42180ed0dd6 0x231c0bf818104ee 0x148405288bf018a) (w 0x236436088d710c2 0x2e446a80e91182 0x232429a85d6814b 0xc446580a509de)) (q (w 0x2e446a86f311ae 0x2a205cc141014b 0x235405288cd00fe 0xa84014407f8172) (w 0x2a62488b46814b 0xa205cc3290051 0xac401440bd8352 0x3a63378028818b)))) (q (q (q (w 0xa2098c6750051 0x19e401441378cf6 0x5064ed8028827b 0xa20a4c29f0051) (w 0x694014414f862e 0x5be0d5802882d7 0x6ba0bec1ad0051 0xabc01441a58552)) (q (w 0x6a61968028834f 0xa20d5c9e70051 0x2cd401441ad899e 0x7164988028835f) (w 0xa2041c0830051 0x102401441d996ea 0x7be154886a83cb 0xa2097c12f0051))) (q (q (w 0x137401441fb873a 0x7fe1a5802883fb 0xa20a1c1430051 0x75401441898312) (w 0x816154828483ab 0x27d2103c2410051 0x8401442118552 0x86e24980288043)) (q (w 0x2612014c0930051 0x5c4b740938546 0x8ec103422f92ea 0xd841ee82f7016e) (w 0x2de1d0809b126a 0x25a211cc1cf0049 0x2d406d844f0a76 0x1d7439a82388477)))))) (q (q (q (q (w 0x26241a0819e8473 0xb7411c88ca833f 0xd6c56e801712fe 0xaf407380f1033e) (w 0x26043ac89d11482 0x6fc05a82931266 0xb74465835b15ba 0x262211cc01712fe)) (q (w 0x2604125873f0682 0x8e416e88cb141e 0x2d4149823b130e 0xda2120c35b15ba) (w 0x17041ee863b0e4e 0x18e430b85fb0c16 0x177c0df846f0c6e 0x25fc16e88cb004a))) (q (q (w 0x34c4398173002e 0x2b7405a823b130e 0x287c3b2883106b6 0x1a5c35542498ed2) (w 0x9341b4873f0602 0x164c30585c107ba 0xdf41af85b70b6a 0x2abc50f824907d6)) (q (w 0x2fc43b287691062 0x64c4a787ff0482 0x6fc4998981031a 0x5c4bf85df141e) (w 0xb74465802500c6 0x34c43983b702e6 0xa4c11d89870472 0x16741ad8add016a)))) (w 0x120c2690cd6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2576128490155799620174094440783916),(1,123703179010133),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,981897982155915292),(9,38387195256942410892484649),(10,11953868503918762827785),(11,2040039),(12,1333122667527872517),(13,11073994836),(14,515044718053547161499015979150),(16,9298118385984391315508),(17,6936718953624775114885),(18,16711688264),(20,9224241334397867106356),(22,1026926276680589412),(23,30830781623002576043130886),(24,2072663),(25,1135033563357323369),(28,129659876868988179732037639),(29,11953940565911451246596),(31,1013416031312355400),(32,3800484172986658922518),(34,623991301447188226015902662857),(35,8781690615065086386311),(36,1121520016568606785),(37,7674683292164526555269),(38,138551887863880),(39,4464580480334823686151),(42,8412679184485817327657),(43,89464347903039054343880711),(44,67707889638215354966122592),(45,106115556941876),(47,4464580480334823677969),(48,1139533865322020917),(50,1139548157161881652),(51,10921017467326362361892),(53,539806844418294389203784573063),(57,515043509127709532470593568902),(58,255046176052570540550318596104),(59,8458074321168365905515481684746257),(60,262463237633895815541051154436),(61,981902929958609095),(63,1376296),(64,73752887684684622807498884),(65,8412688192242478899252),(70,389300641935207681905832873525591345864708),(71,2287643984012358369288),(72,9187491976835310936265),(73,16644751446),(74,7637744768021773295756),(75,8301971688004395319432),(76,515044718680813029445344657553),(80,869299194304897169),(82,12013690932),(84,8302016734450324480084),(85,544992731664138248),(86,8301998720048258031644),(88,8302003219252859297939),(89,138552828133500),(90,16711688244),(91,182603031390929483412618232247593841360864911685722164),(92,103915459944500),(94,95118829854772),(95,7969930302377963323527),(96,12953509940),(97,1040457421293019302),(98,1098981675118133300),(99,1135026966690889849),(100,968371787091099795),(110,10470015029),(111,138554371768492),(112,113944468610484082428870684),(114,74053827750395782869803165),(116,16712114228),(117,1121531562515243209),(121,1261055727171272711),(123,1396163717401862163),(124,126452226793574),(125,12617996332615961337863),(126,959367336615452819),(128,139103590547649),(130,16980295801),(131,123151745458229),(133,139103255052384),(135,14905446623357811671084),(136,9335092958719668560078),(137,136902620020800),(139,123159530176565),(140,1135030815518523513),(141,16979255381),(142,2150128559605231334346751075393563),(143,139103590383803),(144,31435023117833409923301384),(147,224307217989731),(151,968391031362986036),(152,16980549684),(153,6936818032816711508108),(155,16443416628),(156,31434469602905265436540945),(157,127007486189744),(158,16443547700),(159,138555177050236),(160,9002857882568084234292),(161,972894630654926900),(162,15237906878391454023718),(163,139103590424753),(164,12550823988),(165,123708883837061),(167,103916399468596),(172,4685720713594600153096),(173,105015575683230),(178,1134992876326363169),(180,981900731069595794),(181,125905424130100),(183,125905692565556),(187,1013430327178821792),(190,125905155432500),(194,1035953821330170015),(195,139104932782281),(196,1139536611752910900),(197,127008962699471),(205,107598382910851810972770309),(206,224854557499398),(207,3456906805092346305065938137266048766300012550),(208,10773348927599370608644),(210,774711505958502453),(211,12684927028),(212,139100905775156),(213,134698496884788),(214,139100905914420),(215,968361341596360756),(216,1135037413527748797),(218,125358687879268),(219,71939609680755968468893830),(224,138553499181212),(226,767596575768646658959346139169),(227,10846928735012546469894),(228,252559716987521837668862312452),(229,10847144912193109417990),(231,10920936402533539455012),(233,1013427578130645113),(234,9335083949869669654580),(235,85770296565788),(236,7969952822025367101492),(238,2398324448454615752712),(239,123153758740545),(241,864791192537112630),(242,869298640253255708),(247,8449559153043764707381),(248,1098998720098902212),(249,4685720713594533027848),(250,1013427027032145948),(252,136904567431383),(253,1031448572971753524),(254,1031427680707575860),(255,8707894651364685422644),(256,127007486189734),(257,869299194305134752),(258,567040921078029975301299183669),(259,1098981674178469940),(261,8707894651365021622478),(262,1135012667737251904),(263,402911604467305548626650698080924291088388),(264,69218973125754595602104373),(265,69218862422775455957721223),(266,36573843430019112808931369),(267,1121518367436087494),(268,463918595274367017),(269,127008962355252),(270,12483674284),(274,1022569606016082725675769102377),(275,3800484176835083935785),(276,1139547059529613432),(277,6004316231099598000573751083728900),(278,13134550210374361653293),(279,116556286443604),(280,1139534415145844822),(281,8412688191693260398790),(282,1099004218328096973),(283,3800484190580992712745),(284,1391749188418019414),(285,1139547609285271638),(287,1261038134314115080),(288,616563358463368019978075021335),(289,138554371768461),(292,6308445950094132869917058630598737),(296,1396146124410445839),(297,138555176222816),(298,1139533865390080096),(299,139102516133941),(300,1040457423105220809),(301,549703412597462412191520178318),(303,67102393593621030745907342),(304,116556621684789),(306,12101528030948740333609),(309,12953534641),(310,1135023662853529684),(312,139101174472756),(316,102762605759835960655773702),(320,106115355779217),(323,116561117970485),(327,972891882211803271),(330,1387177408666705956),(332,116556621840449),(333,9335115477815639122096),(337,14362288214),(338,1026874047126208553),(339,58337607564905673344139280),(346,1040453574143418569),(352,124809201172684),(353,153940822065174),(355,117656133484609),(356,8302007728900203356305),(358,136904230830134),(362,1135044003818635329),(363,12953395252),(368,4501446954581060010003),(370,16711606324),(372,1396149423549374486),(373,76473561164708684857049252),(374,16711491636),(375,139103590449316),(376,37480722203630075017445420),(377,8043753304170949574789),(378,1117016416941883512),(380,3210116313280856645670),(381,126454307012693),(385,123159664640065),(386,188022797295635),(387,1013423179211972742),(388,7121298993149788815517),(389,106111328239668),(390,1026930677478531177),(391,62644859323837023775130256417501741064),(392,106115557081140),(393,106115557081245),(394,76473782561670215486791873),(396,139103321096245),(397,1261055726500159496),(401,954843394345041973),(402,139102516789344),(405,1139542112868245588),(408,1265563178176593975),(409,139102583947317),(411,9150598488138068787264),(415,144295676237479092629783422816950273032236),(420,4464580488031405080584),(437,1491011),(438,9297870651718048931895),(440,1071986468787331217),(441,1013428127148531847),(442,108311694327940),(443,109411205955716),(444,116008275722372),(445,124804368744580),(447,13134536697924534214661),(448,8043708269824144621700),(450,6510272577),(451,1139541561568526509),(452,1878056575655624781),(453,4464580466589988864008),(455,1135013220848730128),(457,139104932782293),(459,767554863178799545422083964932),(461,1008911878171107424),(466,954875284611965060),(467,623989789847137798515049357436),(475,117658347823127),(478,869283245211238428),(479,31133566426180850846867494),(485,40878264097695866566059376236701155336),(490,1035941177416278150),(491,138546787311701),(492,1035945575865442438),(494,106115691282591),(496,36573843389496062011432982),(500,373829008393240583),(505,1062972121566273712),(506,1108012517094449353),(512,4464575970687882436639),(514,1040455773166575782),(517,127008761110703),(518,1261061226876813329),(519,119860593524862),(520,117661971955765),(521,1135037963283595468),(522,15053020595190753755202),(524,112709740839044),(525,116561655931021),(527,113809252466820),(529,1860038328989442086),(530,120406322233476),(531,9298172442926835679356),(532,1031448024021803144),(535,136905708183753),(538,126035128835749417312296977),(546,1062976521022120100),(549,108211478896886720404004943),(552,1116962534630105175),(555,18858582120),(562,569520428118585570021531459753),(565,13134563722822712729673),(572,609133602681357536392912289938),(575,139101174472878),(593,139102180974737),(601,12101609091893742321705),(603,99136381775375726545518600),(604,15385052987366054633508),(606,13134568226422474448964),(608,1396146124611698710),(611,657599221734547577),(616,9039760383413524357277),(620,103366958029716177836752903),(621,123158188253309),(623,8302007728900068868255),(626,999917878962077846),(627,584371778990724007074964283556),(628,1076479072627450006),(629,1013428127551529110),(644,16913006713),(647,7121262956101197553687),(648,8486529217774857560160),(649,15385147559110341443610),(651,1540282755446259743),(654,1135037963283595461),(678,16912425057),(679,100066162040855),(683,186923084324932),(691,1139547058992291960),(692,138552693194805),(699,1013420430030151791),(720,9335065929424181543044),(725,138548935098453),(727,136904298914005),(728,7261726628803544325791146861584425),(730,129757741613220),(733,28412966863747914834034705),(737,89464237222577361335427080),(742,13208364209366676987945),(756,71939609054679745840807944),(759,4564081967968275707289125445165120),(769,1135026966690889852),(780,123153423269953),(782,123158188204128),(788,131407076245678),(793,130855843766437),(804,1103503968993730758),(838,886458763938104537795170590758),(850,1013428127148810399),(861,105561505669184),(874,1751936540138848260),(876,1769950938648330244),(877,1787965337157812228),(878,79173293252617),(879,1139534413668458560),(880,9076798001593164415059),(881,1823994134176776196),(882,1842008532686258180),(885,1261048029784490001),(887,3547445),(890,4686017987457581506591),(892,12101532530700077023273),(894,136349911810133),(896,4685864852973475381279),(897,3514641),(902,7674633752569565028492),(904,3514649),(905,3547417),(906,16644571233),(909,4685864846376405737503),(910,3514655),(913,3252517),(915,1711471770639220844),(918,123160269275294),(921,117654254436417),(922,3481897),(924,3547433),(926,262472305868950137102397882384),(927,1783483730447679532),(928,2150098843603716459575852614696964),(929,1819512527466643500),(930,1842030525603495980),(931,14942340130748496445506),(939,1878068121400131634),(945,36574064795469738422878230),(947,3137847),(950,3547447),(951,421967749342159459622661963987299036446724),(952,3837386685926659776553),(954,1396151622304055327),(955,13134550211474074664996),(956,1013428127551529120),(963,129756332417199),(964,89464975227449398050234376),(965,3252549),(968,1139536613296578748),(973,8302007724501753921695),(977,1139544861512794276),(978,1031442526463713481),(979,14610298737421724516418),(980,9335061420876953264224),(981,125354795368533),(982,544994935452770340),(984,8301899612812734611484),(985,1121515068766961860),(987,76473782561643824523026564),(988,108210298305266000844955695),(994,131405532577964),(996,7121262956101197283358),(998,954843394345042004),(1000,10920940921525859852293),(1002,864771401797632064),(1008,1134987379439861884),(1009,139102583947348),(1010,80273342496894),(1012,67102393593621030745907350),(1018,139103321440341),(1022,963850593599782998),(1026,819735405523927094),(1029,1035908187637710950),(1030,869299194304913553),(1032,1008886589873487968),(1033,123155772080213),(1036,12101519022650443767849),(1037,9076811512392852299977),(1038,1117012568181407864),(1042,31133566403654604560826376),(1045,105565331456053),(1048,3416445),(1049,1008892084880941089),(1052,105564391006261),(1055,31435023117832310411673608),(1059,1117016416471720056),(1061,1139536614303375561),(1062,74961702823805669243854968),(1067,10920940906132697063460),(1072,139103321989303),(1098,1062963875161890992),(1099,38085258972469627871150124),(1105,1396163716931960851),(1106,10773348927599706152964),(1107,1026930674659663941),(1108,9150598493085333971064),(1110,1261030437732663313),(1113,138546787590241),(1114,138555109081185),(1115,123153691910240),(1129,1531279404750774345),(1150,9335034403677772824780),(1156,1139547060267057237),(1162,9298185943824139755625),(1170,229261395533906),(1174,981901280825409620),(1180,262474421489161483201370275844),(1181,72241804197143180798927044),(1182,9335174023512558469308),(1184,136347831435361),(1187,129757473218736),(1189,1116972980930379896),(1193,1013431976446206112),(1224,9150657026134043983974),(1230,257517825333530544712203034632),(1234,1116998269227999352),(1239,1121512868400496694),(1241,1008928926306238620),(1243,40878324964733532166222064296324644998),(1247,12618144960200965808201),(1248,76472860107361394691244233),(1249,1540282755446382614),(1251,3416421),(1252,3468379737510031573000),(1253,14228111413),(1254,3383639),(1255,136347831435329),(1256,3383607),(1259,1540282755446104086),(1260,819742003734659205),(1262,6936696435076882391180),(1263,9002984002601856082053),(1265,1067469668241670228),(1266,8523409190731657134287),(1268,9297884160865784561694),(1269,136352327770232),(1272,9150310206077084893214),(1276,69521204585161854402232454),(1277,153933775552517),(1280,3416405),(1281,1139544861513105604),(1283,8191327264457543114887),(1284,1013428676904665224),(1285,136905774579798),(1287,11363757328498919055401),(1288,139104060145843),(1290,262470492037476332793191841836),(1295,3481959),(1296,3383655),(1297,139104194699472),(1301,123153691705409),(1302,125908511531209),(1303,999917878962077875),(1304,1135043454063018049),(1306,657599221734514753),(1307,2576128491667288936085707345477676),(1312,1396149973036736550),(1313,15385071003414905397316),(1315,136905708282069),(1317,3514711),(1319,136354475253880),(1321,1139528367697477686),(1323,136905708314840),(1326,16711868629),(1331,10920927395334150496294),(1336,116554742792257),(1337,3514697),(1341,12885925985),(1343,1531279404348096585),(1345,1121526064957112516),(1347,100063947268150),(1353,1139537714687410376),(1354,1121512867729408064),(1355,138546787393601),(1356,138548935098421),(1357,10470015061),(1362,109961632456776),(1367,3481929),(1368,1098997070764351684),(1371,11437445230550092947487),(1373,32038895664264827462058000),(1377,105563586043937),(1378,1396185707164516383),(1380,9150242659781672165473),(1381,1031443076219551945),(1382,1135012667737473121),(1387,1040457422299799716),(1390,1121513960731312182),(1392,15052921508301967499268),(1394,837764099362381959),(1395,100066027806774),(1400,109960826789897),(1404,1013431976446255264),(1405,1013428676904648840),(1406,1026929028479910053),(1407,8412679160296561352741),(1409,1013428677844263072),(1410,139103590703292),(1411,1135023662853726292),(1412,8302007728900270465183),(1413,130856984846512),(1414,106114751381520),(1415,1040457422433992870),(1417,100063947726902),(1418,32704555895081730669069113375939151433695290867716),(1419,136905774579814),(1420,9187491980683735875782),(1422,1008926177124515936),(1423,1139547607807819828),(1424,222656809418758),(1425,1099004218328064201),(1429,9298185943824139460677),(1432,136903627808964),(1437,139103321096220),(1438,206716307021865),(1441,170428463505427),(1442,136347764326487),(1444,1396146124410372127),(1446,139102180999341),(1449,1860038328989499447),(1450,139105000005820),(1454,1022632168259496368033604354070),(1460,1396149973036711967),(1462,74357129229057803783684231),(1463,105561572778071),(1464,136901479612480),(1465,139103590695076),(1467,9150553421901131186296),(1468,9187591007089449164841),(1469,1117015861414002753),(1470,9076784491345179041942),(1475,206716307038249),(1477,1139536614907257008),(1478,76472823137299957770125408),(1481,14228357173),(1482,549710667369995835210221011076),(1483,15436456101),(1484,9076770979996205965462),(1485,7379265139667557081129),(1486,206716306792489),(1491,107598235323386772274618404),(1492,11216408561937858002960),(1494,130855843930257),(1498,15385147564608570695757),(1502,1130525566757953671),(1503,1396163717401862197),(1504,123709353345077),(1505,1540300897388216351),(1508,11437553313092724973609),(1510,136905574064343),(1512,968361341193584766),(1514,136349911810101),(1516,139104932790487),(1525,1112515016539152585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755148 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35c4e88a211629 0x90414a81cf0e5e 0x8e450789331302 0x2d411d89870526) (w 0xb7446580250bbe 0x2b74073801712fe 0x11ec057424186b6 0x1dbc4bd885304a2)) (q (w 0x35c0868a47101a 0x36c15689690602 0x283c4998981052a 0x8ec4c382930472) (w 0x1cdc38180e7076e 0x1cbc4e88a41066a 0x942ef806303d6 0x232c1ad8add037e))) (q (q (w 0x2d400b897f05ba 0x1cbc4e88a41033e 0x24cc4c0824103d6 0x25fc2ef80b5037e) (w 0x232c0128063002e 0x2b7407880e705ba 0x35c3b740af86b6 0xa4c5208bc90682)) (q (w 0x1c9a0cfc0e7037e 0x9a42d983690bf6 0x1cd40e781eb031a 0x67c3b287691062) (w 0x195450581850d26 0x24cc4c0866b015e 0x25fc2ef8a0f037e 0x232c0128063002e)))) (q (q (q (w 0x21cc1db817305ba 0x8ec4c3823901a6 0xd6c56e80b50526 0xa54112872e815f) (w 0x6fc4be8aff14ce 0x67e4658293141e 0x91c189818506d1 0x5540b08abb1122)) (q (w 0x291c4bd8115081a 0x34c4398a0f1302 0x1da439a81eb04d2 0x36c4b485df00c6) (w 0xa4c15e876b0e22 0x8e40cf80af037e 0xd6c56e823b130e 0x9405a801712fe))) (q (q (w 0x1aaa112c2dd1196 0x16cc34985fb0556 0x20c433586551416 0x1cd40e7818d0eca) (w 0x6fc14982bd0ed2 0x261c11c819f015e 0x25fc1ad8add0476 0x232c01280b5002e)) (q (w 0xed437c424185ba 0x22443a582490db2 0x1034066816104ea 0x8944bd8209022a) (w 0x9a44b48241148e 0x73c0f580db0326 0x1dac39a8aaf0e22 0x67c05782bd0ed2))))) (q (q (q (q (w 0x24cc01285df00c6 0x283c00b897f037e 0xd6c56e82930472 0xb74465823b130e) (w 0x46c4bf40af816a 0xc0406240cd845e 0x3120b0c6ab031a 0x211a0a7c149029e)) (q (w 0x264188419f8ef2 0x1d0402b86e28133 0x8962b682f48413 0x8e628a84391039) (w 0x75a11dcb13121d 0x2f5454c81d781a6 0x271c0b085a88483 0xb5c46a41619062))) (q (q (w 0x216404686b50b9a 0x34436289270592 0x1da43b58a1f0e3a 0x26b427a84eb01c6) (w 0x144a046c5ff068e 0x70c08e8a150abe 0xaec5628645052e 0x5842ff85fd011a)) (q (w 0x904517844706d6 0x38c32484c906fa 0x13d403d856d095a 0x1654297887d135a) (w 0x26e43498a2d133e 0x3fc44c83470a5a 0x24448689bb09d6 0x14ac058851f001e)))) (q (q (q (w 0x1c2c1618a08811b 0x38c03d84f5011a 0x2264297887d02ae 0x3c04884eb01fe) (w 0x251a046c52b0a3e 0x60c2c8411d8512 0x1bc0a081b1023a 0x19241208a2f1412)) (q (w 0x244240856d01fe 0x28b427a852f00f6 0x14ac28f800f09d6 0x1b0400d406f8a5a) (w 0x842c88365040e 0x90425d806f05c6 0x244240856d0c92 0x13d429780b100f6))) (q (q (w 0x14ac28f800f011a 0x3e44d340218a5a 0x24429680211352 0x147c00784f513ca) (w 0x2822010c4ad0a56 0x13ac0108109007a 0x206c34384f50782 0x277c20f403d895a)) (q (w 0xdcc1e08649095a 0x15b401084f5007a 0x8406382f48043 0x14b428f852b0b5e) (w 0xf60748bcc8043 0x9c45aa865f0189 0x2e344ca406f827a 0xf5a03dc91d12b2)))))) (q (q (q (q (q (w 0x2b443e408d8236 0x2b622889ba8123 0x246a058c6570f65 0x2bc4c240c7815e) (w 0x3e648d80af8546 0x150c16086070415 0x50645b8994823b 0x12bc56541618a9a)) (q (w 0x1254241811d0307 0x6c61cc83f70872 0xf6456b86c70035 0x12ec26580310382) (w 0x4720e1c57b0362 0x81e3d285370a4a 0xa8c2bd86cd1166 0x14b408541c38386))) (q (q (w 0x5060e181410483 0x1194102c2051595 0xe02123c4290732 0x166456b83f5003e) (w 0x7c1238508803f 0x14ac0e1824117d6 0x6c40a084290a3e 0xe640368204803f)) (q (w 0x265401088b680db 0x70c00f8021040e 0x50652789b8803f 0x6a0e1c02114ba) (w 0x81c0e142058d86 0x2c2a0e1c01f0042 0x118c31981a503ee 0xf641f8806d0382)))) (q (q (q (w 0x70c0d8839913f2 0xbd4102899283ef 0x12ec4dc81f70786 0x2614018801f0362) (w 0x27aa0fbc1c3003e 0xf644dc81c1048e 0xe640fb8ad705de 0x7e0e1801f0362)) (q (w 0x7c1cc80b1085d 0x2c8c2148542803f 0x212c108866100d2 0x7c00281f11596) (w 0x84a00fc3990cee 0x5a40f783790906 0x2fa034c3990962 0x2b2a058c00d0906))) (q (q (w 0x7c29c852700d2 0x1a403682f280d3 0x7e1cc801f0a4e 0x5a405881fb083d) (w 0x14e456585270cc2 0x1a61cc801f0286 0x107c1fb84950239 0x7c0a183770832)) (q (w 0xa3a034c0690732 0x762036c0b1091a 0x1a2058c1fb0cc2 0x7c058839900da) (w 0x153c1db8902803f 0x7e0c1801e80d3 0x41400f84fb02c1 0x264a036c01f09e2))))) (q (q (q (q (w 0x13fc4c284fb015a 0x7e00f806d09e2 0x2642036c0c1124d 0x6b2056c1b9037e) (w 0xc44c240b18f0e 0x3ce079819c817f 0x31205ec0bd0189 0x112425b411d82de)) (q (w 0x179c02b416987d6 0x184c0b782ea80af 0xda413883dd0262 0x8a20c1c271028e) (w 0x46c151419d8a5a 0x19742c484e2835b 0x27020d8c6b30ca6 0x1c4ec41c18a42))) (q (q (w 0x70e5c982d6800f 0x2c0e1807107fd 0x2c240bf80070b42 0x120427587790592) (w 0xacc30681c10782 0xc52005c4f50042 0x1de432481b10d5e 0x13d41e084810ada)) (q (w 0x14c40e0400b8016 0xc4057400b8016 0xf34276400b8016 0x36c4b640718d06) (w 0x6c606d8974815f 0x2e4a0e0c2dd00fd 0x267a0e1c52d0a6a 0x11ac4cd41d9979a)))) (q (q (q (w 0xb5c03f41ef92be 0x7de4aa85e703e3 0x45444781571675 0x8164aa807f00c6) (w 0x2dc081828d00e5 0x1bac42880a90136 0x14c449685351676 0x554102856f0a42)) (q (w 0x4c403f8063022a 0x115c16b827112aa 0x1f8c05a897503ee 0xe92039c00b0386) (w 0x2a6037818302fa 0xf7205bc1f70d15 0x25bc1b4832b070e 0x7dc42b81cf04d2))) (q (q (w 0x20a439c82d700fe 0x12140058955016e 0x9c40bd8531125a 0x1cc076888f0a42) (w 0x60e0e180b512ea 0x8161ee83611699 0x9a4173874103d5 0x64410283690406)) (q (w 0x2a44b68183032e 0x25c4159836b090a 0x148449680e703ee 0x1ce416b807f00c6) (w 0x9c429880b71052 0x1cc076888f02f6 0x70c05a897512aa 0x42039c52d0016))))))) (q (q (q (q (q (q (w 0x1cc2b6801181aa 0x2a629885350a42 0x2400781091729 0x13a431b40b7801a) (w 0x1ab444a84e281cf 0xb5c1b387b70ca6 0x12d40988271018a 0xd9c0734109814a)) (q (w 0x12140e1810881cf 0x14c405480b71606 0x426159800b0a42 0x28bc06282d70f6d) (w 0x42420f8bbd079e 0x2dc0e1813104e2 0x2c29085310152 0x1c07341098566))) (q (q (w 0x2dc2428b030212 0x148400582b30152 0x2c0c00840078a62 0x1484039800702f6) (w 0xb5a003c5310a6a 0x2d448440a98386 0x87205bc1c300e6 0x7620b801d013a)) (q (w 0x740b784e703a9 0x1acc32d86a10502 0xfaa04ec13104e2 0xe0c521855705e2) (w 0x29fc3d540e79402 0x6fc03882fa8213 0x127c15d82b901c6 0x2a94038c1090c8a)))) (q (q (q (w 0x161429a807f066a 0x2804414876d000e 0x2a4186868b1042 0x60e0058073016e) (w 0xacc1b582090e85 0x1eac0c884b883ab 0x641a2834103aa 0x42403884a51536)) (q (w 0x60c1b48269154a 0x1ce450089c703de 0x1a2c41488210eda 0x2c0e18271061a) (w 0x1cc05b80a900fe 0x1c2c2858d0a6a 0xd62038c1470033 0x181c08f863504c6))) (q (q (w 0x1c4084c36907ba 0x1c2c5858d0566 0x87c0e182710032 0x15e0de805680e3) (w 0x163415982690211 0x9c400c80070b16 0x72084c21f0386 0x27417386130502)) (q (w 0x7b40f38af10e82 0x1b5200ec2b306d6 0x740d0872100ae 0x12ec159836b00e2) (w 0x1674003858b0b1a 0x33c41487390032 0x2a403f85e70d16 0x2c0e180b70a6a))))) (q (q (q (q (w 0x2ec578401d80e6 0x5f40f4808900a2 0xa440628189031a 0x1d5a02bc1310572) (w 0xf3434181270dc2 0x1e417d86e50d36 0x15c0df81bd0e82 0x1674159836b1536)) (q (w 0xda419a839701c6 0x14c400e82690212 0x1c2c585850b1a 0x1ce43b682710032) (w 0x1a2c41080cf1052 0x14d4054807f0bce 0x1cc00581c3016e 0x21ea003c07301b2))) (q (q (w 0x1cc29a800701aa 0x1c29a8aa4800f 0x148400880730016 0x1e03985350a62) (w 0x1c0d680b50451 0x1e0e180730976 0x2e17680310125 0x2e005852d0665)) (q (w 0x15400b82190199 0x2c03f852d0452 0x2b8200cc1050023 0x116c1f9401d8dca) (w 0x25e408d898880ab 0x2404001890280af 0xd6c41c4071920a 0x1214058407383b6)))) (q (q (q (w 0x19a430387a30462 0x1ac4058823080f3 0x12543488659018a 0x1e400889570a02) (w 0x1e6344866900e6 0x12542518afd15f5 0x255c42985011716 0x73c134827300a2)) (q (w 0x5c4bf81e703d2 0x1cba044c18d03b6 0x1e40448233028a 0x16540df80071236) (w 0x5c4bf897d0bb2 0x444ab84950a02 0x1f12008c52d0d12 0x2c45cb8a23023e))) (q (q (w 0x8c40398079090a 0x1c48d80110c0e 0x2c03f4011802e 0x291c208400b8022) (w 0x2c481868105ca 0x2c399897a8017 0x460d3893c8017 0x1502039c2ed00fd)) (q (w 0x31a03cc4170842 0x176c10a400b8016 0x24e144807e8113 0x9aa04ec16b00fd) (w 0x2a631c86b30d42 0x2de2ba85731639 0x224a05dc2830489 0x20ca066c16d02be)))))) (q (q (q (q (q (w 0x126c31b40cf82da 0x4262978866820b 0x1f92093ca350fa9 0x1c40241458d8a) (w 0xc43fe415f90c2 0x57c363881082d7 0x5aa0afc7e50fc2 0x57c40e83751662)) (q (w 0x1f8420c841f084a 0x5ae369894a82bf 0x5aa0c1c0310fc1 0x1f54296881114ba) (w 0x60c3fe87e102be 0x5ae36387e482bf 0x2c620c1c15f0645 0xa9440884f7136e))) (q (q (w 0x19fc176807f05ca 0x109447e837906ee 0x23420f84190fc2 0x57e0c1815f0f9a) (w 0x11420c4c0310015 0x116c11c41a18d8e 0x2de2b780b6834f 0x11a04bc49b012d)) (q (w 0xdbc01740478c46 0x26602d8098805f 0x3920d6c1370189 0x1ac405840e582e6) (w 0x5a62f081688163 0x1fa0b9c2d100fd 0x68c03f41c3839a 0x68e0ed81b280ff)))) (q (q (q (w 0xb8a0d2c1db0349 0x76c41541b383b6 0x1f940af8ac8839b 0x2044003812683ab) (w 0x57c4a587e103aa 0x57c51a894a824f 0x57c06087d482bf 0x280c0c18127100a)) (q (w 0x60c098837506f6 0x63406241278fc2 0x2d2414b8aba82bf 0x20a43b6805f0eea) (w 0x131c09341838d16 0x76e360812683ab 0x295a0f3c6d10fa9 0x79a0f6c67f09f2))) (q (q (w 0x7e458e81270382 0x252c20c841f084a 0x2d40f341ef83aa 0x2c7411e81ef034a) (w 0x19ac0fc8a830b6e 0xdd41bd81d51296 0x107c2128419024e 0x79e263894a834b)) (q (w 0x1ff20b5c16b1021 0x5143ea41a5834a 0x29743e64145804a 0x76c4a541ef81b6) (w 0x252a0edc7e503de 0x195c34841ef83aa 0x7bc1ba866d0f66 0x9a42e1809283df))))) (q (q (q (q (w 0x7bc27e81e683ef 0x5ae0b581e7824e 0x70410c82d31009 0x252c00b80251016) (w 0x76c3fe87d502d6 0x79c40881270da2 0x76e039816b8646 0x49c0ed82190289)) (q (w 0xb92093c0171016 0x252c093880502d6 0x5160ed894a824f 0x20420d2c1270349) (w 0x6940a282a5007a 0x5ac4a581270ffa 0x9e20a2c1d5024f 0x1cf405381eb037a))) (q (q (w 0x2ed4469881902d2 0x1ce4031857b0706 0x29cc4108a011052 0x18d20d2c68b104e) (w 0xe3c31b41d58486 0x21fc24286210dd6 0x14ac28f852f0c06 0x265429781651252)) (q (w 0x180a0b2cb071352 0x14ac0bb859108d2 0x17442d8181012e 0x14624a84fb00a2) (w 0xc6c44d89e9074d 0x2cf4414871300a2 0x13ec29789a110fe 0xd6c26580b3003e)))) (q (q (q (w 0x1464ca82531372 0x179c07a81550155 0x243c028896500c6 0x26e40f889870182) (w 0x55c44d409784a6 0x14bc2b8887f0156 0x2cc24280970b22 0x18c2f3899501ea)) (q (w 0x304487805112ca 0x94c4dc81f1130e 0x2cc213899480a3 0x76e22b86ea812f) (w 0x2cc028851f012d 0x115c0b24051932a 0x3d412989b9011a 0x35c0e44097930e))) (q (q (w 0x26f201bc0370762 0x1b8c4d887430682 0x25920b2c94d01ae 0x7be4d081e7803e) (w 0x25340c78199006e 0xf8201bc0b3130e 0x135c182803702ca 0x261c345881f139a)) (q (w 0x6541d881ee806f 0x2cc01b81c70396 0x253436c872b09ae 0x207c4e680d7060a) (w 0x169201bc9870d16 0x7c4d087770862 0x26c41d8893912ca 0x79a0b2c0b3130e)))))))) (q (q (q (q (q (q (q (w 0x8b411189a110ae 0x7240e582e90e7e 0x2cc4d882ad02ca 0x20844e387390eda) (w 0x134c253864109ae 0x253436c872b0db6 0x27344eb80d7060a 0x1a2c41486ef103e)) (q (w 0x248a01bc037130e 0x245a0b2c9ad004a 0x94494891b030e 0x18241cf85b4831f) (w 0x4c19e82268333 0x19c3e8801c8027 0x50c408401d8bc6 0x120c58e4143825e))) (q (q (w 0x14e02981ea838f 0x20420e4c3a31561 0x72e50384e501fe 0x294064851b00b1) (w 0x72c40881430782 0x49a02cc12f140e 0x544091812515ca 0x136c4ca40c9829a)) (q (w 0x49e01881608247 0x7c2097c60702c1 0x1cb2083c96b020e 0x4ec08382b5016e) (w 0x49c151812f0a22 0x186431c843f123a 0x49e30c891d0126 0x178c4c5810102c1)))) (q (q (q (w 0x7c2097c619123a 0x13c4083413b81b6 0x181c28883c707ee 0x18e409381610216) (w 0x186448e812f0126 0x188c23f86b2820f 0x204c4b541278c56 0x2c740b08529064a)) (q (w 0x41e0838483091a 0x18c458e869f024d 0x181c338818b046a 0x16640b0810b0202) (w 0x1784049898d1316 0x41c4ac85e70bb6 0x7c2080c619123a 0x1a2c414876d156e))) (q (q (w 0x62c292820a820f 0x181c2cc87911526 0x180400e412784e2 0xe5c0f085a70b4a) (w 0xac06281f1031a 0x21d40ab89fb0156 0x263c49b84bb0a76 0x1ce422b82710262)) (q (w 0xa445a18821138e 0x20a43b682bb0c86 0x2e9a00ec0ed0d16 0x1ea4409402b82be) (w 0x101432d86b30c1a 0x25ac01589590402 0x190c093898b003a 0x2b1415d81b90522))))) (q (q (q (q (w 0x20844c6876d138e 0x3b434581071052 0x9c4098810b068e 0x9c409880a8803b) (w 0x164c34183f48057 0x17ec3d685a5131a 0x63458e84830056 0x204c062853d0a52)) (q (w 0xf6c03d81310216 0x271c13886a706b6 0x71a03dc68b1042 0x1acc015869f091a) (w 0xef2015c2710262 0x1ec0a4820301aa 0x224c015860f07ba 0x16203dc271003a))) (q (q (w 0x2dc03d896b09e2 0x224c085802b0c1a 0x28c0a9402b803a 0x19429283250252) (w 0x14ec32f8149014a 0x1ab4341866680b3 0x73c2d2898d0b26 0x16406281f1031a)) (q (w 0x203442a86eb01c6 0x181c307898b07ba 0x12b413881310bf6 0x1c4c29d88750216) (w 0x20844e388290e72 0x225427640598d16 0x1bac18780e308de 0x7c442a815500c6)))) (q (q (q (w 0x21d4256880d0406 0x194c41487130a76 0x1acc350826b064a 0x2252032c13104e2) (w 0x2f4408407b88b2 0x1ec276810301fe 0xc94135806507ba 0x1acc329865f0d42)) (q (w 0x9c4098868b00b2 0x74449810b095a 0x2da02cc02b12b2 0x224c08580590a6e) (w 0x10e40544059803a 0x19613881310c1a 0x138c58e826b00f5 0x194c32e869f0d42))) (q (q (w 0xe0c52140a58d66 0x2942fd86071316 0x1a2c4108065016e 0x256402c896b0a16) (w 0x9c400e88930056 0x7608586890262 0x1844b5402b81b6 0x4044cb801d0056)) (q (w 0x3040308116803b 0x18740b0801d120a 0xae0b9890e803b 0x181c14d87911525) (w 0x14ec0b04059828e 0x74363897901ba 0x2d5432f81fc80cb 0x24ac0328271054a)))))) (q (q (q (q (q (w 0x6c0b080310da6 0x7c2032c01d0d8e 0x5844bc806504ae 0x7436386d31256) (w 0x4c413886b280cb 0x6340e7830a814b 0xa943c8806f12ce 0x2e1c414873904e2)) (q (w 0x1b4c49580db1356 0xa92037c6c70062 0x740b0803101b6 0x16403740a980ca) (w 0x1b1c369892b0152 0x19425d8161003a 0x16409d806480b3 0x7436386d31256))) (q (q (w 0x1db40df868c803b 0x16640f8a211052 0x24006800f0289 0x3629885210013) (w 0x25e436487f50039 0xf1c119400f8d92 0x1c430890080cb 0x2c145b9406f9232)) (q (w 0x3c36f806e8153 0x218457340bd803a 0x1bc29a80bd000e 0x74296801d001e) (w 0x15a205ec509001f 0x100444d40dd801e 0x243a07fc9a9121e 0xda080c9a90432)))) (q (q (q (w 0x93c40f89cd01f6 0x1db407a84c1177e 0x2f201bc68b1052 0x5fc18440fb83e2) (w 0x42e2958008820f 0x272a019c00f0065 0x72093c0dd0d82 0x25e208cc00f0232)) (q (w 0x132094c00f160e 0x3c54c404d801e 0x49c00e852f03ae 0x147c5818008825f) (w 0x4ee277817b09be 0x216a0a1c00f0475 0x2a6a0a6c89b00be 0x3540f241518d82))) (q (q (w 0x2b1413489e906d2 0x26f44d481bf0f12 0x4a41ad801d0af6 0x1a2c41487390eda) (w 0x50c07d8063001e 0x2f4097804d0066 0xda402d8a9a82a7 0x8840c1889d02f6)) (q (w 0x73c3c482690f72 0x1b044da89ab037e 0x7407d806302a6 0x20a439c876d0252) (w 0x134345881f1442 0x50c05e812f0066 0x2f409781f081f7 0xa5c590874282a7))))) (q (q (q (q (w 0xafc01a861b0442 0x22402c87890572 0x26c44d481bf039e 0x20a43b68739137a) (w 0x225a01ac0630d16 0xebc3dc8221052e 0x22402c87890572 0x26d44d581bf039e)) (q (w 0x54c03180350d82 0x4a41b580fb066a 0x288441487390eda 0x134007868b103e) (w 0x3fa01ac1430066 0x76a02cc9bd06da 0x7cc44d408981da 0xa8c297813b10fe))) (q (q (w 0x26f44d48101037e 0xd40a1800f003a 0x3ee05e804d00c6 0x1ee411081831139) (w 0xa8c1c581cf0276 0x6fc3b687391442 0x26ac414881f0432 0x3ec360868b136a)) (q (w 0x134019801d00c6 0x7c401a8143017a 0x42a01ac0bd025e 0x3ee2778b030a3e) (w 0x7407fc17f1531 0xea085c0bd001e 0x29c03385c30326 0x1e9c39e80f30f16)))) (q (q (q (w 0x12cc216844b082a 0xa8c1d889bf04ca 0x5cc031810b01f6 0x1ce44e68a2114e6) (w 0x20a440f88270e26 0x25344d889a90d16 0x3c00e857b137a 0xd4019804d017a)) (q (w 0x72019c1270976 0xee36081271782 0x2f401a80c10066 0x147c2b880088067) (w 0x25c06980e0806b 0x15ec01b868b0d72 0x13401985bd003a 0x37425d800f137a))) (q (q (w 0x11c0db40378546 0x11e2cc86230386 0xcc02381071531 0x3ec01b89150126) (w 0x2f400e800f01ba 0x185c082885a808f 0x18f408a86bf02ba 0x1c6c2b18bc307c6)) (q (w 0x1dac525871101ea 0x3ce5df876d107a 0xf7403f860b0889 0x11c19a80f31136) (w 0x3ec1518037122a 0x3c4de804d003a 0x2f4049803301ba 0x3c05e801d01fe))))))) (q (q (q (q (q (q (w 0xae00780bd0056 0x30c20582c5020d 0x83c0ca89a10b32 0x216c1d583b3051a) (w 0x145c43f80d7060a 0x34c0778563115a 0x253401985bd017a 0x1ce438982a300c6)) (q (w 0x2e7440f89cd1052 0x42c07d8037121e 0x179c00e80dd137a 0x11e007804d0056) (w 0x28c04f814b02d5 0x41c31181d104ce 0x243c54c835301fa 0x111431685ca80ff))) (q (q (w 0x26840c681b90b32 0x9a40fb806703d6 0x1a14023889b00fe 0x20a401b8739121e) (w 0x18c0858b9d01f6 0x7406e802b0bce 0x13401980bd001e 0x2f40f8802b8076)) (q (w 0xdfc0c88396806f 0x3ec3218129174e 0x3b41a382a316d2 0x3040a189b10dea) (w 0x271c414876d1342 0x3c4de868b1042 0xac00e80370bce 0x39a01dc04d017a)))) (q (q (q (w 0x4ec0948b2b02d2 0x20844d0894d00c6 0x179c345882714e6 0x87c026801d006e) (w 0x2f4007889b07ba 0xa8c04b8348808f 0x16f42bd804700ff 0x3c4de80630066)) (q (w 0x13400e80370bce 0x16f42bd807e808f 0x18c2f3801d0066 0x3c4de804d006e) (w 0x11c0f2836880ff 0x3ec094803b01aa 0x74060814300fe 0xc1a01dc0bd0056))) (q (q (w 0x6e4023cb0f07a2 0xda41ee889b158a 0x86c4de887f03ca 0xcc01d80d50316) (w 0x1a2c414876d0252 0x3040a1807f01f6 0x7401b85e7001e 0xee02680bd0056)) (q (w 0x35443f80e5029d 0xc440a6834f031a 0x9ec146826b00ce 0x20a439c803b04d2) (w 0x1fc07d81290d16 0x179c00e80c10286 0x2f4015804d006e 0xac060403b801e))))) (q (q (q (q (w 0x2240a1407f817a 0x27a443f885b00fe 0x15ec01d817f0302 0x7405e835b001e) (w 0xee02680370bce 0x29fc4d1818b008d 0x2da415f86450372 0xba023c33501da)) (q (w 0x12dc0d28169009e 0xf7410d89a3114e 0x3ec0948047113a 0x18c01985bd0996) (w 0x1db40a189b512a2 0x29cc4108a011052 0x1b04060868b104e 0x7401b85e70076))) (q (q (w 0x11e02680bd0056 0x4dc00d81c501c1 0x11c15181d30006 0x220402d8369066a) (w 0x1a2c414876d0286 0x179c01d86c10182 0x2f4015801d006e 0x54401d4003809a)) (q (w 0x26415340478256 0x217444e821b0332 0xda419a81c4809f 0x1c34121837080ff) (w 0x13c03f83110c46 0x45444e885d0936 0xa8c07a831b0dd6 0x25e400d813701f6)))) (q (q (q (w 0xcc0078003008e 0x1c4c3b6814300c6 0x1b04060868b1052 0x7401b85e70076) (w 0xe02680bd0056 0xc4413584d1029d 0x9a4033818d04f6 0xf7434588290e72)) (q (w 0x179c586805f113a 0x3040a1804d006e 0x2f400182830056 0x25e2019c03b0d82) (w 0xcc44080d5035a 0x19c1888149031a 0xc134827b04d6 0x179c34588290e72))) (q (q (w 0x2f4015804d006e 0xc2a001c03b0d82 0x60444e885d00be 0xec360800302f6) (w 0x13401580370bce 0x254a001c0bd003a 0x110c004402b89f6 0xce27a877902ee)) (q (w 0x5fc00785ab0251 0x4a40a880bd003a 0xde05e801d02fe 0x1c4c1b888ad10b9) (w 0xdc41486170066 0x6fc2ee8b870ec6 0x1b0444e89ab01da 0x464352849500b2)))))) (q (q (q (q (q (w 0x74007803f0286 0x54c05e800307b6 0xcc12c80648067 0x7408c849509ea) (w 0x119c2bc40338006 0x16440bb8413006a 0x1b7405540378a56 0x178c01b81550302)) (q (w 0x1b040a189a301ea 0x125400f8051007e 0x8427d82a302a6 0xc1ed812f0066) (w 0x742bd800f017a 0x4f405c811c8007 0x760818b6c801f 0x722019c5250011))) (q (q (w 0x2184486403b8cee 0x14ec4ba403f800e 0x504023cbd501b6 0x13e5be8008809b) (w 0x197403d805509c5 0x51c5aa85670ca6 0x1c52028c3270c0e 0xb2417a405586b6)) (q (w 0x3ec0d8405989de 0x249c069887d02fe 0x5fc0cf404d809a 0x11c4e789b880bf) (w 0x29741434047809a 0x25ba026c0470382 0x25e2033c01701b6 0x4e05780db0026)))) (q (q (q (w 0x24f203fc0db135d 0x2e4c4bc826d064e 0x19a044ca5d01b6 0x297404480138026) (w 0x22606d890080cf 0x13452e806700fd 0x4c03f4067808e 0x4c0fc81168027)) (q (w 0x134023806714ba 0xa1c52e80468027 0x34c0fa40138026 0x297406d8a70809b) (w 0x2f6427b811680cf 0x94a03fc06714ba 0x19c52e807f04c2 0x1aea009c013008e))) (q (q (w 0x11c265818f004a 0xa1a033c01307b6 0x24741ed80250042 0x4c1ed802500ce) (w 0x61c54b4067808e 0x84515407f8da2 0x94c130818704a6 0x4c0c3806700fe)) (q (w 0x14bc43e4013808e 0x26ec0d0899301a6 0x11e0d88013130a 0x125400f84fb006d) (w 0x19e1ee80c8806f 0x1fe13583610fd1 0x24e49386c51689 0x25e0ce8a31124d))))) (q (q (q (q (w 0x26aa04fc00b130d 0x282c07540a39736 0x1b1404f40ab92fa 0x11c00980c6815f) (w 0x2be0098047015e 0x2be05780131311 0x11c00981891251 0x11a05cc0470382)) (q (w 0x4c0c440bd8382 0x2f426d40c3808e 0x2f449540b98172 0x1d9c35f40b98172) (w 0x2f402689188193 0xb52026c0db0172 0x11c365896b00c2 0x77c0574061809a))) (q (q (w 0x2f02030c061009a 0x94c14c804d0d8a 0x15ec023804d0632 0x62409f404d80c2) (w 0x2e606182d480c3 0x402026c0db0099 0x11c00b80130312 0x2f636180af009a)) (q (w 0x10448c801f123d 0x248447c80f501b6 0x5c05e8025122e 0x10602680af008e) (w 0x34c4b7852f10f1 0x5c020898d01b6 0x1f242c840bd808e 0x151c2b1846f09fa)))) (q (q (q (w 0x36c4e481211202 0x24141d885df00c6 0x2be400440d38432 0x13f4295851f006a) (w 0x143c034808901af 0x864482801301a6 0x4e02380af009a 0x35c44381570211)) (q (w 0x2414009808902aa 0x13405e821911f2 0x4e0208047015e 0x4c020c0250399) (w 0x732009c04d008e 0x4e026801306b6 0x4c02380171355 0x1a410c891080d3))) (q (q (w 0x104009804d015e 0x11a009c04d008e 0x834020c01305a6 0x291c48e404d8186) (w 0x4c340804d0082 0x2e40234041808e 0x106020804d8d96 0x1a608d806f04a9)) (q (w 0x4c02380db1529 0x4a020c04d0082 0xe14023804116e2 0x291c4cb404d815e) (w 0x11c009868112f2 0x4e06d804d0082 0x1061fb828f07b1 0x2652009c0030025))))))))) (q (q (q (q (q (q (q (q (w 0x29c0f540318062 0x1360c58110808f 0x2552019c5370065 0xd2037c957011a) (w 0x18a2015c02b0a56 0x4c0f8403584ba 0x136292804c8113 0x26e2053c01300e5)) (q (w 0x1c52057c00314ba 0x264a05cc089014e 0x29c05c80bd8a5a 0x2f205cc0af0006) (w 0xe4c05780030e2a 0x2ddc44c40bd815e 0x6fc0d3815909da 0x304312890d0c6a))) (q (q (w 0x7fc0fe816f043a 0x194c32d807b02ce 0x28444d3803310fa 0x26ec29d811f014a) (w 0x12b4303804d028e 0x264c4b1806304e2 0xc009801f007e 0x2d405e80b9015e)) (q (w 0x2fc026c013017a 0x29c03dc0031372 0x25941728100814b 0x1ec04f8017003e) (w 0x29600980a5009a 0x29403d804d0311 0x43a03dc6c5009b 0x29615f82bb0376)))) (q (q (q (w 0x134057c0891349 0x2e600189bb0006 0x13205ec089124d 0x13205fc003139e) (w 0x14bc4c980c39282 0x35e001887d01a7 0xe2061c0030185 0x1c8436a808b076a)) (q (w 0x1cd406580d10456 0x3b456287690ed6 0x4ec02c889910b2 0x6fc03182b306d6) (w 0x1b1449380130bbe 0x1342ce89bb12c6 0x264c06b801f0172 0xe600189850186))) (q (q (w 0xe44d389e505e9 0x12b4061899309de 0x34a01cc003130a 0x26440640598006) (w 0x8fa045c8590936 0x2661a385630662 0x272421183ab0159 0x2b607a85e90d72)) (q (w 0x1c22061c62105e9 0x18c0b186eb015a 0x22c10c89a701ea 0xf7436189930186) (w 0x249c10d80991132 0x269c02c887d0d8a 0x258c03180390432 0xc02680b9003e))))) (q (q (q (q (w 0x1b0c4c9852b0026 0xc4dd8003009a 0x1d1c19f80a48073 0x30202cc2b306d6) (w 0x2fc036408b8026 0x4c0018039121a 0x2f445cc804e8073 0x6fc0cc81dd113a)) (q (w 0x26ac00d816d00c6 0x7e44cb89671222 0x19fc25680170976 0x13cc01d80a7003e) (w 0x13200dc07b0072 0xe200dc01b058e 0x6e00d80f914ba 0xee00980b51239))) (q (q (w 0x13e00980730071 0xe400b801f0145 0x1b600d807b009e 0x13203dc9d116b9) (w 0x2482026c06d150e 0x44c0278219016a 0x4c01c8017003e 0x23e200dc04d0036)) (q (w 0xe4026801b016a 0xb9401c401b8026 0xb9200dc0130036 0x142c028401f8026) (w 0x16c00d82290f22 0x15449388b50026 0x25d437e80030af6 0x15a01cc0030036)))) (q (q (q (w 0x24644bb81ed0d96 0x1361ed80250036 0x13404681ed013d 0xcf41e5404d8072) (w 0xe94002897907aa 0x1e421e89b312d2 0x86403186550cc2 0x16d448c8ac3037e)) (q (w 0x9c40d4807316e6 0x25544bb893d0022 0x15ec2ce822f13c6 0x4c00d8689002e) (w 0x24f40d48a9a800b 0x1b2c009801b137a 0x2c7c4944005800a 0x1600980b5000a))) (q (q (w 0x243c49e81a915cd 0x6c02680051202 0x2d2002c0130072 0x29ec00240118026) (w 0x27a002c0390022 0x4c0624039811a 0x13e00980e8809b 0x4da028c0130261)) (q (w 0x4c09e40558026 0x1b6009814880af 0x6a2039c01302f9 0x4c0d540798026) (w 0x27e0098310811b 0x20a052c013035d 0x4c15240838026 0x2d600988a4815b)))))) (q (q (q (q (q (w 0x7ea05cc013163d 0x4c10d40bf8026 0xa600980288183 0x53a02dc01300b5) (w 0x4c01e40c38026 0x2c600980b0807b 0x6b204ec0130139 0x4c00740c58026)) (q (w 0x4e0018992801f 0x204a065c0031375 0x25ac0c3893d00f2 0x264c00881230036) (w 0x772069c0050006 0x265a066c893019a 0x28aa069c00501a6 0x34c01c803b000a))) (q (q (w 0x6c4b580031326 0x1214058403b800a 0x3604e80a9001a 0x7e400680031371) (w 0x7e406586c50076 0xec0fc81b30076 0x624114400d86b6 0xc362801b0166)) (q (w 0x29c4dd409d801a 0x1d9449283f68153 0x3d417c82bf0756 0x1e6c20740b18942) (w 0xcec44e81750a46 0x6fc06a88810162 0x25e432a8b171646 0x26ec28080eb0156)))) (q (q (q (w 0x6c02b859d092a 0x28c4c440ab8152 0x2a405589bb002e 0xec0068003013a) (w 0x3400180bc801b 0x1bf204ec03b03f2 0x6c02fc97500be 0x1d345d440a983f2)) (q (w 0x284061872306b2 0x16c0c680b50442 0x21640e781eb01b2 0x55c0ae873510fa) (w 0x4d456281590ed2 0x6c4ba80570b3a 0x258c2ef81bf00c6 0xc00689270152))) (q (q (w 0x2ae04e803b03f2 0x1fc1b4800f07b9 0xafc15c80e30522 0x2072007c56f00b6) (w 0x19543308523003a 0x106c04285b9028a 0xda41ee860b0176 0x73c0f5818d04d2)) (q (w 0x6fc031801b00ae 0x16c0fc89630bbe 0x762b78533014a 0x1b45bb80730099) (w 0xcd41b4826b00fe 0x7439789d1001e 0x7e4054805700b6 0x27c437e856f037e))))) (q (q (q (q (w 0x249c00280ab1132 0xc4ba809d001a 0x3e01d81f90036 0x7e44d3818b108d) (w 0xc4ba800f0dfa 0x26ec01d81f90036 0x3e01d81f90006 0x21a43d885230bdd)) (q (w 0x195459180d51112 0x1c04089850101d6 0x128405381bf0432 0x15c48c83371236) (w 0x10c0a2401d8036 0x22a44ee806704be 0x196c05f8b23010e 0x203413582830052))) (q (q (w 0xa602b805b06d2 0xa601480d50121 0x1c0444c89f1030a 0x944c289750942) (w 0x10e00d800307b6 0x15e4c2821912c5 0x2240df80430022 0xc00285bd003a)) (q (w 0x7601d800d001e 0x10e4908017066d 0x22b435f857710b1 0x2d4c52587091076) (w 0x3d41a385631786 0x27c41ee802880cf 0x30404480671132 0x944c289a70942)))) (q (q (q (w 0x1c059869307b6 0xc00d822f0086 0x185c24d8bac8053 0x20ec45686bf10b2) (w 0x2f0c5a98a4b0e12 0x19e07a83470ac6 0x5fc033884d1131 0x141c25080d50122)) (q (w 0x1c0598693130a 0x224008801b045e 0x6c00e80430052 0x340078003000a) (w 0x944dd401d8076 0xc49580890432 0x3c006801d01f2 0x1ce00889ba8053))) (q (q (w 0xc00e80290086 0xec00d800d001e 0x7e4001890c801b 0x3e002800d120a) (w 0x1b1400ec01111f1 0x294c038890f121a 0x14006801b001e 0x26e2002c00d1222)) (q (w 0x444d3400d84a6 0x7c4ba400f9242 0x6e002801b0006 0xa6065800316f5) (w 0xc01dc9091371 0x26ec36280290036 0x7c002401b8006 0x22c493401b8036))))))) (q (q (q (q (q (q (w 0x7c00d80050006 0x1c540094005800a 0xc4c980ad0112 0xa6053801b800a) (w 0x10e01480050159 0x51403e81330095 0x14ec16a404b82e2 0xe6a038c01b0086)) (q (w 0x1994026407d8086 0x9cc09c80e309da 0x96c035408590aa 0x122404d804b0206) (w 0x2dc1d5808502e2 0x3341df818d014a 0x240318383104a 0x61c294853d12b2))) (q (q (w 0x6fc03e899500f2 0x19fc027801f120a 0x6c00b898d0bb2 0x24744c5807112d6) (w 0x2600280290086 0x12b42798b990065 0x38c409896b0cfe 0x61c4ac8063011e)) (q (w 0xcf40df86c5132a 0x33c00d8017131a 0xa4021891d0012 0x2600d8043059a) (w 0x22019c1bf02b1 0xa2004c01b0022 0x14004897b015a 0x62200dc1a10013)))) (q (q (q (w 0x6c56680090996 0x4400d40298d86 0x140da401b8052 0x10e01181a28053) (w 0x136c00d80310011 0x4400d80128013 0xc0ec40098012 0x14004897d00a2)) (q (w 0xa2009c0051342 0xb2009c0130996 0x4c001899f0022 0x20c23c4013800a) (w 0x25d200dc005095a 0x34053852d0076 0x3544ba40298af6 0x2f340d9402d90fa))) (q (q (w 0x3400382b3011a 0x2400180290af6 0xa605c8926800f 0xb400f8ae71201) (w 0x15ec00685350a5a 0x1e00180070012 0x34003800b1309 0x1e00180090af6)) (q (w 0x1b14493802100bd 0x1b14003400b8012 0x19641b280c4801b 0x20411280270036) (w 0x12b427780fb1562 0x1400482b300aa 0xf9c224802e8037 0x20fc0de870f155e))))) (q (q (q (q (w 0x18c0ac81150066 0x18e2013c38301da 0x16c050815b01be 0x1414680090936) (w 0x9c0ae88590dfa 0x1a9c44c801b12ea 0x3449380890566 0x4c003800b12c6)) (q (w 0x2ed413c401b8006 0x16c401740279402 0x9c3cc87f307ce 0x3c44238447090a) (w 0xe0c03189ad0d4e 0xb6002853312c6 0x112453f83e9004d 0x1c3c5008aaf07ce))) (q (q (w 0x18c08a883f0e16 0x26b44b1802d0706 0x8c5bb402d8dfa 0x9ac03f81250186) (w 0x8e02d836901ca 0x6f440c80470e79 0x9c39a8aaf0aae 0x1d943b48a01176a)) (q (w 0xcd41ee821f072e 0x111c06c810d0046 0xacc1b5857b108e 0xe0c0bd8063135a) (w 0x4ec4ba8963005a 0x4ec4ba86fd0ade 0x3449380890036 0xc00980090016)))) (q (q (q (w 0x2e004803d000e 0x2434003808b1349 0x78a00dc0030016 0x1c00d8011003e) (w 0x1254032400b8016 0x258c007802109ea 0x1b1405785e50bb2 0x1c00180050012)) (q (w 0x2401e800b0026 0x261400680c6800f 0x25a003c0070006 0x1c26580090112) (w 0x543bb400b8006 0x1e3c371819703d2 0x6ca006c7450e86 0xda007c00b06b6))) (q (q (w 0x249c003803f0996 0x560048003001e 0x60442c805d0131 0x22644868007002a) (w 0x3c493852f10fa 0x5600180090016 0x544b180630131 0x1c004852f10fa)) (q (w 0xc44c890d0016 0x25d42508066802b 0x2c0038899002a 0xfc4dc8693121a) (w 0xc004800f124e 0xe5c30b80c8802b 0x1aac2fd85ff06e2 0x45442c80d1025a)))))) (q (q (q (q (q (w 0x2d4c41787090dd6 0x1a4c48680f5135a 0x1c009803f1372 0x258c031852f10fa) (w 0x249c00a817b0056 0x2c0018009001e 0x190c2ff819a8037 0x3dc15d80590dca)) (q (w 0x271c21a89d1082a 0x1c2c38481bb037a 0x3d40b186eb011e 0x752011c0630bca) (w 0xa3417a80950c42 0x156c01188590936 0x4c2bd801b0ac2 0xfc4dc8949135a))) (q (q (w 0x269c297887d12c6 0x540bd802b00ae 0x2434004800f124e 0xc00384cb0016) (w 0x1dc000401b800a 0x190425383ad086a 0x1bac2dd89c90e16 0x179400380f502c6)) (q (w 0x1c32000c0630026 0x203404f862303aa 0x140bd849b051a 0x216435c80008047) (w 0x269c00d83350046 0x14bc4b1805710fa 0x26b400584cb0056 0x26e4003890d1292)))) (q (q (q (w 0x249c00a817b007e 0x60048003001e 0x6fc4d38201108d 0x1f1c3b682bf0372) (w 0x6e00480f51386 0x1d941c480d91271 0x1dc40df82e1057e 0x128407a85950bb2)) (q (w 0x269c31084128047 0x156c29988470046 0x26b400580070036 0xfc4dc8693121a) (w 0x25d4009800f124e 0x2424a80030002 0x10c026401b800a 0xa0c0368125000a))) (q (q (w 0x5ec072836904d6 0x9c3b2402380b6 0x26741cb83ad0766 0x1794031838301b2) (w 0xf7400d821f12c6 0x2c0098023066a 0x26e448680f5135a 0x3c4938015007e)) (q (w 0x44ba84a10012 0x25d437e80070006 0x24a000c0030002 0x1c00180010116) (w 0x2005c0a70003 0x294a007c0090092 0x18200ac0050032 0x400480070996))))) (q (q (q (q (w 0x147401a89468033 0x11420b8041087e 0x125400c86a70037 0x5c00384cb0a02) (w 0x1400780090002 0x4fc00a806e8033 0x2400780190d8a 0x3e00080070996)) (q (w 0x191451b84d90019 0x6442fe83450682 0x1ddc25e82bf057a 0x1cbc3f3876d1496) (w 0x1ec1be87f90fee 0xb8430b893b0b9a 0x6fc07a84130d26 0x14ac09f85950bb2))) (q (q (w 0x594014892111f2 0x4c1ed8495004a 0x1a2400b80070996 0x12ec007836b0016) (w 0x14004800109fa 0x86400889208027 0x44c00e8015802e 0x2c00080070026)) (q (w 0x125400d4013801e 0x1400480170a02 0x44c00a800a8033 0x242bd80690032) (w 0x400784cb0026 0x4007801d000e 0x32c000c001003e 0x2dba004c0a7000f)))) (q (q (q (w 0x2b400189bb004a 0x2e00280010012 0xce413480530019 0xaf415f8639052e) (w 0x6442fd85fd1146 0x1f9c3bb85a30eda 0x1ec1be87f90e5e 0x104c30b893b0b9a)) (q (w 0x6fc296852b027e 0x26ac49585d90b2a 0xc4dd8017004a 0x25444da891101ea) (w 0x262424a84fb1346 0x259c00589970042 0x2e00080050012 0x36001801f1375))) (q (q (w 0x44bc80010016 0x3e1c280ac8017 0x2b405180170195 0x144cb83db1222) (w 0x3a009c0090002 0x24aa007c009000a 0x265c009800f0116 0x2b2007c0010016)) (q (w 0x162423c40138996 0x1d200ac4ad09fa 0x5e410b885d0756 0x262407d80150ade) (w 0x13f44d580a30106 0xc4dd801716f2 0x268c03183db1222 0x3400280010012)))))))) (q (q (q (w 0x4007800b12f2 0x24ac00180728017 0x12ec001c0010016 0x1400980088017) (w 0x345e68996801b 0x360038001009e 0x449580010606 0x40068988801f)) (q (w 0x400289a28027 0x3542998880802b 0x1a9c00b8501008a 0x3c003800d0072) (w 0x1400580030002 0x2411b8002800b 0xc00289668007 0x26ac0008013002a))) (w 0x440008007002e 0xe 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h28 h44 h58 h59 h64 h81 h92 h110 h116 h120 h127
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755148 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3816,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1045 21),(R Z1870 u116 116),Z2772⟩,⟨⟨Z288,(R Z3960 u127 127),Z288,Z288⟩,Z1222,Z2042,(R u121 Z3029 121)⟩,⟨⟨Z554,Z4054,Z554,Z554⟩,Z1500,Z2266,Z3395⟩,⟨⟨Z823,Z4127,Z823,Z823⟩,Z1724,(R u64 Z2445 64),Z3616⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1077 21),(R u101 Z1895 101),(R u120 Z2838 120)⟩,⟨⟨Z344,Z3983,Z344,Z344⟩,(R u121 Z1271 121),(R u57 Z2067 57),(R u121 Z3138 121)⟩,⟨⟨(R Z644 u5 5),Z4072,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1539,(R u110 Z2358 110),Z3488⟩,⟨⟨Z908,Z4146,Z908,Z908⟩,Z1757,Z2560,Z3660⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3898,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1111 85),(R u101 Z1938 101),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z443 65),Z4019,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1367 u59 59),(R u110 Z2144 110),(R u64 Z3265 64)⟩,⟨⟨Z755,Z4090,Z755,Z755⟩,Z1566,(R u110 Z2377 110),Z3522⟩,⟨Z946,Z1796,(R Z2616 u59 59),Z3718⟩⟩,⟨⟨⟨Z160,Z3941,Z160,Z160⟩,(R u85 Z1168 85),(R u101 Z1995 101),(R u121 Z2942 121)⟩,⟨⟨(R u10 Z484 10),Z4037,(R u10 Z484 10),(R u10 Z484 10)⟩,(R u92 (R Z1443 u76 76) 92),Z2214,Z3324⟩,⟨⟨(R u12 Z784 12),Z4109,(R u12 Z784 12),(R u12 Z784 12)⟩,(R u92 Z1637 92),Z2399,Z3570⟩,⟨Z995,Z1825,Z2661,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3821,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1050 21),(R u37 Z1876 37),(R u120 Z2791 120)⟩,⟨⟨(R Z298 u69 69),Z3966,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1226 120),(R u120 Z2047 120),Z3052⟩,⟨⟨(R Z559 u76 76),Z4059,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1519,(R Z2274 u76 76),Z3432⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4132 u127 127),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1729,(R u110 Z2465 110),Z3633⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,(R u21 Z1081 21),(R u101 (R Z1904 u69 69) 101),(R Z2858 u127 127)⟩,⟨⟨Z374,Z3993,Z374,Z374⟩,Z1288,(R u57 Z2080 57),(R u64 Z3162 64)⟩,⟨⟨(R Z669 u69 69),Z4077,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1543,(R u110 Z2365 110),Z3496⟩,⟨⟨Z926,Z4152,Z926,Z926⟩,Z1763,(R Z2566 u58 58),Z3668⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3903,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1130 21),(R u37 Z1959 37),(R u121 Z2930 121)⟩,⟨⟨(R Z455 u74 74),Z4023,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1393,(R Z2167 u74 74),(R u64 Z3271 64)⟩,⟨⟨Z771,Z4097,Z771,Z771⟩,Z1577,Z2383,Z3545⟩,⟨Z959,Z1800,(R Z2641 u116 116),Z3733⟩⟩,⟨⟨⟨Z177,Z3946,Z177,Z177⟩,Z1182,(R u101 Z1999 101),(R u121 Z2973 121)⟩,⟨⟨(R u12 Z516 12),Z4041,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u21 Z1449 21),Z2220,Z3331⟩,⟨⟨(R u12 Z794 12),Z4114,(R u12 Z794 12),(R u12 Z794 12)⟩,(R Z1656 u128 128),Z2409,Z3577⟩,⟨(R Z1013 u28 28),(R Z1843 u44 44),Z2700,Z3776⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3830,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1060 85),(R u37 Z1882 37),(R u120 Z2795 120)⟩,⟨⟨(R Z326 u5 5),Z3971,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1235,Z2052,(R (R Z3099 u116 116) u128 128)⟩,⟨⟨(R u12 Z570 12),(R Z4064 u127 127),(R u12 Z570 12),(R u12 Z570 12)⟩,Z1527,(R u37 Z2291 37),Z3437⟩,⟨⟨Z896,Z4136,Z896,Z896⟩,Z1735,(R Z2486 u128 128),Z3644⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3874,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1102,(R u37 Z1911 37),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z400,Z4001,Z400,Z400⟩,(R Z1339 u74 74),(R u121 Z2100 121),(R u110 Z3204 110)⟩,⟨⟨(R u110 Z706 110),Z4082,(R u110 Z706 110),(R u110 Z706 110)⟩,Z1547,(R u110 Z2369 110),Z3509⟩,⟨⟨(R Z931 u81 81),Z4158,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1773,(R Z2588 u116 116),Z3690⟩⟩,⟨⟨⟨Z141,Z3907,Z141,Z141⟩,(R u21 Z1141 21),(R u37 Z1970 37),(R u121 Z2934 121)⟩,⟨⟨(R u12 (R u10 Z470 10) 12),Z4027,(R u12 (R u10 Z470 10) 12),(R u12 (R u10 Z470 10) 12)⟩,(R u92 Z1425 92),(R (R Z2191 u44 44) u59 59),(R u64 Z3280 64)⟩,⟨⟨Z775,(R Z4101 u127 127),Z775,Z775⟩,Z1584,Z2388,Z3550⟩,⟨Z980,Z1811,(R Z2645 u116 116),Z3753⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3950,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1194,Z2016,(R u121 Z2977 121)⟩,⟨⟨(R u12 Z520 12),Z4045,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u85 Z1475 85),Z2251,Z3341⟩,⟨⟨Z805,Z4118,Z805,Z805⟩,(R u37 (R u1 Z1677 1) 37),Z2417,Z3602⟩,⟨Z1018,Z1851,(R u37 (R u21 Z2720 21) 37),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3840,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u85 Z1068 85),(R u101 Z1890 101),Z2823⟩,⟨⟨Z334,Z3978,Z334,Z334⟩,(R u57 Z1251 57),(R u120 Z2056 120),(R u57 Z3117 57)⟩,⟨⟨Z619,Z4068,Z619,Z619⟩,Z1533,(R u110 (R u101 Z2310 101) 110),Z3458⟩,⟨⟨Z901,Z4141,Z901,Z901⟩,Z1752,(R u121 Z2516 121),Z3653⟩⟩,⟨⟨⟨Z113,Z3883,Z113,Z113⟩,(R u85 Z1107 85),(R u110 (R u101 Z1933 101) 110),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z404,Z4013,Z404,Z404⟩,(R (R Z1363 u28 28) u59 59),Z2112,(R u64 Z3221 64)⟩,⟨⟨Z742,Z4086,Z742,Z742⟩,Z1558,(R u110 Z2373 110),Z3515⟩,⟨⟨Z936,Z4165,Z936,Z936⟩,Z1785,Z2592,Z3712⟩⟩,⟨⟨⟨Z153,Z3915,Z153,Z153⟩,(R u85 Z1156 85),(R u101 Z1985 101),(R u121 Z2938 121)⟩,⟨⟨(R u12 (R u10 Z474 10) 12),(R Z4033 u127 127),(R u12 (R u10 Z474 10) 12),(R u12 (R u10 Z474 10) 12)⟩,(R u92 Z1433 92),(R Z2196 u59 59),Z3319⟩,⟨⟨Z779,Z4105,Z779,Z779⟩,(R Z1605 u127 127),Z2392,Z3563⟩,⟨(R Z985 u81 81),Z1817,Z2651,Z3758⟩⟩,⟨⟨⟨Z262,Z3954,Z262,Z262⟩,Z1216,Z2026,(R u121 Z2981 121)⟩,⟨⟨Z531,Z4050,Z531,Z531⟩,(R u85 Z1488 85),Z2257,Z3385⟩,⟨⟨Z812,(R Z4123 u127 127),Z812,Z812⟩,(R u101 (R u65 Z1703 65) 101),(R Z2434 u127 127),Z3609⟩,⟨(R u92 Z1029 92),Z1866,(R u101 (R u85 Z2746 85) 101),Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3817,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1046 21),(R u37 Z1873 37),(R Z2776 u56 56)⟩,⟨⟨Z289,Z3963,Z289,Z289⟩,(R u120 Z1223 120),(R u120 Z2043 120),(R u121 Z3039 121)⟩,⟨⟨Z556,Z4055,Z556,Z556⟩,Z1507,(R Z2271 u76 76),Z3397⟩,⟨⟨(R Z824 u76 76),Z4128,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1726,(R (R Z2457 u44 44) u46 46),Z3619⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1078 21),(R u101 Z1896 101),(R u120 Z2839 120)⟩,⟨⟨Z346,Z3985,Z346,Z346⟩,(R u121 Z1274 121),(R u57 Z2070 57),(R u121 Z3150 121)⟩,⟨⟨Z645,Z4073,Z645,Z645⟩,Z1540,(R u110 Z2359 110),Z3491⟩,⟨⟨Z922,(R Z4147 u127 127),Z922,Z922⟩,Z1758,(R Z2562 u58 58),Z3661⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3900,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1112 85),(R u110 (R u101 Z1939 101) 110),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z446 65),Z4020,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u92 Z1369 92),Z2145,(R u64 Z3267 64)⟩,⟨⟨Z759,Z4091,Z759,Z759⟩,Z1570,(R u110 Z2379 110),Z3524⟩,⟨Z954,Z1797,(R Z2618 u59 59),Z3721⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3943,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u85 Z1170 85),(R u101 Z1996 101),(R u121 Z2943 121)⟩,⟨⟨Z512,Z4038,Z512,Z512⟩,(R u92 (R Z1445 u76 76) 92),Z2217,Z3325⟩,⟨⟨(R u12 Z788 12),Z4111,(R u12 Z788 12),(R u12 Z788 12)⟩,(R u92 Z1643 92),Z2401,Z3572⟩,⟨Z1001,Z1828,Z2662,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1052 21),(R u37 Z1878 37),(R u120 Z2792 120)⟩,⟨⟨Z305,Z3967,Z305,Z305⟩,(R u120 Z1227 120),Z2048,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R Z562 u76 76),Z4060,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1521,(R Z2275 u76 76),Z3433⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4133,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1731,(R u110 Z2472 110),Z3635⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1082 21),Z1905,(R u120 Z2888 120)⟩,⟨⟨Z375,Z3995,Z375,Z375⟩,(R u10 Z1305 10),(R u57 Z2083 57),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z671,(R Z4078 u127 127),Z671,Z671⟩,Z1544,(R u110 Z2366 110),Z3500⟩,⟨⟨Z927,(R Z4153 u127 127),Z927,Z927⟩,Z1765,(R Z2567 u58 58),Z3670⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3904,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1131 21),(R u37 Z1960 37),(R u121 Z2931 121)⟩,⟨⟨(R u12 (R u10 Z460 10) 12),Z4024,(R u12 (R u10 Z460 10) 12),(R u12 (R u10 Z460 10) 12)⟩,(R u92 Z1421 92),Z2170,(R u64 Z3274 64)⟩,⟨⟨Z772,Z4098,Z772,Z772⟩,Z1579,Z2385,Z3546⟩,⟨Z962,Z1801,(R Z2642 u116 116),Z3735⟩⟩,⟨⟨⟨Z180,Z3947,Z180,Z180⟩,Z1187,(R u101 Z2000 101),(R u121 Z2974 121)⟩,⟨⟨(R u12 Z517 12),Z4042,(R u12 Z517 12),(R u12 Z517 12)⟩,(R u21 Z1452 21),Z2221,Z3335⟩,⟨⟨(R u12 Z795 12),Z4115,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1659,Z2412,Z3578⟩,⟨(R Z1014 u28 28),(R Z1844 u44 44),(R u37 (R u21 Z2710 21) 37),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3833,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u85 Z1062 85),(R u37 Z1885 37),Z2797⟩,⟨⟨Z331,Z3972,Z331,Z331⟩,(R u57 Z1239 57),(R u120 Z2053 120),(R u57 Z3106 57)⟩,⟨⟨(R u12 (R u10 Z576 10) 12),Z4065,(R u12 (R u10 Z576 10) 12),(R u12 (R u10 Z576 10) 12)⟩,Z1529,(R Z2299 u46 46),Z3439⟩,⟨⟨Z897,Z4138,Z897,Z897⟩,Z1737,Z2488,Z3645⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3875,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1103 85),(R u37 Z1915 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z401,Z4003,Z401,Z401⟩,Z1341,(R u121 Z2102 121),(R Z3206 u128 128)⟩,⟨⟨(R Z718 u74 74),Z4083,(R Z718 u74 74),(R Z718 u74 74)⟩,Z1550,(R u110 Z2370 110),Z3510⟩,⟨⟨(R Z932 u81 81),Z4159,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1774,(R Z2589 u116 116),Z3696⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3908,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1143 21),(R u37 Z1971 37),(R u121 Z2935 121)⟩,⟨⟨(R u12 (R u10 Z471 10) 12),Z4029,(R u12 (R u10 Z471 10) 12),(R u12 (R u10 Z471 10) 12)⟩,(R u92 Z1427 92),(R (R Z2193 u44 44) u59 59),(R u64 Z3283 64)⟩,⟨⟨Z776,(R Z4102 u127 127),Z776,Z776⟩,Z1585,Z2389,Z3551⟩,⟨Z981,Z1813,Z2646,Z3754⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3951,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1199,Z2020,(R u121 Z2978 121)⟩,⟨⟨(R u12 Z521 12),Z4047,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u85 Z1481 85),Z2252,Z3347⟩,⟨⟨Z806,Z4119,Z806,Z806⟩,(R u37 (R u1 Z1678 1) 37),Z2421,Z3603⟩,⟨(R u92 Z1020 92),Z1855,(R u101 (R u85 Z2736 85) 101),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3841,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u85 Z1073 85),(R u101 Z1891 101),Z2824⟩,⟨⟨Z335,Z3979,Z335,Z335⟩,Z1256,(R u120 Z2057 120),(R u57 Z3118 57)⟩,⟨⟨Z621,Z4069,Z621,Z621⟩,Z1536,(R u110 (R u101 Z2311 101) 110),Z3460⟩,⟨⟨Z902,Z4142,Z902,Z902⟩,Z1753,(R Z2537 u81 81),Z3654⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1108 85),(R u101 Z1934 101),(R u57 Z2923 57)⟩,⟨⟨Z405,(R Z4015 u127 127),Z405,Z405⟩,(R (R Z1364 u28 28) u59 59),Z2117,Z3227⟩,⟨⟨Z747,Z4087,Z747,Z747⟩,Z1559,(R u110 Z2374 110),Z3517⟩,⟨⟨Z941,(R Z4166 u127 127),Z941,Z941⟩,Z1787,(R Z2593 u116 116),Z3713⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3916,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1157 85),(R u101 Z1986 101),(R u121 Z2939 121)⟩,⟨⟨(R u12 (R u10 Z475 10) 12),Z4034,(R u12 (R u10 Z475 10) 12),(R u12 (R u10 Z475 10) 12)⟩,(R u92 Z1435 92),Z2198,Z3321⟩,⟨⟨Z781,Z4106,Z781,Z781⟩,Z1606,Z2394,Z3564⟩,⟨Z989,Z1818,Z2655,Z3760⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3955,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u120 Z1217 120),Z2029,(R u121 Z2982 121)⟩,⟨⟨Z532,Z4051,Z532,Z532⟩,(R u85 Z1490 85),Z2260,Z3386⟩,⟨⟨Z813,Z4124,Z813,Z813⟩,(R u101 (R u65 Z1704 65) 101),Z2435,Z3610⟩,⟨(R u92 Z1032 92),(R Z1867 u116 116),Z2753,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1048 21),(R u37 Z1874 37),(R Z2777 u56 56)⟩,⟨⟨Z290,Z3964,Z290,Z290⟩,(R u120 Z1224 120),(R u120 Z2045 120),(R u121 Z3040 121)⟩,⟨⟨Z557,Z4056,Z557,Z557⟩,Z1513,(R Z2272 u76 76),Z3399⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4130,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1727,(R u110 Z2462 110),Z3620⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1079 21),(R u101 Z1898 101),(R u120 Z2842 120)⟩,⟨⟨(R Z349 u69 69),Z3987,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1277 121),(R u57 Z2074 57),(R Z3155 u127 127)⟩,⟨⟨Z647,Z4074,Z647,Z647⟩,Z1541,(R u110 Z2361 110),Z3493⟩,⟨⟨Z924,Z4149,Z924,Z924⟩,Z1760,(R Z2563 u58 58),Z3663⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3901,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1128,(R u101 Z1941 101),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z449 65),Z4021,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 Z1372 92),(R u110 Z2154 110),(R u64 Z3268 64)⟩,⟨⟨Z761,Z4092,Z761,Z761⟩,Z1571,(R u110 Z2380 110),Z3525⟩,⟨Z956,Z1798,Z2636,Z3722⟩⟩,⟨⟨⟨Z173,Z3944,Z173,Z173⟩,(R u85 Z1171 85),(R u101 Z1997 101),(R u121 Z2944 121)⟩,⟨⟨(R u12 Z513 12),Z4039,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u92 (R Z1446 u76 76) 92),Z2218,Z3327⟩,⟨⟨(R u12 Z789 12),Z4112,(R u12 Z789 12),(R u12 Z789 12)⟩,(R u92 Z1644 92),Z2406,Z3574⟩,⟨(R Z1010 u28 28),(R Z1840 u44 44),Z2663,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3824,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1057 21),(R u37 Z1879 37),(R u120 Z2793 120)⟩,⟨⟨Z308,Z3969,Z308,Z308⟩,(R u120 Z1228 120),(R u120 Z2049 120),(R u92 Z3088 92)⟩,⟨⟨(R u12 (R u10 Z566 10) 12),Z4062,(R u12 (R u10 Z566 10) 12),(R u12 (R u10 Z566 10) 12)⟩,Z1524,Z2276,Z3434⟩,⟨⟨Z883,Z4134,Z883,Z883⟩,Z1732,(R u110 Z2474 110),Z3639⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1085 21),(R u37 Z1906 37),(R u120 Z2889 120)⟩,⟨⟨Z376,Z3997,Z376,Z376⟩,(R (R Z1310 u28 28) u58 58),(R u121 Z2093 121),(R u110 Z3192 110)⟩,⟨⟨(R u10 Z683 10),Z4079,(R u10 Z683 10),(R u10 Z683 10)⟩,Z1545,(R u110 Z2367 110),Z3505⟩,⟨⟨Z929,Z4156,Z929,Z929⟩,Z1770,Z2577,Z3672⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3905,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1133 21),(R u37 Z1961 37),(R u121 Z2932 121)⟩,⟨⟨(R u12 (R u10 Z462 10) 12),Z4025,(R u12 (R u10 Z462 10) 12),(R u12 (R u10 Z462 10) 12)⟩,(R u92 Z1422 92),Z2181,(R u64 Z3276 64)⟩,⟨⟨Z773,Z4099,Z773,Z773⟩,Z1580,Z2386,Z3547⟩,⟨Z969,Z1808,(R Z2643 u116 116),Z3750⟩⟩,⟨⟨⟨Z183,Z3948,Z183,Z183⟩,Z1188,Z2009,(R u121 Z2975 121)⟩,⟨⟨(R u12 Z518 12),Z4043,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u21 Z1461 21),Z2222,Z3337⟩,⟨⟨(R u12 Z796 12),Z4116,(R u12 Z796 12),(R u12 Z796 12)⟩,(R u37 (R u1 Z1666 1) 37),Z2413,Z3579⟩,⟨(R Z1015 u28 28),Z1845,(R u37 (R u21 Z2716 21) 37),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3835,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1064 85),(R u37 (R Z1888 u5 5) 37),Z2804⟩,⟨⟨Z332,Z3974,Z332,Z332⟩,(R u57 Z1242 57),(R u120 Z2054 120),(R u57 Z3111 57)⟩,⟨⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z4066,(R (R (R u12 Z590 12) u28 28) u44 44),(R (R (R u12 Z590 12) u28 28) u44 44)⟩,Z1530,(R u110 (R u101 Z2304 101) 110),Z3445⟩,⟨⟨Z898,Z4139,Z898,Z898⟩,Z1749,(R u57 Z2490 57),Z3651⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3880,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1104 85),(R Z1931 u46 46),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z402,Z4006,Z402,Z402⟩,Z1352,(R u121 Z2106 121),(R u64 Z3219 64)⟩,⟨⟨Z724,Z4084,Z724,Z724⟩,Z1553,(R u110 Z2371 110),Z3512⟩,⟨⟨(R Z933 u81 81),(R Z4160 u127 127),(R Z933 u81 81),(R Z933 u81 81)⟩,Z1775,(R Z2590 u116 116),Z3707⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3909,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u21 Z1144 21),(R u37 Z1972 37),(R u121 Z2936 121)⟩,⟨⟨(R u12 (R u10 Z472 10) 12),Z4031,(R u12 (R u10 Z472 10) 12),(R u12 (R u10 Z472 10) 12)⟩,(R u92 Z1429 92),(R (R Z2194 u44 44) u59 59),Z3317⟩,⟨⟨Z777,Z4103,Z777,Z777⟩,Z1587,Z2390,Z3559⟩,⟨Z982,Z1814,Z2649,Z3756⟩⟩,⟨⟨⟨Z259,Z3952,Z259,Z259⟩,(R Z1206 u56 56),Z2022,(R u121 Z2979 121)⟩,⟨⟨(R u12 Z522 12),Z4048,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u85 Z1482 85),Z2254,Z3375⟩,⟨⟨Z807,Z4121,Z807,Z807⟩,(R u101 (R u65 Z1692 65) 101),Z2426,Z3606⟩,⟨(R u92 Z1023 92),Z1857,(R u101 (R u85 Z2742 85) 101),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1892 101),(R Z2829 u56 56)⟩,⟨⟨Z336,(R Z3980 u127 127),Z336,Z336⟩,(R u121 Z1265 121),Z2059,(R u57 Z3124 57)⟩,⟨⟨Z622,Z4070,Z622,Z622⟩,Z1537,(R u101 Z2320 101),Z3465⟩,⟨⟨Z903,Z4143,Z903,Z903⟩,Z1754,Z2541,Z3656⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1109 85),(R u110 (R u101 Z1936 101) 110),(R u57 Z2924 57)⟩,⟨⟨Z406,Z4017,Z406,Z406⟩,(R (R Z1365 u28 28) u59 59),(R u10 Z2126 10),Z3231⟩,⟨⟨Z749,Z4088,Z749,Z749⟩,Z1560,(R u110 Z2375 110),Z3519⟩,⟨⟨Z944,(R Z4167 u127 127),Z944,Z944⟩,Z1788,Z2594,Z3715⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z3917 u127 127),(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1159 85),(R u101 Z1987 101),(R u121 Z2940 121)⟩,⟨⟨(R u10 Z476 10),Z4035,(R u10 Z476 10),(R u10 Z476 10)⟩,(R u92 Z1438 92),Z2205,Z3322⟩,⟨⟨(R u12 Z782 12),Z4107,(R u12 Z782 12),(R u12 Z782 12)⟩,(R u64 Z1615 64),Z2395,Z3568⟩,⟨Z990,Z1819,Z2656,Z3761⟩⟩,⟨⟨⟨Z284,Z3958,Z284,Z284⟩,(R u120 Z1218 120),(R Z2034 u56 56),(R u121 Z3027 121)⟩,⟨⟨Z550,Z4052,Z550,Z550⟩,(R u85 Z1493 85),Z2261,Z3388⟩,⟨⟨Z817,Z4125,Z817,Z817⟩,Z1712,(R u64 Z2443 64),Z3611⟩,⟨(R Z1038 u116 116),(R Z1868 u116 116),Z2770,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1049 21),(R u37 Z1875 37),(R u120 Z2790 120)⟩,⟨⟨(R Z296 u69 69),Z3965,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1225,Z2046,(R u121 Z3041 121)⟩,⟨⟨Z558,Z4057,Z558,Z558⟩,Z1518,(R Z2273 u76 76),Z3417⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4131,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1728,(R u110 Z2463 110),Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1080 21),(R u101 Z1901 101),Z2851⟩,⟨⟨Z373,Z3990,Z373,Z373⟩,(R Z1282 u81 81),(R u57 Z2076 57),Z3158⟩,⟨⟨Z648,Z4076,Z648,Z648⟩,Z1542,(R u110 Z2362 110),Z3495⟩,⟨⟨Z925,Z4151,Z925,Z925⟩,Z1761,(R Z2565 u58 58),Z3665⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3902,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,Z1958,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z450 65),Z4022,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 Z1375 92),(R u110 Z2160 110),(R u64 Z3270 64)⟩,⟨⟨Z765,Z4094,Z765,Z765⟩,Z1572,Z2382,Z3528⟩,⟨Z957,Z1799,Z2639,Z3724⟩⟩,⟨⟨⟨Z174,Z3945,Z174,Z174⟩,Z1180,(R u101 Z1998 101),(R u121 Z2945 121)⟩,⟨⟨(R u12 Z515 12),Z4040,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1447,Z2219,Z3328⟩,⟨⟨(R u12 Z790 12),(R Z4113 u127 127),(R u12 Z790 12),(R u12 Z790 12)⟩,(R u92 Z1649 92),Z2408,Z3575⟩,⟨(R Z1011 u28 28),(R Z1842 u44 44),Z2667,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1880 37),(R u120 Z2794 120)⟩,⟨⟨(R Z323 u5 5),Z3970,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1229,(R u120 Z2051 120),(R u92 Z3094 92)⟩,⟨⟨(R u12 (R u10 Z567 10) 12),Z4063,(R u12 (R u10 Z567 10) 12),(R u12 (R u10 Z567 10) 12)⟩,Z1525,(R u37 Z2290 37),Z3436⟩,⟨⟨Z894,Z4135,Z894,Z894⟩,Z1734,(R u110 Z2476 110),Z3641⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3873,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1086 21),(R u37 Z1908 37),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z378,Z3999,Z378,Z378⟩,(R u92 Z1325 92),(R u121 Z2096 121),(R u110 Z3194 110)⟩,⟨⟨(R Z695 u46 46),Z4081,(R Z695 u46 46),(R Z695 u46 46)⟩,Z1546,(R u110 Z2368 110),Z3508⟩,⟨⟨(R Z930 u81 81),Z4157,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1771,Z2586,Z3689⟩⟩,⟨⟨⟨Z139,Z3906,Z139,Z139⟩,(R u21 Z1140 21),(R u37 Z1969 37),(R u121 Z2933 121)⟩,⟨⟨(R u12 (R u10 Z463 10) 12),Z4026,(R u12 (R u10 Z463 10) 12),(R u12 (R u10 Z463 10) 12)⟩,(R u92 Z1424 92),Z2188,(R u64 Z3277 64)⟩,⟨⟨Z774,Z4100,Z774,Z774⟩,Z1582,Z2387,Z3548⟩,⟨Z972,Z1809,(R Z2644 u116 116),Z3752⟩⟩,⟨⟨⟨Z186,Z3949,Z186,Z186⟩,Z1193,Z2011,(R u121 Z2976 121)⟩,⟨⟨(R u12 Z519 12),Z4044,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u21 Z1464 21),Z2250,Z3339⟩,⟨⟨Z801,Z4117,Z801,Z801⟩,(R u37 (R u1 Z1672 1) 37),Z2415,Z3601⟩,⟨(R u92 Z1017 92),Z1849,(R u37 (R u21 Z2719 21) 37),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3839,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R u85 Z1066 85),(R u101 Z1889 101),Z2806⟩,⟨⟨Z333,Z3976,Z333,Z333⟩,(R u57 Z1248 57),Z2055,(R u57 Z3112 57)⟩,⟨⟨Z618,Z4067,Z618,Z618⟩,Z1532,(R u110 (R u101 Z2307 101) 110),Z3446⟩,⟨⟨Z899,(R Z4140 u127 127),Z899,Z899⟩,Z1750,Z2511,Z3652⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1106 85),(R u101 Z1932 101),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z403,Z4011,Z403,Z403⟩,Z1358,(R u121 Z2109 121),(R u64 Z3220 64)⟩,⟨⟨Z734,Z4085,Z734,Z734⟩,Z1554,(R u110 Z2372 110),Z3514⟩,⟨⟨(R Z934 u81 81),(R Z4161 u127 127),(R Z934 u81 81),(R Z934 u81 81)⟩,Z1782,(R Z2591 u116 116),Z3708⟩⟩,⟨⟨⟨Z151,Z3913,Z151,Z151⟩,(R u21 Z1145 21),(R u37 Z1973 37),(R u121 Z2937 121)⟩,⟨⟨(R u12 (R u10 Z473 10) 12),Z4032,(R u12 (R u10 Z473 10) 12),(R u12 (R u10 Z473 10) 12)⟩,(R u92 Z1431 92),(R (R Z2195 u44 44) u59 59),Z3318⟩,⟨⟨(R u12 Z778 12),Z4104,(R u12 Z778 12),(R u12 Z778 12)⟩,(R Z1601 u127 127),Z2391,Z3560⟩,⟨(R Z983 u81 81),Z1815,Z2650,Z3757⟩⟩,⟨⟨⟨Z261,Z3953,Z261,Z261⟩,(R u120 Z1215 120),Z2024,(R u121 Z2980 121)⟩,⟨⟨Z528,(R Z4049 u127 127),Z528,Z528⟩,(R u85 Z1487 85),Z2255,Z3384⟩,⟨⟨Z811,Z4122,Z811,Z811⟩,(R u101 (R u65 Z1698 65) 101),(R Z2432 u127 127),Z3608⟩,⟨Z1027,(R Z1865 u116 116),(R u101 (R u85 Z2745 85) 101),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1076,(R u101 Z1894 101),(R Z2830 u56 56)⟩,⟨⟨Z343,Z3981,Z343,Z343⟩,(R u121 Z1268 121),Z2064,(R u121 Z3137 121)⟩,⟨⟨(R Z639 u5 5),Z4071,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1538,(R u110 Z2356 110),Z3470⟩,⟨⟨Z906,Z4145,Z906,Z906⟩,Z1755,Z2551,Z3658⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3896,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1110 85),(R u101 Z1937 101),(R u57 Z2925 57)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4018,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R (R Z1366 u28 28) u59 59),(R (R (R Z2138 u44 44) u46 46) u58 58),(R Z3237 u59 59)⟩,⟨⟨Z752,Z4089,Z752,Z752⟩,Z1565,(R u110 Z2376 110),Z3521⟩,⟨Z945,Z1791,(R Z2615 u59 59),Z3716⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3940,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u85 Z1167 85),(R u101 Z1988 101),(R u121 Z2941 121)⟩,⟨⟨(R u10 Z478 10),Z4036,(R u10 Z478 10),(R u10 Z478 10)⟩,(R u92 (R Z1441 u76 76) 92),Z2206,Z3323⟩,⟨⟨(R u12 Z783 12),Z4108,(R u12 Z783 12),(R u12 Z783 12)⟩,(R Z1627 u28 28),Z2398,Z3569⟩,⟨Z992,Z1822,Z2657,Z3762⟩⟩,⟨⟨⟨Z287,Z3959,Z287,Z287⟩,(R u120 Z1221 120),(R Z2035 u56 56),(R u121 Z3028 121)⟩,⟨⟨Z551,Z4053,Z551,Z551⟩,Z1496,Z2263,Z3390⟩,⟨⟨Z819,Z4126,Z819,Z819⟩,Z1723,Z2444,Z3613⟩,⟨(R u21 Z1044 21),(R Z1869 u116 116),Z2771,Z3813⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
