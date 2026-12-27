import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2730340 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100065759117336) (lf 155653) (lf 155653)) (lf 1466531) (lf 140200686117047) (lf 1925347)) (node (node (lf 92919001391241) (lf 15301640227) (lf 92919001391241) (lf 92919001391241)) (lf 1433763) (lf 110514274869385) (lf 2040054)) (node (node (lf 99516339658901) (lf 139650862661696) (lf 99516339658901) (lf 99516339658901)) (lf 12953460881) (lf 15101206733) (lf 3375385)) (node (lf 10404369013426501148690) (lf 9150449853405433495704) (lf 69825498701915) (lf 3408215))) (node (node (node (lf 2483200005) (lf 10940022812) (lf 2483200005) (lf 2483200005)) (lf 125906229436549) (lf 106115691323553) (lf 69826438291535)) (node (node (lf 112711552868493) (lf 109962437656616) (lf 112711552868493) (lf 112711552868493)) (lf 12684992677) (lf 1794255) (lf 16846119099)) (node (node (lf 30238247673863) (lf 17046683715) (lf 30238247673863) (lf 30238247673863)) (lf 1387137825643986964) (lf 14698569875) (lf 3522847)) (node (lf 52231030431771) (lf 68723570860061) (lf 140202833862871) (lf 3457383))) (node (node (node (lf 13355786375) (lf 286750) (lf 13355786375) (lf 13355786375)) (lf 127005875314855) (lf 1859779) (lf 15973843152)) (node (node (lf 6493974569610265067656) (lf 123157382692916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819243183) (lf 15906480269) (lf 140204578824415)) (node (node (lf 118209782161559) (lf 125359358771296) (lf 118209782161559) (lf 118209782161559)) (lf 105015777091751) (lf 1108007568553853078) (lf 3424565)) (node (lf 35736342749201) (lf 139100906021045) (lf 6913040483) (lf 3375485))) (node (node (node (lf 40133852274697) (lf 17046683678) (lf 40133852274697) (lf 40133852274697)) (lf 97318121808009) (lf 98531217785703672605851654) (lf 2056403)) (node (node (lf 1220629) (lf 12214689846) (lf 1220629) (lf 1220629)) (lf 35737416572945) (lf 16040714383) (lf 3350935)) (node (node (lf 88520954912905) (lf 139653412798566) (lf 88520954912905) (lf 88520954912905)) (lf 101717107875993) (lf 2072795) (lf 3440961)) (node (lf 106113677893777) (lf 35738356211743) (lf 131407143297191) (lf 98965710602256)))) (node (node (node (node (lf 1335429) (lf 109961363914776) (lf 1335429) (lf 1335429)) (lf 29139809902597) (lf 864796144299327662) (lf 68726792429613)) (node (node (lf 6198790635083801870468) (lf 1925283) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1053944579064430754) (lf 936859236700815496) (lf 2039992)) (node (node (lf 12147957909) (lf 14362894422) (lf 12147957909) (lf 12147957909)) (lf 3959857203) (lf 14027399313) (lf 3490073)) (node (lf 119859250946194) (lf 12819341499) (lf 53332690001951) (lf 3359067))) (node (node (node (lf 13221568645) (lf 105563585773596) (lf 13221568645) (lf 13221568645)) (lf 8412526040113556504708) (lf 869299194305118384) (lf 17114718439)) (node (node (lf 17043571204103) (lf 126455112319016) (lf 17043571204103) (lf 17043571204103)) (lf 15906349229) (lf 1053962173398220994) (lf 1711436586065690684)) (node (node (lf 47830836371475) (lf 125357748158536) (lf 47830836371475) (lf 47830836371475)) (lf 101716973625493) (lf 1540282755446358086) (lf 3211559)) (node (lf 86441664234464075638292494) (lf 35738221912093) (lf 1008928926708973774) (lf 3244399))) (node (node (node (lf 11208417415) (lf 12214255646) (lf 11208417415) (lf 11208417415)) (lf 127005875298439) (lf 15369576645) (lf 15973613744)) (node (node (lf 7674638256168252833928) (lf 15772057652) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 7449747535) (lf 1148555360443547838)) (node (node (lf 963853893275631750) (lf 16644833376) (lf 963853893275631750) (lf 963853893275631750)) (lf 9076653869361651925158) (lf 6376087579) (lf 3408183)) (node (lf 35736342732825) (lf 106115557073053) (lf 13134568224772871192612) (lf 3506557))) (node (node (node (lf 84122371432583) (lf 12080930868) (lf 84122371432583) (lf 84122371432583)) (lf 828759099802173604) (lf 127008023060679) (lf 1728691)) (node (node (lf 15944596496389) (lf 139650191573046) (lf 15944596496389) (lf 15944596496389)) (lf 11879702697) (lf 53331750412305) (lf 3547567)) (node (node (lf 828750302635278484) (lf 16913358972) (lf 828750302635278484) (lf 828750302635278484)) (lf 106115288703129) (lf 2072801) (lf 3342663)) (node (lf 123705863905425) (lf 69823350956063) (lf 1108012517094375590) (lf 109960827043856)))) (node (node (node (node (lf 1597575) (lf 126454038577176) (lf 1597575) (lf 1597575)) (lf 88255274378863047984037892) (lf 11806208975238779502624) (lf 15906676941)) (node (node (lf 42333143965709) (lf 16912769148) (lf 42333143965709) (lf 42333143965709)) (lf 7315267629) (lf 745549) (lf 8389615675)) (node (node (lf 6641530511650192507012) (lf 15302418532) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12282405043) (lf 6107619411) (lf 3293467)) (node (lf 10478020867438799962132) (lf 12550824091) (lf 69825364451415) (lf 3375457))) (node (node (node (lf 7231862348606289805445) (lf 117658213859356) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540153895) (lf 869298094524989600) (lf 17114718383)) (node (node (lf 95667176464518) (lf 138549740404776) (lf 95667176464518) (lf 95667176464518)) (lf 4228259887) (lf 7315496973) (lf 16980484285)) (node (node (lf 47832447049751) (lf 139651399532616) (lf 47832447049751) (lf 47832447049751)) (lf 846776247694688404) (lf 12617996332616565440534) (lf 3244331)) (node (lf 1318945) (lf 68723570810925) (lf 1585320401457250336) (lf 3482023))) (node (node (node (lf 1122313) (lf 13422362654) (lf 1122313) (lf 1122313)) (lf 8486322021408760414342) (lf 15369543813) (lf 811091)) (node (node (lf 1812127763) (lf 105565330604086) (lf 1812127763) (lf 1812127763)) (lf 8781505959783715618958) (lf 14966989007) (lf 3162371)) (node (node (lf 10330320810210796666888) (lf 15772450916) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 9076653868811560468630) (lf 2056411) (lf 3522871)) (node (lf 53330676293661) (lf 139100905971885) (lf 125909249589412) (lf 3408255))) (node (node (node (lf 110511187370119) (lf 12886237248) (lf 110511187370119) (lf 110511187370119)) (lf 828759099802157192) (lf 118211393151111) (lf 16712130775)) (node (node (lf 10182728842672787832836) (lf 117660629778496) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 106114751766697) (lf 12396576851988690042896) (lf 3293453)) (node (node (lf 1269787) (lf 17047683198) (lf 1269787) (lf 1269787)) (lf 136901614280857) (lf 16980385949) (lf 3244363)) (node (lf 1008894837687255184) (lf 69823216672815) (lf 6913040425) (lf 16644177936)))) (node (node (node (node (lf 1089541) (lf 138548666662936) (lf 1089541) (lf 1089541)) (lf 99517145063557) (lf 1441187619047604256) (lf 15906480301)) (node (node (lf 95117487743109) (lf 100066832859176) (lf 95117487743109) (lf 95117487743109)) (lf 7315234829) (lf 1679555) (lf 16980599003)) (node (node (lf 47830433718291) (lf 2031683) (lf 47830433718291) (lf 47830433718291)) (lf 12282388627) (lf 1794259) (lf 3522845)) (node (lf 12684861581) (lf 35738222026805) (lf 69825364353055) (lf 3514795))) (node (node (node (lf 4765048839) (lf 15771861020) (lf 4765048839) (lf 4765048839)) (lf 100617059377319) (lf 811075) (lf 9372022478413690945710)) (node (node (lf 44533509398537) (lf 12080144436) (lf 44533509398537) (lf 44533509398537)) (lf 7449468967) (lf 14027432077) (lf 1720444884832075838)) (node (node (lf 100615582834835) (lf 15772336214) (lf 100615582834835) (lf 100615582834835)) (lf 1396149973036711958) (lf 1108007568553951430) (lf 3178801)) (node (lf 53328528793629) (lf 106115557187765) (lf 193520556703776) (lf 3252619))) (node (node (node (lf 13745036271621) (lf 15435874334) (lf 13745036271621) (lf 13745036271621)) (lf 3288670217) (lf 56630687899719) (lf 2023651)) (node (node (lf 10403111059) (lf 117659958689846) (lf 10403111059) (lf 10403111059)) (lf 35737416622097) (lf 16040714439) (lf 3252619)) (node (node (lf 1261025489527685128) (lf 15435915366) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 136901614297269) (lf 14967070875) (lf 3277119)) (node (lf 53330676293649) (lf 35738356244535) (lf 6912794663) (lf 83572547584016))) (node (node (node (lf 110510650499205) (lf 13423108168) (lf 110510650499205) (lf 110510650499205)) (lf 1433773) (lf 8486466157489704943750) (lf 17114783927)) (node (node (lf 10268876947) (lf 12885778496) (lf 10268876947) (lf 10268876947)) (lf 11879686289) (lf 123709085573265) (lf 3358995)) (node (lf 10404224882845128286226) (lf 136901614182553) (lf 16980222109) (lf 3178833)) (node (lf 417827) (lf 96114251527134608856825886) (lf 909419) (lf 10200834072))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105563317338136) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1859747) (lf 140200686117039) (lf 2056427)) (node (node (lf 110511187435657) (lf 15302156388) (lf 110511187435657) (lf 110511187435657)) (lf 1532079) (lf 114912455614601) (lf 16712122552)) (node (node (lf 10537345173) (lf 13422362691) (lf 10537345173) (lf 10537345173)) (lf 7084346957107568115856) (lf 14027432081) (lf 3408153)) (node (lf 120407060603027) (lf 4228358203) (lf 53332690034719) (lf 3424599))) (node (node (node (lf 9463472261) (lf 92369446043676) (lf 9463472261) (lf 9463472261)) (lf 6641602578041397330052) (lf 106115557171361) (lf 69826438291503)) (node (node (lf 95118293049477) (lf 117659019165736) (lf 95118293049477) (lf 95118293049477)) (lf 11611185293) (lf 1925327) (lf 9372081034554964132026)) (node (node (lf 47830433718279) (lf 17047249022) (lf 47830433718279) (lf 47830433718279)) (lf 11363464594523139899412) (lf 1613973) (lf 3178789)) (node (lf 52231030431767) (lf 35738221977645) (lf 140202833862863) (lf 3178861))) (node (node (node (lf 10134610055) (lf 1335326) (lf 10134610055) (lf 10134610055)) (lf 127004935774343) (lf 1613893) (lf 15973843120)) (node (node (lf 7674638247921714299016) (lf 125356405981236) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040468655) (lf 1695823) (lf 140203773386943)) (node (node (lf 118209782145171) (lf 126458870415456) (lf 118209782145171) (lf 118209782145171)) (lf 101717107859607) (lf 9076798001593970114710) (lf 3506485)) (node (lf 53328528793617) (lf 106115557138605) (lf 15504023779) (lf 3391869))) (node (node (node (lf 40134926016521) (lf 11274616867) (lf 40134926016521) (lf 40134926016521)) (lf 101716168319113) (lf 118211393167559) (lf 2056371)) (node (node (lf 15944596496403) (lf 15772074038) (lf 15944596496403) (lf 15944596496403)) (lf 11215908654132681343016) (lf 8781650092566125265038) (lf 3416479)) (node (node (lf 101715094446217) (lf 2031723) (lf 101715094446217) (lf 101715094446217)) (lf 136901614297257) (lf 1794205) (lf 3506497)) (node (lf 123705863938193) (lf 69823350956087) (lf 1108016365720846534) (lf 105562780467216)))) (node (node (node (node (lf 1597573) (lf 117657945423896) (lf 1597573) (lf 1597573)) (lf 55528894308389) (lf 1144019871287689390) (lf 68726792233005)) (node (node (lf 7379382255801213173892) (lf 2031651) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1417261) (lf 110514207752328) (lf 2056315)) (node (node (lf 10537312389) (lf 15033172035) (lf 10537312389) (lf 10537312389)) (lf 3557187603) (lf 15101206673) (lf 3522841)) (node (lf 1286173) (lf 12685107355) (lf 69825498701903) (lf 3391835))) (node (node (node (lf 11074183301) (lf 10469531676) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 869299194305118368) (lf 16040911055)) (node (node (lf 25840603766799) (lf 11275165736) (lf 25840603766799) (lf 25840603766799)) (lf 15906218125) (lf 1679437) (lf 208915598884924)) (node (node (lf 47832446984211) (lf 126457259802696) (lf 47832446984211) (lf 47832446984211)) (lf 846777897163571364) (lf 1540282755446358038) (lf 3309863)) (node (lf 86441664369572614550798358) (lf 68723839311917) (lf 1144037465621479630) (lf 3285391))) (node (node (node (lf 13355901063) (lf 12885426206) (lf 13355901063) (lf 13355901063)) (lf 6715398561535624495238) (lf 13490495621) (lf 15839396016)) (node (node (lf 1204243) (lf 16644472884) (lf 1204243) (lf 1204243)) (lf 12819226767) (lf 7449731143) (lf 1148555359906676926)) (node (node (lf 963870385950048390) (lf 138553498501216) (lf 963870385950048390) (lf 963870385950048390)) (lf 9076653869361651925142) (lf 12765696389844703002650) (lf 3424567)) (node (lf 53328528777241) (lf 139101174472877) (lf 130307497435301) (lf 3539325))) (node (node (node (lf 92918464454791) (lf 12214255651) (lf 92918464454791) (lf 92918464454791)) (lf 792726454291169416) (lf 118210990497927) (lf 1126035161941164210)) (node (node (lf 29139004497941) (lf 12885450816) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783057) (lf 53331750395977) (lf 3383707)) (node (node (lf 828746454143238280) (lf 17046683755) (lf 828746454143238280) (lf 828746454143238280)) (lf 136902151184565) (lf 1843357) (lf 3424585)) (node (lf 123708011454617) (lf 34638576148511) (lf 1108016365720617126) (lf 123154966773776)))) (node (node (node (node (lf 1335443) (lf 10201423896) (lf 1335443) (lf 1335443)) (lf 99517413531813) (lf 1441187619047702576) (lf 15906676909)) (node (node (lf 9887797121270329483268) (lf 17046683683) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4094009381) (lf 745551) (lf 8523833435)) (node (node (lf 1237015) (lf 15435874371) (lf 1237015) (lf 1237015)) (lf 12550840499) (lf 5839151123) (lf 3391773)) (node (lf 10478020867438799962124) (lf 16845856923) (lf 52232909938719) (lf 3408225))) (node (node (node (lf 1105927) (lf 123155772080156) (lf 1105927) (lf 1105927)) (lf 56628540203047) (lf 1597507) (lf 16040714415)) (node (node (lf 113259362508934) (lf 139649252048936) (lf 113259362508934) (lf 113259362508934)) (lf 3288719375) (lf 14027432133) (lf 139105000063164)) (node (node (lf 47832446984199) (lf 123159664394326) (lf 47832446984199) (lf 47832446984199)) (lf 846777897163456660) (lf 122609976631447) (lf 3260715)) (node (lf 18144022470681) (lf 68723570810909) (lf 193520556818464) (lf 3359091))) (node (node (node (lf 13745036271623) (lf 14362001438) (lf 13745036271623) (lf 13745036271623)) (lf 8486322024707295297670) (lf 8412634141899923931268) (lf 679987)) (node (node (lf 82814444134824463330082835) (lf 12214362166) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1450033) (lf 16040730831) (lf 3187075)) (node (node (lf 10330320810210796666888) (lf 16644866148) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115288719541) (lf 1794203) (lf 3391803)) (node (lf 35736342700049) (lf 9298023808194401632412) (lf 1062975421309026468) (lf 3441023))) (node (node (node (lf 110512261111943) (lf 1335363) (lf 110512261111943) (lf 110512261111943)) (lf 876589) (lf 127008023044231) (lf 16712130743)) (node (node (lf 10182836931262867980292) (lf 123158187999296) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11879686313) (lf 123709085573321) (lf 3326221)) (node (node (lf 17044376608787) (lf 139654889193596) (lf 17044376608787) (lf 17044376608787)) (lf 106115288604825) (lf 2072781) (lf 3260747)) (node (lf 1008911880453062800) (lf 69823216672799) (lf 6912811049) (lf 139647641436176)))) (node (node (node (node (lf 1409359877) (lf 139648178307096) (lf 1409359877) (lf 1409359877)) (lf 125906229469349) (lf 1441187618913386528) (lf 139104127590605)) (node (node (lf 112709673787525) (lf 105564391079976) (lf 112709673787525) (lf 112709673787525)) (lf 11879686309) (lf 1794253) (lf 16980598971)) (node (node (lf 17044108140551) (lf 2031811) (lf 17044108140551) (lf 17044108140551)) (lf 1482805) (lf 1728659) (lf 3359007)) (node (lf 6936696433977169445004) (lf 35738222026781) (lf 123710025195735) (lf 3539297))) (node (node (node (lf 9597689991) (lf 16644276252) (lf 9597689991) (lf 9597689991)) (lf 96218610196615) (lf 1614019) (lf 16040960209)) (node (node (lf 82209907356971112272592904) (lf 13087703092) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 7449600047) (lf 1679557) (lf 1720444884831944766)) (node (node (lf 118207768879251) (lf 16644751446) (lf 118207768879251) (lf 118207768879251)) (lf 1396146124410372118) (lf 999917328870719638) (lf 3211569)) (node (lf 18144022437905) (lf 106115557187741) (lf 15101206689) (lf 3449251))) (node (node (node (lf 22541666164741) (lf 1925150) (lf 22541666164741) (lf 22541666164741)) (lf 97318121824421) (lf 47833655336967) (lf 2023635)) (node (node (lf 12013723795) (lf 123157516910646) (lf 12013723795) (lf 12013723795)) (lf 35737416605737) (lf 13893165199) (lf 3260675)) (node (node (lf 1261025489527668744) (lf 15772467302) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 106115288719529) (lf 1843419) (lf 3350935)) (node (lf 88521223381137) (lf 35738356244511) (lf 61029808365607) (lf 85771570872336))) (node (node (node (lf 92919001325701) (lf 14362001443) (lf 92919001325701) (lf 92919001325701)) (lf 1417379) (lf 1646665) (lf 16577781975)) (node (node (lf 10537312403) (lf 15772155968) (lf 10537312403) (lf 10537312403)) (lf 106114751733905) (lf 14027448465) (lf 3178773)) (node (lf 10404368998033204142098) (lf 7084382990303170461848) (lf 1135030266031079580) (lf 3342673)) (node (lf 811043) (lf 106115691405495) (lf 1007723) (lf 10939990040))))) (node (node (node (node (node (lf 1106053) (lf 10201096216) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 140200551866551) (lf 1941613)) (node (node (lf 110512261177481) (lf 15435874339) (lf 110512261177481) (lf 110512261177481)) (lf 1925295) (lf 114362699792580) (lf 16712122552)) (node (node (lf 99516071190661) (lf 13423370312) (lf 99516071190661) (lf 99516071190661)) (lf 1466419) (lf 15101206729) (lf 3424537)) (node (lf 120409073885339) (lf 4228341787) (lf 53332690001999) (lf 3490135))) (node (node (node (lf 10000343173) (lf 98966515908636) (lf 10000343173) (lf 10000343173)) (lf 8412490009117514285188) (lf 106115557105825) (lf 13503516619794991923246)) (node (node (lf 918820095555379332) (lf 123156577386536) (lf 918820095555379332) (lf 918820095555379332)) (lf 15906218149) (lf 1794243) (lf 2072701)) (node (node (lf 47832447000599) (lf 117661166649416) (lf 47832447000599) (lf 47832447000599)) (lf 1387141674136010772) (lf 14094467220) (lf 3227941)) (node (lf 52231030431759) (lf 35738221977629) (lf 140202699612375) (lf 3309933))) (node (node (node (lf 11208351879) (lf 11274616862) (lf 11208351879) (lf 11208351879)) (lf 100617059360903) (lf 13758963909) (lf 130857723101360)) (node (node (lf 7674638256168252850316) (lf 126455917625396) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226791) (lf 5436465223) (lf 1148555360443678942)) (node (node (lf 118209782145159) (lf 15033262176) (lf 118209782145159) (lf 118209782145159)) (lf 105015642742935) (lf 1794139) (lf 3522869)) (node (lf 53330676293663) (lf 106115557138589) (lf 8634112179769926238370) (lf 3416479))) (node (node (node (lf 40134926082057) (lf 11275624488) (lf 40134926082057) (lf 40134926082057)) (lf 101716705222793) (lf 127007486189767) (lf 1859795)) (node (node (lf 29138736029715) (lf 16644489270) (lf 29138736029715) (lf 29138736029715)) (lf 11215841098488869093392) (lf 1712209) (lf 3449251)) (node (node (lf 6789122479188201341064) (lf 2031851) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297241) (lf 16980336797) (lf 3522881)) (node (lf 123708011454621) (lf 35738356146207) (lf 1108016365720846502) (lf 9664225296)))) (node (node (node (node (lf 1204359) (lf 123155503644696) (lf 1204359) (lf 1204359)) (lf 55528894341157) (lf 1144019321196298414) (lf 13429720636300764741676)) (node (node (lf 7379454313395251101828) (lf 2031779) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288703013) (lf 114362699792520) (lf 8523849851)) (node (node (lf 12147990677) (lf 15033983072) (lf 12147990677) (lf 12147990677)) (lf 3959873587) (lf 8265082710607389065360) (lf 3195163)) (node (lf 33537051025429) (lf 16845873339) (lf 53332689936415) (lf 3490139))) (node (node (node (lf 13221666949) (lf 13087506460) (lf 13221666949) (lf 13221666949)) (lf 30239724216359) (lf 869299194305052832) (lf 16040911023)) (node (node (lf 43432789794823) (lf 15771959336) (lf 43432789794823) (lf 43432789794823)) (lf 8707709976289488437388) (lf 7315529805) (lf 1711436586065690684)) (node (node (lf 30238650327047) (lf 16644636744) (lf 30238650327047) (lf 30238650327047)) (lf 846777897163571348) (lf 1540278906820018198) (lf 3162411)) (node (lf 86441664369572614550765582) (lf 68723839311901) (lf 1843297) (lf 3309935))) (node (node (node (lf 13356032135) (lf 548894) (lf 13356032135) (lf 13356032135)) (lf 8486322024707362447522) (lf 125907571875973) (lf 1007699)) (node (node (lf 1812111379) (lf 138550545711156) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 7449862223) (lf 1148553160883421374)) (node (node (lf 1253401) (lf 139653010145376) (lf 1253401) (lf 1253401)) (lf 9076626847213796245654) (lf 1827035) (lf 3473719)) (node (lf 35736342732817) (lf 139101174472861) (lf 129757741859012) (lf 3359103))) (node (node (node (lf 110510650499207) (lf 12215148598) (lf 110510650499207) (lf 110510650499207)) (lf 828755251310133384) (lf 127007083520135) (lf 17114800375)) (node (node (lf 29138736029701) (lf 13087801408) (lf 29138736029701) (lf 29138736029701)) (lf 12953460911) (lf 53331750395921) (lf 3178761)) (node (node (lf 828750302635278472) (lf 17047576702) (lf 828750302635278472) (lf 828750302635278472)) (lf 101716973658265) (lf 16980385997) (lf 3162443)) (node (lf 123708011454609) (lf 69823216705591) (lf 9076870067985174806694) (lf 125353990062096)))) (node (node (node (node (lf 1597587) (lf 15771828248) (lf 1597587) (lf 1597587)) (lf 95119098552453) (lf 1441187619047702560) (lf 16980484301)) (node (node (lf 9887797121271134789636) (lf 17046986878) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7315234853) (lf 12175328519692063703106) (lf 8523833403)) (node (node (lf 17044108140563) (lf 15436636262) (lf 17044108140563) (lf 17044108140563)) (lf 12148170899) (lf 12470404365078690807826) (lf 3440925)) (node (lf 10478020867438799912972) (lf 9224227824150620029082) (lf 69825364451359) (lf 3440993))) (node (node (node (lf 1543577607) (lf 125354795368476) (lf 1543577607) (lf 1543577607)) (lf 56628540137479) (lf 581699) (lf 140203773452495)) (node (node (lf 113261375774854) (lf 100067638165556) (lf 113261375774854) (lf 113261375774854)) (lf 7449485359) (lf 1712333) (lf 2089087)) (node (node (lf 84023517438318590189256710) (lf 125358687682646) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1499191) (lf 135804653068487) (lf 3309867)) (node (lf 18144022470673) (lf 68723570745373) (lf 1585320401457250336) (lf 3391859))) (node (node (node (lf 22541666164743) (lf 15033171998) (lf 22541666164743) (lf 22541666164743)) (lf 1384489) (lf 1630279) (lf 1666398938913718322)) (node (node (lf 10134659219) (lf 13087719478) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 14027448463) (lf 3195139)) (node (node (lf 1261025489527685140) (lf 138553766936676) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 101717107974313) (lf 14967070931) (lf 3277117)) (node (lf 53328528744465) (lf 9298010295745849426076) (lf 129757741613220) (lf 3506559))) (node (node (node (lf 84122371432581) (lf 1597603) (lf 84122371432581) (lf 84122371432581)) (lf 483375) (lf 7896134315035445444742) (lf 17114783975)) (node (node (lf 86321931657363) (lf 125357211287616) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766673) (lf 14027448521) (lf 3457297)) (node (lf 32437673631771) (lf 136902151184553) (lf 1679517) (lf 3293515)) (node (lf 303139) (lf 69823216607263) (lf 6778593321) (lf 85772107743256)))) (node (node (node (node (lf 2483101701) (lf 10469228572) (lf 2483101701) (lf 2483101701)) (lf 125905424130181) (lf 106115691421857) (lf 9298226494919463764140)) (node (node (lf 95118293082253) (lf 11274838056) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 1925325) (lf 17114816731)) (node (node (lf 30238650343447) (lf 16912449603) (lf 30238650343447) (lf 30238650343447)) (lf 1387141674136125476) (lf 14698602707) (lf 3408159)) (node (lf 34636696870935) (lf 68723839311931) (lf 140202833862875) (lf 3391845))) (node (node (node (lf 10134560903) (lf 138548935098396) (lf 10134560903) (lf 10134560903)) (lf 127005338443943) (lf 1630403) (lf 16040960177)) (node (node (lf 82209907429036952849072136) (lf 109963242962996) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7449468943) (lf 15906480325) (lf 1720444884026638398)) (node (node (lf 100615582834823) (lf 138552827412566) (lf 100615582834823) (lf 100615582834823)) (lf 1396149973036613654) (lf 1108007568553951382) (lf 3375413)) (node (lf 35736342749209) (lf 139101174472891) (lf 123709957996704) (lf 3187075))) (node (node (node (lf 40133852209157) (lf 2031646) (lf 40133852209157) (lf 40133852209157)) (lf 92919941079177) (lf 56630687948871) (lf 2023603)) (node (node (lf 14161207443) (lf 125356540198966) (lf 14161207443) (lf 14161207443)) (lf 26941055115281) (lf 16040845519) (lf 3293443)) (node (node (lf 88520954929301) (lf 16644882534) (lf 88520954929301) (lf 88520954929301)) (lf 106115288719513) (lf 16980386011) (lf 3375425)) (node (lf 106113677893785) (lf 69823350956091) (lf 61029808136231) (lf 9663922192))) (node (node (node (lf 110511187370117) (lf 14362632278) (lf 110511187370117) (lf 110511187370117)) (lf 1532077) (lf 5436416009) (lf 16577781943)) (node (node (lf 12147925139) (lf 16644571200) (lf 12147925139) (lf 12147925139)) (lf 12953460905) (lf 123709085556937) (lf 3277077)) (node (lf 10404369013426501156891) (lf 9150449853405433594024) (lf 1826911) (lf 3277139)) (node (lf 1351843) (lf 140200686117051) (lf 1941739) (lf 92369177608216))))) (node (node (node (node (node (lf 1204357) (lf 13087473688) (lf 1204357) (lf 1204357)) (lf 29140078370853) (lf 140200551833775) (lf 68726792429645)) (node (node (lf 110512261243017) (lf 15436374118) (lf 110512261243017) (lf 110512261243017)) (lf 1532067) (lf 936859236700815496) (lf 16712122552)) (node (node (lf 10268876933) (lf 14362001475) (lf 10268876933) (lf 10268876933)) (lf 3691421747) (lf 123709085524113) (lf 3473689)) (node (lf 119859250954395) (lf 94905178124558541550665754) (lf 69825498701911) (lf 3539287))) (node (node (node (lf 11074084997) (lf 100066027552796) (lf 11074084997) (lf 11074084997)) (lf 8412526037914533249156) (lf 7121298999747529801888) (lf 13503584176538449985582)) (node (node (lf 918828892453707908) (lf 125355600674856) (lf 918828892453707908) (lf 918828892453707908)) (lf 12684992653) (lf 1925339) (lf 208915598884972)) (node (node (lf 30238650327059) (lf 123158724870216) (lf 30238650327059) (lf 30238650327059)) (lf 103915996995749) (lf 1761367) (lf 3309861)) (node (lf 86440483642843358226989070) (lf 68723839311925) (lf 140202699579599) (lf 3211631))) (node (node (node (lf 13355835527) (lf 12080021534) (lf 13355835527) (lf 13355835527)) (lf 127005875364007) (lf 125907840344261) (lf 130857723101360)) (node (node (lf 7674638256168252850312) (lf 12080472116) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11745419407) (lf 6376005711) (lf 1148555360443678910)) (node (node (lf 819738705199775878) (lf 15772418144) (lf 819738705199775878) (lf 819738705199775878)) (lf 7010591510958326464662) (lf 6376087635) (lf 3359031)) (node (lf 18143888220177) (lf 139101174472885) (lf 1876069) (lf 3441021))) (node (node (node (lf 79791760605864921497911300) (lf 12080021539) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 6789194545579406164104) (lf 113812943986823) (lf 1859763)) (node (node (lf 29139004465171) (lf 138550679928886) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783081) (lf 53331750412361) (lf 3514795)) (node (node (lf 720660063086346376) (lf 16912449643) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115288703145) (lf 1843405) (lf 3547567)) (node (lf 106113677861009) (lf 69823350956079) (lf 1071983720075411622) (lf 13087408144)))) (node (node (node (node (lf 1335431) (lf 125354526933016) (lf 1335431) (lf 1335431)) (lf 55528894275589) (lf 1581121) (lf 16980484325)) (node (node (lf 15944059559941) (lf 16912449571) (lf 15944059559941) (lf 15944059559941)) (lf 4094042157) (lf 114362699776136) (lf 8389615707)) (node (node (lf 12147925125) (lf 15301640259) (lf 12147925125) (lf 12147925125)) (lf 3691405331) (lf 1728595) (lf 3244315)) (node (lf 33537050976269) (lf 16845889723) (lf 69825498701855) (lf 3318163))) (node (node (node (lf 13221798021) (lf 109961632350236) (lf 13221798021) (lf 13221798021)) (lf 30239321546759) (lf 869299194036617376) (lf 17114718415)) (node (node (lf 113809185431687) (lf 16644374568) (lf 113809185431687) (lf 113809185431687)) (lf 3288719399) (lf 5436448781) (lf 208915598770236)) (node (node (lf 47830836371463) (lf 138551887888456) (lf 47830836371463) (lf 47830836371463)) (lf 828761849185206420) (lf 1540282755446259734) (lf 3195179)) (node (lf 86441664369572064459407374) (lf 33538661785629) (lf 193520556818512) (lf 3342703))) (node (node (node (lf 7305658333200028598407) (lf 1597470) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8486285992611741450374) (lf 15369609413) (lf 1007667)) (node (node (lf 5570207763) (lf 139650057355316) (lf 5570207763) (lf 5570207763)) (lf 16040452239) (lf 14027448519) (lf 9408965512754617893054)) (node (node (lf 18143619768341) (lf 126459138850916) (lf 18143619768341) (lf 18143619768341)) (lf 9076653869361651826838) (lf 1794259) (lf 3506487)) (node (lf 53328528777233) (lf 103915996946589) (lf 129757741858980) (lf 3383707))) (node (node (node (lf 92919001325703) (lf 12885426211) (lf 92919001325703) (lf 92919001325703)) (lf 828759099802173576) (lf 127008023109831) (lf 16712130791)) (node (node (lf 29139004465157) (lf 109964048269376) (lf 29139004465157) (lf 29139004465157)) (lf 11879702673) (lf 53331750363153) (lf 3244301)) (node (node (lf 828750302635262088) (lf 16913465468) (lf 828750302635262088) (lf 828750302635262088)) (lf 136901614280873) (lf 15101173917) (lf 3195211)) (node (lf 864779649611399312) (lf 34638307647519) (lf 6913040457) (lf 126453501706256)))) (node (node (node (node (lf 873787397950718084) (lf 16644243480) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692598437) (lf 11806208975238779502624) (lf 16980484269)) (node (node (lf 86321394720901) (lf 98967321215016) (lf 86321394720901) (lf 86321394720901)) (lf 7315365933) (lf 1695949) (lf 17114833147)) (node (node (lf 30238247673875) (lf 1925187) (lf 30238247673875) (lf 30238247673875)) (lf 12550856883) (lf 1761491) (lf 3490077)) (node (lf 12684894365) (lf 1548349) (lf 69825364418591) (lf 3490145))) (node (node (node (lf 2617434119) (lf 126454307012636) (lf 2617434119) (lf 2617434119)) (lf 88859811084653856798556166) (lf 680003) (lf 140203773452463)) (node (node (lf 44532435656713) (lf 105565196386356) (lf 44532435656713) (lf 44532435656713)) (lf 4228243495) (lf 15906513101) (lf 1720444884832075870)) (node (node (lf 84023517546408279781031942) (lf 126458199326806) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1396149973036711974) (lf 122609976533143) (lf 3326251)) (node (lf 35736342749213) (lf 95509714830349899919622172) (lf 1585320401457250336) (lf 3506547))) (node (node (node (lf 40133852209159) (lf 15301640222) (lf 40133852209159) (lf 40133852209159)) (lf 26940786663461) (lf 47834058006599) (lf 2056439)) (node (node (lf 12013707411) (lf 109963377180726) (lf 12013707411) (lf 12013707411)) (lf 26941189333009) (lf 14966972615) (lf 3227907)) (node (node (lf 1261021641035644936) (lf 139653278580836) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 101717107974297) (lf 16846151899) (lf 3211583)) (node (lf 53330676293657) (lf 1564735) (lf 1892455) (lf 3539327))) (node (node (node (lf 92918464454789) (lf 13422362659) (lf 92918464454789) (lf 92918464454789)) (lf 10994736881380318609442) (lf 8486430125394151096454) (lf 17114783959)) (node (node (lf 99516071190675) (lf 126456722931776) (lf 99516071190675) (lf 99516071190675)) (lf 12953460909) (lf 15101206735) (lf 3522833)) (node (lf 50029859676187) (lf 136902151184537) (lf 2072733) (lf 3342667)) (node (lf 319523) (lf 96111964126363120197550110) (lf 893035) (lf 10200793112)))) (node (node (node (node (lf 1409392645) (lf 10469269532) (lf 1409392645) (lf 1409392645)) (lf 125906229502117) (lf 106115691389105) (lf 1957999)) (node (node (lf 112710479126669) (lf 13087604776) (lf 112710479126669) (lf 112710479126669)) (lf 15906250925) (lf 1695939) (lf 17114816699)) (node (node (lf 47830836387863) (lf 16913031292) (lf 47830836387863) (lf 47830836387863)) (lf 1387141674136125460) (lf 14430134419) (lf 3490079)) (node (lf 52228882915351) (lf 68723570860085) (lf 123710025162959) (lf 3359079))) (node (node (node (lf 11208302727) (lf 139648446742556) (lf 11208302727) (lf 11208302727)) (lf 100616656707719) (lf 1728707) (lf 15906513073)) (node (node (lf 97317584773257) (lf 117659824472116) (lf 97317584773257) (lf 97317584773257)) (lf 11879702695) (lf 1941709) (lf 14093884496544365527102)) (node (node (lf 118207768879239) (lf 139652339056726) (lf 118207768879239) (lf 118207768879239)) (lf 11437260579116744491030) (lf 1108003719927611542) (lf 3391797)) (node (lf 53328528793625) (lf 103916399665309) (lf 1859683) (lf 3219847))) (node (node (node (lf 22541666230281) (lf 16912449566) (lf 22541666230281) (lf 22541666230281)) (lf 101716705222823) (lf 56630687883271) (lf 2056419)) (node (node (lf 7748434236364146507923) (lf 126456051843126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416605713) (lf 14966972559) (lf 3326211)) (node (node (lf 88520954929289) (lf 138553901154406) (lf 88520954929289) (lf 88520954929289)) (lf 136902151184567) (lf 15101288605) (lf 3408193)) (node (lf 123705863938201) (lf 35738356211759) (lf 13208364209366475784230) (lf 10939924496))) (node (node (node (lf 110512261111941) (lf 15033720928) (lf 110512261111941) (lf 110512261111941)) (lf 1925293) (lf 12101424440460528091144) (lf 16577650871)) (node (node (lf 86321931657349) (lf 138551351017536) (lf 86321931657349) (lf 86321931657349)) (lf 11879653521) (lf 14027432137) (lf 3277079)) (node (lf 10404369013426366930962) (lf 9150418326558640242840) (lf 53332690034775) (lf 3359063)) (node (lf 1368227) (lf 106115691372719) (lf 1958123) (lf 98966247473176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6dc4bac3e10829 0x25e622c852892ef 0xd1e1a3865d069d 0xd3e38287bb0f29) (w 0xc441a5497b8b66 0x25fe34686ba92fb 0x100c144498187e6 0x193435d43fd87fa)) (q (w 0x1e763e2879c9307 0x1c04375877f0a5d 0x16244c3c159130b 0x262e2c4852e9313) (w 0x14e24c6c3690659 0x1dfa4c7c6770b4e 0x1f3c3a349918f9e 0xce44cac7011327))) (q (q (w 0x26024cbc30702aa 0x1f143e149818b1e 0x1a9c4cdc7931333 0x181c4cfc5b3133b) (w 0xfc411683369343 0x1c8c398821104ee 0x1b4436b86d30db2 0x199c2f247238006)) (q (w 0x2bc06149a38cba 0x1b12057c4a9014e 0x1c024d2c65b0cc2 0xce24d3c52b1322) (w 0x1d3c4d4c6bb0c9e 0x1e1437286e70fa6 0xb8445749ab8f06 0x26b6034806f0fe2)))) (q (q (q (w 0xce24d7c6530a55 0x14f24d8c131060e 0x1f3c3e649b38cee 0x1aec4dbc7c1136b) (w 0x26e634685970d56 0x14ee29d865b0a81 0x14922a0c59f08c6 0x26f608789bb8896)) (q (w 0xe944dfc0eb063d 0x47c4c549c18ca6 0x23f41bc889a9387 0x1c4e3e28712938b) (w 0x271e3a087bb0e29 0x27124e4c7c50ebd 0xdd434449cb86ee 0x273e3df876e939b))) (q (q (w 0x27144e58373115d 0x272e3e78790938b 0x274e2db89d18f9a 0x1ece37587b30ca9) (w 0xdb61b68371115d 0x13a3a0c7bb0e81 0x264c39e49d588d6 0x112430785cc93af)) (q (w 0x1dfe4e5877e93b3 0x1e643cb49cb8a52 0x1cfa4edc7630f2f 0x1e4c2da49dd9392) (w 0x2786234853e93bf 0x1ff44018375102d 0x193435b49e3938a 0x225c1bc88ca93cb))))) (q (q (q (q (w 0x1a5c359436d86da 0x27a61f186ba93cf 0x1d724f5c36f0d11 0x1efc38649ed8f9e) (w 0x27be4c9875c8e1b 0xcb24f8c1091049 0xbc414449f38cba 0x19b4338893e93eb)) (q (w 0x27e6339868693ef 0x1c5a4fdc1091195 0x1e3c3ba47178dce 0x27f613b84950e6a) (w 0xcb24ffc6710d09 0x5a500c0fd062a 0x11ac00b4a0381fa 0x9dc3708736940b))) (q (q (w 0x281e33c834a8e6f 0x27c2504c9830a51 0x12cc24649f18206 0xa6c14444b38916) (w 0x28363e2873e9417 0x246e446891b002d 0xa22507c7990e85 0x27b43e64a11880a)) (q (w 0x2812509c41913db 0x77c0b34a05887a 0x1e7e3e7879e942b 0x1902349c6930d75) (w 0x19a41a64a178c1e 0x1cd413b4a198cb6 0x286e33686848e6b 0x12a250ec4bd0c81)))) (q (q (q (w 0x16f426b854d0976 0x28864c1852a943f 0x288e0ee810102dd 0x213e421884f002d) (w 0x190a512c67f0699 0xbf41374a27854a 0x7741e684309453 0x28b64f784149457)) (q (w 0x28be37587470675 0x1aac3e3c7410f8d 0x280a519c3251463 0x15443354a03821e) (w 0x28de041816c946b 0x1f0251cc5170a79 0xf8c35583371326 0xd644004a3b8d1a))) (q (q (w 0xdc445a4a3d8ffe 0xcda51eca3d06ca 0x1d7420a4a3f87c6 0xf8c51683369483) (w 0x27264e487c29487 0x3fc0b74a45882a 0x14c43748786948f 0x11242e84a498ea2)) (q (w 0x2936350866a9497 0x293e22284ff091d 0x1e9a528c1c50fed 0x273e3128495139e) (w 0x1b9c3e987851411 0xcdc3a5874f0dca 0x1e0a372c3e30b0e 0x1e0e3e986e78f76)))))) (q (q (q (q (q (w 0x193c32989e90a52 0x1daa372c5870dca 0x1a5c362476b8f76 0x1f4c3dd874a9413) (w 0x294e35d83370e97 0x1b5a031c0630fb1 0x1f6600187310f72 0x29561e083d10511)) (q (w 0x1aaa4cec99d0b5d 0x1aaa52bc6e30f86 0x296e2dc8a599336 0xcba52ec3070639) (w 0x161c2944a5f8622 0x186e30d85cc94c3 0x1aea531c307066d 0x1b8436f4a6593a2))) (q (q (w 0x1b8618a80de8dbf 0x1d3c3c2c7990f09 0x29a618b828894cf 0x1aaa535c3e314c5) (w 0xfcc5294a6d8d1a 0x16e2537c68d0b1e 0xfec2154a719336 0x29d63e086aa94e7)) (q (w 0x29de2d989db0829 0x1aaa4e5c9cb0b65 0x277420a4a79948a 0x12a253ec31f14f7) (w 0x192432184cf0c32 0x29642d94a7f887a 0x192414f864094b3 0x2a0e3bf85b29503)))) (q (q (q (w 0x14ba542c66f0d01 0x2a0430e4a8794ce 0x97c1254a898c82 0x1a7c144425f857e) (w 0x2a364e486a89517 0xcea547c3a70836 0xc1c2978a9194ce 0x47c4c44a93824a)) (q (w 0x1c2e374870a9313 0xa54ac6050c85 0x10a236bc6d90dae 0x56a36cc2c5057e) (w 0x13943204a9792f6 0x192425b861c9533 0x17c0ac4a9b8c86 0x293628e8a4c953b))) (q (q (w 0xd2a54fc6050c89 0x29a60ff824714d2 0x1d42550c3110655 0x1ba43a247518dd2) (w 0x1d163ec82768dd3 0x1252398c73104ed 0xee414447718ee2 0xf3c1df82888fb3)) (q (w 0x2a8e4e486ae879f 0x2a9639f87c50e05 0x27a2553c2a10659 0x1f3451f8aa98c9e) (w 0x16dc3c886eb0e8e 0xd3c2dc46eb83ae 0xcf23e6c15b0e8f 0x72c4144aab823a))))) (q (q (q (q (w 0x193c35d4aad83ae 0x2ac64ca8158955f 0x1b4636986d10005 0x14b2369c3f31555) (w 0x2a4609283071522 0x2a2a559c1130a5d 0x6fc4c44a8b8c06 0x1c163dd87049313)) (q (w 0xc5c1ca47bb8ec2 0x2ad61f0833c872b 0x97a55bc6970d8d 0x47c424425f83fe) (w 0x2aee55283209573 0x1740ad4abd82b6 0x2b06183833a957f 0x1a1a561c05102b1))) (q (q (w 0x19bc3434ac586b2 0x2b2622885d0958f 0x1912565c6530a59 0x1eec0ac45cb8b96) (w 0x2b3e0328acd8836 0x29e2568c06502b1 0x56a569c68d07c6 0x4745174ad581da)) (q (w 0x28b65168a6295af 0x1aaa56cc09d0189 0x2b7618f8adb8c9e 0x1b8e371873f0f86) (w 0xc7a39fc3a71459 0x16da3e1c709141e 0x1a1a507c52f0efe 0x161c4594a2d86be)))) (q (q (q (w 0xc643354adf9146 0x1d0c56e4ae18a36 0xddc3434add8f92 0x2b961bc868895c7) (w 0xc72573c3e114c5 0x6e452c4a7b94f6 0xe443354ae98766 0x13ac2d743918726)) (q (w 0x2bae043816e8727 0x14b2576c2e10835 0x1a1a533c33f14ce 0xf0c3ec4aef86e2) (w 0x2bc615083d28fb3 0xcf2579c9d7063d 0x20fa57ac41913de 0x145c2924af78ad6))) (q (q (w 0xeb40e4841a95f3 0x165c1f486ba95f7 0x192425b864295fb 0x4745588aaa95ff) (w 0x2c0e16380b49603 0x2c1622c85970a5d 0x10bc21582eb0fb1 0x10c417a83fc960f)) (q (w 0xa6c1954b098856 0x2c2e14f86b30cc6 0x2c360ba817713f9 0x2c3e13c827d0815) (w 0x52600380050291 0x14e2588c6370511 0x166c29c4b138b3e 0x147c29f4b158a3a))))))) (q (q (q (q (q (q (w 0x14fa58bc67f0286 0x50c48d4b198a2e 0x10c414d83329637 0x19402f87e8963b) (w 0xeec1e48288963f 0xc4c112832a8777 0x7942184b2184fa 0x12c026834c9647)) (q (w 0x188431189fc964b 0x280e21e8a02964f 0xcba594c5c30bc9 0x2cae082816f004e) (w 0xeea596c2ed085d 0x2cbe217843107fe 0xbb414483bb14e5 0xcba539cb2f05ee))) (q (q (w 0x1ec43d04b2f8212 0x2cc627b85bc8f43 0x2cce27b859f0b79 0x1d12523c07d148d) (w 0x5d40b980a90156 0x2a60da81ab035a 0x5a20b9c4550bd9 0x14920bac16d004a)) (q (w 0xe2457841b58052 0xa22578c32f065a 0x10c41fd83ff05ee 0x91c1a44b358856) (w 0x2ce61fd8288966f 0x2cee33c84010691 0xb141a280490495 0x2cfe30786b2967b)))) (q (q (q (w 0x17a2505c2c11415 0x4242924b418082 0x2d163e886b89687 0x19d42f6865f0d8d) (w 0x2d26333832e968f 0x1b1a5a5c5171685 0x14143244b4d8586 0x1b7e36f8002969f)) (q (w 0x17925a8c23112b9 0xbb43ec4b538cea 0x2d5e124834c96ab 0x10c421783ff0fb1) (w 0x2d6e1c4840a96b3 0x28425aec3e91371 0x8841974a11880e 0x25f4162834c96bf))) (q (q (w 0x19f459b4b618622 0x25f45b08b5a966f 0x2a9e553832e96b7 0x52a5b1c5a11365) (w 0x14c25b2c007000a 0x1d925b3c7d50f0a 0x1f5c20b87658ece 0x2dae508897c96d3)) (q (w 0xcb25b6c50b0191 0x2daa5adc31116b6 0x19e44be4b6b8cf2 0x2a2c363497d8802) (w 0x1494224822496df 0x14142464b71865e 0x7f41008b2e96e7 0x184422385cc96eb))))) (q (q (q (q (w 0xf2c1de828896ef 0x9e414183d496f3 0x2df633186c696f7 0x2bf25bfc5c30bc5) (w 0x2da61f4868d16d2 0x1ae2390c7670e41 0x11b45b94b818d1a 0x2e163468afc9707)) (q (w 0x2e1e47383ad104d 0x1b3436486311515 0x257c1d688369713 0x24bc1d6882e9717) (w 0xce41eb86c8971b 0x284a5c7c64f0d16 0x2cd2509cb8507d2 0x10c25aacb5916aa))) (q (q (w 0x1b325acc3c305ee 0x52a365c6cb0cae 0x25fa366c311062a 0x1145814b918b2e) (w 0x2c0e0ff8b3c808b 0x932128c1ff04a1 0x180c351424d83fe 0x18e62ff86388c07)) (q (w 0x11da23cc43d08f1 0x11042e24477887a 0x11d621e84748b8b 0x92a229c43b08a5) (w 0x7fc129424b83fe 0x93e0ff824e84a7 0x89230ec5fd0c39 0x7f4111422583fa)))) (q (q (q (w 0x89e0fe82268447 0x1a02114c1fd0451 0x19cc56246a38ce2 0x25f61a9897c958b) (w 0x1832505c1fd1415 0x7dc11b460d8bee 0x145621b8514846f 0x189a230c43508c1)) (q (w 0x17e431246278bf2 0x8460fa82108c4b 0x27e2511c3691445 0x47c5824b3d86c6) (w 0x2e4e0988ab4960b 0x287a585c3d11615 0x19f45344a1f8876 0x29fe13f8a7e94d3))) (q (q (w 0x2c9a590c2871641 0x440574b278bf2 0x1c8e0fa8722815f 0xa36ec6dd0005) (w 0x1b6c00146d58daa 0x34e37c80d28007 0x9da36dc72d04ed 0x1ccc13b46f98e5e)) (q (w 0xe1e3a9838684ef 0x1252396c76d0929 0x1dcc24a472f8ede 0x1d4e3ba84948e67) (w 0x145224ac7770929 0x1e242a545158efa 0x1dbe3c5854a8edb 0x19522a5c78d0a95)))))) (q (q (q (q (q (w 0x1edc32a47738f6a 0x1c6e3e7871a8cab 0x1db2069c7cf01a5 0x1f141c3476d8f9e) (w 0x1dbe3e2876e870f 0x1bd23b9c7c50ee5 0x1e6438446f58f62 0x1c7e3cc871e8e13)) (q (w 0x1c622a5c7990a95 0x1d9c37b47198ece 0x1b6e3de86da8def 0x1b52396c7bd0e59) (w 0x1efc37c46d58f7e 0x1cbe3df872e8df3 0xa392c7b90e49 0x1eac13b40038f56))) (q (q (w 0x1cce3d5873284ef 0x1c42378c78f0de1 0x1e3c36e47118f1e 0x1d4e3c787528dbb) (w 0x5a379c75b0de5 0x10fc00b449f893e 0x10ee21d8016887f 0x5a219c433002d)) (q (w 0x110400b443d887a 0x126624c80168883 0x5a252c4a5002d 0x244400b475b913e) (w 0x1dd648280168ecf 0x5a3bbc8ed002d 0x248c00b477d923e 0x1e2e48480168f13)))) (q (q (q (w 0x5a3c6c8d5002d 0x201c00b478f922a 0x1eae48680168f33 0x5a3d8c8bb002d) (w 0x20b400b47b58fce 0x5600a84a8802f 0x12a23dbc8750951 0x44254400b8016)) (q (w 0x12a644487b68023 0x10ca2e2c2030b89 0x80c220443390e6 0x1d6e432875a8883) (w 0x1dd23b3c8830ecd 0x21c43bb477590f2 0x1df6448877c8eef 0x1e2a3c4c8950f11))) (q (q (w 0x21b43c6478b90fa 0x1e3e443878e8f1b 0x1eaa3ccc7fb0f31 0x21a43d847ab90fe) (w 0x1ed63ef87b48f63 0xd1a00bc821002d 0x1405747b794d2 0x26c44f78410815f)) (q (w 0x1c45c147b987c2 0xe941d3883c8f7b 0xc2c18487448f7f 0xc9418f82090e8b) (w 0x1f3e224848e8f8b 0x9c11247df8a0a 0x246a3f3c32f154e 0x25940058011002a))))) (q (q (q (q (w 0x4f409c891a900f 0xf8409883389043 0x219633e85e8905b 0x21d63eb87510671) (w 0x21fe30885010c81 0xcb2444c3f31361 0x198c34f8aa707a6 0x22ee18a832e913f)) (q (w 0x284450348d58436 0x144c22d86d691db 0x23a2482c52b0a5e 0xcba484c3e907c2) (w 0xeb4412490d8432 0xe943dc4825874e 0xc1c57989b08f73 0x10ba48ac3e11223))) (q (q (w 0xbd459c491f8806 0x248e218842b05d6 0x322534c3ff085d 0xb2c0604b3989ca) (w 0xac1954b958582 0x2c865908313172f 0xcb25ccc6970d91 0xa22590c3131642)) (q (w 0x1b5a5cdc2f505d6 0x16043494117822e 0x2e76074815a8d27 0x1bfa5cfc5830b65) (w 0x16ca09bc1370006 0xc3c19c4ba193a2 0x2e9633b8b989747 0x201a5d3c3531541)))) (q (q (q (w 0x2e9426e8ba98b4a 0xce25d2c677156e 0xc37e4bab8ca6 0x2eb623384868dfb) (w 0x14fc2be81131351 0x12ec4034baf8a72 0x279c25f8ba49763 0x2ece231898e974b)) (q (w 0x279c25f8561100d 0x2ede07186dc976b 0x2c00880150eed 0x2eee117833a9773) (w 0x25b400580110f11 0x25c03c80c8977b 0x2f061a9834a977f 0xce208bc121022d))) (q (q (w 0x163c42e4bc3823a 0x2f1e4da8700978b 0x1e443a889b51351 0x1aa44b34bc98f36) (w 0x1d624b3c5f70bf6 0xfe61c183f904ee 0x1aaa3acc5fb0d4d 0xe861d08bcb8d22)) (q (w 0x201a5e6cbc512e1 0x145c5d985630aea 0x2c6e0a28b1a979f 0x1cb6278872d0ef1) (w 0x2f4618883530659 0xcf25e9c1131471 0x1d625eac2b1055e 0xa3c35747598bee)))))))) (q (q (q (q (q (q (q (w 0x2f5e1ce8bca851f 0x1922079c6fd01e5 0x124427846fd8c52 0x18a436544918926) (w 0x18a423485e28927 0x16dc26486b697b3 0xc445e04bdb8b16 0x2f76017843a9783)) (q (w 0x2f7e1ce83db0829 0x69e15882b3034d 0x2c00a80110ecd 0xa3e148828e8567) (w 0x27825f0c6290d9d 0x1c240aa4be38a2e 0x2f9e33f8bc097cb 0x17aa5f4c10f0ef9))) (q (q (w 0x1aea5f5c6770c52 0x7f45ee4bed87ae 0x2ee647d8bb897bb 0x10625f7c7a90c49) (w 0x1bcc3bd4bf187ca 0x13c6257809309e2 0x15ea379c11d0675 0x28223bdc5250976)) (q (w 0x185c4f34bf38c5e 0xa221e8c3d117eb 0x5421e4bf79642 0x1d4c3d2860c97f3) (w 0x1ebe3d786248f4b 0x44c2d9834f02b1 0x145c29c853f0afa 0x18a42f2425984b2)))) (q (q (q (w 0x2ff63188a5497f7 0x2ffe16a82db0e69 0x300631682470bc9 0x300e3ae89b50d75) (w 0x18a42a186650bc5 0x140c3224c0588d2 0x18a436785a5100e 0x130c28b866b0b8a)) (q (w 0xf5c302860713fa 0x1054357868b0d1e 0x19fc48c896514b2 0x1d944b888e50622) (w 0xb843f882d30f36 0x1e4c4cc8bd705aa 0x222c4b189530b66 0x2f3c41d4c0785b6))) (q (q (w 0x197c3674bcf875a 0x2fac60285e31606 0x2c0e234867b0c52 0x301612a857d179a) (w 0x301a604c3ad1075 0x106a603c971179e 0x1d944b88c07179e 0x1fc25e7c5b30f36)) (q (w 0xb4c170864b0a12 0x302e1f4885c980f 0x1a9c3028c070832 0x1d944cc8bcf0d1a) (w 0x30142d9879b0f26 0x24b42f8895d11fa 0xcf25e7c9530bea 0x1e6c1f0811d0ea2))))) (q (q (q (q (w 0x8ac2be85b310ba 0x2fae2348beb1606 0x24b4234867b04b1 0x9662f8895d0bea) (w 0x16e430f86051531 0x26643cb86b90d4e 0x1d743af8763136a 0x96420c4a998d1a)) (q (w 0x2fac4b883e31532 0x17d44ae892d179e 0x254c49d82550be2 0x2c6c29e425991fa) (w 0x2a9c5b84a998cfe 0x2dc64de831501fa 0x11ac29c86771799 0x2a641c08b711236))) (q (q (w 0x145c4de888d0afa 0x11ac0a2853e979b 0x118c5d84bcf8cfe 0x37c58b85250ab2) (w 0x2f3c48d814301fa 0x145c4de83111532 0xf425988068ab3 0x2ecc29c853f0b4a)) (q (w 0x12ce23585170cee 0x150a54cc7650829 0x2ff45d24bb18a2e 0x22341e88a11156e) (w 0x2e9633f896f12ca 0xe6c5f5cc030829 0x2fde52a8bf697fb 0x201c30a84b50c8d)))) (q (q (q (w 0x1b1c2d285a70582 0xf445fb86311412 0x259444686770d2e 0x1d8420a4bf792de) (w 0x17d44964c038e0a 0x2fda603c953180b 0x1af25d2cba50702 0x15644724bf7936a)) (q (w 0x3036603893b0ab3 0x2f3612a814d1799 0x193c33d8b51147d 0x1d444da89e9175e) (w 0x11ac2d9879b0f22 0x145c5b889bd1236 0x2f341f1888d04aa 0x301c60683350702))) (q (q (w 0x24ec12c8ba512e2 0x96647e814d04aa 0x264c4da8aa90671 0x2d461fe8b889553) (w 0xbdc17683fd16dd 0xf140868bd096df 0x2ebe2b98806974b 0x2572558cab10679)) (q (w 0x2c0e5818bcd8be2 0x15f449d825512e2 0x2f466038953178a 0x2bfa581c2551605) (w 0x30363148b6f0c52 0x16942d38807179a 0x22344b886771606 0x96449d895312ca)))))) (q (q (q (q (q (w 0x187c35b4259980e 0x26543694b038c92 0x10a2607c11d02b2 0x1232608c39707ae) (w 0x14242f8895d08d2 0x304e028805f0fe2 0x305649d8c0712a6 0x17ac327861f0d7d)) (q (w 0x264c4da822b0672 0x217438083f3181e 0x145c29f811302b2 0x201a60bc4690cf6) (w 0x217260cc4f509fe 0x305c4ae8231181e 0x301c5e88559182a 0x260212cc2591276))) (q (q (w 0x2f4636985598e96 0x964607c1bf10b9 0x149425d845284b3 0x305e00380fd182b) (w 0x1aca522ca4514d9 0x2e844bf469b8d36 0x295430b86b29743 0x1a3452c4c1b8512)) (q (w 0x2f7260fc58f183b 0x197c2f24c218022 0x29e61d68a789847 0x1d4a546ca8d0829) (w 0xcf2612c58b0b02 0x16043b84995932a 0x545de4c278b16 0x2fdc3c84bbd92da)))) (q (q (q (w 0x30a63eb86bc97ef 0x16ca580c3e11601 0x1c240a84c2b93b6 0x1b3a617c74f185b) (w 0xbb41444c3189b2 0x7f41954c3385ee 0x2b5c3804c358402 0xf461e883fc95af)) (q (w 0x10c261bc663065d 0xd3c2db4c3983c2 0x43408780169877 0x30fe346899c987b) (w 0x2fe2620c3010861 0xce25fcc46308d6 0x193c621c75d1326 0xeb453c8415188b))) (q (q (w 0x312628b89bc988f 0x106a551caa30835 0x3f461e49c99392 0x2aa61f18aa8987b) (w 0x216203cc0790919 0x17c447b4c4b8be2 0x1712627c8f5189b 0xa424245c58c02)) (q (w 0x8c457a4c51891a 0x314e07e852495eb 0x9625cbcb970659 0x15443014c558d46) (w 0x315e28f843e8c07 0x27462d989d10d6d 0x1ada62cc36b0d0d 0x18bc5444c5b8d1a))))) (q (q (q (q (w 0x317e31886c698bb 0x318608683cf0659 0x24da631c66d0d01 0x1a043378c658be2) (w 0x315412c8c67926a 0x315608e885284b3 0xce216cc2d917e1 0x29e25f8c11d07c2)) (q (w 0x4741f08977188a 0xf7c1198336988b 0x31ae11a833a98d3 0x1cd439886dd022e) (w 0x31be16f841a98db 0x14e2638c58d0b6d 0x19dc5ec4c738b4a 0x2ad608e8ab497b3))) (q (q (w 0x11d263ac3a70d51 0x14de02584d70a6e 0x16da63bc4490449 0x31ee0ea8c7989de) (w 0x3140638023014d 0x31f627685b48047 0x1f4263fc10702dd 0x10c05a4c818ee6)) (q (w 0x135c23c404389be 0x321629184869907 0x2c761fe83c31639 0x29a2643c679156d) (w 0x2cd41de8b791866 0x2d5e33e8b5694d3 0xa4644c6691685 0x5040b44c8b9656)))) (q (q (q (w 0x323e2678474991b 0x324633a862916dd 0x2d02649c04108ed 0x18443254b41807e) (w 0x266e4cd85b4992b 0x14aa64bc64d0a55 0x279a64cc5b30efe 0x18c45bc84290c7a)) (q (w 0x1a34574463d956e 0x295c3e84ae98b1e 0x326e1d9897f0d1a 0x5ba64ec64d14b1) (w 0x286429f4c9f80ea 0x1c421f4a198282 0x328e26b84769943 0x10aa652c53f0a7a))) (q (q (w 0x5ba653cb5907fa 0x3262654c169007a 0x32b652c8cab8c9a 0x1aba63bc44b18ed) (w 0x2a9c1124a7194e2 0x184c10f85ce995f 0x32ce2e185ce9963 0x14ba65ac5c30b99)) (q (w 0x1241274cb788b2 0x299653285b29973 0x10a265dc6b30d16 0xafc1274cbd853e) (w 0x3306282864a997f 0x3262661c1451631 0x106a662c57f0a22 0x331e1d5828f851e))))))) (q (q (q (q (q (q (w 0x14b2664c5050b79 0x170c3354ccb824a 0x333e0e585b8999b 0x18413782fb0fc9) (w 0xc545ee4cd180a2 0x552669c333065a 0x75c0aa4cd581d6 0x161c1f189aa99af)) (q (w 0x2e142cb8b6699b3 0x2d9e21b84350262 0x326266dc6310d95 0x4c466ec5890372) (w 0x2f8633a8be099bf 0x1b12670c4650bc5 0x29d2671c6750c52 0x10dc18383a70f66))) (q (q (w 0x168c36547b38872 0x10ca672c62f14eb 0x13dc219c0150016 0x33a633d853e99cf) (w 0x2782675c2a50445 0x140467349e18cf6 0x33b6224852499cf 0x292a677c3cb0d65)) (q (w 0x11242ea4cf18b86 0x33d65f8884c99e7 0x49453085871355 0x16f267bc437086a) (w 0xddc3444cf989f2 0x14f426b853e99f7 0x33fe5e485b299fb 0x34060eb83e1023a)))) (q (q (q (w 0x642681cc631241 0x2f0a4e3c31f138e 0x12ec2924bc3860e 0x341e62184149a0b) (w 0x339a684c2e10831 0x1a344f44ce7922e 0x32063468c8113d3 0x14c2685c3ad15a5)) (q (w 0x2a144894d0d824a 0x10dc21a8d0c9a1f 0x34461f98bc29a1b 0x344e3408671120d) (w 0x195268ac36b0d11 0x1a3421c8437060e 0x345e28b85388cab 0x346629c804b0a79))) (q (q (w 0x22e268dc4710a75 0x145c68c4d1d86d6 0x1c7c3a74d1f8ce2 0x2fc41f081ab1a43) (w 0x183c2e74d23823a 0x349e024853e9a4b 0x562694c65b0d01 0x34744754d2b80c2)) (q (w 0x33dc3c283e30caa 0x195621b84351996 0x201444e82311521 0xdac1bb83751172) (w 0x243a68ec437086a 0xde444e85f113b2 0x23ac1f18cf7100a 0x196433689211a3a))))) (q (q (q (q (w 0x332a487c6890d02 0x27a24ecc437086a 0xc1c18f4cf78b0e 0x1bc1b9826e9a3b) (w 0x34be23e8a0e9a5b 0xce2698c1bf0b65 0x21320d5c1ab1a42 0x10525b3c91d16ce)) (q (w 0x6f420a4d218392 0x339a69ac3e11a67 0x147c06f4ce78022 0x34de09d80f7062a) (w 0x1a6a219c0110865 0x245c673469b8c1e 0x245c2194ce789ee 0x245e16086468867))) (q (q (w 0x33b268dc13f1a35 0x167c2194d398a36 0x134c3654d3b8b36 0x1a343d94d3d89a2) (w 0x4c452488888f67 0x19ec23485ea9113 0x34fe3388aee9493 0xdea6a0c1eb0b79)) (q (w 0xce26a1c1df03ca 0x351e1838d4587c6 0x22244264d49824a 0x10d42ce88899242) (w 0x22226a5c57d086e 0x10d46a584330b46 0x34ec483857d086e 0xcf41f18d028867)))) (q (q (q (w 0x49468687870ea2 0x227440288eb0462 0x22e41b7837106d6 0x15f469d89070866) (w 0x241c2b48b668867 0x23ac63186a31242 0x474617488986d6 0x2134075805f0de6)) (q (w 0x8c40f6882b0fca 0x6c444e837b1a86 0x201446988b9060e 0x24743d989208fcb) (w 0x1ece475856918c6 0x22e448c87e506ea 0xddc3d947e591a6 0x234c45c89190fca))) (q (q (w 0x244c21985bd1112 0x234c48c8567150a 0x3462219c9190d12 0x156c67347b38a3a) (w 0x10ce21985010866 0x30a23f2c3a70639 0x147c4f0482b8ea2 0x22264e986bc909b)) (q (w 0x32025b3c1130671 0x242c21c84370b0e 0x340c46983070866 0x1f9a21cc6a3120e) (w 0x196c32e8ced010e 0x2bbc1b8810902d6 0x276429888050226 0x161c4f487d30dce)))))) (q (q (q (q (q (w 0x10e445c8c631242 0x10cc4858437086a 0x10e646986a3120e 0x1a04487866f1225) (w 0x241c219890b11a6 0x10e4487c91d0d46 0x234c32a86888873 0x1a8c48384331216)) (q (w 0x19564878c631242 0x23ac32a8cfb1009 0x8c437244398872 0x19bc49089130cab) (w 0x234c21a86810cda 0x33ec47584331216 0x344c3448379113a 0x10bc0d889868dcb))) (q (q (w 0x336447582fd19a2 0x1a0c33689210b0e 0x10d421b8a910456 0x1d44183833907ae) (w 0x27644f588b90f0e 0x10cc48584391206 0x1b9440288d3024a 0x241e04f80c88867)) (q (w 0x10cc1ba8cf511d5 0x1d444f588b9060e 0x1b9440289d90f0e 0x17cc687443391a6) (w 0x10e44818433113a 0x13d432444339a26 0x192c26986428873 0x22e618389be8dcb)))) (q (q (q (w 0x2462469c69d0ef5 0x112424244338866 0x240e23184f511d7 0x1922485c1d10829) (w 0x16242d9490f8c5e 0x247623b85389227 0x34142bd84a10a9a 0x276628e853c9243)) (q (w 0x28e2548c10702d5 0x1732577c67f0282 0xc641a64c298cca 0x174467585cc985f) (w 0x123a668c6651903 0x3e469c4ce78a0a 0x33d6200834699d7 0x10cc681c36513f1))) (q (q (w 0xb40b54d0d9232 0x10450c402d8052 0xd32687c67f007e 0x32f44f34d138cce) (w 0x2fce2d18bf2997b 0x60e290818301bd 0x105269cc22b0bbd 0x4944f14d3b874e)) (q (w 0x13dc62e4d4391a2 0x26bc19d4c5d892e 0x14f42398c569a97 0x27d262bc67b0a76) (w 0x19f41a449f585ce 0x136402084789a9b 0x178a6a7c485091e 0x19ec5f14d518cea))))) (q (q (q (q (w 0x18a433a85ea97c7 0x355601782229aa7 0x355e2e785cd0542 0x35660ec81c50fb9) (w 0x1e62528c1d714a1 0x20540058011002a 0x146c07e86e09ab7 0x321e5088c869abb)) (q (w 0x264c09289af0671 0x6cc66a4d5f9322 0x1d163a2831e9ac3 0x31ce33b851d18e5) (w 0x358e34683b30d55 0x359627781c30b6d 0x8426b3c1410a75 0x1b7439281331776))) (q (q (w 0x1aba392c7350e62 0x28341d8831d052a 0x13142304bbb9332 0xf8c2c38a2088c3) (w 0x19bc2f888849ad3 0x7e43f24d6b8d02 0x19c451c47e583ea 0x25625880949adb)) (q (w 0x5526b7c3ad14b1 0x11644c44c039806 0x163c2d94d7180ca 0x35d60a0853e9ae7) (w 0x1052486c10f1219 0x91c5944d77836e 0x27964f2852a9653 0x5b26bcc05f02b5)))) (q (q (q (w 0x183c6594d7b9a1e 0x35fe334832e9afb 0xcea420c1311081 0x196c6764d81824a) (w 0x1a8c43d4d838d02 0x361628b8cec90f7 0x361e3148675156d 0x1ae228ac7330a29)) (q (w 0x36261f187338e96 0x33b26c5c1eb085d 0x21dc4408a4b0652 0x19bc44285f30be2) (w 0x218c34086590cb6 0x36026c6c68906de 0x2cba6c7c1f903ee 0x1ada6c8c6870cba))) (q (q (w 0x2baa6c9c68d0b0e 0xcea6cac1eb0212 0x146c5b848419082 0x365e3148a9a96e3) (w 0x2d643ec83fd1659 0x36344454b2d994e 0x179426c847496b3 0x36360898168994f)) (q (w 0x219a6ccc6891115 0x222a3f2cb590fca 0x2a144424d9b939a 0x366c43185f31116) (w 0x33b46b58880910b 0x366c43148819116 0x38444288771102 0x143c3f2886f0642))))))))) (q (q (q (q (q (q (q (q (w 0x7ec0fa81f90ee6 0x7ee5068b5910ce 0x10e23f2c1bf1225 0x318c44544398c5e) (w 0x7ee0fd868d1126 0x222c33986811115 0x218c6c0886a90c7 0x7ec3a481f903ee)) (q (w 0x7dc420886a90c7 0x7ee0fd874903f2 0x1fe40fd83651115 0xd220fdcd9910c6) (w 0x15dc40f4841862e 0x7e419080eb103f 0x223c5ac886703ea 0x363c3a48a0d03f6))) (q (q (w 0xd7c1bb886b0ff2 0xe9440f47f98d12 0x28fc3a48a0d063a 0x19cc336886b1126) (w 0x219c0fa81f903ee 0x21bc0fd888f16b2 0x2de20fac6810ff2 0x7d444541f78c62)) (q (w 0x13143268a6083eb 0x19f459441f997b6 0x7d60fa887a83f7 0x18e23fcc13b1099) (w 0x207e321864b09a6 0x21360f4850b0b79 0x222a431c1070ef5 0x343440241f583ea)))) (q (q (q (w 0x219e33f8cc2900b 0x1ee2435c3711b21 0x1a5c44f47b9836e 0x21de0098b7090df) (w 0xb6243dc67f1431 0x128c62e42d98382 0x22061a98b548947 0x3032442c1d114f1)) (q (w 0x6f4691488b8cea 0x179c32c85ea911f 0x17ae28d8c168bcf 0x246a24ec49d1115) (w 0x2eda445c8af00e6 0x3082449c1f501d2 0x18c404489f802a 0x83c1904063963e))) (q (q (w 0x185c17c864a9433 0x2c7e2c4884a94f3 0x2ee2594c2310675 0x179c31585730ac2) (w 0x264c4c88d4b0456 0x56447b84550e02 0x2ab403285f3130e 0x15a44798b1f0aee)) (q (w 0x234435188f1024a 0x26446a54b55958a 0x1ac41984b599326 0x29e43208ced044a) (w 0x38424687e309b2 0x5640aa805100be 0x13d41188b590e02 0x19bc5dc89bd11ee))))) (q (q (q (q (w 0x15cc2b0865b0cba 0x226c5aa88ef0d02 0x23cc58f8577155a 0x1a8c47881250ad2) (w 0x2ab656288d11006 0x2ab258fc5ef11e9 0xdc43444aad93d6 0x55a556caad16ab)) (q (w 0x25441594b71824a 0x2ede08c852a8567 0x327a5edc4590a59 0x32bc5974c0d820a) (w 0x7ac0b74c178212 0x1f6411e89209843 0x10942538b6504ce 0x240b7816b0ef6))) (q (q (w 0xc4432e807b000a 0x86419983c5078e 0x243433489bd0212 0x12942bd490d86d2) (w 0x162449f49218932 0x161c4304b658b1e 0x2d965b2885318bb 0x14ba64fc1fd1241)) (q (w 0x8ec133477f8efe 0x24346968c9e995f 0x5ba64fc3c5078e 0x17aa661c42504c2) (w 0x86c1378c9f010e 0x327e08483691986 0x1bc4fa8caf0511 0xc543bd8921094e)))) (q (q (q (w 0xee41e282010cd2 0xccc19783c3078e 0x27d648683690212 0x129c14482c91535) (w 0xee4490851b0ef6 0x86c0fe890d078e 0x124511825b0426 0x4244fa825d02d6)) (q (w 0x2d2c366425b86d2 0x12412d832d19a6 0xda4084825d02d6 0x1bc514425b93ea) (w 0x19a418a85250876 0x24341b48109065a 0x327c12d89f503fa 0x207212dc9f504b6))) (q (q (w 0x1f6a164c7dd039e 0xb2616481b90386 0x19d42f685ff1621 0xc1c1d38a3a894f) (w 0x24860e98c6e921b 0xf8c1838c430825 0xcdc01b813493eb 0x23542f541358672)) (q (w 0x10429d433781fa 0x11a458a48d5807a 0x4c419e4a238cf6 0x164c2954b1187e6) (w 0x6f40ac4593823e 0x7d40544b15823e 0x2c360fa8b0c8153 0x1f12593c1f5164d)))))) (q (q (q (q (q (w 0x7d436847c583ea 0xe0fa80028da3 0x1b7a36ac1f50da9 0x7d436b46df83ea) (w 0x1b760fa86dc8daf 0x1cda39ac1f50e69 0x7d4398473783ea 0x1b6e0fa86da8e63)) (q (w 0x9da37cc1f50df1 0x7d4482427783ea 0x4de0fa8136920b 0x2ffa4fec1f513f9) (w 0x7d40794bff83ea 0xfe60fa83f881e7 0x31b208bc1f5022d 0x7d43a24c4383ea))) (q (q (w 0x7d60fa87248e8b 0x34ca2d4c54d0b51 0x1a8c451472587d2 0x31be33788de98db) (w 0x3fe07a80ff1235 0x1cae36e872b046d 0x16aa64fc7970b65 0x1b7439a4caf8a9a)) (q (w 0xfa40e28a769987 0x268c1a64d0d8b1e 0x2a6654c87d69a47 0x34b6152829b0c89) (w 0x19e03386d10dd9 0x84610886dd0e4d 0x2582376c66d1411 0x1eaa393c66d0cde)))) (q (q (q (w 0x251c00a800b0022 0x35ae36f84949a67 0x2c8a6c0c1d10b65 0x17c44084b238776) (w 0x36460f0842c9b1f 0x188c1f8873314c5 0x50c29e47338466 0xc826ccc51f0cfe)) (q (w 0x7dc55b4d9b8416 0x367625a848683ef 0x367e0dd81c71039 0x8425b0c35716c1) (w 0x84618e831f0042 0x1d45cd80990181 0x368e1aa8aa09b43 0x36962c2857f0ee1))) (q (q (w 0x369e082835716bd 0xce46d4c9ef12ed 0x49419c4dab87c2 0x334c6444dad860e) (w 0x32260848ca9065a 0x17fc2f2804d0bc5 0x5041a64daf8c02 0x5b406a816e9b63)) (q (w 0x36d61188a629b67 0x2c9a555c2311555 0x36de35c897f0b2a 0x17342e78d151aa9) (w 0x36e630085fd04fe 0x25926ddc1bb02b1 0x1b1a6dcc9511b72 0x17c44564dbd8cda))))) (q (q (q (q (w 0x4ec0b44db99b72 0x32e41a54dbf81f2 0x32e41a44dc18692 0x305a5e0c3111782) (w 0x41c6104c17937a 0x36e617e8db89973 0x97a6cacd9504b5 0x17946d7868906be)) (q (w 0x256c33786010bfe 0x19d4363466f9b72 0x36e60928b589b5f 0x2aca6e1c1250a5d) (w 0x20e2559c35108aa 0x259241cc9690aee 0x35542e6466f8cde 0x18042fe827f0b9e))) (q (q (w 0x25a628987728c03 0xc604b84510061 0x5aa646c35d1919 0x5b26aac13b01f2) (w 0x2a144b24dc58282 0x161c66c852e9b8f 0xc441ab8b2e9b93 0x2eae5d58cca9b97)) (q (w 0x20e61d383a51071 0x332e1f481bd0831 0x25926e6c2bb13f9 0x260c4bc4dcf98c6) (w 0x104a6e8c991136a 0x47442d49dd93ba 0xb4c464883913ea 0x27ac33788fb11c6)))) (q (q (q (w 0x25946e7896d167a 0x20e457288149073 0x161c375483992ca 0x1904272850b128e) (w 0x2542375c6711272 0x371c4ad885b8be2 0x17fc37548c9915a 0xdc440a86810bfa)) (q (w 0x8c446486010d12 0x22b46e3895b11f6 0xa14337827f0606 0x256c300885a84ff) (w 0x238c1ac88ad1b8e 0x238c339868704fe 0x27f213fc83904fe 0xc0e1ce82858756))) (q (q (w 0x25b213fc27f12c9 0x106213fc27f1b9e 0x47c4c3460183ae 0x5041a3466f837a) (w 0x205632e832a8dd7 0x20e629f8c9302cd 0x11da42dc04d1a4d 0x19cc34048ad809a)) (q (w 0x17f413f86429193 0x21d435e427f8bfe 0x4941f18cd9135e 0x26445ed45fd8b0e) (w 0x26bc2ee8a528bff 0x17f42c38cd91b92 0xc922fec12507c6 0x161c2d748e3840a))))))) (q (q (q (q (q (q (w 0x24e6081816891f7 0x2c524a3cc2b0835 0x21d23ddc4190f76 0x25464d58875935e) (w 0x256e1f1812513d2 0xc72034c06902d9 0x11c23b49658416 0x30ae015822292db)) (q (w 0x2f02649c5871b85 0x188435b4bc186a6 0x1b6c3d14d278b16 0x370e5ff841a8f47) (w 0x17402b86d50e75 0x8bc36b4dc785ca 0x48c36f4dcf8e62 0x75c69d4dd38232))) (q (q (w 0xf9c1ee87349bab 0x120624085d49baf 0x20b26ecc50b0c8d 0x376e2c48131135e) (w 0x3c26eec1330dad 0xc72078c6d10df6 0x1ba42098a6304ae 0x1bfa12bc7650ea2)) (q (w 0x24e2001c1350006 0x764684413583ba 0x1bee30486a88da3 0x258237fc1e510a9) (w 0x377e1a6867d0cf2 0x378610583a50649 0x9de1db82770ea9 0xede1d1820d0649)))) (q (q (q (w 0x121237dc3ab0df5 0xd7467a47558a0a 0xd74200834a99eb 0x379612485e89bc7) (w 0x195c3458bed0695 0xffc0ff828897db 0x9fc1a5834d07f6 0xb5e16b87309bcf)) (q (w 0x82c18382070e45 0x18a42e18d508e47 0x378e33c8de29bd3 0x5a26f5c67906a1) (w 0x21c45084ded86ba 0x37ae6f5827f0802 0x175216bc2dd05ad 0xf9439842dd8c1e))) (q (q (w 0xda41994def87b6 0x8040ff83489be3 0x81c1d783249be7 0x37de3148dae9beb) (w 0x2fee33a85c317f5 0x37e633c84010d91 0x17326fdc4d90c81 0x4ac5d14dfd8cbe)) (q (w 0x7ac58e842a9747 0xff258ec27f06d2 0x9fc14443fd84fe 0x2be13f80ae8513) (w 0x1eda50fc27f143d 0x9fc54d47b784fe 0xf3e13f83ce9537 0xeea3ecc27f0fb1))))) (q (q (q (q (w 0x9fc54443bb84fe 0x220613f88809513 0x2842505c27f1415 0x9fc59a4a1184fe) (w 0x2de613f8b78966b 0x2daa52ac27f14a9 0x9fc5834b6b84fe 0x23b613f88ec960f)) (q (w 0x248a005c27f0015 0x9fc584492384fe 0x2e6e13f8b9a9613 0x52008c27f0021) (w 0x9fc5b7401584fe 0x306e13f8c1a96df 0x31825a8c27f16a1 0x9fc31e4c6184fe))) (q (q (w 0x30ce13f8c328c7b 0xf42596c27f1659 0x9fc64843d184fe 0x29a613f8a689923) (w 0x2fe2539c27f14e5 0x9fc6434bf984fe 0x227e13f889e990f 0x2c8a6cbc27f1b2d)) (q (w 0x9fc6d04b2384fe 0x7de13f81f69b43 0x354213fc3df0e69 0x543be4dff8c52) (w 0x13f42798bbc9c03 0x54008878e9c07 0x1bfc40e4e058016 0x381e30985ce8dff)))) (q (q (q (w 0x382600580150eb5 0xc72705c3a70d5d 0x447004e0d8c9e 0xa342094e018016) (w 0x208a707c31d0422 0x38343554e11875a 0x384e22d852c9c1b 0x385610081fd065d)) (q (w 0x385e40e81db0fb9 0xa22029c05302b1 0x358270cc2e905e6 0x4bc7094d61823e) (w 0x368e10d8da29c27 0x10a23b7c68f0edd 0x83418e4e1b96f2 0x447044e1d8746))) (q (q (w 0x387e1fd82889c13 0x2d3a11bc2b7046d 0x387a710c2fd1a9e 0xa5418e4e1f87fe) (w 0x37f63078dfc852b 0x2daa653cca70bd1 0x379c5ad4b6b9042 0x2bc2711c311154e)) (q (w 0x1792712c32d14aa 0x157c4034e278c5a 0x16742b788068abf 0x4940aa4e298b46) (w 0x323e64786489c57 0x246a716c6330c8d 0x7842134e2f807e 0x4041e783329c63)))))) (q (q (q (q (q (w 0xf3e3a483388203 0x38ce2c481bf1931 0x17522afc56f0abd 0x201a2b7c611088e) (w 0x2a6a71ac59d0b46 0x38de1dd83c90c62 0x122c24784cf08f1 0x38ee31a84749c73)) (q (w 0x106a71ec6590ba1 0x5524edc5b913b6 0x2c9421e4e3f954a 0x390e15f82529c83) (w 0x36b419d82b707f1 0xfe63d1860c856f 0x11e2306c61f1b25 0x1b5c6f747a38872))) (q (q (w 0x29b44db8cf69c8b 0x391e27f864a936f 0x10c2724c1bd02a9 0x9a2725c1dd0776) (w 0x35aa726c1fd03fe 0x201a22ec45f08ba 0x9fa2aec55d0ada 0xa4c13b427f87b2)) (q (w 0x162442e42778706 0x5fe0bf81ae8527 0x39220d7c70102a9 0x7f4692456d823e) (w 0x1c8e10487229ad7 0x1a5c36384dd1731 0x2a760ea8a9c9733 0x37026bcc1d51af1)))) (q (q (q (w 0x22d236cc3490db2 0x179a724c36b06be 0x1c8c1904e4f8c56 0x394630b83fc8e47) (w 0x22da729caa502ad 0x18ac3244aad955a 0x395e098885c9cab 0x18a46c38e510c85)) (q (w 0x17d44a94e519922 0x396e038891a9cb3 0x113622682210ba1 0x111c44f84f50c95) (w 0x173c2e686991866 0x183c59f869b0cbe 0x39762ea8952913f 0x217272fc4650bcd))) (q (q (w 0x443ba4e61823e 0x2ae2731c0150016 0x2a941924ab9824a 0x1a6e34d8c329ccb) (w 0x186a727c4651c9d 0x13d472a461b888e 0x348e33e8d229cab 0x338272dc07d1cb5)) (q (w 0x18cc3204ce18c56 0x39a64f68aae9ccf 0x39ae1f18a43082a 0x195c32c8d57167d) (w 0x7244194d578c1e 0x39be22c86549cdb 0x562738c5f112c1 0x15240be405580aa))))) (q (q (q (q (w 0x15266af870082fb 0xc72739c63703f5 0x39a453e4e75840e 0xf8c4ee831e9cd3) (w 0xc446d349dd860e 0x36561b48d949b4f 0x30026b5c2031ad5 0x14442c94c018cfa)) (q (w 0x39de0f28a728b27 0x11726d0c0091b41 0x198c5f6445d886a 0x389670a8e2497db) (w 0x38ca6d0c1e71b41 0xf3471b4e33823e 0x2dc60328b709c6f 0x200273cc6330c91))) (q (q (w 0x28b273dc37906c6 0x1d2c4d84a2d8ce6 0x39fe038848c9cfb 0x13ce27e84f30015) (w 0x55227ec4bf13cd 0x28bc38049e78392 0x3a061048320945f 0x5ba741c35d14d1)) (q (w 0x39a420a4e85990a 0x7440eb87f49cd3 0x361c1628bfa9d0f 0x369c5538b6a9b0f) (w 0x2dae44683570622 0xf8c311882b18d1 0x1964333834a9057 0xd441eb86bc9b4f)))) (q (q (q (w 0x17a42f386670c3e 0x298429584550226 0x161c33e8991136a 0x22543148b5294c3) (w 0x1d0a5a9c1ff0406 0x343442e4c9f993e 0x301c4574e89874a 0x1941058abc980f)) (q (w 0x269e4d38154957b 0x269a745ce3f0641 0x5524d3c5130232 0x83c3a24985930a) (w 0x25221dbc3b7064a 0x10045cc47458ad2 0x3a3e31686489d1b 0xa4c4bd8e6102a9))) (q (q (w 0x1d145428817181e 0x7fc1a64e91950a 0x7e42db4e938402 0x37362658dcc83f3) (w 0x2bf657e8597192d 0xa225d7c561175d 0x268c5594e958582 0x1adc1eb861f0bce)) (q (w 0x161c530864d1306 0x29864da89910cfa 0x2ace1cd83a90e69 0x353274bc309063d) (w 0x187c1eb85ed0cce 0x14bc4f2898308aa 0x19f44c889b50a56 0x187c0b985289d33)))))))) (q (q (q (q (q (q (q (w 0x1caa0b9c6bd1306 0x2d6429583f10a26 0xcd421989911abe 0xa3420d4e9b824a) (w 0x30ca74ec3a3064a 0x144c3914e9f877a 0x10cc2c383ed0a56 0xc1c19d822f066a)) (q (w 0xe601c852e845f 0x20ca391c59710b9 0x5421d4ea18aee 0x114422784a90022) (w 0x3a962bb88269d47 0x3ac753c5771075 0x10dc2944e919d22 0x132c5f74435886a))) (q (q (w 0x10de29789e5120a 0x116e02b845b130d 0x116a02ac12300a9 0xaec4c1445b8246) (w 0x10de21b89e50a56 0x35a24c1ce911195 0x81c0fa4bef824a 0xe474d41f58416)) (q (w 0xe64c8812516b2 0x351c66c874b1441 0x10da6b4c58707c6 0x260a21bc991136a) (w 0x74c6954983950a 0x10cc18381f49d37 0x2a1474841f5866a 0x30ee61d81589d23)))) (q (q (q (w 0x3aa62c885110a55 0x2412078c80501e1 0x205a755c6d7025e 0x23924c1ca851306) (w 0x134c2f14ead9a3a 0x1cde39b87ae9d5f 0x1d123d7ce1f0f6d 0xcc3e247b7950a)) (q (w 0x3ac618389648f8b 0x1d240c68a0d1b35 0xb145bc418d8356 0x3a32759c42f0862) (w 0x197460b4e8d8cf2 0x30a46764c178cb6 0x2d62614c60f0892 0x28bc0aa4eb58462))) (q (q (w 0x3ade09283070462 0x3ae60aa8aa51a39 0x26445ac85d90a5d 0xbf41b984288bb3) (w 0x3af63e181549d77 0xc1c09281cb01d6 0x26444d7831e9d7f 0x3b063818701141a)) (q (w 0x254a761c5f31259 0x3b040aa4ec58be2 0x3ad2763c0eb1d83 0x72c75b4eb58262) (w 0x2a1c4d84eb781d6 0x20b2764c3f30262 0x2a1e1838131150e 0x3b2e17e83670851))))) (q (q (q (q (w 0x376a766c1251539 0x24b26edc9931322 0x1032767c7f100c2 0x7da768c27904fa) (w 0x19aa0fbc3cb07fa 0x80410184a90a32 0x7dc5fa83fc9da7 0xa743234ed58cda)) (q (w 0x223a76bc4d10c2e 0x1a0a447c30f019a 0x4943fb4ed986ea 0x9f42044edb8262) (w 0x38fc6cd4edd84f2 0x357a76fc0eb0396 0x28344c98991045e 0x31ba117c7030e02))) (q (q (w 0x355c3404c6f8ce6 0x3ac732815a9dc3 0x2d640d74e65874a 0x3ac3e18cd6835f) (w 0x2dc2771c307074a 0x8be0928587045e 0x221a772c5ef114d 0x19f46704ee7950a)) (q (w 0x3bae26e86469dd3 0xef45bc8c331c59 0x321c76b8a08877b 0x338a716c62f0cf2) (w 0x19458a4ed78b3a 0x2636084898c962b 0x2aae4c98aab12b9 0x3ae2776c4f50919)))) (q (q (q (w 0x15cc6994eef824a 0x165c7644d338ac2 0x3bc606a81109d93 0x2dc2579caf31b59) (w 0x82c7324abb9576 0x17c44504b718392 0x3bd617087b89de7 0x15b277bc4a9087d)) (q (w 0x2f6a77cc3e10a92 0x11545d54efb8ca6 0x1c042f389931322 0x49455881590456) (w 0x19be2cb866e9757 0x1fd277ec1e71d05 0x3bfe2d987e50372 0x1062780c4eb0b71))) (q (q (w 0x21d45104f0385aa 0x21d61f981311356 0x1e44510c1c51225 0xf9c7814ddb9bb6) (w 0x31415380229e07 0x20a40dc884a9e0b 0x3c260e8881c9e0f 0x2c00a84410b99)) (q (w 0x3c2e3078ea30022 0xa22784c1c51e11 0x72c71542ef85de 0x3c36041848e9c57) (w 0x3c3e0f3835d085d 0x21d261acc3510d1 0x4a47554f118b2e 0xda46444eab920a)))))) (q (q (q (q (q (w 0x374e02d8dd29913 0x2b525cec05b1739 0x26440fc4f1380b6 0xb6c20d41f9936a) (w 0xaec3124f158752 0x6c42174f178d6e 0x3c6e27584949e33 0x3c278ec3f50d79)) (q (w 0x4ac6ee4f1f8042 0x33560928cd49bbb 0x3c8607680e50dbd 0x292a244c4490911) (w 0x2aca791c1fd0406 0x1042424ab39126 0xe946bb4f25891e 0x1b746ee8c6a9aef))) (q (q (w 0x31ae1ec827f0e62 0x377627a84ff0015 0x3c9e091845f0a5d 0x123a5dbc513176d) (w 0x6cc0ac4f2984c6 0xe561fd83949e57 0xfee4498abf0db9 0x29ea449c5f112ad)) (q (w 0x24a255fc3a503a2 0x235a779c92b1de6 0x1b6c39c4f2d8be6 0x3b944544f2f85ca) (w 0x17cc2fa894e9dcb 0x3b967798ee51e63 0x3722779c5ef12a5 0x336464b4dc9824a)))) (q (q (q (w 0x17f62c381250bfa 0x301e6038a851dc9 0x325e45983e31131 0x336634a83ed0d75) (w 0xa22772c14113c1 0x1a7c60085e314fe 0x32446d7865f0d3a 0x28e253fc4010c52)) (q (w 0x31cc6ee4f338b42 0x2d7e0878b5e9e6b 0x23e2548c07d1521 0x2dfa463c8c718ea) (w 0x314421d4b7f8c56 0x3cde1d98a5898eb 0x18e46964f398396 0x3cee13c849709fe))) (q (q (w 0x173401586130445 0x373e1168dce9e7b 0x24ba049c4b10125 0x3cfe4a589550fbe) (w 0x1eea7a0c1d90b6d 0xcea3ddc3e1037a 0x3940768dcf022e 0x2a543564f43860e)) (q (w 0x21844ba88e8952b 0x1341a849759202 0x3d1e2ce8df89e8b 0x24b27a4ca2d1119) (w 0x118c29c4f4b8bde 0x3d3e26c86469e9b 0x36ea7a6c59f1e99 0x2fe43aa4dbb80be))))) (q (q (q (q (w 0x4400a800b0876 0x35d633f8d748eab 0x19ec29c86650bd9 0x33e62cf8cf88bdb) (w 0x14ec29f85550b55 0x3d461d98ebe8aab 0x354631a846f1aa1 0x3d4e0a281430875)) (q (w 0x55245cc3b31171 0x1cc200dc1590036 0xbe40644f5597ae 0x7b40634f578a12) (w 0x14942a7857a9eb3 0x214404187dc8a9f 0x1345fd4f5b82de 0xd7473b4f5d9bd2))) (q (q (w 0x39d61d88e749ebf 0x2b227b0c6691a09 0x14e27b1c2211692 0xcb27b2c65d0cd2) (w 0xc6c1cb83ad13e2 0x3da61d28d0c9ecf 0x34325a0cd131681 0x162453b4d13874e)) (q (w 0xc5c6194f6b836e 0x37066e0842f1edb 0x2bca7b7c1d315d9 0x27045ed4af3860e) (w 0x1c0c3808a0d1322 0x17a27b8c0eb13ce 0x19ec23481ff0406 0x216c63a4f7390fa)))) (q (q (q (w 0x11a433d87f9090a 0x393617e8e4c98eb 0x1d6c7bac5f10ecd 0x3de61b88b2e9eef) (w 0x19cc1b2840b1be5 0x3c00480130f1a 0x1d6a205c2870502 0x4c34483790be2)) (q (w 0x3de23adc00f0012 0x22327bcc1fd0402 0x22343ad8887150a 0x36d411a8e0e8eb7) (w 0x1d443748a6b1746 0xc1c35487cb0eca 0x225420583e30d1a 0x2a143c786810cda))) (q (q (w 0x18143078891074e 0x7f43ad88830b9e 0x21f43bb88730406 0x22347bc87b10d46) (w 0x1fec0098009001e 0x1d6e1f088428817 0x80c0ff800f194d 0x210e34e8ed28f63)) (q (w 0x21ce10181fd0b9d 0x5045778ca30a7d 0x2cfa43ec5170cfe 0x183c2e948838d2e) (w 0x31e2101c20303fa 0x1f1c6b145d3839e 0x1fec67d888c94d7 0x11dc2a14ba38816))))))) (q (q (q (q (q (q (w 0x1b2c330862f1947 0x11da653c6770d92 0xda45ba4e0f899e 0xf1c61a4b7590d2) (w 0x16342d74c3590d2 0x30966128dd69da7 0x21a64348c3d0661 0x126e250849b1085)) (q (w 0x180619c89ef0c01 0x1062421c59f1a2d 0x21a23adc1b10eb6 0x8041cb83a7075a) (w 0x341a434c1fd001e 0x10c261ec307074e 0x284a7bcc42b1416 0x19342964a138382))) (q (q (w 0x3dee78889708a5b 0xe2413c840307a5 0x3dfe08e8a9c9efb 0x2cea7c0c1070a49) (w 0xc441a9897d0092 0x3e16084832c9f07 0x224a36ac0e50da9 0xdec5018f8799da)) (q (w 0x1a04344865b0ce6 0x2584459840f112a 0x159c5de846508ce 0x2a144b04f898ab6) (w 0x266456d89649f17 0x7645764adb941a 0x28344cc8e0c83b3 0x149432d868695db)))) (q (q (q (w 0x17cc4984e0d805e 0x25c44f588ce9f1b 0x30ee0328c3a9f1f 0x207a7c8c46f16fd) (w 0xa6e13c829b054a 0x1c9a40fc7270d0d 0x1a04459865b1f0e 0x1c9a7c3c6890652)) (q (w 0x24c47c9c6810be6 0x3e3c4598f871f2b 0x22ca7c3c971119e 0x7247324f8f9f26) (w 0x314422482269ccb 0x156c7018f89090a 0x3e2618d8f8f1262 0xc1c11886f310c1))) (q (q (w 0x2a144c988e912c2 0x2404192873d145a 0x25cc0758f890766 0x8142b58569107e) (w 0x24fa7c4c81b1166 0x8c419d81250d46 0x2a144748961060e 0x255a7c7c8b3145a)) (q (w 0xc840708e711b06 0x23a43a48307141a 0x8145168a851f1e 0x360e480881b1166) (w 0x27dc3938eb711d1 0x22cc41f86810ce6 0x27de7c4894d1036 0x2182560c2311581))))) (q (q (q (q (w 0x1e41134eb79442 0x3adc49f84631206 0x1e4c7b787f30a12 0x2ef41d38aed0ebe) (w 0x15dc2b1857512e6 0xc6c1028d8313ee 0x3e244a6881b1166 0x27de4b888b31f2a)) (q (w 0x334255dc3071575 0x2a1414d4d838892 0x17cc4b0429b8446 0x32426a80c09d6f) (w 0x1e4a7c4c1e11edf 0x2a940ac4f8f95da 0x17327c9c12514ba 0x41c7064f958c22))) (q (q (w 0x360e6c18cec9c1b 0x19642e684491f19 0x258411182a50d0e 0x22cc7068227158e) (w 0xc6c14d4e0d8636 0x29ee1d38a7a8537 0x20fa7cbcddd091d 0x25cc3ae85771aee)) (q (w 0x24244168a7b1326 0x145c49f8861038a 0xa6c083802f0a4a 0x38341b288e9060e) (w 0xa6e67d8901040a 0xa6e14d85691299 0x3e2a1b2cd0311d1 0x1cf448489931b6a)))) (q (q (q (w 0x25cc1d38a5d10c2 0x24041b283350536 0x81445989f719f6 0xc1c53d429b92e2) (w 0x25c2416c8e91212 0x1a9a4fbc29b15ca 0x1ba44c887cb0a5a 0x494745452d8e7a)) (q (w 0x81418386a3127e 0x139c5074d779036 0x28bc0ac4e0d8b0a 0x177a517c057046a) (w 0x180432887a1056a 0x31a41ef8a670e9a 0x27e2300c1250466 0x2cf4474474d86ea))) (q (q (w 0x1cae1f7872a8f43 0x6f41028b3d1059 0x273448088611036 0xa6c4b8857712e6) (w 0x6cc4ba482d93ee 0x28343af8b3d10c2 0x81420783a5064a 0x1d34480497581d6)) (q (w 0x35dc474474d92ea 0x21840d980eb0e9a 0x27dc416883f1036 0xa6e4b88f870536) (w 0x1d366f383170511 0x14fc2a684d71d45 0x20b633d851718ae 0x25d626c84dd0a75)))))) (q (q (q (q (q (w 0x27de2ba85630015 0x299e33d846f1625 0x2192589c61d1981 0x3640cd4c578b86) (w 0xecc19240d981aa 0x154c0c44d7781d6 0x314e28d8c528313 0x1cec091805305c9)) (q (w 0xac439a86f90dba 0x16ca029c41b082a 0x3a2e3cb8de796ca 0x3e1e1d681cd0835) (w 0x27626bdc35d1af5 0x112c7c04f8b8b36 0xac06b843c9f03 0x7240758a7c9f33))) (q (q (w 0x7046844f9b860e 0x391e30c8e469a13 0x15ea7cec13b0a7d 0x30727cfc4970942) (w 0x118c0054c1d8b0e 0x1d2c5884bf997f2 0x233c45f8b851f43 0x8c44238c630d46)) (q (w 0x340c45a8ae5112e 0x33ec45b8a85118a 0x22dc77088cc916f 0xb3c05a48b795ca) (w 0x3e8e2f8836c859f 0x22dc4618a85118a 0x3e8e7d188c2916f 0x291245bc8b70d11)))) (q (q (q (w 0xe242064fa587d2 0x3e9e1d68fa4881b 0x3bb2509c2e11425 0x2f242da4eed88ca) (w 0x367623c8d9c9f53 0x3eae6af87910fc9 0xdea7d6c2cd0511 0x3b847d14faf9192)) (q (w 0x2a147d788cd118a 0x3e8e78888469dc3 0x3b8472486a3117e 0x230a770cc63119e) (w 0x3b8434448c38be2 0x2cf443a88b49dc3 0x1a8c45f85971dc2 0x21d64238c63119e))) (q (q (w 0x3102770c0050221 0x39244fc4c4183c2 0x2a046154faf916a 0x1afc30f8a4b19da) (w 0x165c36987510fae 0x1a34282884707e6 0x3ebc45b87ff10ea 0x8c4340865b0cb2)) (q (w 0x225c7d785f3117a 0x273435188bf118a 0x23144e688971186 0x19241548fac908f) (w 0x8a2461c3890c96 0x15f452c4c2b85e2 0x3ebe63188ca9f5b 0x373a7d8c3bb0859))))) (q (q (q (q (w 0x3db42144fb3861a 0x77448f8e4a9edb 0x1d443738d4a923f 0x187c6c987d70fa6) (w 0x1f8418085090c92 0x8c46dc8701153a 0x225c43a8a85118a 0x3ebc467858706ea)) (q (w 0xddc3ff8e49024a 0x2a1446243779196 0x225c1bb88bd0be6 0x22fa1bbc8cb06ea) (w 0x232c1bb86e78d46 0x25fa1bbc8cb0d12 0x161c09287d392a2 0x230454288468fc3))) (q (q (w 0x3ebc46788cb06ee 0x211e27f8c9486ef 0x1a6e1768b790d35 0x19aa43ac18b13e1) (w 0x35406b853d0aae 0x20b406d866a8a7b 0x145c29e85250aa2 0x3e4206dc5c30cf6)) (q (w 0x184465a453d8cf6 0x36a416cea30aaf 0x1ecc23b4007800e 0x138416740db98e6) (w 0x17402b86d6859f 0x37a47ae8474917b 0x230633d8d16917f 0x134c26789a5131d)))) (q (q (q (w 0x25461f186b8918b 0x16da4c7c6711a2d 0x14ea4d2c58f037e 0x1f465049f197f2) (w 0x282633b8a089943 0x282265ac3011b21 0x1aea6a5c62f0b4e 0x139c2d74d919e2e)) (q (w 0x30ac1364d938b16 0x33c28a4c2b84de 0x19dc5a840cf8a8e 0x151e2398ce88a2b) (w 0x19fc18c81430699 0x1cc233848899d3 0x37661808dd88913 0x27f20dac1070369))) (q (q (w 0xc040644e498b06 0x40c50a4e4b83ce 0x35b406a843c942b 0x34c24c7c98f1a3e) (w 0xae439a4d1f8b1e 0x34c60068ee08573 0x16ca695c1d51a55 0x139c6384c27984e)) (q (w 0x1b461f186d098e3 0x2062770c68d1e6d 0x1b5278bc8b106f2 0x1a7c70c46d581da) (w 0x7e270cc6490d8a 0xa7474a41f98b0e 0x7446b7429d8712 0x11d426b8c309adf)))))))))) (q (q (q (q (q (q (q (w 0x45408d8e449863 0x45408d86d69d2b 0xf941ed86da9e6f 0x119c5018cec9f23) (w 0x3ebe34088eb0cb6 0x257c7dac5f11161 0x3ed27dbc9eb150a 0x2bca7dac8ff139a)) (q (w 0x25cc49e80eb07c6 0x239c63186a31e2e 0xe944588b3d0d12 0x257c4668fb50be2) (w 0x15ac41e8a851f6e 0x19f42368de49f6b 0x14862908a349f6f 0xc4419683430dc1))) (q (q (w 0x7ec16683508687 0x11d20fdc67d048e 0x13640a1801516ee 0x3443285e506a2) (w 0x146c335838f0d42 0xb3633e85c30622 0xe3416680fd0685 0x19f428d866b0722)) (q (w 0xcc2166c3110b86 0x173c154834381fa 0x170c1238289043e 0xe3616680130622) (w 0xd3414483291c0d 0x4c18880d503f6 0x19f42e1838d059a 0x173c15483308723)))) (q (q (q (w 0x1a6400a45cf843e 0x11d433586030c36 0x39cc0fd814301ba 0x13641c885cf0512) (w 0xb341c688650bca 0x170c33e800d0026 0x3c8c3d841fb8622 0x3a8c7ca8010859b)) (q (w 0xd441c7866b0a32 0xc442f084750096 0x170c6008cb10512 0xd46315867d059a) (w 0xe3612482211235 0xe3e2e88ac90875 0x9241c78ac50719 0x170c0fd83510bd2))) (q (q (w 0xe3a1a8c67d059a 0x178c124843d0442 0xb340fd85c30bca 0x18ec24242498cfa) (w 0x1134224843d0b9a 0xb3412483511f6e 0x9260fd85c30cfa 0xe3c1108ac51235)) (q (w 0x22320fdc5c303f6 0x37920fdc1fb158a 0x7ec166c67d08e6 0x2d5a0fdc5c30492) (w 0x23b45ad4249828a 0x21521a8c311154e 0x17321c6c7eb0382 0x158c698438f9d46))))) (q (q (q (q (w 0x282a1c8c5190a4a 0xb847c34473862e 0x10f421d848a88eb 0xac425689fc8b9f) (w 0x2f5c20d84150d5e 0x7b467c42b1998e 0x2e7402a86d68bc3 0x186e33b8f328c07)) (q (w 0xcea34ccf0113f9 0x14fa11bc339046e 0xa44354447788ee 0x316a370c3ab0826) (w 0x201a3d8c97f0576 0x34ca432c55b0ace 0xa640494a0b8ad2 0xa660fe8f988127))) (q (q (w 0x3d8a51ac27d1b41 0x1a747a34b57821e 0x2e7628f8f9c96b7 0x3aca462c5a71189) (w 0x19e453f4bd783fe 0xc6085803094ff 0x35ea461c29d1185 0x17e439b4cf9827a)) (q (w 0x1d5625487548e6f 0x383263ac1ff18e9 0x38541a84d3388ae 0x241621a890486a3) (w 0x6ba21ac4351d55 0x162477f41af824a 0x36861d68f6a9af7 0x20e26f2c5891f55)))) (q (q (q (w 0x484517483999fa 0xac63ac82b08243 0xe523acc5050df9 0x61635083bb030a) (w 0x155a1cac5f7118d 0x1a7476b4557888e 0x60e18c81828d43 0x2102463ca111711)) (q (w 0xeac49048419422 0x231e33c88c69243 0x1bf250eca1d1511 0xafc2f24a2f9922) (w 0x2a2e33a865f1516 0x1e32271c4f709c5 0x2e2621e843f1aea 0x35d64a085f11285))) (q (q (w 0x1c92703c68f0d55 0x2372392cb8513da 0x328a4f6c125145a 0x3633f800d0286) (w 0x328e1a98e1f0691 0x1eaa4dfc3b3137d 0x249a706c13b027e 0x168468c4e158be6)) (q (w 0x2a644a84e738cee 0x29ca755c1c907c6 0x156c7004eb386be 0x187413c86389daf) (w 0x9945448cc109ba 0x14145428b7311d6 0x159c7004eff8ace 0x1d0a700c59b0b3e)))))) (q (q (q (q (q (w 0x23142de4c2d985a 0x3d1e1838a7c9e67 0x20f43df81c91a0d 0xc1c6b681130ad6) (w 0x3c5c1b788cd1c02 0x23fc631897307c6 0x1a241b188e706ea 0x2c1442f47bf9162)) (q (w 0x3cfc1318a4a907b 0x20f44978fb512aa 0x257c6a4874f0f0a 0x318c542865912e6) (w 0x23341ba88ff0d02 0x3c5c3df893d06de 0x16b4344836311ce 0x2a144af47bf9162))) (q (q (w 0x257a466c5f3107b 0x23343df4e018be6 0x3cfc0b18cec919b 0x196c2f8892f12aa) (w 0x2334542895f0d02 0x58e34487bf0b5a 0x2a2278bc5f3125d 0x3ebc76b4f638c3e)) (q (w 0x257c2b385f112aa 0xdec4488a850a0a 0x103c466892f0d12 0x1efc12a8163066a) (w 0x23362f987be82c7 0x33b422480251901 0x17c44aa892f1e7e 0x196432d868906d6)))) (q (q (q (w 0x1efc12a85ad0d02 0x20f4466816311fe 0x1efe50f8ce682c7 0x58e0b188c911cd) (w 0x7e241ec5dd13c9 0x7e6380870b0f36 0x25ba466cc6918d5 0x58c4b74c6996aa)) (q (w 0x9c6bf4c6b9296 0x289276bc109036a 0xfcc4d44a258622 0x4ec28f8b629353) (w 0xf2e1e58cbc96c7 0x56a54bc065152d 0x2a8a65ec1551ba6 0x2a8e16d83ab0c12))) (q (q (w 0x18726e9c10302dd 0x1ec2155c2ab0982 0x79c51b44c18b0e 0x3cfe2c3895a946f) (w 0x53412a837b0d11 0xc34683437786ee 0x2b2c19c4f6b873a 0x233a565c9931322)) (q (w 0x2cf463188b51f46 0xbbe17c82ee916b 0x22dc3ff88c906ed 0x2a221bbc8b5112e) (w 0xddc37347ff89b2 0x5c60b880de86ef 0xfa40e2858f14c9 0x1f5c3b286d08dcf))))) (q (q (q (q (w 0x22d60128af8912f 0x199466880271495 0xb6c4e486fa916f 0xeb44ed46fb8756) (w 0x225c67b48cf83a2 0x16243bf8a20912f 0x27261f1890a8eff 0x276e2bf85111395)) (q (w 0x359e237859f1acd 0x1dfa1bbc3771195 0x6c22e48cb88aa 0x142258e389f0f) (w 0x16bc25686a69f2b 0x47c5db8f86895b 0x16be2c481bf1386 0x94a7c3c11f0a5d))) (q (q (w 0x136c4b64f99807e 0x31c25c80a689b7 0x29e13c82eb172a 0xf1c34d8b211865) (w 0x168c59840c785fa 0xddc1b48b2c85d7 0x1f663ec83768973 0x38824b6c505145d)) (q (w 0xf1c1bb4a2f8a0a 0x2cc607e8be89643 0x2e5633983530d0d 0x30ea5f4c5c31961) (w 0xd42710c1bf0b12 0x3c27cec65b06ae 0x341c0108127025a 0xc1c53d8a7d01e3)))) (q (q (q (w 0x7c04a4fa387c2 0x2ea200fc297031e 0x4fc2a340958b4e 0xa5e4378376831f) (w 0x3eca437c15f1915 0x2d541bb430f861e 0xf1c063843096ab 0x17762ee8c92878f)) (q (w 0x26ea5d4cd1506ed 0x292c449410b8216 0x224e4b088b30536 0x1fb418085091605) (w 0x9424547ed8b0e 0x2c0e2248ced1902 0x14244af860d1439 0x1fbc41b85770a4a))) (q (q (w 0x366c76f85f101c2 0x11543268b030fda 0x1f5c54e8c930a56 0x1d4450687090f0a) (w 0x2a1418d87490e9e 0x161c340865b0cb2 0x292a306c125060e 0x1fb62248ced1e7a)) (q (w 0x27b4183860d1651 0x1fb454288dd129e 0xc6c34086590cb6 0x196444985f1153b) (w 0xd7c5428c630d02 0x2c0e5d489cd0d12 0x1834594cd1110b1 0x19644498b0318de))))))) (q (q (q (q (q (w 0x27345428c630d02 0x3c44422460d9752 0x1834645c8991607 0xd7c5428c631126) (w 0x273434086590d12 0x24d463288a28c1b 0x196432d87ed0c1a 0x273418d8a850d02)) (q (w 0x2b5c7bf460d9752 0x1836351860c95af 0x10044288ae91261 0x20bc5bd892f1b82) (w 0x2cd459e8a69158e 0xc6c1af86731d66 0x1a8c4924b3590f2 0x8c45e8885098cb))) (q (q (w 0x2ea459a88d71256 0x2f46542860d1142 0x36f469e869d1cc5 0x192457f861307fa) (w 0x19b443c8b6f0c86 0x1c247158c6496df 0x20bc07589bf0e86 0x345618388790776)) (q (w 0xc043f48ad710a1 0x2b5e4508307085a 0x20bc28185631cc5 0x283455889bf00c6) (w 0x1d240df811d0c96 0xff46da88510c26 0x345456b83d7083e 0x8c45b786310c5e)))) (q (q (q (w 0x24a43448a851256 0x2cd446b830710f2 0x24aa20fc9311142 0x2f4420f85f1150a) (w 0x2ea43068cfb1142 0x3afc417441f939a 0x19c41cb83cd124a 0xdd417e86850862)) (q (w 0x192c2698e629253 0x183c2b085730c86 0x134e43c8c070d36 0x235c20f892f1252) (w 0x107e5d4860d166a 0x27343fe8a851b1d 0x196432d87ec8c1b 0xc6c40788798d02))) (q (q (w 0x107c40489cd1752 0x33ec20f860d19f6 0x196c3f6880e883f 0xc6c340860d0cb2) (w 0x339a306c809139a 0x141450f8c830082 0xacc2f88e048fdb 0x23ac50e84dd1c12)) (q (w 0x2a142b487ed090a 0x273466485050a9a 0x2502159c6a30ace 0x229418d85f110f2) (w 0x1fb454289428fdb 0x107c4e682b30fdb 0x15ac41742b39752 0x1d2450689bf11d7))))) (q (w 0x24ac49782310676 0xc1c0928a8509a6 0xacc49389cd1142 0x2ea467d841f0c1a) (w 0x20fc2b318ca 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,421964425521710937570674693505602948218884),(3,8523427206779433664659),(5,119860593524869),(6,569519521387309359252769267859),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,1261025489527685125),(15,1207024627612819469),(17,515044718053547161499015979150),(22,887310291930628229),(24,8449347462419258081413),(28,8376949633909195151582347344945156),(33,122607224676495),(34,13825794191),(41,239478005721006349672821270983615739864671376789094404),(42,10330568516987066195975),(49,900803498021822473),(51,178283314408939000453610389508),(52,6789122479188201316487),(60,936859236700397701),(73,1207024624592855044),(74,1148554259388358860),(83,3914977999496187675971710406951044),(84,389300641935207681905832873525591345864708),(87,4422080338314117699579800034803847),(99,9334921797192333533346),(103,262472003489930288054682533909),(105,124824616366432827151122451),(108,6936696433976968110220),(109,631423777459952433327421112520),(120,88483718133492098334851968080602464452629),(121,19949194611137382822494212),(127,1116979029519540358),(128,55617266207344130883035289),(133,115462211084421),(139,14647012062339038109700),(144,31132533327436932286980103),(154,869295893689606294),(155,212945636025492529259076435972),(164,117657945956485),(177,138555177050236),(184,7748434234164989026331),(185,63477573991950504935607605853692813374),(186,828750302635278469),(190,10404391531424638009371),(191,389329884951174371177438964367626783047694),(193,8080498149338322731155),(194,66195809909387146512580765),(196,12483518610),(198,28409064391208423985656142097124633493288001970198),(199,1040449725516685447),(211,86440004095051986280595478),(213,232751467765222564116929134614),(215,28412966742131483441569812),(218,115458989695109),(236,11806353092076122742801),(250,421967749017621098016838501415330152333316),(251,9408979023550479835298),(252,10367642179909597126688),(253,127008962437301),(257,139103590449315),(264,51177306242105847302383458256748167174),(273,810742502202318980),(274,1026915284316102788),(275,1026919682362613892),(276,1026919682631049348),(279,21103644608690191010825628886476464148),(283,767611684168060962188527058950),(292,8523364137141049639047),(293,819750800968704134),(294,1035927981531660455),(295,1035923583082487942),(296,1035927981128999046),(297,1035927981531652230),(299,1072075721353374567144484126761),(300,8412530502476195242009),(301,1008912431551160473),(303,833265998501306502),(315,307041168638461097597651427356),(319,14905446628856175190060),(322,20771337592410081520240230993746149422),(324,102266259734690),(327,114859759342582637286236192),(329,136345952182359),(330,11363685274753373192237),(331,77078282130749906077515828),(332,896314743211597958),(333,17047003262),(334,105016045478050),(341,138554371768461),(344,63144820480368886138476753365068382240),(345,1121506821087166536),(347,28317999314527931696611639795903146108757618139158),(348,14905469169393964777511),(356,85771571437601),(358,1040455773166428295),(359,16040190086),(363,14610298719827592028177),(364,1441187618040832017),(366,139103590449316),(373,140202833731744),(375,102266460979345),(385,2535563670948496279326200072478766),(391,262463237633895815541051154436),(411,900821092691943571),(417,846776247694688403),(419,855785096552431766),(423,2892057),(424,74356022284786947610296468),(434,1144051204818452534),(438,101715093651496),(443,1474612),(451,126035017979635242799349786),(454,1008885487811174433),(455,1062975421309206734),(456,986396082614501511),(457,1585320401457225801),(458,14020390286112150470763),(464,208915598368797),(475,51177428023221085793878941840464576518),(477,869298643609600157),(478,76473265890690621108625570),(483,9334921797192333410464),(485,9408978994413220331693),(487,1873531533537984534),(488,9408978994413287415970),(508,32947139744644019507281964),(509,8215069157966257656968425051930630),(510,1148524020670759074),(517,12886237208),(518,1144019321397625006),(527,1121502420825342007),(537,1491011),(538,119998505593084561550729220),(539,8376949633909195151592244694401028),(540,140201625723056),(541,887298196832829572),(542,896305396087570564),(543,950348591616016516),(544,124804368744580),(550,1031448572972146821),(553,1026932878649892996),(557,3468379739159299039239),(558,262474421489161483201370275844),(560,12027736547755672788998),(569,860288146155643045),(570,11806479192864413949969),(571,609136020496080757307890385030),(572,1035945575865442438),(576,8707894637619850805385),(580,8449545648294411444359),(584,1513259508011958288),(585,140203236507838),(586,15053020595190753755202),(588,923326993851793540),(589,140204243116195),(590,1148544912331382946),(591,932334193106534532),(593,1148556458747240655),(594,986377388634980484),(595,631419243840446821342454792354),(596,119860593524899),(598,114860939934234693262360653),(601,1148554258851373191),(604,9408708761391134351412),(608,14093884498192760496175),(617,1139520669840900168),(621,126457260597391),(625,8781663611061588770958),(632,24483625863555102978187268),(633,1013429776953188485),(638,140204712763580),(650,9408839394919600980130),(656,1108009767845380243),(662,11400650846885391155222),(667,122608969900183),(669,122060220711062),(670,127008962699471),(672,1013428127551529110),(675,1040449725516660871),(676,10367493555622657843225),(677,15827855906080488570906),(679,9298167931629485654164),(682,76775866352537745550262422),(683,127008962617545),(684,11474446839726003904543),(686,139104865755342),(687,136354543026333),(694,10330568530181138620436),(695,125907840344228),(713,1540281106178498585),(724,123160269340878),(727,56830176156968597781785874137180528665),(738,15436906723),(741,8781681617762845589669),(743,7416320781044350500996),(745,12986944728737324965905),(748,15237474527328594223126),(750,6936898554770341732061924385153049),(752,1013428127551463569),(755,130857387475110),(757,125357748822163),(758,8781690632659889864870),(766,38387195238940657437827097),(767,15237474523479968129046),(768,2089328375840462830992616904319001),(769,8052809885368284702762095335383058),(774,9187347827003155193880),(781,140202833797270),(782,1135037413527748780),(786,1648378493358686254),(787,1648386740299874350),(796,1144045712428351662),(798,77078356160925530878050466),(810,314467903397401868480129982505),(823,38386604821521011883319304),(841,1720444883154198590),(844,479135186863242091029777826669338405732384),(845,1139536612759576738),(848,140203236532443),(849,2040023),(869,140203706269886),(870,963869838073323654),(872,96718751479049957876768785),(873,11437553313091718209561),(874,14499438108649850052614),(875,1787965337157812228),(876,4990042273254063605149242020479144),(877,1751958533056086060),(878,1823994134176776196),(879,1842008532686258180),(880,114859759342613973703311405),(881,1878069768117198868),(882,15839387824),(883,572024229395439647),(884,3547445),(885,7932955736791659626649),(886,1148557009912447198),(888,3318029),(889,11437229051169768464409),(890,3481873),(891,3547409),(892,1769972931565568044),(893,37783433323410446352719904),(894,140203236393136),(895,869283245211238428),(898,3449113),(900,3514649),(901,3547417),(902,3219739),(904,3318043),(905,3416349),(907,3514653),(908,3547421),(909,3383583),(911,3514655),(912,3547423),(913,136347965448279),(914,38388006850631809420746777),(915,136905774579814),(917,16948995741288587545664319651470950404),(918,262470492148165809933201719312),(919,14499618272979467206722),(920,1783483730447679532),(921,4686022490505305563183),(922,1819512527466643500),(923,4095636594410358423596),(927,37781330218940160975093792),(928,3449141),(930,16980574304),(931,154487893917728),(933,3137847),(934,609124836788429574634028155030),(936,3547447),(937,14942340130748496445506),(938,8302016736099391078601),(940,1148544913673625776),(941,11806650382428422987824),(946,3547457),(947,1026900988382969956),(949,3449161),(950,15237560095721782919194),(951,15385147559110341443610),(952,14610298737421724516418),(953,1878068121400131634),(954,900800198816596040),(955,864771401797632064),(957,9298167939327006572692),(958,1134987379439861884),(959,3579060201954503548950),(961,3137879),(962,3514711),(964,1143994578694602878),(965,963850593599782998),(966,819735405523927094),(967,1035908187637710950),(971,3514721),(972,684627416702812184),(974,3416421),(975,3383655),(976,1144051205892194358),(977,77077507466587350813245574),(978,269902968788186869195566759980),(981,1008886589873487968),(983,69822587354720235020370070),(984,1720444885033271343),(985,1108007568822427783),(986,657604719426961424),(987,16980435040),(988,26296534901074886576562205),(989,26296534901072136656592904),(990,1040455222470844551),(991,8301971692406065856648),(993,1265544484197122068),(994,51178016225478991900676069276831260692),(995,3121461),(998,3579028655863706583048),(999,125908041670792),(1001,38388006882169101574660118),(1004,869298643609600052),(1007,125909182521480),(1008,38388006895679900456771609),(1010,1585320400987086873),(1011,68915560935102388437680265),(1014,9187487465536081362997),(1020,1040449724912705683),(1023,9298185948227756982471),(1026,548888),(1027,136354073264332),(1034,1112492474403037348),(1039,136901546721382),(1040,1116993323170717828),(1042,810733703222796349),(1045,38387195225417763256680495),(1046,1040457422635385037),(1052,4990042279903893536822650238845076),(1054,7748727257969004527485739950465046),(1056,631423775873361286408464285858),(1057,1108009217821368518),(1059,125907840344240),(1062,123709957546129),(1063,80273342496798),(1069,1108003719927357575),(1073,76170591758966837843533957),(1074,16644841678),(1075,118210789040263),(1076,89618586804285),(1077,136901345706137),(1079,6789217054780443140229),(1081,15839568035),(1082,86321931657268),(1083,905324692319305875),(1084,1121522214786990248),(1085,7932991765588678590617),(1086,8486470657789723353222),(1087,130857253478605),(1088,869295345544478880),(1089,140204712960188),(1090,4612235510912603635741),(1092,38387453493361538668937248),(1093,9150490364358582894632),(1095,28412155085388391460806675),(1097,9371981941617051631742),(1099,314474552489409746191140593681),(1103,9335083936125573103778),(1110,1035941177416278183),(1114,118210654445701),(1115,69218788604267915004674185),(1116,11363757329598631878681),(1117,828761848245551251),(1118,14647043593583743614985),(1119,9408879935014238273736),(1120,127008492937414),(1121,114362028630178),(1122,140202162659535),(1123,1148539963052490914),(1124,2039991),(1125,7342241038333374619670),(1126,3456759802611396243640586916833859183545827332),(1127,4612122911576070422557),(1129,77078319289972425367978132),(1130,122060220211335),(1137,1387199398966370324),(1141,123708480487452),(1142,77075810226508334890238102),(1149,1585336894333050960),(1153,125908511482057),(1154,119998505593084561550655492),(1155,62871706577752443885592712),(1156,1144014365272825887),(1157,11806353092076257116189),(1158,4686035980413466746918),(1159,140201692881072),(1160,26296424243129542303277076),(1161,1585320400987095071),(1162,26296534923593984560586772),(1163,1071986467646464175),(1165,136349240836228),(1166,609136020754357694537387278470),(1167,77076142272404161106780313),(1168,11806479192864682352657),(1169,58337607600940520094040209),(1180,828750302903738518),(1187,3579091724402780667936),(1192,14093884496544365289527),(1197,38388006882169101775986713),(1202,11363649245956354228265),(1203,208924121587772),(1204,15385134050510213890067),(1206,9408879932814342496418),(1210,131406069620886),(1211,11806208974138932191261),(1212,12618036868861838114889),(1213,154487894032416),(1214,1148524020133961878),(1215,1720444885033271358),(1216,14093884498192760234015),(1217,1139537711398584407),(1218,28412966809682178847457300),(1219,28412966809682178847457288),(1220,3579060201952221798408),(1221,12618009843414641926166),(1222,869298094323679385),(1223,9187478466033005797508),(1224,3383639),(1225,3383607),(1226,1265545583842869270),(1227,18740379584583234373206036),(1228,3416445),(1229,1715924790650994720),(1230,4612235516962065334352),(1231,4612235516962065334304),(1232,37783433323428041827393568),(1233,130857387319462),(1234,12987079838375883300889),(1235,3468379716618840866835),(1236,115463853326531619520241686),(1237,12655038443398636167190),(1238,9150274186628532019249),(1239,1540282755446104086),(1240,11437373172956055117855),(1241,1148539965200285846),(1242,3383679),(1243,38388006895679900658139191),(1244,4686035992508564471839),(1245,115462211010693),(1246,115462211281029),(1247,11363757328498918924313),(1248,11363568183911840456729),(1249,12618009843414641926169),(1250,101715093749800),(1251,18135842874288826334003220),(1252,96718751479049958212427805),(1253,3579091736498885148704),(1254,16711688361),(1255,274854729019115366590001463342),(1256,4686022494356415168544),(1257,1724931989905735712),(1258,64987179143083960426365063),(1259,2548021),(1260,1108007568822427798),(1261,436899197473046560),(1262,38385793119740276307787796),(1263,1873550777608962080),(1264,1040449725517078678),(1265,101709120864280),(1266,115465033918161135642271766),(1267,10330469431197724491796),(1268,14093884498192558989367),(1269,16711590057),(1270,75264044855557987183566871),(1271,2629943),(1272,67103426737414140121596054),(1273,1112492474403037332),(1274,38385793119740276307787798),(1275,13825712261),(1276,16711614647),(1277,136349710721076),(1278,262470492037476332793191841836),(1279,16711868600),(1280,103366442524819),(1281,896315842521899142),(1282,7933005284632488460420),(1283,9408695262688423854230),(1284,1148557009174118615),(1285,16980230240),(1286,3416373),(1287,29319919505397767626555414),(1288,1148522920622260386),(1289,38388006850631808145678353),(1290,1013396238090027144),(1291,139104194699472),(1292,11363649242107861958661),(1293,17114800312),(1294,1135037963283595461),(1296,1585320400987365407),(1297,1040455223679312073),(1298,7932928714644005372054),(1299,130853696282789),(1300,869295894495019144),(1301,9334921797191997825177),(1302,16711688375),(1303,69521536626555181174628521),(1304,169882936098876),(1305,4612235490570833002516),(1306,7121222419309793493125),(1307,7416460413524660895889),(1308,135254830145686),(1309,38388006751549868504137766),(1310,1121498015665127448),(1311,11437553318590417354790),(1312,1855518784765788192),(1313,38385793119740276106379296),(1314,4686035980413936566304),(1315,7416419867934143488133),(1316,1071983719337238694),(1317,125909249630372),(1318,9076816018191838306482),(1319,13758963848),(1320,83569393803297),(1321,38387896201690914952200230),(1322,1139514621721690274),(1323,229256563998780),(1324,4612235510914549776416),(1325,4612235510913610252320),(1326,1387141674270367780),(1327,828762948898160788),(1328,124830114095222515898785879),(1329,1396149973036736550),(1330,4686022487209387999264),(1331,1040455223410835663),(1332,9334921797192467628192),(1333,1391682112234889245),(1334,208915733127228),(1335,38388006895662307465281567),(1336,4612172460518827065376),(1337,7121271975399509983389),(1338,1148548761964372158),(1339,3579091724402914983968),(1340,139102180974737),(1341,37781330218939061262123040),(1342,19647332235247982129446932),(1343,1148544911525994658),(1344,15973613741),(1345,188572754493472),(1346,2040039),(1347,28412966809700322802835487),(1348,1135037963283595468),(1349,77078282337941328869294242),(1350,37783433354935644885319712),(1351,37783433354935644281241632),(1352,905324690440110213),(1353,28412966809694825110355993),(1354,14020597449495986257980),(1355,29319919442325929816432660),(1356,1724914395572043808),(1357,1135037963283333292),(1358,2776716396311384228491021800396848458614775833),(1359,130855843790957),(1360,846777897297813668),(1361,4612140917726900461600),(1362,2531609),(1363,828761849185280148),(1364,15237582613718174720022),(1365,1022613434336321741398120587289),(1366,1139547607807819828),(1367,1720444882952634419),(1368,18740379517029239962648584),(1369,2150098845719558013830939430526982),(1370,11437274089914821238809),(1371,1148557009711120574),(1372,100061396803607),(1373,215423631761244696245591810068),(1374,250085952787434856848778534932),(1375,29318849481636657039179805),(1376,11437445226701668032534),(1377,1261083214357930006),(1378,16711606453),(1379,16711999672),(1380,125909249327237),(1381,15237402456538739040278),(1382,19647258394216945212899336),(1383,180758892994059742028757147670),(1384,10330505466592283009046),(1385,4686035980413802307616),(1386,10330415389651463372805),(1388,62870636653085369849487502),(1389,15385147562956551528489),(1390,1927609364018274324),(1391,9371909852130196578344),(1392,1126035161940942995),(1393,136905708019865),(1394,16711491737),(1395,11437274089915827929119),(1396,4686035998005518393373),(1397,7416419872882147139732),(1398,1878069768117198884),(1399,122060220588185),(1400,623979815286658158755778363540),(1401,26296424243129542303227924),(1402,255035295425001063863829135382),(1403,139653077254172),(1404,14430011540),(1405,11806479192864883712025),(1406,115465033918148489311936534),(1407,15973589168),(1408,19647073881740212246355976),(1409,756674562225528872),(1410,103367843513964111937658905),(1411,58337681387915715420618897),(1412,77076142290422957662797969),(1413,1139511872942645421),(1414,2150128559605231334346751075393563),(1415,139650863194285),(1416,11437553330685045162015),(1417,76170739364441329396744364),(1418,84628017435291377369079833),(1419,118210789040275),(1420,135254360244374),(1421,1117010917370028164),(1422,631417429234187251788138356884),(1423,1026926275069550656),(1424,139101174472756),(1425,68009198625294443101831325),(1426,9076694401758298259591),(1427,314470321470415540720478142508),(1428,93700237094420898893963289),(1429,6789217068524942598277),(1430,9408708773487171616928),(1431,828761849185206425),(1432,1135006621899997308),(1433,123709488226464),(1435,8523251547150365376687),(1436,6493974569610130817105),(1437,9408708773487305965734),(1438,16711606441),(1439,139105000005820),(1440,609136321583715909211664752775),(1441,115461875736729),(1442,1873567272162672702),(1443,9408911461310067622054),(1444,1022418282630906004),(1445,118210654806169),(1446,9408965512751396298927),(1447,130856984846512),(1448,9408947485158948569250),(1449,15503483006),(1450,16711360564),(1451,125906430894213),(1452,15237433991081509568534),(1453,1148541614736023735),(1454,4686035992508765798431),(1455,1031425481885761669),(1456,9076622342514455814294),(1457,1148541614467260563),(1458,139652338819167),(1459,1396198901773951026),(1460,314474552120375782775898505247),(1461,77078171616918101954863252),(1462,8301827554674377588872),(1464,30527775260712291088408584),(1465,123708548628616),(1466,106113812078644),(1467,125909249663177),(1468,1139516821281816738),(1469,1135011022027219100),(1470,1148553160883159219),(1471,1108012517295775942),(1472,1720444885033402430),(1473,1040455222470705287),(1474,14093884498192089227295),(1475,9297978754048064987190),(1476,64985740238497216365363254),(1477,9298194926832661831741),(1478,9298059818841827450941),(1479,93701159967618915289718806),(1480,14093884498192089202719),(1481,11437373174605322436639),(1482,136902151168181),(1483,846777897163571333),(1484,1148557009710866622),(1485,869296994543485073),(1486,1108003719121936531),(1487,1585320401255530527),(1488,4686035998008270110752),(1489,1335320),(1490,106115154485405),(1491,869298094457921700),(1492,16711688244),(1493,589329277375936477927898816520),(1494,7674777890300112208007),(1495,16980574414),(1496,1108007568553853078),(1497,1148536116574019785),(1498,1148557009845076156),(1499,1540282755445891091),(1500,981897982156210240),(1501,1878069767647412269),(1502,1144034165945630846),(1503,62871559003799854209179781),(1504,609136019684333933426464112808),(1505,11437260579116945760281),(1506,136347965464671),(1507,3137817),(1508,13023973324872827199510),(1509,208915598377019),(1510,136354877710377),(1511,968389382095954055),(1513,135254830145559),(1514,1396146124343336982),(1515,9334921797191997907104),(1516,1148544913740849353),(1517,12618036865013211799574),(1518,108312969494662),(1519,11806479192865621934111),(1520,1148555359436914878),(1521,127008023060630),(1522,1932061834005889044),(1523,7932969250889076744342),(1524,127008962420909),(1525,38387896201692564689485856),(1526,115461676867485035196833886),(1527,945889557857517472536567668761),(1528,11437274089915626545177),(1529,1148557009711014095),(1530,140204712624301),(1531,1589840494832894014),(1532,8043748802220925706402),(1533,140203236565158),(1534,314473645684265489936201023517),(1535,14905446628855839596585),(1536,127008761110703),(1537,19647332235236435579551764),(1538,136352864444457),(1540,1116978477883990077),(1541,136347965202495),(1542,6789217058628868120709),(1543,136345951674393),(1544,869295894963937341),(1545,74961333821337757129318409),(1546,1026936177184374916),(1547,74659581981825655412949145),(1548,136354073288905),(1549,9335178503470605254818),(1550,4686035998007800332320),(1551,4686035998005988163615),(1552,8301904129062719357064),(1553,1130538762374013094),(1554,2576128492272046993798201755557932),(1555,980554901272097694701622673440),(1556,139103590490260),(1557,564558995374142371189595635844),(1558,11400231966485950660616),(1559,9076626847212990808211),(1560,631424986976031819071848169606),(1561,106115355779234),(1562,1139516820946182196),(1563,1130504673687797908),(1564,7121289990348714778769),(1565,240188780329932554224498057238),(1566,37781330218940160975044630),(1567,4686036004055785652304),(1568,869298094524833937),(1569,3456759802610970293228846808983953707041439748),(1570,309504657079770810867788259353),(1571,37781330218940159565733910),(1572,118210990350469),(1573,126450615525406),(1574,1035933474190000169),(1575,1035953271506206761),(1576,114362699792517),(1577,13154820243),(1578,963817602948472855),(1579,1040457421293019302),(1580,136905708019893),(1581,1720444885033402462),(1582,1143967638042107934),(1583,1148555360443285679),(1584,6789217068525882196125),(1585,2089209),(1586,136902620135496),(1587,1121521665902821417),(1588,138550613057660),(1589,16912449632),(1590,136900472651816),(1591,136905774383158),(1592,12986944720490987782175),(1593,140202431144134),(1594,69823399128566814393819289),(1595,905331838540906661),(1596,12986944728737324990481),(1597,12986944728737324933137),(1598,12986944728737593425937),(1599,828750302635163781),(1600,8449626707038980866180),(1601,1035950524204638342),(1602,936859236700430472),(1603,9408979019151762096290),(1604,869298094323531929),(1605,819747499681701928),(1606,7932969247039242313876),(1607,8781614059370522738822),(1608,1148544911525945506),(1609,103367843486942513972305945),(1610,125908041703600),(1611,9371765736939972976680),(1612,3579091736498884837398),(1613,4686035996356855111709),(1614,4612122919273859874848),(1615,169881056821280),(1616,7785431311701242953865),(1617,609124836751527081486377599138),(1618,74357424376962982666748038),(1619,631418941461494533986939224198),(1620,828750302635262087),(1621,4538335942979289874454),(1622,37782510954693659118010390),(1623,139653010940110),(1624,125909249466541),(1625,129757876101284),(1626,869299194304897169),(1627,12618036868861838041110),(1628,8301904129062719258757),(1629,626468993438307464420354670624),(1630,1012719580152844817852717539348),(1631,1035925232349929606),(1632,129757473218736),(1633,262463237744553761983627837444),(1634,436899197472735254),(1635,14020966716623856967712),(1636,123709957939360),(1637,11806488200064138469401),(1638,9224480049372071608498),(1639,1585320400517308441),(1640,8449559153044570308740),(1641,7268863942938726662278),(1642,84628017354219986402648089),(1643,10330613566177009647636),(1644,1720444882952609847),(1645,140202632265903),(1646,3579060208549291597846),(1647,3579060208550902226973),(1648,1108012517094449353),(1649,140204511650014),(1650,140202833731774),(1651,123708548612232),(1652,968375087236694163),(1653,125907571515539),(1654,125908175888532),(1655,1139548160517480621),(1656,127008962584740),(1657,129757741654180),(1658,9408708772936409096342),(1659,115457101809195093984813111),(1660,7932969247039242313863),(1661,16711688345),(1662,1108003719927685270),(1663,38386973864487229474471958),(1664,38386973864488878741905433),(1665,16711606425),(1666,14094540948),(1667,19647332235249081641074710),(1668,11806208975237504294929),(1669,4686035980413466574877),(1670,572010483352567839),(1671,7932928714642126086279),(1672,11437553313092724842521),(1673,4686035998006323879967),(1675,135254830145734),(1676,1108007568553951367),(1677,999917328669024391),(1678,1387141674270367764),(1679,1585336894332592153),(1680,11806208975238779346969),(1681,8781690611767021191318),(1682,139103590695076),(1683,14093884496543895789647),(1684,2040019),(1685,10330613570575056158737),(1686,130855843766437),(1687,240188780588186987199350358025),(1688,810733705035423879),(1689,3579060206902842753046),(1690,11806208974138932191257),(1691,968373436022988947),(1692,13208620918393862373446),(1693,11806479192865823432736),(1694,140201759989950),(1695,136903627546777),(1696,1013431975909269657),(1697,58035265456512438152527895),(1698,11437553318590417354774),(1699,11437553318590417379350),(1700,93696436884977388666396697),(1701,140204712845519),(1702,8523251547150365376678),(1703,8818579612809165349060),(1704,1148544913740849359),(1705,140203236311206),(1706,968375085223272584),(1707,1139546510780170408),(1708,79171347292193),(1709,981897982155882520),(1710,99516138307731),(1711,15237433991081979469849),(1712,10330568523584068886553),(1713,1711437685778194461),(1714,12986944728737324982289),(1715,8523409190181364228249),(1716,38386973832963681350492182),(1717,16980418723),(1718,136904097587350),(1719,4612235510914549817373),(1720,31133418915280303409061913),(1721,1585336894332600351),(1722,1035953273653952553),(1723,11363757328497979400217),(1724,10330613552982870097937),(1725,12987210473002788118559),(1726,139103724937380),(1727,950360688592978068),(1728,1585320401457127453),(1729,8449514108251398111364),(1730,125908511432852),(1731,1148557008704413871),(1732,11474446838077608960055),(1733,8301904132363334844569),(1734,828750302635261975),(1735,1035911483957256216),(1736,115465919361883271307444302),(1737,1585336894332985417),(1738,905329640121639065),(1739,9408974511706863960236),(1740,122060220588179),(1741,11363649242107862130708),(1742,569517103203606215920463184006),(1743,85764121763857),(1744,37782510923156367232720925),(1745,1031427681043259561),(1746,119687567288493311217205314),(1747,1022421581367271574),(1748,11474167580812160262173),(1749,19647258425752038611853334),(1750,11437373172956055117849),(1751,1148555359906750654),(1752,74356870835014338048475289),(1753,828750302635253896),(1755,519972560685230346670207241320874834755615),(1756,15237433991081509568537),(1757,10330361345906179227665),(1759,968375085693083795),(1761,1000352269719158943043914375200),(1762,7932928714642595979400),(1763,12130544221903226470881691335905116169),(1764,38386973832966430800666649),(1765,100617461989529),(1766,2251609936497299083896645445173292),(1767,2150098843603716459575852614696964),(1768,124826276812127629019258942),(1769,828750302903738504),(1770,96718677692073663508422681),(1771,14905541226988472623148),(1772,1071986468787331217),(1773,436896996973273119),(1774,119860794826885),(1775,55617340012335922936791142),(1776,93091014645392451370721300),(1777,9408708772937214402710),(1778,3579060197555785949209),(1779,1585406721173233696),(1780,140203236565190),(1781,77075773310498890396647488),(1782,7121267459154894831764),(1783,14610298723676822274079),(1784,7121289988698641997972),(1785,1107989974287311011),(1786,11363433064927097757716),(1787,140204511649982),(1788,1148555358832697527),(1789,129756332417223),(1790,139105067114692),(1791,140203236540614),(1792,1135033558256656425),(1793,9371959419221405409406),(1794,1035947774888738918),(1795,208915598630972),(1797,1711436585125814325),(1798,8265109703064537825376),(1799,1035942826683719814),(1800,6198808639032118452264),(1801,12617964804669790478343),(1802,1008916274606768169),(1803,725163654659670032),(1804,77078097870495646051803298),(1805,76471679389622843269824674),(1806,11363649248705133297709),(1807,869299743725289634),(1808,240186664709748228623375212566),(1809,76775866172376166591283348),(1810,475426708082689692630238068884),(1811,1108012517094187174),(1812,1148554259522642077),(1813,84628386433217747979804692),(1814,9408979002109734609058),(1815,1116984526607818884),(1816,58337681405931764137042065),(1817,436896998113927193),(1818,1148554259522642124),(1819,77077433585028865186873501),(1820,8486466154740724072582),(1821,77077839584549018143350918),(1822,135805055565988),(1823,1391629878721429524),(1824,609126650177158998776142250116),(1825,1035927981732978822),(1826,2150098845719631791801134055735300),(1827,112713432170669),(1828,17614238573113873849913672600012554271),(1829,7674714813513627435144),(1830,106115221495971),(1831,127007486189734),(1832,1148557008704118946),(1833,1391626030229389320),(1834,127007486189744),(1835,136345280765975),(1836,136354743263273),(1837,1117003218775326857),(1838,1117022463114641508),(1839,1071983718800367782),(1840,136345280520215),(1842,2398315440155648008200),(1843,129756332417199),(1844,314465182133603519358027694100),(1845,38386863053417298511839264),(1846,8264843959344669401113),(1847,314467903397401870129397424169),(1848,1144040757645844521),(1849,1148541614467727495),(1850,11363757328498919055401),(1851,8301904129064732737693),(1852,114363102265519),(1853,1121498023382663192),(1854,14130597807717649653791),(1855,936859236700463239),(1856,11363433067675876753413),(1857,9334921796641302511769),(1858,62871559102892240352256136),(1859,702645111263600673),(1860,9150157071043290112029),(1861,1932183892480761888),(1862,1148557007093506231),(1863,127007553093807),(1864,9335092916379678318617),(1865,1107986675685154966),(1866,2150098845719631791801134525636612),(1867,1387141674538803220),(1868,8377207150223629689048501349703702),(1869,10330505479785952755729),(1870,96725429056282854917668884),(1871,1139516821281841314),(1872,139103254085660),(1873,125908712800453),(1874,139100435169308),(1875,16980574236),(1876,1540300897656692758),(1877,314473646274561299195126587417),(1878,11364311342172256772116),(1879,9076838540037863366854),(1880,11363649245956488470569),(1882,124825391327875843876003871),(1883,1144040757645615145),(1884,18135916674775919785852948),(1885,869299194304995481),(1886,18135842874288826065534996),(1887,29319661129369800717606937),(1888,232759023736076107084845989908),(1889,136352864460841),(1890,136354743509033),(1891,232759023736076107085114449942),(1892,4685864846376405737503),(1893,869299194305093801),(1894,84628386433217748785111057),(1895,1117002668414541833),(1896,139650796011693),(1897,1585320400517718047),(1898,9408979025199747293346),(1899,828761847507263621),(1900,136905708019881),(1901,83568722632727),(1902,105565935550637),(1903,250093206342352544623625445398),(1904,38388006895683748143300637),(1905,29318849450111458238210070),(1906,8523364151435908800665),(1907,16711442534),(1908,1040455772629704887),(1909,1062972121566273712),(1910,127007486189704),(1911,26296350433634148407255060),(1912,6641530511650326749316),(1913,136354743509065),(1914,215421213909605466986906886161),(1915,65894242622850078675615876),(1916,28412966787176825497002004),(1917,12618036865012607639574),(1918,9334921796641302454417),(1919,5152356036371258429598217520226473),(1920,1585320400316342304),(1921,11806488200064071442464),(1922,515044718533180521813973803150),(1923,864776896872185889),(1924,85768417058849),(1925,1139536614437535948),(1926,936859236566245521),(1927,7121298996998213673105),(1928,69824827285535),(1929,10330415394599735599109),(1930,11806208965891655467037),(1931,1135017065582485545),(1932,869299194036617249),(1933,1010191112170163810792387452994),(1934,14093884489946221633567),(1935,1365185175439622160390),(1936,15089733919008555704326),(1937,15369576611),(1938,114362699776135),(1939,12618036868861837647879),(1940,7674750865952830988453),(1941,10330316308810393894920),(1942,900819987944882217),(1943,32038674262801896899411984),(1944,126459138613289),(1945,9408852909568250470560),(1946,9408807866424211587205),(1947,14647012049144898576388),(1948,37783433305411991298613273),(1949,9371981930072179581093),(1951,38388006895679900658098201),(1952,12986944728737795022865),(1953,540419908405385789073630399235132445892629),(1954,74356280566225577106915463),(1955,19647332235249081842401300),(1956,12953510051),(1957,136352864460901),(1958,9076811512392852299977),(1959,1062963875161890992),(1960,37782510923150869070585881),(1961,7932987261437885997188),(1962,119697676230352539455176748),(1963,7416370328337436999816),(1964,68009752068149049088393352),(1965,55616491349508640773226512),(1966,140203236565127),(1967,8301904128513567596697),(1968,13758783636),(1969,1135032464383246447),(1970,122060220711091),(1971,55617266225352479594782781),(1972,4685909879623765975069),(1973,37781330218942360132517910),(1974,58337681405931764606984354),(1975,7637744768020833730696),(1976,255041944922882352690147565590),(1977,127007083225174),(1978,8412372896833289904169),(1979,8412471982622296277095),(1980,7121289991448763343008),(1981,1144050650632871967),(1982,9408974489714014150812),(1984,115462211051653),(1985,1148524020133961863),(1986,846777897163571353),(1987,12617996332615759814681),(1988,62569032400989367489888392),(1989,1108009218089869462),(1990,1144024264971444265),(1991,1589839391965487140),(1992,14352044306644888551455),(1993,215419702752330945951726510088),(1994,1035945575529382021),(1995,981895232839811205),(1996,1035927981531652233),(1997,19647332235249081842376729),(1998,63777921358654241313570964),(1999,138553499181212),(2000,14130777965446639697951),(2001,2535462150797482577205063485456408),(2002,4686035980413802119199),(2003,4686035980411923062813),(2004,314466089897960452498001231894),(2006,8227810873904600678432),(2008,58337681351883070110957725)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730340,get4 s2730340 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730340 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x235a494c20b1aed 0xace159841f145a 0x56441781e100c5 0x1d3c5068709137e) (w 0x494118833b0e92 0x235a20fc1b1060e 0x2494495841f13f2 0x273445089ff158e)) (q (w 0x344220fccfb0566 0x47461645598ab2 0x214403180eb137e 0x6c40f281ed105e) (w 0x38fc4df4063860e 0x47450fc30701d6 0x2b5e7668c64958f 0x2a1449582310de5))) (q (q (w 0x1fa456b87011326 0x6c4563882f03c2 0x18c4938851060e 0x228420f835f11ae) (w 0x18e67d82b3139a 0x18c49789cd09a5 0x20dc0928ede80c7 0xc1c3f685f1126e)) (q (w 0x17c446f441f8d46 0x107e516841f09a7 0x107c4a08a9d1269 0x2a142e28c631126) (w 0x107e2bb8a2d0d46 0x2264411897b19a9 0x107c4528c6d15be 0x6c463185770ad2)))) (q (q (q (w 0x1a1220fca2d0d46 0x35ac6ab889f0846 0x21e220fc31b083e 0x134a211c0630636) (w 0xd7c5428a9d1e22 0x2a1454e8c4b0d12 0xd7c645868906be 0x17c441b46858d12)) (q (w 0x228a379c8351046 0x1fb434287e998ce 0x224c1d986f303ca 0x1a8c54285c518c6) (w 0x25542f8895e90f3 0x264c59448a19162 0xc1c2f889650e7a 0x20d450689be958f))) (q (q (w 0x1fb419d81e50e92 0x27b44a78a9d0462 0x224c1838ac7126a 0x1a8c54285c518c6) (w 0x27b643c868906be 0x2a144f684d311b9 0x1fb2269c68906be 0x224c379868503ca)) (q (w 0x228c54285c518c6 0x2112342c4d30d46 0x1a140758af307e6 0x21e426988991146) (w 0xd7c2e288931142 0x1a245428c630d46 0x18c159841f0846 0x18e67d860d139a))))) (q (q (q (q (w 0x161c64c864d14c9 0xd7e11881ae8567 0x35da031c0631751 0x16944ec441f94d6) (w 0x119c24244238cee 0x18366698af889a7 0x25a21a9c35306ed 0x168446346858616)) (q (w 0x1b667b686d88de7 0x210a25fc4bf0c39 0xbdc72347ed88c6 0x21e621e84849087) (w 0xd1a440c88106ed 0x1872449c03f007a 0x3d4c43c48a184f2 0x2fe243cc1450286))) (q (q (w 0x19fc0a18b171f16 0x27661808f5892d3 0x6261e481890335 0x37b20cdc27d0146) (w 0xdda4f6c13901f2 0x306c1bb4a6b974a 0x2b1e2c18494953b 0x32fa56bcc691031)) (q (w 0x2ca62148ecb1922 0x2cd666e81b91939 0xfda5b7c025093d 0x8421fbc6f90eae) (w 0x16ca3abc31f01ca 0x58c4a54ba59f1e 0x301e541852e97a3 0x22ca60dc5891091)))) (q (q (q (w 0x32ac6b74c4b98c6 0xffe1ff8b3698cb 0xf2a3e1c7c302a1 0x9641bb43cb8802) (w 0x2cde08f8e2084b3 0x1efa633c1cf1dc1 0x289c54d47bf8a0a 0x322e6b78826944f)) (q (w 0x179a450c8a10c89 0x1cda64ec62b08de 0x33844fb4cab8576 0x2782085c10b0cca) (w 0xaa430e487990f2 0xd0e18a834293c3 0xa3a65fc3a71a39 0x1c0c38489990ec6))) (q (q (w 0xf647b5428f8756 0xe9c0e28fa299ab 0xce4187833c99bb 0x29d2187c3350866) (w 0xc1c12b4a758c6a 0x95c3e58a6c84af 0x18341bb4257874e 0x345669f83768c1b)) (q (w 0x163c1f981b914c9 0x30fe2c38c3e94cb 0x95a69fcf110fed 0x35741bb425787c6) (w 0x1b9e34686e69abb 0x20c2084c10906ed 0x13cc6284db58aee 0x31560928c5489e7)))))) (q (q (q (q (q (w 0x2d4a6dec00b1ded 0x1ddc3d5878b1b92 0xaca6e0c455087a 0x38444584dc987c6) (w 0x38262678eae9bdb 0x20c26f6cded1135 0x1c02418c8f1075a 0x75c6e44aa99552)) (q (w 0x11545a34dc9824a 0x4360868376968f 0x22126dec0111b79 0x16ca708c68d07c6) (w 0xe947cd4bf797ee 0x2b545528a189c43 0x269250cc0ed00ba 0x4742c783f31792))) (q (q (w 0x1a346c48d46934b 0x2f2603188ee954b 0x36260ac80e51179 0x347271fc3e11879) (w 0x5623e3c6a90f8e 0x6840be4e47917a 0x7d4482851301a6 0x3d0c3888abb0412)) (q (w 0xcd421987310e6a 0xcec1168dad1322 0x34e18381251326 0x5f60758e53137d) (w 0x68607583b30f8d 0x7d61d882950d51 0xc1c4df8e7501a5 0x8b61b7837681a7)))) (q (q (q (w 0x200214ac3ad14d9 0x1a3454747c7967a 0xb0c13c8b12951f 0x28741328ce68587) (w 0x18e2132c5050c92 0x1cc3ef82650586 0x3bfc64184d70ace 0x2a1434485690d46)) (q (w 0x15a45e8426598c6 0x1d443eb89e90587 0xdbc09283771a8e 0x2cf4344892511ae) (w 0x24c42be85ad0d46 0x23bc572880918c6 0x23aa132c06304ca 0xf8c1b783771c42))) (q (q (w 0xd8c46b837511de 0x18e63448c631262 0x18e631c8ae51011 0x1fd2475cae51005) (w 0x15a42b581631a16 0x332434481b11cf6 0x273413288eb15ca 0x2b9440d48eb8c72)) (q (w 0x380a475cc6311d6 0x318c31c848f0ab6 0x15a43ff8bbc943b 0x11242828b730ab6) (w 0x318c31c8a1d088a 0xdbc07e88ba943b 0x4946b6893e86df 0xe9407587c30226))))) (q (q (q (q (w 0xddc183856b107e 0x1e240e9829b06de 0x1fc04280730fe6 0x23ac1328a1d00a2) (w 0x318c31c89cd1202 0x30f21b7cc630f42 0xf8c53e47a187c6 0xfa442447c3860e)) (q (w 0x6c44128a4515a6 0x18146fd8b728fe7 0x1f2c0a886ad00a2 0x26fc3a186e90e12) (w 0x2ee418383b301d6 0x23c446888291a86 0x15ac2ad83770fe6 0x14144f585670362))) (q (q (w 0x9543468cc90d12 0x2cf41b788eb139a 0xb0c13286390d46 0x3ca42b742658b5a) (w 0xdda1b7c4ff088e 0xdac1bb43c5878a 0xef627d83bc86d7 0x28b444c8b0318d9)) (q (w 0x1fb2223cc631166 0x6cc50f46398ce2 0x1fce3a88a628fdb 0x241a412c66111a5) (w 0xdda45dc1e10602 0x3b40ab48d3972e 0x3a7c21548eb80ba 0x275c45c442b885e)))) (q (q (q (w 0x288c27948b99786 0x3040208e0e920f 0x30626d809d15b2 0x342a26dce070561) (w 0x245c36349cd836e 0x22f456a49178c62 0xe9c371870293af 0x12842d280da93d7)) (q (w 0x22c4373884481b7 0x318c45984471136 0xc5618a8376943b 0x287e0eb89eb02b5) (w 0x29c2522c68f14b1 0x29f2276c60709da 0xe9444281d10c9e 0xda61b483769577))) (q (q (w 0x2b560e480eb1d39 0x2f8a56ccc8906ed 0xca41374b03827e 0x84c1bb4b1384d6) (w 0xdc61b883768427 0xdda195c32b06ed 0xcb41bb432f865e 0xd661ac8376865b)) (q (w 0xdda1dcc3b906ed 0xcc41bb43c38786 0xcce19983768663 0xdda088c31b0221) (w 0x3f41bb40f781ee 0x416082837681fb 0xdda087c10f06ed 0xd9c1bb43298652))))))) (q (q (q (q (q (q (w 0x86610c837686cf 0xdda1aac35506ed 0xc441bb435786ae 0xf5618d83d48623) (w 0xdda193c32706ed 0xefc1bb43138626 0xf061e08376877f 0xdda10dc21b06ed)) (q (w 0x8841bb421f843e 0xdfe18d837e8443 0xdf21bdc31b06f5 0xc6c111437d8636) (w 0x89e18d82268447 0xdda114c31b0451 0x2b141bb4aa19542 0x25f64be8376958b))) (q (q (w 0xdda5a1cb4306ed 0x2c2c1bb4b4b9696 0x2a9e55383769617 0xdda578caf106ed) (w 0x2cac1bb4a5594aa 0x2c1e58383769657 0x2dea5a4cb4906ed 0x1b341bb4b7b8636)) (q (w 0x1f9e3f383768d9b 0xdda5cbcbe706ed 0x17ac1bb4ba7974e 0x21de43b83768bd7) (w 0xdda4dec9bd06ed 0x2cb41bb4bb998c2 0xf461e88376965b 0xdda5deccd306ed)))) (q (q (q (w 0x2cbc1bb4be39a6e 0x2f9e18d8cd0965f 0xdda624cc4906ed 0x21ac1bb4a5f94be) (w 0x96e12d837690d7 0xdda606cc0d06ed 0x280c1bb4337866e 0x31866ca83769407)) (q (w 0xdda5e0cbc106ed 0x2d841bb4815902a 0x2c7658e837696c3 0xdda636ce2306ed) (w 0x368c1bb4c899c4a 0x27ce4f9837699a3 0xdda080c10106ed 0xc6c6ab4b6b96d6))) (q (q (w 0x1136226837699a7 0xdda4c6c98d06ed 0x3d9c1bb4c17982e 0x2d5e5ab83769a6f) (w 0x260a640c31b1901 0xc6c77849838636 0x355e6f883769a8f 0xdda6b6cf8506ed)) (q (w 0x28041bb4c5398a6 0x36567c183769403 0xe520fdc1fb06ed 0xd441bb43958636) (w 0x316662c837686a3 0xdda615c31b1855 0xc6c1c84cb19962 0x34c618d8d308723))))) (q (q (q (q (w 0xdda5afcb5f06ed 0x28941bb4ca39946 0x31a66348376944b 0x22da61bcc3706ed) (w 0x35fc1bb48b78636 0x368e76b83769aff 0xdda6e5cdcb06ed 0xf1c1bb4ad795ae)) (q (w 0x37c67ce8376878f 0xdda1a1c34306ed 0x2cc41bb486f90de 0x31e06383769663) (w 0x360a594cb2906ed 0x2e541bb431b8636 0x2fa65f48376972b 0x3221bbcb1306ed))) (q (q (w 0x4c471f4b138a06 0x7ac2828e849b07 0x380e10383249bf7 0x2cfa703c5f31249) (w 0x17cc0314dfd9bfa 0x2a1449b83751146 0x38960768e809c47 0x38fe34f83130cd5)) (q (w 0x1ab410283970661 0x39ee1f084189cc7 0xefe18983bf0661 0xb422a9c553030d) (w 0xa0c1e98f7d084a 0xb462b688fc8507 0x2192212c6771761 0x12d44034bb18b3e)))) (q (q (q (w 0x266c6b14e818a9a 0x2ece28b8bb29337 0x180a742c0e3134d 0x3a7e742891912f6) (w 0x2172757c64d1add 0x26d44c8811315fa 0x38861f08e2095fb 0x22e2759c6a31235)) (q (w 0x22e642e896f07e6 0x205c472883b12e2 0x2f965f2874e9d97 0x6b435f82bd1619) (w 0x182430380cf0356 0x1722067c3f30d1a 0x6ae4cc879d1cc6 0x33e34680cf0ee5))) (q (q (w 0x33c186868d1b6d 0x1d4438f87d717ca 0x44c26185270e9e 0x6cc2e089630a82) (w 0x33e303860907e6 0x2c344fe85950edd 0x1b4c329830d0466 0x182430380cf0672)) (q (w 0x3d9426184330356 0x44c29284431d96 0x258c5fc859f0a2e 0x15ac41d813b102e) (w 0x3546c289530b82 0xfcc2b4896f0d1a 0x2ecc4b8854110ba 0x156c00a863911ca)))))) (q (q (q (q (q (w 0x33e009856712d2 0x33c3818ac316e5 0x20ec0d9811317f2 0x217409d88170ad6) (w 0x156c00a86390a82 0x18e44ae80130ace 0x159c2ad801514ce 0x23545b740cf8a2e)) (q (w 0x123206ac523090e 0x14140678147007a 0x3d3433f84630a82 0x26ec24f41478a2e) (w 0x2e8c231851701aa 0x167c0a3814d1a36 0x159c3aa8505019e 0x334c34040cf8ab6))) (q (q (w 0x51e0f384b881ab 0x19dc34e85a50d89 0x6b624085388357 0x3032240c39715a5) (w 0x1974197453983d2 0x16562d08f328a83 0x6222e4c1b91ae5 0x674531418984fa)) (q (w 0x59a304c3070676 0x341a31cc071027e 0x214a369c307074a 0x1d56631893f1a1a) (w 0x88a3b7cc63127d 0x1734292802b054a 0x1dce32c865b1c7a 0xe9c1d28db51279)))) (q (q (q (w 0x1dce3b986808f3b 0x1752429c2311219 0xbb4214490d8436 0x24ec57287e8927f) (w 0x25a667d893a8fd3 0x26ee4bb89ef15cd 0x24f41d38a3b0edd 0x1a241b8830701aa)) (q (w 0x24dc68188d90462 0x25a447888a3150a 0x24ec572893b0fd2 0x1fa628d8c1481ab) (w 0x25a655b829d0c85 0x1b661ae8ebb0db1 0x3ab2531c10319d9 0x32843e74ab786ba))) (q (q (w 0x15ea3e7cceb1e46 0xecc3714ac3896a 0x12dc2678dbc95cf 0x199422485cd0916) (w 0x33ac7918ca10a32 0x16244ef44b78f9e 0x25bc42e8ae70372 0x10f23e7c9491076)) (q (w 0x277e247848500e2 0x110424580871901 0x2d0c6758f23087a 0x2dbe25b8f810892) (w 0x12dc5a18ae50ee5 0x3843e74b738892 0x15842358b7301aa 0x2dbc03880110916))))) (q (q (q (q (w 0x13946768a631686 0x277c27a8505096a 0x112467584b71f02 0x3c2c2bd44b79e46) (w 0x239433c89708f9f 0x72c1d98f93183a 0x25bc4a4883b1276 0x8141318689102e)) (q (w 0x14425b8a4b0cd6 0x161c63349df8a0a 0x25c44b7883b0fe2 0x142431d86c50d02) (w 0x72c1d98f9294c7 0x205c4b7883b11ca 0x98c12e8687069a 0x12dc5318cf3040a))) (q (q (w 0x1a0449d4a6380a2 0x253456988da96df 0x2cf41d981c711e6 0x1fac406806318c6) (w 0x298c4a4894b1066 0x141425b847b16de 0x14ec4ef86590a12 0x4440448d4701ae)) (q (w 0x15842a88ced004a 0x13d43e785190a9a 0x121425a85050a12 0x35e25b84490916) (w 0x240c2b985610f9d 0xac17e82229207 0x210e2b788471086 0x7b467680250111)))) (q (q (q (w 0x320c51785bd116e 0x1f7c28284b70892 0x16f405f86489297 0x9445b8cec817f) (w 0x88a2dec44900fe 0x2f144cd48b784c2 0x252441d89710396 0x1a8c0d5881712de)) (q (w 0x123c2ea84e50c76 0x1124012802b1f2e 0x960678d85096e 0x263c6cc89b31d95) (w 0x3c8c012843d1a8e 0x9628b8d85096e 0x107e2b78205083d 0x2aec4c7c19d02a1))) (q (q (w 0x1c5447e87090322 0x35dc3a088430e86 0x107c14d8c6310ba 0x8146c280e10396) (w 0x123c028857b0ade 0x33c481854d1586 0x88a20fc3b30892 0x318c3438f3b06de)) (q (w 0x107c4a4436f8ade 0xdbc40b896f1076 0x2b0c2b7848f004e 0x942a685350af6) (w 0x112406784691206 0x11e2012c0d7096e 0x382a1b7c4970aae 0x1ba432287cb0c0a)))))))) (q (q (q (q (q (q (q (w 0x23f41118d7704c2 0x3e7c26c894b1a5a 0x38e423c84830b7a 0x205c01280d70892) (w 0x25bc102883b096e 0xa6c33a8ccc883f 0x72c6768c1d0532 0x1f3c4a485190aa2)) (q (w 0xecc20f846510ca 0x205c06b836f12de 0x9449d883b096e 0x34b445b86448533) (w 0x306401584d91c72 0x30a43078baf1d22 0x35c22482990ac2 0x9449d84b7102e))) (q (q (w 0x2a3c70c89708533 0x2fc044860505a6 0x252c47e81c90c92 0x120c2de8f9f09b2) (w 0x38e4641847912de 0x38f467882dd0baa 0x3c8c40b883b0532 0x9406b84b70892)) (q (w 0x11ec13287728533 0x285c7cf42dd8892 0x11e424184d905ba 0x9414c8a851c72) (w 0x15ea012c44901ae 0x19940398b770fbe 0xe446768c290636 0x112401280051a62)))) (q (q (q (w 0x13d42444025896e 0x146c6de8be7087e 0x134a06bc4491e46 0x246a14cc01109ea) (w 0x142404482630d12 0x110424584851496 0x35c67680fb087a 0x158c14c84b71e46)) (q (w 0x35e22480250aea 0x158c06b85bd1f2d 0x127a012c449004a 0x19946de8299089a) (w 0x4342ba8ced0ac6 0x11240128c531e46 0x121428287ce81af 0x3c8c21e8499093e))) (q (q (w 0x35c224802518a6 0xa6427f8f2485bb 0x113433289bc8533 0x112414c82dc8637) (w 0xd7a16ec0250636 0x22bc47281cb0b0e 0x20ec40b895d1292 0x12dc362829b16de)) (q (w 0x1544070855b01ae 0x17541948e410b86 0x196468c866719da 0x314c791831b094a) (w 0x146422480250a9a 0x1e7c2ef435f85ba 0x38ac118870106df 0x25744a488af11ca))))) (q (q (q (q (w 0x12dc5b7883b102e 0xca4720835f0c3e 0x3842ad80d70baa 0x170c2df866719da) (w 0xc6c25286591a32 0x942a68c531e46 0x115416e85190892 0x252461f897086bf)) (q (w 0x18ec3628b6f12de 0x15842ad835f0c0a 0x346479284e50aa2 0x3c8c18d84a50cb2) (w 0x1124012854d18a6 0x23621afc2dd0a32 0xdda1c8cab918aa 0x1341af890d0c7e))) (q (q (w 0x3c9432c86810082 0x314c791831b094a 0x9416e851919da 0xb243f5435f8892) (w 0x1d1c6bc43779b3e 0x25243f88377083f 0xd7c245888b102e 0x35c25b86590d02)) (q (w 0x146467680e10ab6 0x1294792850909ca 0x314c791831b05ba 0x205a1afc449004a) (w 0x1fc445781cb083e 0x1a2441d88171292 0xd7c525821b0652 0x38479284e50a12)))) (q (q (q (w 0x156c28c84a519da 0x314c06b831b05ba 0x12dc2248f23004a 0x35e0258f44804b) (w 0x36e4649883d0071 0x26d44c88587024a 0x2f041228ca28073 0x399c52a42458622)) (q (w 0xc6e788885c85bb 0xca665e80551e41 0x27921afc5930b5d 0xdde4da89910b0e) (w 0x3d0220fc6790d01 0x336439a444989de 0x1a8c457444d8dba 0xf8409886d28907))) (q (q (w 0x2e141f48a988913 0x37b40db8c4b09a7 0x15a42b588b11046 0x22bc223889b108a) (w 0x22ba27fc4831146 0x232444c451998c6 0x228c54288a90bfa 0x22bc223889b0906)) (q (w 0x14d468187fc8a6b 0x22cc27f88a5115e 0x83422645518a32 0x1f0c55f89b501de) (w 0x4ac099882b0eba 0x1b4c18388a71216 0x1a045aa8cd3074a 0x1ff42a88899192e)))))) (q (q (q (q (q (w 0x14644598adf0a6a 0x226c44e88ab03a2 0x22a424188a3088e 0x13fc4528a1d150a) (w 0x15dc4114447915e 0x13fc4528a1d088e 0xe9c26d4447915e 0x2e420d444d898e)) (q (w 0x32dc49d40b7816e 0xdcc22340b9925a 0x201c5428e0486e7 0x131e2cd88068907) (w 0x25c226dc1251309 0x6dc24444ff8636 0x14661f589b08913 0x6fc08e83f3132d))) (q (q (w 0x15463e384468a6b 0x39222abccd1088d 0x17a22b7c5b318e2 0x29c22cdc5e51c76) (w 0x232446c41cf839e 0x1a24339837a8b5f 0x103c2dec2550d02 0x9412c45bf81aa)) (q (w 0x15a449980d51016 0x2a1449b8e070b7e 0x17408b8c268b7f 0x1e5c0ad81551e02) (w 0x8b434445df8e12 0x1e742df85e5888e 0x15a43aa89328b7f 0x388c34445bf8b7e)))) (q (q (q (w 0x34822dfc5bf11e2 0x11ac58c463b8eca 0x26f4067843b1c1a 0x318425b8c1710ee) (w 0x145c5a58b7506d2 0x150434189488c7f 0x30540da802f1842 0x2d2c28b810906d2)) (q (w 0x2f8a0dac0d50c7e 0x10ec1e283b90aa6 0xda45a58b75177a 0x2c842bd463f8212) (w 0x235458c854d13e6 0x5ac09a81eb0082 0x4241b4813f1952 0x6d225dcb4b0976))) (q (q (w 0x2d2c25d863f08a2 0x377424341b581aa 0x9c613884468af7 0x111a32cc3c50665) (w 0xbb4218421b8436 0x1c5618a832e8d07 0x3dcc2e740f781ee 0x5042008b968b9f)) (q (w 0x42425d860c8e83 0x31a4590874786d2 0x12ee25d863e8eab 0x239433f814116c1) (w 0x1f044da885d1302 0x22341cb87d90d56 0x6d406a87470d1a 0x246a31fc0d50eaa))))) (q (q (q (q (w 0x25c23aac13b027e 0x18fe06a8d150c7e 0x34541e1888d0a29 0x1f46bf84768ee7) (w 0x414002816b004e 0x12e60af84b888ef 0xa0a3cecc3718bd 0x9442e2866b0d82)) (q (w 0x1e7410c8221064e 0x12e40b781e70166 0x1408284770a66 0xda43b985a70976) (w 0x2c843ec87410cee 0x22341e183fd078a 0x20946d740b39a2a 0xf141e183fd0b5a))) (q (q (w 0x1f6405986371642 0x9460828d15111a 0x12642a386611b5d 0x61c5f182510eaa) (w 0xee41e285a5012a 0x2cc31b83c307fa 0x145468a888d0fb2 0x6d468a888d0786)) (q (w 0x1a2059c0d50c7e 0x2cc3a3406983ce 0x25450440b381aa 0x6d6331832c830f) (w 0xff41448b4d0851 0xa0e39080a884a3 0x16a2193c6291799 0xc9c362864709a2)))) (q (q (q (w 0xa941098953088e 0x149c6198251043e 0xda40da89f30166 0xc4c6ab81fd163a) (w 0x6d61b48a1b131a 0x87e1b489f315c5 0x239442e8a651075 0x4c415942518d1a)) (q (w 0x23944a4832790ba 0x30cc14d842907ae 0x7f41b483130622 0x6d456c81b11aae) (w 0x87c1b48d6d0166 0x3de4189898c836b 0xda46ab81b503d6 0xda443b814a836b))) (q (q (w 0x32a40b480b30a4e 0x7f61b481eb15d6 0x341475184f91e09 0x156c59782250a4a) (w 0x2e6c58382cb0a72 0x1b3400980dd0fb2 0xf1405985270296 0x32a40da83b90786)) (q (w 0x3760f5836902d2 0x30846d18ca90119 0x7f406e81eb06d2 0x149c19b814a811b) (w 0xda40598ca902d2 0x2360fe808d03d6 0x192469e80250a19 0x51c3188a9b15fe))))))) (q (q (q (q (q (q (w 0x2c841e187d907fa 0x2e8c619808d036a 0x3760da83b9029a 0x25c20a3c4b71281) (w 0x31a41e2894904a2 0x37404681b51642 0x262c42e408d96aa 0x2cc4fc897d0226)) (q (w 0x2dac77940dd86d2 0x2c84634868d12e2 0x21720a5c08d036a 0x1e5c06e829b0b92) (w 0x1aac3e087c91322 0x372c1cb883b0296 0xf145908c69011a 0x3760598459036a))) (q (q (w 0x36720a5cb950119 0x153c3f382451f3e 0x24b425b8c1718ee 0xf1459080b30a4e) (w 0xf0c70f8dcb04b6 0x6d45ba87d907fe 0x52c046831106d2 0x52c06e895c8167)) (q (w 0x6d45ba87d907fe 0x2cc046831106d2 0x2202059c14b1292 0x2cc04681eb16ea) (w 0x1be0378446811b 0x642046c1090119 0x2d2059c7170c12 0xbd451a80c909aa)))) (q (q (q (w 0x37603a81e704f2 0x52e46e84b711ad 0x1aba0dac5670905 0x33d447241fd8766) (w 0x4fc67d867710b6 0x87e0a68ba31712 0x32ba122c6130c8d 0x87c68c825b99fa)) (q (w 0x2e2409f816d03d6 0x87e6aa814d1746 0xa662b085230531 0x33ec10f867f11c9) (w 0x17c46158446843f 0x33ec4ae808d12a6 0xbd617e8c948537 0x1cf43a189930165))) (q (q (w 0x111c1188d1d0167 0x25414d8e8105ea 0x2341d9899b12e2 0x20ec0b580e10362) (w 0x63c4ae885d026a 0x252449684ef043e 0x33ec3f8816d03d6 0x135c2be813f00d2)) (q (w 0x2ebc4b7429b809a 0x33ec26b829b05eb 0x137c2b085aa8537 0x25c44cd896f009e) (w 0x4d441d8b190cee 0x7ac4a4892d09de 0x2342be80690fe2 0x33ec09f816d0362))))) (q (q (q (q (w 0x16d43f9879a809f 0x13bc4b8885d07e6 0x8ac67d808d125a 0xa6c58c8677009e) (w 0x25240d8821f0afa 0x33ec3f8816d03d6 0x111a027c13f00d2 0x326c17a406984da)) (q (w 0x346c4b883f30b1e 0x21744a4804f1366 0x87c67d808d1076 0x4fc0b681eb026a) (w 0x9b65148446809f 0x326c4b7829902d5 0x4d441d885d07e6 0x25c429d857d011a))) (q (q (w 0x35545028b190cee 0x13c67d813f001e 0x1fe42e7404f843e 0x133c324421f8a4e) (w 0x37a431488bf1922 0x354432f8ce28537 0x4c45ac42f58b4e 0xda622a8d52866f)) (q (w 0x1baa1ffca570e91 0xbdc156447786ba 0x12ee1fe842c8973 0x2b3a26ac61719dd) (w 0x2a1449b44f983ae 0x4f42b580168a1b 0x2032299c86f0272 0x14e65288855037a)))) (q (q (q (w 0x151e7438e6d1019 0x213c0e680750fb9 0x1d43ed454f903a 0x153c0db81c1002e) (w 0x5a4654816f0272 0x1d61ab81090362 0xd5c2a7c1b102d1 0xd5c299807510ea)) (q (w 0x6c40b780750316 0x1d61ab807510ea 0x14ce3d581c5109d 0x14cc6068d590719) (w 0xd5c0d8813d0272 0x4242a7407580ea 0x205a03ac35700ea 0x1a241c6c85d037a))) (q (q (w 0x72440b453380ea 0xd641c6454f9076 0x111a03ac0750a66 0x2a1448d4533967a) (w 0x1dd42f985ab910e 0x1d6a2e4c43b088e 0x187c664864905a6 0x1f5c4f486b90afa)) (q (w 0xcf44c987510eba 0x318c3c4868d07c6 0x18c3c788710462 0x11ec282888d150a) (w 0x111c3c581250b92 0x17bc77345c98876 0x10ec22787671236 0x21b22e7c4450eea)))))) (q (q (q (q (q (w 0x1df421d85c91e92 0x246a304ceb30ad2 0x182431bce4d06ea 0x182621d8ba30876) (w 0x172443688c91119 0x10ec304840b1d66 0x1724132891a8b93 0x9962e7845308f6)) (q (w 0x10ec13285691121 0xcc434681a084cb 0x18143c6801707a6 0x19cc2b585230efa) (w 0x22343408d2510e6 0x80413d8bdd0882 0x10ec304840b050e 0x318c48d41a184ca))) (q (q (w 0x68621d81a1112a 0x10ec100c6a31119 0x33ec48d42658f16 0x10ec3fd840b04f7) (w 0x1e342fe887088a7 0x2254631888c8b93 0x111c59e85c88b9f 0x1e3c2f785f100c6)) (q (w 0x1d9c0d087ab150a 0x10ec2e7845304ca 0xdd472642659236 0x1a341f18a8c88a7) (w 0x2cf443645c983ae 0x114c43888690b92 0x2e8c3c785f3088e 0x1dd4302888d150a)))) (q (q (q (w 0x1eac21d8f2310e6 0x994692877d0342 0x10ec2e7844117ba 0x6841018f768343) (w 0x2e62132c77d0b56 0x15cc24d84a90812 0xa0614382810cda 0x1e242fe85690f55)) (q (w 0x2cf43c7878d0502 0x8043c5888d150a 0x1df4205887104ca 0x18a132c6370403) (w 0x80c3b3888d0bea 0x1df413284470342 0x2af422342018402 0xdd4182876701d6))) (q (q (w 0x18f43358dfd06d6 0x1104031866d03ee 0x13541fe843f0342 0x1eac0e582010d2e) (w 0x5c48d877d0ad2 0x1df2101c77d0aee 0x28b43c642658aee 0x161c22c8c07024a)) (q (w 0x1e240d08af90f16 0x201c03184830406 0x80424c849f094a 0x1eac13280170396) (w 0x2ea2101c77d0ad2 0x201c13282030222 0x1264252849f029a 0x9ec6ad42038402))))) (q (q (q (q (w 0x1264252849f0406 0x32047ba42038402 0x201c2418ae5088e 0x129424f81a10882) (w 0x6845a182010932 0x1e22132c201087e 0x372413dc6810cda 0x1ddc5628a0b0f1a)) (q (w 0x201c13287990406 0x127c25284990efa 0x15dc08842038402 0x10fc0d082030a4a) (w 0x806132877d0402 0x804101ceb30f15 0x99676c84468403 0x227a140c4d11d01))) (q (q (w 0xa1c0c2440b9ad6 0xa1e2fd8394830b 0x27621cac08d1be1 0x30d4063443b8a16) (w 0x10fe24b882c818f 0x22ea06dc67701b5 0x100c49f44538a06 0x12662018c5e8907)) (q (w 0x3224dc3111945 0x3a4c3a6400d8a3e 0xfe62fb83f8894b 0x3720dec1bd1cf5) (w 0xe9c69b40dd800a 0x147e2fc89ce8953 0x29a2d5c5f70f49 0x19d42cd40a78596)))) (q (q (q (w 0x2fe28580be8b37 0xb722e4ccfb156d 0x7fc59442dd8d62 0xde61bc844683ff) (w 0xbc422345cf8d12 0xbce179844685e3 0x111a10ac215088d 0xb9c22342138426)) (q (w 0xbee17d844685cf 0x111a17ec2fd088d 0xdd4223436386c6 0xd6e1ad844686eb) (w 0x111a1b3c367088d 0xba422342ff85fe 0x986130844685d3 0x111a040c081088d))) (q (q (w 0x21c2234085810a 0x1ee03d8446810f 0x111a03bc077088d 0x1cc223406b80d6) (w 0x86610c844680e7 0x111a1b0c361088d 0x8e4223435586aa 0x8ee11d84468473)) (q (w 0x111a11ec23d088d 0x90422342438486 0x85e10b84468483 0x111a10ec21d088d) (w 0x974223407f80fe 0x98e131844684bb 0x111a11fc23f088d 0x9a4223422d845a))))))))) (q (q (q (q (q (q (q (q (w 0x99e133844684d3 0x111a137c26f088d 0x954126426b84d6 0x92e12a824a849b) (w 0x892127c255049d 0x954111422584aa 0x89e12a82268447 0x2221c0c2550701)) (q (w 0x9541bf408984aa 0xdee12a837a86ff 0x3a7a12ac25506f9 0x86c2e8437d83ae) (w 0x17441528222888f 0x9042f442238b9a 0x122e043848a8b9b 0x174647a84b711dd))) (q (q (w 0xd222f4c4010db1 0x247a2fbc67916fa 0xecc0e745f986e6 0xb16162824a839f) (w 0x17ee18883571ad9 0x246a2e6c67d0b99 0x88c7ba46098b9e 0x11040d083710c6f)) (q (w 0x182448d8a850f1e 0x18f61d689b68c13 0x182648d86090d11 0x18a45a9843d0bc5) (w 0x2b4a21ec7890882 0x34a429245e3874e 0x18240d081111236 0xd6c21741118ad6)))) (q (q (q (w 0x1e644e1884e8a4b 0x2a143c784590c12 0x18dc1ba463f80c6 0xf5c18081e1085e) (w 0x1f5463d897f0f6a 0x18fc4c887850f22 0x1a342c38f39002e 0x1e6422081a10402)) (q (w 0x18c542878f0c12 0x1d9a00bceb30f16 0x19b413282230bde 0x18c3c780170f12) (w 0x6843bb891b150a 0x5e08887ab0882 0x88e275860b14e1 0x1e3413dcf3f04f5))) (q (q (w 0x5c304879906c6 0x1e2c10081110f56 0x1e3c31b86891d66 0x5e22081a1150a) (w 0x246a088c6750879 0x320c05f4017802e 0x123c6a784850112 0x6843448505045a)) (q (w 0x22654280170c12 0x179205fc5ef00c5 0x9ec3bb41a1802e 0x8040d085f300c6) (w 0x2a143c786090f32 0x1dd42f985e48343 0x5c0d087ab0112 0x2262938a850f1e))))) (q (q (q (q (w 0x2243c680171589 0x2e3a044c2031236 0x4443c441a18ea2 0xbfc0f18b6c8223) (w 0x7419041e3812e 0x22200ec0ed02ae 0x806013826319d2 0x9b2101c6131965)) (q (w 0x21c137426386b6 0xd84043806884db 0x353410a8e1e84f7 0x36c221ec35b00d2) (w 0x222220c67f06c2 0xbfc589460b847e 0x18fe1b384288c6f 0x23da330c58f1a01))) (q (q (w 0x19ae542881119f6 0x1ae617982e90511 0x125c44689f11259 0x8fc43d44978942) (w 0x5040b580ff08d6 0x9ba235c361010e 0x21c24646c18482 0x24ec22c8f868dd7)) (q (w 0x167c2634721925a 0x1d062bb896e898f 0x3da441d87439a26 0x9041ad8b3a8e8f) (w 0x184422785d48e9b 0x32401d80c4889f 0x184608686588077 0x22232cc07b1971)))) (q (q (q (w 0x1d6e6d9816d027a 0xd341eb866702e5 0x90474c8113068e 0x5ce4da89910cfa) (w 0x1d6c3b3c06f0111 0x3d607a80888ee7 0x774646817519f2 0x99a3bac14106ba)) (q (w 0x1bc0274777842a 0x8fc0a283468efb 0x1e2e040816c8f13 0x5b40b48d0f01e9) (w 0x67c35d40f58282 0xc7c0c8864f033a 0x149620085248d77 0x4f609e81390111))) (q (q (w 0x3d1a3c6c35d14e5 0xde4343478f87c2 0x90c2f343798cda 0x8646e5424388da) (w 0x5a404081f288db 0x140c06145e782d6 0x1e7617f82708f33 0x1e962e1821d1591)) (q (w 0x13a3d5c45115f1 0x145c1ae80051a1e 0x145c1b9877c8f6b 0xc5c21e477d800a) (w 0xbc417382290512 0xb9e120826f00d2 0x110413783170d71 0x11445a542f186c2)))))) (q (q (q (q (q (w 0x5b412a8104887b 0x31fc3ad444182ce 0x1f1e169826e8eb7 0x1f3e08282190665) (w 0x32923efc20504d5 0x10458c47e78a2e 0xa601488b48083 0x31b2020c03d0081)) (q (w 0x86c19747eb86ae 0x1fce1b685eb062a 0xde44a68f1110a9 0x5ba1bccd0311b6) (w 0x390c03447fb80f6 0x11cc13747fd84e2 0xa22239c347069a 0x284418b83470472))) (q (q (w 0xbcc138431791da 0x250c2f881469047 0xde470a8379150a 0x297a0a3ca851286) (w 0x51c4a443798436 0x26604c80dc828f 0x3a5a06ec3191bc5 0x4e406e4825873e)) (q (w 0x20ae33c884081bb 0x1a2416c0fd0111 0x8fc039847388e6 0xd2414e8268907b) (w 0x1e7603b879c9083 0x188e1f386231701 0xe3a192ce530649 0x183c2e1853d0ac2)))) (q (q (q (w 0x133e2678f4e871f 0x133c27d8eeb0a85 0xbf41b98a2a9087 0x36540ff8348908b) (w 0x7fe20083530622 0x20ac2528049049d 0x120c17e8c3305ee 0x126a415c4010852)) (q (w 0x126e1e187d90472 0x13f452a84b5122d 0x20aa25ac6970c2a 0xd6c3c444fd86b6) (w 0x8fc13146158802 0x18a4121469780e6 0xa2410982708487 0xcda427c23b007e))) (q (q (w 0x18a412743378b12 0x378c33184990d8e 0x19dc20084770282 0x18bc4628648849f) (w 0x18c411c85f688ef 0x120e5bd84828bef 0x2a7411d804104cd 0x43c33183130112)) (q (w 0xd0c40a83330656 0x205617e8b2106ce 0x2c242dc23d1c4d 0x213468d85ed058e) (w 0x2c62cf846f09c6 0x24722eac21b0ba9 0x21a633b85a11ce6 0xb0422884bf099d))))) (q (q (q (q (w 0x22476e840915f2 0x39cc5b18aef02ba 0x165430d8ce50a2e 0x345c26c86c50d3e) (w 0x2a2a0aec5a10cee 0xb0631486fd1502 0x10261b981eb0861 0x5a228c3731b15)) (q (w 0x136600580150022 0x13622cac4f7121d 0x7ac2b3855b05d6 0x7947d842eb811a) (w 0x21b611d808a89b3 0x34a427c84f04d1 0x2c04440d38a32 0x13dc005c0150022))) (q (q (w 0xbf437e8aff0023 0x2a00ac6290d42 0x1a8453a886f8ace 0x24007801690e3) (w 0x1bcc30c864a90e7 0x14042d0800d10e6 0x2d6c2008ce50016 0x30cc3188afe801b)) (q (w 0x7fc6f983b90fb2 0x7fe200867906a6 0x159c27b855b0015 0x19643b943b99a82) (w 0x18660f589ed06ba 0x2ccc32cc55b10dd 0x2e9c1098e1e8ee7 0x21be17e849b0c7e)))) (q (q (q (w 0x33242d1859d0015 0x1ec00b459d8ace 0xa94138401780de 0xc6400b429f853e) (w 0x8fc0a28a2490e7 0x51c499414586aa 0x21de25a800a828f 0x213c138807b0111)) (q (w 0x21d408083bf05d2 0x40610d836d01ee 0x371243dc4e71da5 0xc341c3488786c2) (w 0x1c3437c817b0d22 0x2ce20bdc2e50e76 0x17dc1dd4097812e 0x2a172c40109fa))) (q (q (w 0xc366a585650af2 0x99a1c3c2131045 0x38c227ec345053a 0x6b413842fb85f6) (w 0x147428a82170c26 0x10e4423800b0b4a 0x192a0d6c67705fa 0x142404280c30556)) (q (w 0x10e40d680b503e2 0x1efc6fd41ad85fa 0x1476043837303d6 0x19245a7850903e1) (w 0x23459687d90c62 0x51c4064565878a 0x31d479a821e8bef 0x18a45248243010e))))))) (q (q (q (q (q (q (w 0x87e5ec866508d2 0x101400b86b90d81 0xd846918d4d0272 0x101631482411346) (w 0xb046a885010015 0x1a842d08ce30cbe 0x1d3433385cc8e1b 0x1734025859a8b9b)) (q (w 0xd6c1208401068e 0x2a025c74d0cce 0xbd631481ab05ea 0x352c25a81ab0015) (w 0x12d6189832a8357 0x446039807f0221 0x166e174823d04dd 0xbf43148aff05e9))) (q (q (w 0x17365f9887685eb 0xa223a6ce131c89 0xfbc39847bf9c7e 0x2932187c30f07d6) (w 0x3c042b743eb8626 0x20362008f0e8fb3 0xb165fd8f5d0589 0x2a411c3071ce9)) (q (w 0x19dc67286c90d3a 0xe7c5e548478b42 0x6ac3188a5490ef 0x15ba446c6771106) (w 0x21fc005456f87b6 0x3243fc6290d42 0x2c0ff86f305ee 0x365ad840119ca)))) (q (q (q (w 0x2a0ffc0611b8d 0x15cc6a582f78ac2 0x22b402485428de7 0x225610d826a9123) (w 0x11c42a18049007a 0x24007808888e3 0x87401840098026 0x4e04f8636801f)) (q (w 0x170c5f4823d0f7d 0x11da018c00917f6 0x18bc362869f0d72 0x19dc067851710d2) (w 0x24386409f8012 0x11de03b80c2843b 0x3caa04fc21d013d 0x41c3044543823a))) (q (q (w 0x145c0848d048c13 0x1c360818d048c6f 0x3c1a3dfc087149d 0x33a400b48999e12) (w 0x2de244dc24105e2 0xdcc213489d8472 0x3c744fe437383ba 0xaec1fb489f964e)) (q (w 0xc7c13b83208577 0xd8c1b0881684ef 0x1d943748e9c8643 0xfde004889a86c7) (w 0x162c27386211111 0x22264ca8cd68c43 0x1d8a44dc2b50e6d 0x177e0e889c90bbe))))) (q (q (q (q (w 0x1f0a451ce8912e1 0x3c453d47c3874a 0x3e8a078c78f07c2 0x2c9443348a5874e) (w 0x2294472832110fa 0x36246014867902e 0x4544eb8f36914b 0x1e5c6388771114a)) (q (w 0x37543b087630e0a 0x3a52452c1d7074e 0x16343858c3b1e26 0x15bc4fe879b09ce) (w 0x22941ed83e503ae 0x14f421f880687b7 0x15be2f9895c887f 0x932453c0251d89))) (q (q (w 0x9478b42bf857e 0x25c42d0809e9153 0x22b60678c049157 0x22be3f881c117d5) (w 0xfa445780810025 0x168426389710d1a 0xe9c42e81df0afa 0x53419080f48027)) (q (w 0x534190814102ea 0xc860f4878a81eb 0x1a222d0c5591095 0x1ba413b478b86ea) (w 0x22be1d88e0284ef 0x20ec075853510b9 0x22ce4d2885c9163 0xb9c674807f1115)))) (q (q (q (w 0x349a173c0090482 0x562445c4e713a6 0x2fe208bc8bd022e 0xd6c73b41838306) (w 0x7943b948b58012 0x22ee09d8016916f 0x2eba462cd0311a1 0x235630786e58dca)) (q (w 0x352c5da48ed85fa 0x22c44b8867703ee 0x47442e48b18012 0x25bc1d98ebd1207) (w 0x20ec07581cb1162 0x227421448b1860e 0x2276004835b068e 0x387c30b8843175d))) (q (q (w 0x145c33f82fd113a 0x1ac41de48438012 0x1dda1dec009175e 0xef42148e1f068a) (w 0xbf44218b1b00ee 0x29a40f8800906b6 0x386a1dec00906b6 0x98c53c82391c3e)) (q (w 0xd6c17e8509010a 0x2d423b40858012 0x2542d380890a06 0xc5c6538319054e) (w 0x30a05ac009140e 0x25402185030136 0xb3c3cc88068087 0x1b2c34e82a70c5e)))))) (q (q (q (q (q (w 0x1dc0218df90a2a 0x6b40f880b51636 0x20ac30a84010906 0x217457489710a4a) (w 0x25bc1ad867f05fa 0x252445888e5077a 0x10e00488171076 0x9a40f8806b0401)) (q (w 0xd6c12086c114d2 0x239203bc00905fa 0x252442e80770a6a 0x25c440b883b01d6) (w 0x92203bc04305ea 0x8141008323060a 0xd6c12086c104d2 0x1f2c3748d1d11ca))) (q (q (w 0x1dc4b783b31ac6 0x3ac02182f512e2 0x10e17e88171076 0x28c468e40778aee) (w 0x15d42b1800a8137 0x3b3c27787cc816b 0x1cc2061c92d0fe2 0x16c20d6c39f0762)) (q (w 0x3b3c27780bd034a 0x6963f881bf125a 0x694100cbb30169 0x32d436d873905c6) (w 0xf5c1f786f50f36 0xe7c1d887070e16 0x3ae40aa8997072e 0x4740df840f12c6)))) (q (q (q (w 0x2972124c55912e2 0xfbc171828d035a 0x1bd43cd8bc3034a 0x1c1c3858a0d1326) (w 0x1fc469587030e02 0x696496811d12c6 0x336c3188aff0129 0x2417e8cb50776)) (q (w 0x25406c842484c7 0x27406085750312 0x78413183fd0792 0x1b5436b873b034a) (w 0x394100892d0242 0x246412480e101da 0x6fc18382fd081e 0x15644b882f512ba))) (q (q (w 0x252440b800910ba 0x30603b896f0086 0x22405182150559 0xd2c11c8319094a) (w 0xd6c33f8789068e 0x3661eb8ba08147 0x1c2c0a981130146 0x16dc1cb86050f36)) (q (w 0x163c3468c1f133a 0x28e42e81bf05fa 0xd6c33f82f505c9 0x13bc05141898012) (w 0x6244b887f11d9e 0x36417d40a3925a 0x25c442e858f06b6 0x306432240d98312))))) (q (q (q (q (w 0x274444f861f0a8a 0xb9c4d0895d1a4e 0xbf448c896312a6 0x307c1d8839f06b6) (w 0x163c346899f0c0a 0x26d405181a5804a 0xe5c06c8d1f0f22 0x6fc0c48971183e)) (q (w 0x2ac05d40a390ba 0x3cdc37781ad003e 0x24b476784ef1a56 0x1fc40df891912c6) (w 0x36405181a501da 0x1e4438586f7136a 0x347c4cf83970f36 0x21742c781bf183e))) (q (q (w 0x7e0c489710d1a 0x112c25084630af5 0x239203fc9f700fe 0x1dc4b780c1003e) (w 0x7e4a488170086 0x10e47e8e2110b9 0x2eba03bc8171076 0x3c0461240a39a96)) (q (w 0x1e6c56a890b0b66 0x1c243858a0d0ec6 0x2ee1d281d70e06 0x4dc18580d1138d) (w 0x279c0ad803500ba 0xe940eb8f690176 0x1bcc4b740bb81d6 0x3463818ae70183)))) (q (q (q (w 0x16cc780887b158d 0xd8c74a890a81b3 0x1b7c06c879b0eca 0xd402e885d022a) (w 0x25c406889e702b6 0x24644b185270176 0x23f407583a503ae 0x205c00f883b00ee)) (q (w 0x217201ac92d1292 0x11342dc40778cc2 0x26643b1879b0b66 0x2ee38187090e16) (w 0x56c15a811503fd 0x1d94385841902aa 0x347c1d18bf70f36 0x75c68683e90b1e))) (q (q (w 0x366496891910ba 0x7fc3988f3702b1 0x1d943858ccb056a 0xe8c1cc8bf70f36) (w 0x34341f4858f1a3e 0x3b4072885d03ae 0x23f448c896301b2 0x217206cc92d1292)) (q (w 0x1e4c6ea85b30346 0xe9c37181550ebe 0x45648c81d70176 0x22943b881a31c8d) (w 0x16cc780887b173e 0x56209bc1d70176 0x331c1f281ff1d2a 0x1d944cc8dd50836)))))))) (q (q (q (q (q (q (q (w 0x217409b879b0f26 0x2ec08a80ed01ca 0x25c4186896f074e 0x75c48c896301b2) (w 0xd4496894911fa 0x25201ac817003e 0x44c0288a39149e 0x25c406889e702b6)) (q (w 0x3ac47e81d71d12 0x10e02188e50cfe 0x60a03bc07711f9 0x22429f80fb0aea) (w 0x239433f8bcf1636 0x8044b8807f00ee 0x24021883b0a2e 0x7c4a48817006a))) (q (q (w 0x25c468f885c803f 0x56c38580d10f36 0x72c00f892d00ca 0xd640b80eb1292) (w 0x2eba021c5f10e6d 0x474472867f19fa 0x1de28b88170226 0x1adc1fa84c90085)) (q (w 0x16d43278309155e 0x26d43cd8df51b36 0x1c0c380870b141a 0x25c42c7802512a6) (w 0x304c0a8407f8146 0x7c42e807700fe 0x205c07589490396 0x20ec01a802512a6)))) (q (q (q (w 0x1dc427485b480ef 0x23c0a88f37033e 0x192a03fc1cb00be 0x1fc3f885090602) (w 0x24644b188fd10ba 0x16c4c7818080ff 0x1bc438880930002 0x2aec23a8afb17fe)) (q (w 0x12c4302868f00fe 0x6541d081fd0d56 0x1ba438b87cb0322 0x2b743af87030f26) (w 0x25bc1d98ae71aee 0x944a9820b00ee 0x20ec0e580eb006a 0x7c4a4881712c6))) (q (q (w 0x3c042fa85aa8003 0x26643cd88af0d4e 0x162c381870b141a 0x19454b815b0b02) (w 0x10041bf40358d1a 0x14541e48431196a 0xc040f0857d12e2 0x6fc0618a97006a)) (q (w 0x24b42bb896f10ba 0x7c4a488171232 0x316a01ac0090002 0x16d41fa84e90086) (w 0x26d43cd8d9b155e 0x1c0c380870b141a 0x28cc1d8839f0b1e 0x28e2021c20b0d1a))))) (q (q (q (q (w 0x16e28b867f04b6 0x1443f8804302a1 0x118c27a848700f2 0x44c58d89f70896) (w 0x25bc2ac88e500b6 0x25c442e81bf0aee 0xd4012820112a6 0x7c4a4881711fa)) (q (w 0x2ec3a040358002 0x2464496806502b6 0x1d0c42e404383ae 0x1e6100897100ef) (w 0x252440b80350086 0x25fa01ac001003e 0x2b4479b81ad07ea 0x1e6c3c8870b136a))) (q (q (w 0x3b42c78d1f183e 0xfbc5584043837e 0x1e6c43b87d91b9e 0x1c0c38589991776) (w 0x3b4183811d15a2 0x1fe0df806501ca 0x6b439a820715d9 0x1b7416b80bd0156)) (q (w 0x2b4443b811b1e6e 0x1e4c38586f71332 0x3b427785b90f36 0x24e0df806501ca) (w 0x126466d868b1f59 0x1fc465a83970776 0x1fc47284010126 0x25bc02189710cee)))) (q (q (q (w 0x24b442e81bf0aee 0x2447e891912c6 0x118c27a84848087 0x16c58d89f70896) (w 0x25bc42e855911ca 0x10c100857712e2 0x2f7c6e140439292 0x1e6c08d87650dba)) (q (w 0x2ec1d3813715a2 0x24b442e857712de 0x1e40eb891912c6 0xd407680e50086) (w 0x7c4a488170002 0x7e2f088648003 0xecc0758c2d1a39 0x10e00483fc806b))) (q (q (w 0x220202dc0090511 0x2450840798012 0x24e0048b7880ff 0x248a055c00914a9) (w 0x2458440bd8012 0x346004849e8187 0x127206cc0091539 0x245a840fb8012)) (q (w 0x46e0048bb8822b 0xf4209bc0091865 0x2464841818012 0x6260048a688307) (w 0x129a0cfc009190d 0x2450141a38012 0x7f60048b22834b 0x39da0ffc0091c3d)))))) (q (q (q (q (q (w 0x2471b42078012 0x98e0048e828493 0x3b52144c0091ca1 0x240fb42ad8012) (w 0xb5e0048e2c83ef 0x1eba171c0091df9 0x247af42e58012 0xbee0048a7e85cf)) (q (w 0x230a182c009123d 0x2400343098012 0xc2e004869a800f 0x231a14ec0090539) (w 0x2454543238012 0xbbe00482ee8697 0x21e21ccc009078d 0x244b643a18012))) (q (q (w 0xeee004842a8747 0x25a21dec0090db1 0x2416e43c78012 0xf460048a0485bb) (w 0xa6a1fec0090975 0x242f4429b8012 0x40600481008833 0x1592202c0090809)) (q (w 0x2426c44258012 0x113600485f88857 0xbc223bc0090f19 0x2427e42f18012) (w 0x126600486b8890f 0xb0224ec009109d 0x2440a42c18012 0x1286004886e893f)))) (q (q (q (w 0x210224dc0090935 0x2418b44a58012 0x6ae00481aa862f 0x2232253c0090b99) (w 0x2400644b18012 0x3608e80348013 0x205c00085691171 0x20ea25dc0011156)) (q (w 0x447e84bb116e 0x54400f8ece8977 0x3ac42e81b30d76 0x1c64374870b102e) (w 0x1aac3e089b50f96 0x15a44b783b30d1a 0x22d441d800111fa 0x447e84bb11ca))) (q (q (w 0x3141678dd88977 0x7fc15382a90076 0x142c0f680bd085e 0x425d88aa8077) (w 0x20ea05ec001019e 0x21740d881e5001a 0x15a44b788170ee6 0x194472800111fa)) (q (w 0x2a2006c817017a 0xfe42d583f50b32 0x1ab40bb808f0122 0x6440ca88af104a) (w 0x1c4c50689990e36 0x3ac0a887030e02 0x28e2047c68d0766 0x171c04781131762))))) (q (q (q (q (w 0x15a44b7891912c6 0x19fc40b80bd00ca 0x1fc40d8885d001a 0x1dcc0f2883b003e) (w 0x2200fc00111fa 0x254c00f897105f6 0x2f400088fd0bea 0x4067892d001a)) (q (w 0x362b480008013 0xe942a78fa510b9 0x22ac00fc0091076 0x23e006896f0002) (w 0x23c048c56b0001 0x7bc17c8594811f 0xd442388e500fe 0x1dcc089856710ca))) (q (q (w 0x25bc00f89710c36 0x441d854f001a 0x23c0328009081e 0x260488817125a) (w 0x22006c469120d 0x222000c001019e 0x218c3aa4009800e 0x19dc28b87e701b6)) (q (w 0xd608387aa803f 0x1df46aa8f810111 0x125a047c0870a2e 0x23b477940918b4e) (w 0x191a05ec8fd125a 0x133c4ba853b0502 0xd4185860f0eaa 0x15cc40385f112a6)))) (q (q (q (w 0x257447e8561017a 0x260442e40bd8002 0x25bc6b187c1136a 0x252441d80bd020f) (w 0xac05340bd91ca 0x10c40b282670126 0x79c0408bd70776 0x1df400f402b85fa)) (q (w 0x25c400080a311fa 0x2cc2e440a7817a 0x1dec020804f01c2 0x145c33b8035003e) (w 0x28c4b783b301b6 0x2524000885d0372 0x29c1188ec51076 0x25c4472895d11fa))) (q (q (w 0xa04460401f817a 0x2ebc315846f0c92 0x25c408388fd05fa 0x252447e883b05ea) (w 0x10fc01a8008809f 0x2672c8517031e 0x239400f804f0002 0x1ed443e401f925a)) (q (w 0x145c12d40358002 0x13e57781410cfe 0xfdc3da824f0002 0x7c000835d006a) (w 0x7ac3b9401f91fa 0x7e00088fd003e 0xa01ac1d10f85 0xe18380e701de))))))) (q (q (q (q (q (w 0x1d7411a8993006a 0x3da41f189c91486 0x246429380a312e2 0xc1c1d28001029a) (w 0x330a01ac83b03a2 0x1d7c07786911776 0x221409681270466 0x36ac4dd89770f1e)) (q (w 0x24644b1885d07c2 0x29e0e88307074a 0x20ec053803512dd 0x32fa053c01f006b) (w 0x8d43a886e90006 0x29b451d81b70f96 0xc1c1d283e31a16 0x25c40ae88688007))) (q (q (w 0x145c2b4896f0006 0x20ec0a689190a4e 0x29c4a4801f081e 0x228a001c00112ba) (w 0x20ec00f80a78146 0x2f6744883a8167 0x2843cc40db803e 0x221c18b81f305e6)) (q (w 0x2c32050c14106c2 0x6442da8f1509ce 0x1c5c3cb875f07ca 0xe9456e8ae71576) (w 0x1b0c540410783a2 0x7cc06b850300fe 0x41c07088391ec2 0x25442e84ab0142)))) (q (q (q (w 0x2cc4b780db12e2 0x2c6402080470afa 0x258c28b887d15de 0x103c496883b1232) (w 0x23940a0867f003e 0x1064a480010006 0x3e944b840478ad2 0x40a0861b10ba)) (q (w 0x1fc40e6804712de 0x7c1d283610642 0xc47281411076 0x2522023c0010082) (w 0x29e00f883b014e 0x341c08984230ef5 0x21741f0878f01c2 0x25c418383a50a2e))) (q (q (w 0x25240e8896f1a16 0x29e00f80a71076 0x2394059c36107ed 0x29e0208001014e) (w 0x29c02080091259 0x273442e40418002 0x7c41d856912de 0x25c400080b311ca)) (q (w 0x11e0208047043a 0x25c44b781b71f49 0xe9430d856910ba 0x50400f80411076) (w 0xc053c8e50002 0x157431580b08007 0x2c600180010082 0x7c0238257014d))))) (q (q (w 0x25c200fc0b112de 0x104001801f043a 0x278c000808f0007 0x7e47e8001029a) (w 0x7c4ae88a70005 0x1060128952803f 0x201a023c0bd12e1 0x24421180450142)) (w 0xd4472814105e2 0x4001847b010e 0x7c023840f12ba 0x459292))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136353871495221),(1,1117010918510919733),(3,1040457422702567571),(4,9150625510281628426281),(5,14631420108),(6,1040455223410761861),(7,8449315930624192716840),(8,123709689569484),(9,41210631963679456762914054535006036008),(10,1148544913673560104),(11,689131016530862120),(13,1261025489527685125),(14,93097618525725993520513029),(15,9150621006682202308661),(17,515044718053547161499015979150),(18,1876169),(20,14429528197),(21,626455997338303289746328264744),(22,887310291930628229),(24,77078097838974297084166184),(26,614083245004200977757781811253),(28,1022576859423557065249462099972),(29,8301904129064732852369),(32,16644644964),(33,140200686117036),(34,74961887327305439725920296),(35,9372062967920457162805),(37,77077544360074948073938984),(39,1144037465084321945),(41,239478005721006349672821270983615739864671376789094404),(42,10330568516987066195975),(45,12483674284),(49,16711688264),(51,178283314408939000453610389508),(52,828753601908244520),(53,79723788034088),(55,84121834545192),(57,110510113611816),(58,100609676443681),(59,9150292195526933225525),(60,106115154313268),(61,84121834528808),(63,140200551833772),(64,84122371432488),(66,9334957830937288777768),(67,110511187370024),(68,9798992004),(70,12953264180),(73,139101174472878),(74,1148554259388358860),(75,53198639728292135961665617),(76,869289846107152517),(77,4612235490570967359508),(79,1148541614937530408),(81,140204713115863),(84,389300641935207681905832873525591345864708),(85,139100905914420),(87,4422080338314117699579800034803847),(89,8523364136589279535144),(90,1687709),(91,11806281034482084618249),(92,103372308125991632708026390),(93,84931650950831579012177952),(95,136902150512741),(96,140204377301116),(97,9408708775686396182673),(99,1139516820946296884),(103,15101255881),(104,113809252466820),(105,4605525884809369043811123131964265614845141017),(106,14362550358),(108,1139548157161881652),(110,1148524020133732499),(120,20770505939332977272544945416108736536),(121,19949194611137382822494212),(122,7932924198398383562792),(123,828752501658509364),(125,140203236368577),(126,10000425012),(127,1116979029519540358),(128,1031410636598706216),(130,84122639835188),(132,10268876852),(133,1108012515416318085),(134,10537312308),(135,10000310324),(136,8523301065852458090536),(138,1148553159809441964),(139,8052809881137044397161287738605572),(141,828760199649271860),(144,31132533327436932286980103),(154,869295893689606294),(155,12953534641),(158,100615582834820),(162,968374534258720808),(163,123159664861280),(164,117657945956485),(165,819739251532431414),(177,138555177050236),(184,7748434234164989026331),(185,1022608294705032899583736995880),(186,828750302635278469),(189,2556296107952543758779650910271776721382900004244473135120),(190,37780887443024900887068680),(191,389329884951174371177438964367626783047694),(192,1148557006153965620),(193,140203236270257),(194,8080543201829485658269),(195,9408979024653011574988),(196,1139516820946346144),(198,28409064391208423985656142097124633493288001970198),(199,1040449725516685447),(205,58337054090517623159799941),(207,1148557009173799084),(208,130875628920768762411933718),(209,77077544414117043620905126),(210,109411407282228),(211,86440004095051986280595478),(213,9408979023553499947060),(214,14610384314609596538926),(215,28412966742131483441569812),(218,123709689544806),(222,11806208971389683359769),(231,37782916796570230849773585),(236,11806353092076122742801),(241,8301741978034516303912),(250,114859316620756203868667949),(251,1148557009710751933),(252,10367642179909597126688),(253,127008962437172),(254,8301904129064263073949),(255,106115691372716),(256,140202162593949),(257,127008962355364),(259,1013416031379972253),(264,51177306242105847302383458256748167174),(265,95118829191208),(266,95118829854760),(267,125905692565544),(268,90718635196456),(269,125905154768936),(270,140203236532439),(271,9408879927316784029736),(272,125905155432500),(273,37782510878124768871424032),(274,1026915284114505769),(275,1026911433608568873),(276,1026915284114505781),(278,136901613223976),(279,21103644608690191010825628886476464148),(283,767611684168060962188527058950),(284,100617059360808),(285,96218475716648),(286,127005338427432),(287,100616522227752),(288,127005875298344),(289,1148544912062472232),(290,1071982619355644077),(292,9408866404422468894877),(293,819750800901324841),(294,1035927981531652137),(296,9150404801462549848161),(297,1035927981531652230),(298,9150449853405432553513),(299,4686035980413466746921),(300,8412152194057900466201),(302,91820295004200),(303,833265998501306502),(304,97317853143080),(305,1139516820879048857),(306,136905708019752),(307,6789194543930004275240),(308,828759099600830504),(309,792724804889280552),(310,7416419876730840490024),(311,828759099600601128),(312,828759099466383400),(315,71946980553112057894194050500774821908),(317,7416415367633520762920),(319,14905446628856175190060),(321,589386673684719498422297142695471054200836),(322,20771337592410081520240230993746149422),(323,1711473419906539573),(324,140204712976577),(327,1265580219130290208),(329,136345952182359),(330,1711437685778292765),(331,77078282130749906077515828),(332,139101711016071),(333,9408879935014238224577),(334,12819341489),(335,1067454278367510568),(341,138554371768461),(342,1148557009912078527),(344,63144820480368886138476753365068382240),(345,4685909891718997868566),(347,28317999314527931696611639795903146108757618139158),(348,14905469169393964777511),(349,274854727617041208801543684126),(351,1035927981732978729),(352,140204578758864),(353,136904298168416),(354,9408879935012694573097),(356,85771571437601),(358,1040455773166428295),(360,84633957822823561458556948),(363,1148557007093473463),(364,1441187618040832017),(366,1139525068827107380),(369,1139516820878991505),(370,8523265057949247438998),(371,1013416031312650393),(372,11879702568),(373,140202833617049),(375,12483698833),(377,11879686184),(379,16980230348),(381,140203236270263),(382,12953460776),(383,11879456808),(385,2535563670948496279326200072478766),(386,9408708773486836031641),(388,13960208573),(389,139103590424753),(390,140204712845469),(391,8032601757908981983470255819898884),(392,12282388532),(393,12550823988),(394,12013690932),(395,9408668240540165390376),(397,136347965382711),(401,140202632208556),(402,18135842811234582790307848),(403,74958086725998727829839904),(404,1012719580152844824450391343129),(405,846777896962129972),(406,846777896961998900),(407,828760198978109492),(408,846774597487591476),(409,846777896022474804),(411,15237447501880391680031),(417,103365100068916),(419,855785096552431766),(421,9408970011955728621740),(423,2892057),(424,74356022284786945529905204),(425,106115288719412),(426,101717106917416),(427,101717107744820),(428,136901614297140),(429,106115288719400),(431,6937277362911205783907758458003481),(432,101717107744808),(433,15975173130948329078804),(434,1144051204818452534),(435,106115287646248),(436,140203236048967),(437,136902151184436),(438,101715093651496),(439,15237506057474526461990),(440,136901614051380),(441,58337681405927364815429672),(442,136902151184424),(443,15237582622516415488022),(444,8449437548705657290792),(445,7084382990301290471465),(446,8052730660229118212312928069328921),(447,9150418326556760252457),(448,9150449853405433364521),(451,828757448319205416),(454,136349642924065),(455,139103724937431),(456,117659958190103),(457,1585320401457225801),(458,7785350241959946649652),(460,1139516820946157620),(464,69823399128566814393950340),(465,1148544913673625793),(475,51177428023221085793878941840464576518),(476,123709957873817),(477,1139516821349007520),(478,74357424277872794943283353),(479,842263300809064500),(480,139100906020916),(481,106115557072948),(482,106115556941876),(483,9408979023553500119229),(485,9408978994412817670317),(487,1873531533537984534),(488,968384434159108228),(490,9298010295745312423989),(493,11419163613187714893413382348960883793238262276121),(501,9076816018191838306356),(508,4021840609816753848364),(509,8215069157966257656968425051930630),(510,9408708775685859410080),(511,170982447726652),(514,9408879909721375940648),(516,8301904131263286157352),(517,1139536613296578748),(518,1144019321397625006),(524,77078097834450904772173977),(527,17114800311),(530,77076437460848885408071732),(533,8301904132362797957277),(537,1491011),(538,119998505593084561550729220),(539,8376949633909195151592244694401028),(540,140201625723056),(541,1013416028762390664),(542,1031442522436575284),(543,1117019716550607063),(544,5030513005692728290866909575946281),(547,1031448572635545640),(548,12986944728737325260817),(550,9408708769087514419240),(551,15369609380),(552,8301904132362797785128),(553,923344037020311688),(557,3468379739159299039239),(558,262474421489161483201370275844),(560,12027736547755672788998),(565,74961333821382844891734056),(566,824242853374230568),(568,40878406091895764278397132244477444136),(569,74355727132368820700774440),(570,11806479192864413949969),(571,869295344135151769),(572,1035945575865442438),(576,6973441285738725826592),(577,77078319028741654399123509),(579,472950223541218124266982146088),(580,3210026233041367851037),(581,905332389907210280),(584,1513259508011958288),(585,140203236507838),(586,15053020595190753755202),(588,12483698728),(589,9076667382909312073768),(590,56221839806623085169639464),(591,9335020881330796134440),(592,1107991623486570536),(593,1148556458747240655),(594,609123627862609962203474067496),(595,9408979023552627556404),(596,6789203543979815608381),(598,114860939934234693262360653),(600,1148557008570081332),(601,1148554258851373191),(602,846779546632224820),(603,15369576601),(604,8707732500884695056524),(607,138554371768492),(608,14093884498192760496175),(611,1117016417613045964),(617,38388006850631809420754975),(618,139104999710893),(621,28412966809694823700963348),(625,8781663611061588770958),(630,37782658542151550118395921),(632,24483625863555102978187268),(633,1013429776416292997),(636,240182432915918712263783161878),(639,139654620438583),(646,136903559790678),(652,11437373171306787676191),(654,1013420430030217256),(655,33551455035463848864268334),(656,1108009767845380243),(658,9408708772937080242216),(662,11400650846885391155222),(665,16711606312),(667,122608969900183),(668,123155503390753),(670,127008962699471),(672,1112490274037334068),(673,10330424396301230874632),(675,1008892088639037473),(676,10367493555622657843225),(677,15827855906080488570906),(679,1116978479695929377),(680,1121479873723170840),(681,12483526811),(682,76775866352537745550262422),(683,1031427681042202664),(684,38388006895662307666550809),(687,136354543026333),(694,10330568530181138620436),(695,136354877481001),(713,1540281106178498585),(717,1040432680737505320),(718,140202833682592),(720,475407363092481692816866975769),(724,123160269340878),(725,32946918338680239438708780),(727,136903559659574),(734,1121501870532501545),(735,139104932773974),(738,15436906723),(741,8781681617762845589669),(743,16711360552),(744,864775247806136384),(745,12986944728737324965905),(746,1062975419294580776),(748,15237474527328594223126),(750,6936898554770341732061924385153049),(751,172881056634355380324332343279085395582996),(753,4686035980413466746912),(754,16710533160),(755,554655172828296330144885407784),(757,125357748543540),(758,8781690632659889864870),(763,123159664394264),(765,103366375186484),(766,38387195238940657437827097),(767,15237474523479968129046),(768,2089328375840462830992616904319001),(769,8052809885368284702762095335383058),(772,84122639941766),(773,824250550828695592),(774,7932946729590055813172),(776,869295894159401012),(780,1013416031312617512),(782,1135037413527748780),(784,38387195238936259928244256),(785,14093884498193162969135),(786,1648378493358686254),(787,1648386740299874350),(795,118211258556468),(796,7933005263191407755399),(797,15975173135897138012185),(798,38388006895679900658098205),(799,7121298999746991915048),(810,314467903397401868480129982505),(812,1843406),(821,136896043286552),(823,38386604821521011883319304),(833,869298094524981408),(834,15385134050510213914643),(841,1720444883154198590),(843,905329640255578152),(844,479135186863242091029777826669338405732384),(848,140203236532443),(849,2040023),(864,8523224525002375233576),(869,140203706269886),(870,963868736682508340),(872,96718751479049957876768785),(873,19647332212729982784610326),(874,14499438108649850052614),(875,1787965337157812228),(878,1823994134176776196),(879,1842008532686258180),(880,114859759342613973703311405),(881,1878069768117198868),(882,139104865845424),(883,572025878662881311),(884,3547445),(885,936859236700463144),(886,1148557009912447198),(892,1769972931565568044),(893,37783433323410446352719904),(894,140203236393136),(895,869283245211238428),(898,3449113),(900,3514649),(901,3547417),(902,115462479519897),(904,3318043),(906,828752501322965044),(907,3514653),(908,3547421),(911,3514655),(912,846825948168123455144152260633),(913,136347965448279),(914,38388006850631809420746777),(915,136905774579814),(917,16948995741288587545664319651470950404),(918,262470492148165809933201719312),(919,14499618272979467206722),(920,1783483730447679532),(921,4686022490505305563183),(922,1819512527466643500),(923,4095636594410358423596),(927,37781330218940160975093792),(928,16644284540),(930,16980574304),(931,9150157071043290112031),(933,3137847),(934,3813571723129328827618771260309728409155682308),(936,3547447),(937,14942340130748496445506),(938,1117010915356762244),(939,51177306242105847302383458256748224518),(940,1148544913673625776),(941,828762947488784520),(946,3547457),(947,689131016531509288),(949,3449161),(950,15237560095721782919194),(951,136903559987286),(952,14610298737421724516418),(953,15101255840),(954,968380035038945433),(957,9298167939327006572692),(959,3579060201954503548950),(961,3137879),(962,3514711),(965,16711688232),(971,3514721),(974,828752501121523752),(975,3383655),(976,38388006751547119590703126),(977,77077507466587350813245574),(978,127008962027560),(981,125908510998661),(984,1720444885033271343),(985,1108007568822427783),(987,16980435040),(988,26296534901074886576562205),(989,26296534901072136656592904),(990,1040455222470844551),(991,112713431982120),(993,38385793097221177249865748),(994,51178016225478991900676069276831260692),(995,828753600028483624),(999,6936804518167793008680),(1001,38388006882169101574660118),(1007,792724803009445925),(1008,38388006895679900456771609),(1010,1585320400987086873),(1011,9076834030390317596806),(1012,1026930676136566916),(1013,76775866167856072209104948),(1014,37780961243513094387474454),(1017,7379386761600534216744),(1020,1040449724912705683),(1021,6789122479188067000360),(1022,69520023849405603923410984),(1023,9298185948227756982471),(1026,548888),(1027,136354073264332),(1030,9408708772937080184977),(1039,136901546721382),(1040,1116993323170717828),(1041,11363757329598632009769),(1046,81922609938484),(1048,7896071240446439505981),(1052,4990042279903893536822650238845076),(1054,74356354326180272301727784),(1058,1139516819134160936),(1059,1148541614467678398),(1062,123709957546129),(1065,38388006922689403123310633),(1069,1108012517094187048),(1074,16644841678),(1075,185598105054281065475082608365475510451690753570865176),(1077,136900204765236),(1078,495228912380657396922425835560),(1080,140203236532414),(1081,6752314559432829083688),(1082,86321931657268),(1087,1148544913942257870),(1089,140204712960188),(1092,240180014953576495066407682068),(1093,314473646016451016044577366048),(1095,28412155085388391460806675),(1096,4990042282019698233650276585496711),(1097,855785096552194183),(1098,8449401510561984184360),(1099,314474552489409746191140593681),(1100,105563586043937),(1101,4095636594410358448172),(1102,76471679389622293513814056),(1104,76171108312835801694470319),(1107,136352931569705),(1108,1135033008501088297),(1110,1117016417075241001),(1113,9150157071044296761369),(1114,1013416031312650280),(1117,7932789085460417126440),(1118,14647043593583743614985),(1119,9408879935014238273736),(1120,127008492937414),(1122,1121501870599700534),(1124,2039991),(1125,7342241038333374619670),(1126,3456759802611396243640586916833859183545827332),(1127,4612122911576070422557),(1129,846777896961876020),(1130,139104865788080),(1137,1387199398966370324),(1141,10330505473188882989061),(1142,1139547060536090664),(1149,1585336894333050960),(1153,136343133036567),(1154,119998505593084561550655492),(1156,1144014365272825887),(1157,11806353092076257116189),(1160,26296424243129542303277076),(1161,1585320400987095071),(1162,26296534923593984560586772),(1165,136349240836228),(1168,11806479192864682352657),(1172,93091900251237576014536729),(1180,828750302903738518),(1187,3579091724402780667936),(1192,14093884496544365289527),(1197,38388006882169101775986713),(1202,11363649245956354228265),(1203,208924121587772),(1212,12618036868861838114889),(1213,154487894032416),(1214,1148524020133707828),(1215,1720444885033271358),(1216,14093884498192760234015),(1217,1139537709519003701),(1218,28412966809682178847457300),(1219,28412966809682178847457288),(1220,3579060201952221798408),(1224,3383639),(1225,3383607),(1227,18740379584583234373206036),(1228,3416445),(1232,37783433323428041827393568),(1235,3468379716618840866835),(1236,115463853326531619520241686),(1237,12655038443398636167190),(1238,9150274186628532019249),(1239,1540282755446104086),(1240,11437373172956055117855),(1241,1148539965200285846),(1242,3383679),(1244,4686035992508564471839),(1246,115462210887732),(1247,11363757328498918924313),(1248,11363568183911840456729),(1249,12618009843414641926169),(1250,101715093749800),(1252,96718751479049958212427805),(1253,3579091736498885148704),(1254,4686035980413466566685),(1256,4686022494356415168544),(1258,64987179143083960426365063),(1261,436899197473046560),(1262,38385793119740276307787796),(1264,1135037413527748797),(1265,101709120864280),(1268,14093884498192558989367),(1269,1265580219130355732),(1270,869295344135118995),(1271,2629943),(1273,1112492474402766900),(1274,38385793119740276307787798),(1277,136349710721076),(1278,262470492037476332793191841836),(1279,16711868600),(1280,103366442246196),(1286,3416373),(1287,29319919505397767626555414),(1289,38388006850631808145678353),(1290,1013396238090027144),(1292,30528070408622418444886021),(1295,37782510824070575877685256),(1296,1585320400987365407),(1297,1040455223679312073),(1299,1135037963283333285),(1302,16711688375),(1305,4612235490570833002516),(1307,7416460413524660895889),(1309,38388006751549868504137766),(1310,1121498015665127448),(1311,11437553318590417354790),(1312,1855518784765788192),(1314,4612122919274396745760),(1315,7416419867934143488133),(1321,38387896201690914952200230),(1323,229256563998780),(1324,4612235510914549776416),(1325,4612235510913610252320),(1326,1387141674270367780),(1328,124830114095222515898785879),(1331,1040455223410835663),(1333,106115154288692),(1334,208915733127228),(1335,38388006895662307465281567),(1338,1148544913673674942),(1339,3579091724402914983968),(1341,37781330218939061262123040),(1342,19647332235247982129446932),(1344,15973613741),(1345,188572754493472),(1346,2040039),(1347,28412966809700322802835487),(1348,1135037963283595468),(1352,905324690440110213),(1353,28412966809694825110355993),(1354,14020597449495986257980),(1357,1135037963283333292),(1359,130855843790957),(1360,846777897297674292),(1361,4612140917726900461600),(1362,38388006954214600514904086),(1363,828760199582089268),(1364,10367642178258853093398),(1365,1022613434336321741398120587289),(1366,1139547607807819828),(1369,2150098845719558013830939430526982),(1370,11437274089914821238809),(1372,100061396803607),(1375,29318849481636657039179805),(1376,11437445226701668032534),(1378,16711606324),(1380,125909249327237),(1381,15237402456538739040278),(1382,19647258394216945212899336),(1384,10330505466592283009046),(1385,4686035980413802307616),(1387,138546787024920),(1389,15385147562956551528489),(1390,1927609364018274324),(1392,1126035161940942995),(1396,4686035998005518393373),(1398,1878069768117198884),(1399,122060220588185),(1400,623979815286658157105034461236),(1401,26296424243129542303227924),(1402,255035295425001063863829135382),(1403,139653077254172),(1406,15238127580613328953409),(1408,19647073881740212246355976),(1409,1040449724912705671),(1410,103367843513964111937658905),(1413,1139511872674177076),(1415,139650863194285),(1416,11437553330685045162015),(1418,84628017435291377369079833),(1419,118210789040275),(1421,1117010917370028164),(1423,1026926275069550656),(1424,139101174472756),(1427,314470321470415540720478142508),(1429,6789203547829985910836),(1432,1134989028707237940),(1434,309514329740850455494674063382),(1435,29319661219451688064376857),(1437,9408708773487305965734),(1439,139105000005820),(1440,609136321583715909211664752775),(1441,115461875507252),(1442,1873567272162672702),(1443,9408911461309530554439),(1444,1022418281489924148),(1445,118210654576692),(1450,16711360564),(1451,125906430500916),(1452,15237433991081509568534),(1453,1148541614736023735),(1454,4686035992508765798431),(1455,1031425481684066356),(1458,139652338819167),(1459,1396198901773951026),(1460,314474552120375782775898505247),(1461,77078171616918100075774004),(1464,30527775260712291088408584),(1471,1108012517295775942),(1473,1040455222470705287),(1474,14093884498192089227295),(1475,9297978754048064987190),(1477,9298194926832661831741),(1478,9298059818841827450941),(1480,14093884498192089202719),(1481,11437373174605322436639),(1484,1148557009710866622),(1486,1108003719121936531),(1487,1585320401255530527),(1488,4686035998008270110752),(1490,37782510954678815241306144),(1493,589329277375936477927898816520),(1494,7674777890300112208007),(1495,16980574414),(1497,140202162643145),(1498,1148557009845076156),(1499,1540282755445891091),(1501,1878069767647412269),(1502,7268863942936511954996),(1503,62871559003799854209179781),(1507,3137817),(1508,136902620020800),(1510,136354877710377),(1512,138555176222816),(1513,135254830145559),(1514,1396146124343336982),(1517,12618036865013211799574),(1518,108312969494662),(1520,1148555359436914878),(1521,968358592548855860),(1524,127008962355252),(1525,38387896201692564689485856),(1526,115461676867485035196833886),(1527,945889557857517472536567668761),(1528,11437274089915626545177),(1530,140204712624301),(1531,4685968444013859553312),(1534,314473645684265489936201023517),(1536,127008761110703),(1538,136352864444457),(1539,3579091736498079531030),(1540,1116978477883990077),(1541,136347965202495),(1542,6789122479187865673780),(1543,136345951674393),(1544,869295894963937341),(1546,1026936177184374916),(1548,136354073288905),(1549,819708464871432246),(1550,4686035998007800332320),(1551,4686035998005988163615),(1553,1130538762374013094),(1559,9076626847212990808211),(1560,631424986976031819071848169606),(1564,7121289990348714778769),(1566,37781330218940160975044630),(1568,869298094524833937),(1569,3456759802610970293228846808983953707041439748),(1570,309504657079770810867788259353),(1571,37781330218940159565733910),(1572,118210989957172),(1574,1035933474190000169),(1575,1035953271506206761),(1576,114362699792517),(1577,13154541620),(1579,1040457421293019302),(1580,136905708019764),(1581,1720444885033402462),(1582,1143967638042107934),(1585,2089209),(1586,309514329740850458243520241686),(1588,138548733771828),(1589,16912449632),(1591,136905774383158),(1592,12986944720490987782175),(1593,140202431144134),(1594,69823399128566814393819289),(1596,12986944728737324990481),(1597,12986944728737324933137),(1598,12986944728737593425937),(1602,936859236700430472),(1604,475426708082676179631124676660),(1605,450657327019078901515644575798),(1607,8781614059370522738822),(1609,103367843486942513972305945),(1612,3579091736498884837398),(1614,127008023109798),(1615,169881056821280),(1620,828750302635262087),(1621,4095636594410694066220),(1622,37782510954693659118010390),(1624,125909249400884),(1629,626468993438307464420354670624),(1632,129757473218736),(1634,436899197472735254),(1636,123709957939360),(1639,1585320400517308441),(1642,4611978784842451255318),(1643,10330613566177009647636),(1644,1720444882952609847),(1646,309514328670795180183153508376),(1647,3579060208550902226973),(1648,1108012517094449353),(1649,140204511650014),(1650,140202833731774),(1651,123708548612232),(1659,115457101809195093984813111),(1661,16711688345),(1662,1108003719927685270),(1663,38386973864487229474471958),(1665,16711606425),(1668,11806208975237504294929),(1672,11437553313092724842521),(1673,4686035998006323879967),(1674,136903627317300),(1675,135254830145734),(1677,999917328669024391),(1680,11806208975238779346969),(1682,139103590695076),(1685,10330613570575056158737),(1687,240188780588186987199350358025),(1689,3579060206902842753046),(1690,11806208974138932191257),(1692,13208620918393862373446),(1693,11806479192865823432736),(1695,684616968187600920),(1697,58035265456512438152527895),(1698,11437553318590417354774),(1700,93696436884977388666396697),(1702,8523251547150365376678),(1703,8818579612809165349060),(1705,140203236311206),(1710,84672462872628),(1711,15237433991081979469849),(1712,10330568523584068886553),(1713,1711437685778194461),(1714,12986944728737324982289),(1715,8523409190181364228249),(1716,38386973832963681350492182),(1718,846777896962039860),(1719,4612235510914549817373),(1720,31133418915280303409061913),(1722,1035953273653952553),(1725,12987210473002788118559),(1726,139103724937380),(1728,1585320401457127453),(1729,37782141889190203077427231),(1731,1148557008704413871),(1734,828750302635261975),(1735,1035911483957256216),(1736,115465919361883271307444302),(1737,1585336894332985417),(1738,1148524020133584948),(1739,9408974511706863960236),(1744,37782510923156367232720925),(1745,828746453270700084),(1746,119687567288493311217205314),(1747,1022421581367271574),(1748,11474167580812160262173),(1750,11437373172956055117849),(1753,828750302635253896),(1756,15237433991081509568537),(1757,10330361345906179227665),(1759,968375085693083795),(1760,38386002167939151762148302034351611929),(1764,4685909891719199383577),(1765,100616321048628),(1766,2251609936497299083896645445173292),(1768,124826276812127629019258942),(1769,828750302903738504),(1771,14905541226988472623148),(1773,436896996973273119),(1775,55617340012335922936791142),(1776,93091014645392451370721300),(1777,9408708772937214402710),(1778,3579060197555785949209),(1779,1585406721173233696),(1780,140203236565190),(1781,77075773310498890396647488),(1783,14610298723676822274079),(1787,140204511649982),(1788,1148555358832697527),(1791,140203236540614),(1792,1135033558256656425),(1796,1108012517094465743),(1797,1711436585125814325),(1799,1035942826683719814),(1800,4686035998006323896349),(1803,725163654659670032),(1806,11363649248705133297709),(1810,11363433067675876794373),(1812,1148554259522642077),(1813,84628386433217747979804692),(1815,1116984526607818884),(1817,436896998113927193),(1818,1148554259522642124),(1829,7674714813513627435144),(1831,127007486189734),(1834,127007486189744),(1835,136345280765975),(1836,136354743263273),(1837,1117003218775326857),(1838,1117022463114641508),(1839,1071983718800367782),(1840,136345280520215),(1842,2398315440155648008200),(1844,314465182133603519358027694100),(1845,38386863053417298511839264),(1847,314467903397401870129397424169),(1848,1144040757645844521),(1849,1148541614467727495),(1850,11363757328498919055401),(1852,114363102265519),(1854,14130597807717649653791),(1855,936859236700463239),(1858,3468379716619109343251),(1859,702645111263600673),(1861,1932183892480761888),(1862,1148557007093506231),(1863,127007553093807),(1869,10330505479785952755729),(1872,139103254085660),(1873,125908712800453),(1874,139100435169308),(1875,16980574236),(1876,1540300897656692758),(1877,314473646274561299195126587417),(1879,4612122919273859915805),(1880,11363649245956488470569),(1882,124825391327875843876003871),(1883,1144040757645615145),(1886,18135842874288826065534996),(1887,29319661129369800717606937),(1888,232759023736076107084845989908),(1889,136352864460841),(1891,232759023736076107085114449942),(1892,4685864846376405737503),(1894,84628386433217748785111057),(1895,1117002668414541833),(1896,139650796011693),(1901,83568722632727),(1905,29318849450111458238210070),(1906,8523364151435908800665),(1908,1040455772629704887),(1910,127007486189704),(1911,26296350433634148407255060),(1913,136354743509065),(1914,215421213909605466986906886161),(1916,28412966787176825497002004),(1917,12618036865012607639574),(1920,1585320400316342304),(1921,11806488200064071442464),(1926,936859236566245521),(1928,69824827285535),(1930,11806208965891655467037),(1932,869299194036617249),(1933,1010191112170163810792387452994),(1935,1365185175439622160390),(1936,15089733919008555704326),(1939,12618036868861837647879),(1942,900819987944882217),(1943,32038674262801896899411984),(1944,126459138613289),(1948,37783433305411991298613273),(1951,38388006895679900658098201),(1957,136352864460901),(1960,37782510923150869070585881),(1962,119697676230352539455176748),(1963,7416370328337436999816),(1965,55616491349508640773226512),(1966,140203236565127),(1968,13758783636),(1969,1135032464383246447),(1972,4685909879623765975069),(1975,7637744768020833730696),(1976,255041944922882352690147565590),(1981,1144050650632871967),(1984,115462211051653),(1987,12617996332615759814681),(1988,62569032400989367489888392),(1990,1144024264971444265),(1992,14352044306644888551455),(1994,1035945575529382021),(1996,1035927981531652233),(1999,138553499181212),(2000,14130777965446639697951),(2003,4686035980411923062813),(2004,314466089897960452498001231894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730340 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15f44b7820b1749 0x9457780a312a6 0x7441d280030002 0x11401a88e51076) (w 0x25244ae801f008e 0x145c7c0891a803f 0xc00f87f91606 0x1994670401f8002)) (q (w 0x19ec0a08ee50aaa 0x306463a403588d2 0x37fc6a98c730cca 0xc067801e808b) (w 0x24e445d816e8007 0x400181dd0206 0x23f4000814d13c6 0x3d8404a8aee803f))) (q (q (w 0x25bc66e886711ca 0x40a685770206 0x71433b80030316 0x29bc42e404790ba) (w 0x8c42bb896f011f 0xc1c4ae877511ca 0xc000877511ca 0x452048c01f11fa)) (q (w 0x25409d87550336 0x40c28b870d1072 0x2444b8867703ba 0x246001800111fa) (w 0x1de4b880770005 0x17cc04880470122 0x11e4a4892d12ba 0x25c404787410005)))) (q (q (q (w 0x239411883071292 0x7c00188fd0eea 0xc100895d0002 0x118c375408f808e) (w 0x49c36b409189ea 0x1dc4a440a1825a 0x26645dd8f548147 0x84119875f0142)) (q (w 0x1cfc61e8d3b14fa 0xc344b783a714f6 0x21740e280a307c2 0x246423588e5060e) (w 0x2524001800112c6 0x123452383d08043 0x20c28481db1b66 0x264c3ae86d10fe2))) (q (q (w 0xc1c1188255147e 0x103c0008003066a 0x28402788e48143 0x84000894912e2) (w 0x804047895d008e 0xa010c003008e 0x78c3aa8001142a 0x178c0e087f10102)) (q (w 0x25bc00f80f511ca 0xc00081df0ae2 0x11c04f8970808f 0x21742b8896f0026) (w 0x40018021003e 0x4e496895d0be6 0x4a027c56f1259 0x25c2009c021019e))))) (q (q (q (q (w 0x1dc00f4021808e 0x1de2c78fa8808f 0x23e3148579030d 0x21741d381c501e1) (w 0x534023808f12de 0x7c18380030316 0x405988e51292 0x24009401f8026)) (q (w 0x26496801f0002 0x2174009821d0041 0xb1c125401f8012 0x167c68d84e30bda) (w 0x157c6b3862b08de 0xc0008009003e 0x2d9c2aa40098026 0x8ac3eb8e4f0ea2))) (q (q (w 0x11a433d8a6f1302 0x2394183874107e6 0x21740018971006a 0x252400080090026) (w 0x7e23480448007 0x288c3de84f31235 0x1fe4234801f0006 0x600080130012)) (q (w 0x26c52b814f079d 0xc1c34685e307c6 0xfcc03b4003874e 0x34409f8cfc8013) (w 0x861d289c88027 0xdd44f185a11201 0x63518000806b 0x116542826511ed)))) (q (q (q (w 0x163c60f8c111741 0x3e641384047837e 0x17bc46e407784d2 0x26e7c68960811f) (w 0x234204fc5f310b1 0x95c4af4035806a 0x21647b488368143 0x29e2f989428147)) (q (w 0x1fc476781c702a5 0x49418382b68163 0xebc4c9879b0fca 0x38ac75e87010e16) (w 0x20ec4a480eb0396 0x258c4b785770ad2 0x24ec09283070d6a 0xecc76040b38002))) (q (q (w 0x3464f58154817b 0x125445e8f21143d 0x75c4ed85851b4a 0xe9476340d788b2) (w 0x194c2ff40db83ae 0x103c1688ebd0e02 0x449d811f074e 0x176c3428c4281e3)) (q (w 0xcec66c81f5003a 0x316c4cc868d060e 0x34ac1a78c7a803b 0x41e17e889c81eb) (w 0x254a093c18500b5 0x3c9a096c9710536 0x310c36e874f0f0a 0x1f0439e81f50e6a)))))) (q (q (q (q (q (w 0xc1c07680e50072 0xfb41f885870d1a 0xf5c3f040398fc2 0x53e747842a8277) (w 0x3ac0a984591a5d 0x162440b81bf023e 0x546000893b10ba 0x25bc1d887df14b9)) (q (w 0x14407285771886 0x554475822b0466 0xc1c28c8a931312 0x6fc08f89631232) (w 0x116442e8589102e 0x23f417e80011276 0x24b463c87f082bb 0x7842928de682ef))) (q (q (w 0x54441d815d11ca 0x205c0df88fd05fa 0x5dc6b8800110ba 0x1d4438586e90f22) (w 0x257439087871322 0x21742c48817037e 0x546000892d1276 0x265c0d789a70e55)) (q (w 0x5762c481bf023e 0x8dc3a787970b61 0x28640ae86d50e52 0xa6c37e895309ca) (w 0xc1c2ac845b12e2 0x6fc08f891911ca 0x24b442e8589102e 0x24ec4c1896f0bae)))) (q (q (q (w 0x54447e82fd0002 0x24143c18d9082bb 0x1d4c3b880ed0f5a 0x1c043c884ad02a6) (w 0x29846998cc50f82 0x1b044b880510d1a 0x5741ad82410096 0x23f44b1891905fa)) (q (w 0x162440b81bf023e 0x25bc2eb892d10ba 0x449d81511306 0x34e4c980d28097) (w 0x25c40aec29b1cb1 0x26444d78e25086e 0x2b443818701141a 0x24b40a885d70096))) (q (q (w 0x6fc08f88fd1232 0x24ec42e8589102e 0x2cc7bd404b8002 0x1c02059c0011276) (w 0x5462c4811f0bb2 0x5de08f85890bb1 0xd7c7938c7d00cd 0x47c00d81590b12)) (q (w 0x83452e4187837e 0x36b41f78c430762 0x61c3c387510a32 0x3940bb873d0f22) (w 0x2cc0a881550036 0x2464183802512a6 0x205c0df811f12c6 0x2574025847b10ba))))) (q (q (q (q (w 0x7c2059c0011276 0x25bc2bb8189010a 0x24ea042c8fd06b6 0x1c2c3cd80011226) (w 0x54642e8817037e 0x162440b8f391075 0x16b4042893b10ba 0x3d5a0bbc04b0002)) (q (w 0x1fc411481e10546 0x54c028805904e2 0x268422e801901da 0x2edc295864d02ee) (w 0x47c4b189c30b26 0x21742c48817037e 0xd6c49d895d05fa 0x2cc472808511fa))) (q (q (w 0x5444a980010b5a 0x16ca02cc04b004a 0x2a0c02c40858f22 0x21742c48817037e) (w 0x2d202cc0011276 0x25c441d80b38872 0x205c47285591ea2 0x23f417e804b10ba)) (q (w 0x24ec02c898312de 0x2d441d41518002 0xbec727897115d2 0x260c4b781510482) (w 0x449d88fd00b2 0x257202cc04b10ba 0x1640258151914e 0xf5c02f8baa82ef)))) (q (q (q (w 0x92462084290fe2 0x20ec01281830c52 0xdfc2ac8f5112e2 0x205c0df88fd11ca) (w 0x25bc025805910ba 0x449d81771306 0xddc260851e830f 0x66e38081f9136a)) (q (w 0xaac322862d024d 0x130c0648807013a 0x142418081e108a6 0xca402887f1092a) (w 0x26840cd81591b76 0x331441d802512a6 0xbec4b8868d15d2 0x175c4c1896f030e))) (q (q (w 0x1624025805902ee 0x23f44b18919037e 0x449d885d023e 0x15ac41d404b902e) (w 0x24ec08f87ed00b3 0x15a44b7885d0002 0x3260258949102e 0x198c30f8d391675)) (q (w 0x15f42008df90d96 0x2f6c05c89710ca2 0x1c044c8879f160a 0xec41d80eb0162) (w 0x324472835b116a 0x217408f895d08b2 0x252440b80011276 0x23f417e892d0096))))))) (q (q (q (q (q (q (w 0x9d415e817e8163 0x10d438787a90c4a 0x23ac2c98bb70d7e 0x1c0438f87850fae) (w 0x115c6af874f0ea2 0x3b243f683f31a22 0x49e2cb868d023e 0x9c045803d1681)) (q (w 0x904360803b04d2 0x49c472835b0cfa 0x2c42eb801512e2 0x205c000893b05fa) (w 0x25242b4896f10ba 0x5649688fd0096 0x21c40c1840303f9 0x49c4ae883b12e2))) (q (q (w 0x23941bf85f30fda 0x449d885d023e 0x25242b4896f102e 0x5449688fd0096) (w 0x2c602780148117 0x3b0410585970259 0x3ac0d983b3064a 0x449d885d023e)) (q (w 0x12c4a4856912de 0x24b400a806511fa 0x10aa096c0b1102e 0x170c62b8c010682) (w 0x261c22a8e59040e 0x23f40258949023e 0x205c496801500ca 0x4b441d80b10116)))) (q (q (q (w 0x24ec42e89710b2e 0x184c0ff41778002 0x142c72c814f0c96 0x21740bb81bb0fe2) (w 0x5447e804b1292 0x2c40458817125a 0x68a0a7c12d1076 0xf241238deb0a6e)) (q (w 0x10ac32f86630d3e 0x10043638493085a 0x2c433e814f0c52 0x4b441d81e50116) (w 0x53e025894911fa 0x11544a98b7f0369 0x6ec2cb89870bea 0xbb43f88971030a))) (q (q (w 0x53c18081370306 0x175c33e812d1076 0x54032808b0162 0x24ec42e811f125a) (w 0x12c4a488170002 0x2f1c35f401591fa 0x10a402883d702a6 0x111430e89e1053e)) (q (w 0x1a342cb80251a9e 0x24ec2b4896f023e 0x187c660835b0002 0xbf400a85050c92) (w 0x22d441d81b301d6 0x252447e80c911ca 0x22e40b885d0096 0x11e440384bd0909))))) (q (q (q (q (w 0x22c4b88b5b0872 0x417e86971982 0x252400a850511fa 0x22e06488e50096) (w 0x94506892912a5 0x449d8d610e06 0x15a44b7885d102e 0x22c00a804b1292)) (q (w 0x22e025894900b2 0x47c07581b30179 0x15a44b788170163 0x21741d189710b2e) (w 0x5404580011276 0x16447e804b1292 0x219200ac04b1292 0x27044bc404b89be))) (q (q (w 0x1c0c3808a0d1322 0xd8c6eb8dd08117 0xfec2d9879b0f22 0x3ac0eb85870116) (w 0x22e7b881190246 0x1dfa05ec1d701a1 0x257422c885d023e 0x2524000892d1276)) (q (w 0x32b2064c817002a 0x75c49d88e5024a 0x205c0008015074e 0x9044658d5281a3) (w 0x162426980d112e2 0x25bc1d3885d023e 0x449d80c91306 0x205c00a894903ae)))) (q (q (q (w 0x25bc4c1856e8193 0x324000892d1276 0x3ac05d815a81a3 0xb6c1ed411983ae) (w 0x2cdc27c8a4509d6 0xe9c42e811f0b12 0x25240eb80c901a2 0x5449d89631232)) (q (w 0x32640b8001125a 0x308a068c96f0ad2 0x18a433a8ce30482 0x134c078897112ba) (w 0x3ac77788e510ba 0x24b449d883b0a9e 0x3441d388170002 0x5ea078c57d002a))) (q (q (w 0x28344cc80e503ea 0x2a943a48af3056a 0x4946a483e313ea 0x4b634683a7060e) (w 0x28344c88efb063d 0x4de0ab87030e02 0x3c6064856b01e1 0x254c102820312b9)) (q (w 0x1945b88e651ee2 0x34c4728323023e 0x2c543808703141a 0x15f44b1892d01e2) (w 0x205c42e84d312e2 0x24ec00a83a7071a 0x201a078c0d10002 0x3c402c414f8d3a)))))) (q (q (q (q (q (w 0x1c9442e40f18192 0x2c6058885c82a7 0x344000893b1076 0x3242b5881701e2) (w 0x4391893a8193 0x15a4149894881a3 0x1cb2078c0011276 0x65466780b7095e)) (q (w 0x1b8c38b87970ebe 0x15fc2c2811915ba 0x219205bc0eb074a 0x32401281198946) (w 0x3c44b780b71292 0x20ec2a780d112e2 0x449d89631232 0x32423d8817002a))) (q (q (w 0x4149893a816f 0x3462b589488193 0xeda05bc0b70192 0xe9473483e7193e) (w 0x2dc73080da81e3 0x449d80151076 0x24ea0abc745102e 0x2dc40b80010162)) (q (w 0x2c60ab896f1076 0x2dc65641578aee 0x205c42e811f03ae 0x540ab896f074e) (w 0x2c406880011276 0x2c64108164802b 0x211441d81b90565 0x57c13740b790ba)))) (q (q (q (w 0x239404981070472 0xf5c1f983bb0852 0x217417e89c5016e 0x400a893b11fa) (w 0x2de21c8bae8127 0x25c4144895d1e96 0xbf447689530126 0xc2c46a409391fa)) (q (w 0x5de4968e5902af 0x264c4da89a910b9 0x944a98eb10e7a 0x5fe7768bae82f7) (w 0x37c0c2c27d0aa5 0x246c17283190a36 0x1f4038816102be 0x98c0ee815102fe))) (q (q (w 0x5dc0bd88e506ba 0x400a893b0b0e 0x19e40fb841880fb 0x9406480b882c3) (w 0x1d3c2f8878512a6 0x25740b088e51582 0x24c03e89710512 0x23f400a800112de)) (q (w 0x5860ee825080fb 0x1ec426583930a3d 0x1e5c05c852f1d52 0x1f244c889b506ee) (w 0x24b448c8d630f82 0x449d89710b0e 0xa6c513827082ef 0x10a0bdc2fd0c52))))) (q (q (q (q (w 0x30c725842f054e 0x139427787f103ce 0x2e44c887910b62 0x24b417e817b12ba) (w 0x19343148a948187 0x264405c852b12ba 0x16c43c987911332 0x30c04087f109de)) (q (w 0x1a9400a81b902ee 0x21742c4892d05fa 0x3e22061c0011276 0xf5c3f883730332) (w 0x2d460e89b90386 0x5ee42e893b05fa 0x296a0c3c2fd0899 0x65634684ef0386))) (q (q (w 0x6543f8808102f5 0x30c41d818712e2 0x54000892d10ba 0x25c4574883a8187) (w 0x5ec0ee8dd282f7 0x54061808710ba 0x365c14f864282f7 0x122a0cac2fd0c52)) (q (w 0x124026816b0a46 0xa84214840104a6 0x940ca8f950452 0x21c138826f0002) (w 0x540c3848305fa 0x544e280c302f6 0x12603e86a511fa 0x14bc11583d7168d)))) (q (q (q (w 0x264c4c88b591362 0x18a44a989650e7a 0xc1c2f9895d0536 0x3dec49680011276) (w 0xd74472885d0b12 0x136000893b002a 0x20ec47281dd08ed 0x544b881771e22)) (q (w 0x30e000893b10ba 0x20ea0bbc3011019 0x25740c18305166a 0x13400a80c31d86) (w 0x449d885d0b12 0x1067588040809b 0x23945608749141a 0x2574026801506ba))) (q (q (w 0x1a742d48ce28187 0x60c07d8439100e 0x30c4728f1112e2 0x54000893b06ba) (w 0x30e42e804d0b5a 0x77452388210269 0x3c4457488e51076 0x54000893b12e2)) (q (w 0x3ad439e804081f7 0x1fc2020c0011276 0x1424302883b039e 0x1bf4321830509ca) (w 0x5ee00a86290306 0x5dc3f881c31959 0x5ec4ae804111ca 0x24ec42e80c301f6)))))))) (q (q (q (q (q (q (q (w 0x32402680150002 0x10647e807d0092 0x4c447283cb062d 0x1264b7811310ba) (w 0xf5c0b98dd112b9 0x23946b281070f22 0x217401581310fe2 0xa4c0248971108a)) (q (w 0x10408988fd12de 0x24ec4968015138a 0x70c60e402b8002 0x40c0b280810fe2) (w 0x44c574883b03ba 0x126000893b002a 0xef400b82a104e1 0x19e420080dd062e))) (q (q (w 0x44c00a804912e2 0x449d813111ca 0x30bc00b404985fa 0x12436082410cfa) (w 0x217409888e505fa 0x23f4000893b0056 0x544e280410226 0x246c34b88e48057)) (q (w 0x5ac42e80f90262 0x44c000893b1522 0xac024c015010e 0x10447e8015138a) (w 0xd7472b88e48057 0x24ec020801511fa 0x395c49d404d8002 0x1354172407d8002)))) (q (q (q (w 0x26d45f685f312ba 0x21743f88d650f22 0x161c47e896f05c6 0xe1437c40c392e2) (w 0x14442a587a70516 0x257428f862505ca 0x23ec6c984eb0be6 0x1e5c4bf8c5b0f62)) (q (w 0x1aac3e087c9136a 0x25c42c380c30d1a 0x44c00a89631232 0x2394000893b125a) (w 0x104015804d00fa 0x37dc2b740c991fa 0x3246f184010cc6 0x54496807d11ca))) (q (q (w 0xac020811311fa 0x107430b84b880fb 0x3ba44ae40c983fe 0x2940648da70be2) (w 0x23941318baf0ae6 0x254c113885d0262 0x945488a37026a 0x24ec089801512de)) (q (w 0xb2460e40a58002 0x540898a37026a 0x294000893b12e2 0x134015804111fa) (w 0x37dc0a8404d80fa 0x23946f184010cc6 0x1f4026885d0262 0x24ec02081130056))))) (q (q (q (q (w 0xae47e80150002 0x541ae831b11c9 0x449d897111fa 0x24ec72b80928083) (w 0x204137404d8002 0x359419f87f10456 0x1d443cb885d0262 0xf5c4bf87d70faa)) (q (w 0x1344b78161084e 0x5419a830705fa 0x24b4015839711fa 0x449d89710b0e) (w 0x185c65d407d8082 0x10a40d883d703fe 0xbf42c3896f04c6 0x26405840a591fa))) (q (q (w 0x359408187f10102 0x25fc42e87d50f2e 0x7741b983d703fe 0xbf405283b31076) (w 0x23f400a807d11ca 0x161c496802b072e 0x104000893b12e2 0x427f893a80fb)) (q (w 0x17cc21b87908133 0x1fc400c883b0ba6 0xb8c089882103ba 0x24644b780c304c6) (w 0x25c42c3892d11fa 0x2740ff8426814b 0x32ac5d040b18602 0x161c0e185f313a2)))) (q (q (q (w 0x2a7c35340c38d1a 0x13844bf87d11332 0x13ec21380c507ae 0x30c3f883010162) (w 0x77442e80b50986 0xecc1cf83b11076 0x26447280a50d1a 0x25c42c3804100fa)) (q (w 0xac1cb88fd002a 0x106000893b125a 0x2394144804f0099 0x23f44b78bb51d1a) (w 0x136020802b072e 0x61c761815d12b9 0x10402683b31076 0x23f400a8001125a))) (q (q (w 0x21c6e940418056 0x27140248092809b 0x25bc02088fd002a 0x6e40c683388093) (w 0x254c42e813107e6 0xe5c020896f0816 0x25c42c388fd0056 0x12418380011276)) (q (w 0x10840af8da680fb 0x19f472a817f19c2 0x23941ae826302a2 0x20ec0248baf00fa) (w 0x23f44b780410aee 0xa245e6407d802a 0x102c4a9804900fa 0xac1cb88fd12de)))))) (q (q (q (q (q (w 0x39f44c040498082 0x449d885d07e6 0x1d6a03ec9710092 0x24e1ae89ed1cb6) (w 0x774020807d11ca 0xac02483b31076 0x2ca03ec01511fa 0x254c2f8895d0306)) (q (w 0x1f400a8187004a 0x10402483b31076 0x1af2015c8fd0056 0x1a544da86dd0572) (w 0x83c10680e7006e 0x39ac3698beb0eba 0xe940108abf0f86 0xde1f1830703a2))) (q (q (w 0x9041a6887308e5 0x1822020c3610cfa 0x3a9c4b7404981f2 0xac3a3885c80fb) (w 0x3abc4e540a592e2 0x2fd40cf40b183a2 0x2ce5d782d70c5e 0x116405880c392de)) (q (w 0x29400a840512ba 0x12244728589125a 0x449d802b10ba 0x8244c8874c8163) (w 0x2e943c8812905b6 0x36046d08cad128e 0x16241d281d11d5e 0x19e45cc8bae818b)))) (q (q (q (w 0x3241eb8a768193 0x239405880c512de 0xe9442e85890912 0x2944b1891903a2) (w 0x449d892d0056 0x24ec6c1885c8163 0x15dc4b7802b0002 0x31647280b11076)) (q (w 0x314064c1c510b9 0x85c77940c58056 0x110c2f78e5c81bb 0x374138805108fe) (w 0xbcc32686a90c0a 0x26443b583170a52 0x1e443ca81131332 0x13bc6b28a0f0f26))) (q (q (w 0xac2bb896f074e 0x10144ae845906c2 0x21742c4892d014a 0x5406280b11076) (w 0x283a06ec0011276 0x5940898821012e 0x1fc40ed808105fe 0x217422c858901ba)) (q (w 0x294202836112ba 0x314000893b125a 0x54058883b0206 0x37bc10484348103) (w 0x264420a831d1cea 0x1e6c3c887650dd2 0x25e2c48a21074e 0x162404b864f14b1))))) (q (q (q (q (w 0x25bc1d3808110ba 0x24b401589630aee 0x2c441d80011276 0x1f2040c02b0192) (w 0x24ec42e84891b06 0x32401588e50002 0x20f4024407d8056 0xd847ca882102d6)) (q (w 0x19e40008087080a 0x5404080a500fa 0x6742628530812f 0x19343e581910562) (w 0x2b7451986e90e2e 0x2bb43c0875f1bc2 0x3c32058c3a50416 0x64a062c5090896))) (q (q (w 0xac427887cb0e32 0x5c2056c1a9015a 0x146c18c80ad1042 0xcc09780c50112) (w 0x38407380ef0dae 0x16d43bc84910162 0x21742c48def1f22 0x1e4c23a890b0fe2)) (q (w 0x2a8c576875f0e3a 0x246441d81d1074a 0x11ec000893b12c6 0x25c105802b002a) (w 0x25bc040802512a6 0xce052807d0166 0x25c0128adb12a5 0x1f4059896f074e)))) (q (q (q (w 0x2b6040802b014a 0x14245df882102cd 0x1fc416981db0106 0x2b43af81d90836) (w 0xe9c081885d038a 0x25c059896f0066 0x20401580a5002a 0x3b441ea402b80fa)) (q (w 0x10242b484510712 0xac4a4801505fa 0x252400a82eb11fa 0xac06888fd0056) (w 0x1f631a8e5e8067 0x449d848910b9 0x252402c88e50066 0x186400a40338056))) (q (q (w 0x206019802b1292 0x5ac024823f04dd 0xa0c3c3409786c2 0x44c41080b90032) (w 0x105c16982df012e 0x165c4ae8dd10eba 0x2cc4b887b707d2 0x449d89631232)) (q (w 0x7a43f881b110ba 0x1d6c0ef883b074a 0xac4a4803306c2 0x24b404088fd002a) (w 0x25c43e38b688033 0xcc1b080011276 0x25e42e88fd002a 0x8fc04b867908e5))))))) (q (q (q (q (q (q (w 0xe940d8816b0092 0xd843ad81df1076 0x5401589490066 0x1b2204bc08111fa) (w 0x99c1a28ce5029e 0x38d419182f3042a 0x159c5ae89710cf2 0x644b780971042)) (q (w 0x1d6c0ef883b074a 0x23f41b080011276 0x2524019885d0102 0x2d7200cc0150056) (w 0x61418b4097874e 0x25bc0ef809712e2 0xc642b480df02d2 0x5c07c851b0272))) (q (q (w 0x449d885d0032 0xcc1b0802b1292 0x5e04088fd002a 0x9ec1a38b0f0451) (w 0x14740128049047e 0xcc1b0802d02d6 0x252400a808719ce 0x1e8a00cc0170056)) (q (w 0x19e418b883d05e6 0xd8400080410032 0x5c28286eb0066 0x660158949002a) (w 0x339c00c844b1041 0x540198017010e 0x8a00bc02b1292 0xc0428582450096)))) (q (q (q (w 0x1afc4a987f10c3e 0x1f5c75888230152 0x1d440778a0d0e3e 0x26c448887490e9e) (w 0x15f442e813107e6 0x25bc1dc868d0766 0x24640f585690ace 0x5c000893b12c6)) (q (w 0x20ec00a802b1292 0x217477a87f08033 0x54000893b03d2 0x8e00b802b1292) (w 0x38402489ad13b9 0xe94011816d02d2 0x20ec00c88fd04aa 0x15ac00a88e5002e))) (q (q (w 0xa52011c02b1292 0x15a43a4896f1332 0x20ec00c88fd1a8a 0xb6183802b1292) (w 0x239401181130ad6 0xee2011c02b1292 0x1fc2019c5671c6a 0x159c1708e35109a)) (q (w 0x5c000893b0f72 0x252401988fd10ba 0x25c402c80150056 0x239401589490046) (w 0x24b42b780168047 0xd74180803a8067 0x1260db84d28083 0x219426b8b7f1cb1))))) (q (q (q (q (w 0x19f449680170772 0xac4a480150046 0x1d7c4cc8a6c8097 0x1fc402588fd08ea) (w 0x1edc4b783b3002e 0x2172025c9710056 0x10602088fd0092 0x1edc4b783b30096)) (q (w 0x449d89710066 0x8c0158949002a 0x38d442640239076 0x338a025c7f10ace) (w 0x1662d184f70582 0x8c01589490066 0x15ac015894910ca 0x1d12011c02b1292))) (q (q (w 0x6447240338056 0x284c47e81eb0126 0x5c42e803312de 0xac4a480150046) (w 0x1fc4000893b12e2 0x6601589490ad6 0x239442e81310059 0x104000893b12e2)) (q (w 0x25bc49d883b0766 0xac4a480190ad2 0xb64b88001002a 0x59c07087c501fd) (w 0xb4c16a8bbf1042 0x1ba44cc84130dc2 0xfa43eb87d10eca 0xb9c47e83a7170a)))) (q (q (q (w 0xb442e809911ca 0x7a42b4896f0d1a 0x25c400c85070106 0x449d89631232) (w 0x252400a8023002e 0x7ac2ce40198056 0x24ec47287b911fa 0xac4a480150002)) (q (w 0x8a016c0190046 0xb40598119004a 0x5c0f588fd05c2 0x5400c883b10ba) (w 0x642ce802b1292 0x12c01589490046 0xac4a48019002a 0x77c7148cc8802f))) (q (q (w 0x25240118019002e 0x237a00ac0150056 0x5e542866b024a 0x206a00ccd0311bd) (w 0x2552011c90119f6 0x237a015c819096e 0x202a016c8d70be6 0x16fc49e403381aa)) (q (w 0x19e03381588083 0x34cc5078f211e35 0xc1c09284db0242 0x35c11187308103) (w 0x335407680e50dae 0x49477781210c02 0x20e0eb83a7060e 0x117427680bb00cd)))))) (q (q (q (q (q (w 0x75c66283a708be 0x189c1b7873c80cf 0x1b5c3d38e1d046a 0xc1c6d2872f13fa) (w 0x1d4446640938b82 0x14b47058e1d0f96 0x200204bc3070c0e 0x33ec3fb40998296)) (q (w 0x28b440040a59096 0x74c09640a999f6 0x1c944ad87a10b22 0x23c2056c125074e) (w 0x2c600a80010f16 0x2362059c58b1115 0x10434086730006 0x1dbc00080b1002a))) (q (q (w 0x2492001c0150002 0x24d4058c5f3004a 0x540018a85126e 0x2a1449b85f10002) (w 0xe00080150006 0x20da05cc27900ed 0x31bc75f80bb8aee 0x2a14022894312be)) (q (w 0x4da022c003002a 0x238c13540c9824a 0x2a4c3c3822b0dd2 0xbfc42a85871926) (w 0x32402880610fba 0xc02284591d92 0x72c1c88ec08193 0x236c2c38577104e)))) (q (q (q (w 0x324001800111ce 0x7542c389868193 0x35e3ed883300c2 0x3ac06b857710bd) (w 0xc22c8ec9024a 0xf341ba8c3881af 0xbfc42f881d1096 0x116400a8ec901ae)) (q (w 0x239a06bc0eb0006 0x3ac06ec0d71d4a 0x11400a85330192 0x237c00b8996808b) (w 0x4944cb40c9950a 0x306c1c8898481bf 0x32422c80df11b6 0xf5c00a80030002))) (q (q (w 0x37405d895e8193 0x10a40d880c901d6 0x2a1417e83750862 0x5402283970a66) (w 0x26ac0e58276808b 0x14bc26d82330f0e 0xc1c09280d71526 0x23e4468858708b2)) (q (w 0x2a1402288f311ee 0x11600a85330006 0x20a205dc78b0029 0x32600185771d7e) (w 0x20a206bc883163d 0x37e07580dd8aee 0x240406b83970191 0x23cc47f88f711a2))))) (q (q (q (q (w 0x11454285330176 0x17745ac4045802a 0x3262c3899106ee 0x1c0406f8e2b01b9) (w 0x23446a189010192 0x23dc299868918c6 0x11403188f311fe 0x11600a8003150a)) (q (w 0x11406bc56902c5 0x49c42c4045802a 0xc00a8a8501bb 0x3bbc1eb8f1881bf) (w 0x4ec37f40e795e6 0xe5c1d984310852 0xe43e0896681df 0x215409286a50192))) (q (q (w 0x116476480ef01ce 0x14cc219800301be 0xe600a837505fa 0xe446d80471091) (w 0x5429982fd06ea 0x1d443ea801c8073 0x1e043c287010e7a 0x49464980c90f0e)) (q (w 0x23442c384590e66 0xe447988f711f2 0x10cc001868d150a 0x1a2200ec0150a66) (w 0x18c4798533006a 0x11400a86b5003a 0x16240df84da803b 0x6843cd40359096)))) (q (q (q (w 0x13ac780857d14b6 0x34cc66284950102 0x1f7a01cc12508b2 0x1f8c0d68a5d05fe) (w 0x22f411582330dd2 0x2a4c3c3805100c2 0x212c2c489c31312 0x234422c803501ca)) (q (w 0x2ec47988f711f2 0xc54285330866 0x240201ac045002a 0x7401a806318c6) (w 0x3b24425401d802a 0x1d2c35f403588b2 0x212c2cb83f31a22 0x942b38a890c3e))) (q (q (w 0x1a3401a88ef0a0a 0x318c339890111a2 0x7405d88f70d02 0xc54280450d4a) (w 0x15dc2a3401d802a 0x3a8201ac14d02aa 0x2b201ac03501d6 0x251401a8bd1137e)) (q (w 0x1c243c287d717de 0x1d243a78751141a 0xc1c00e80151a92 0x20fa01ac003024a) (w 0x25cc4a68ee30aee 0x746318003024a 0x202022c035002a 0x116404181d7198a))))))))) (q (q (q (q (q (q (q (q (w 0x10cc4b0896b129a 0x14e47774047824a 0x2162030c3a7029a 0x1d5a040c015150a) (w 0xa1c3e585ef0dd2 0x484790803904e6 0x103c0eb8d830102 0xe9c00183070866)) (q (w 0xe600a866d003a 0x2b2c39e85ef0421 0x48422c812504fe 0xa342084081860e) (w 0x264c506875d063a 0x21545f883e10e92 0xc1c09086dd0102 0x14e44a280e501da))) (q (q (w 0x11c03080391286 0x2a140018433029a 0xe600e83a7002a 0x25c60384c30125) (w 0x255c1ef8067016a 0x331441f80ed01ca 0x2f40128c3d19aa 0x253449881d71ea2)) (q (w 0x10cc00e896112d6 0x540018125150a 0x11400a8c630072 0x22c7524035806a) (w 0x238454288df0866 0xc46d8015003a 0x36c09180f08073 0x23742bb882701d6)))) (q (q (q (w 0x161c01c88d7004a 0x75c47080030866 0xbda01cc01d11b6 0x1162b986ed0c5e) (w 0xe4023cc6311d1 0xe601a801511ce 0xe9c0eb8c1d0005 0xe400a8047003a)) (q (w 0xffa01ac03511b6 0xe61d38d490d1a 0x11e01a80d70029 0x2182030c0eb15ed) (w 0x318c01c8061122a 0x741d380150006 0x212201cc035008e 0x2f441d380478e4a))) (q (q (w 0xe463188e90ad2 0x5400180350b5a 0x7600a8533003a 0x2b4407684370e01) (w 0x256446f8017045e 0x10cc00e8015150a 0x7201ac0030b0e 0xd601a80398be6)) (q (w 0x2a1401a81bf013d 0x23d201ac01d002a 0x23bc47b85f1004a 0x54542803500c6) (w 0x15a44a14035803a 0x742f98015150a 0x380406e88de80c3 0x2a14001803500c2))))) (q (q (q (q (w 0x209a01ac01d002a 0x19e42481b30ad6 0x1a2201ac0390069 0x20e031808186f6) (w 0x740a68015006a 0x5342078080806b 0xd600a801d006a 0xab40228b990b51)) (q (w 0x283406988588103 0x256400e87030e02 0x5454288df0006 0x2b440df88588117) (w 0x5c0408e010116 0x447b89610e4e 0xd400e8015150a 0xe601c85ad0006))) (q (q (w 0xc1c0be856b106d 0x19446f80171286 0xc01c80611c02 0x17cc00e8015150a) (w 0x207c00a4003803a 0xc207837b006a 0x742f9814d003a 0x24c401289568007)) (q (w 0x540018082802f 0x54464814d003a 0x762cb89868007 0x2a0403f4035823e) (w 0x5a01ccce50c5e 0x3c7c52e40618be2 0x1542040c307063e 0x116476480838b9e)))) (q (q (q (w 0xcc3358023014a 0x22e00a80010006 0x21646818f1111bd 0x24e542881112c2) (w 0x173c0418edb1ad1 0x5400080030066 0x217c78888e6812f 0x340c54388e8813f)) (q (w 0x116404b881b10c2 0x22c5b280150126 0x22e00080030066 0x19aa049c3651035) (w 0x25e00180150be6 0x17cc40840ad8116 0x15dc4af40bb950a 0x2a1442c80a31a26))) (q (q (w 0x3da475240a3802a 0x2f600a8d031092 0x2b404585f30145 0x54542808b1d6e) (w 0x222045c01518c6 0x173c40140ad8fd2 0x32600a80630006 0xc019858918b9)) (q (w 0x9440740d38002 0x36e2e780d79012 0x206c01b85770fe9 0x5440285cf1026) (w 0x27c4b940dd8006 0xcc064833501ba 0x5400180db0002 0x27e00a80030106)))))) (q (q (q (q (q (w 0x4cc3eb86e90101 0xdc6b489e90256 0x2014409881b01ae 0x400180330116) (w 0x32400a85cf074e 0xde04580d3013e 0x15446898d031091 0x34c04f80370126)) (q (w 0xc04580150192 0x258201bc01518c6 0xcc542858700c2 0x24e00a80010006) (w 0x27e00a80630b79 0x32633585f10ba1 0x34e001801500c6 0x5454280a312c1))) (q (q (w 0x2cfc2bb88348147 0x1d740108081072e 0x1d244c9868b141a 0x28fc22f8a530256) (w 0x5c32a83e31ad2 0xc01983070116 0x17c401b82310002 0x24c04f80d30146)) (q (w 0xaa010c08b006e 0x28c010892f0be2 0xc01b809f01a6 0x2f447440218116) (w 0xdc04f88c51a06 0x54045802100c6 0xac68188e68057 0x22c00a809f0042)))) (q (q (q (w 0x214c40d4021806e 0x5454288111006 0xc064402b8006 0xae00a80630056) (w 0x5454280a112c1 0x20442980608103 0x62015c6a50056 0x340c04c4019950a)) (q (w 0x27c00cc0190be2 0x22c00a80210056 0x5463180370006 0x200476487f68043) (w 0x318c22c86731036 0x2a142e788110d02 0x5400080030066 0x17dc16180148057))) (q (q (w 0x20201bc0010006 0x18635280970be6 0x22e4688d031005 0x24e00a80030175) (w 0x340c4748b5d1091 0x2a404583a70126 0x54019803700c2 0x400180210056)) (q (w 0x2d12015c01518c6 0xe9c346861f14ae 0x159c2b48bd11512 0x206c012850507c6) (w 0x17dc2e788091006 0x400a80630006 0x8c78880a480c3 0x400180150066))))) (q (q (q (q (w 0xc1c51d80168003 0x1a940408231074e 0x404085f100c2 0x8403080370d4a) (w 0x600a8c630056 0x20c00c88c91001 0x54001802b0002 0xe11c83488003)) (q (w 0x222008c5010021 0x15cc17b4015859a 0x29d401c82c4802f 0x5e200cc8bf09ee) (w 0x1444347876d176e 0x1962010c9910afe 0x7ba011c0250946 0x2c2ce82ff0aea))) (q (q (w 0x1a841d187590946 0x16443f402b804a 0xbe47b780b4806f 0x385c7ad4039813a) (w 0xdb45a48d2480b3 0x4a030c0010436 0x86c1b687f30a82 0x10f428b84b70212)) (q (w 0x2e7404440138002 0x20633d818f08de 0x3452041c1410fd5 0x12dc761408b8002) (w 0x10f4040895d0026 0x40458517002e 0x182049c00118d2 0x24b2030c0010212)))) (q (q (q (w 0x3c0a04bc00116aa 0xe6c3cd87370eca 0x2fdc2d984c30752 0x2660e8801714ee) (w 0x15ba04ec00116a9 0xc6c472800103f6 0x18425b8097013a 0x23946ed885c80c3)) (q (w 0x42404e897116d6 0x18606a800100c2 0x1860308569028d 0x24c0308aad11f9) (w 0x186000808d18d2 0x3a8c02d800107d5 0x2fa429e885b088e 0x24e000867b0b86))) (q (q (w 0x1e94018851b1b81 0x47ae8de90cea 0x2cc438a80888063 0x2d5c1348271007e) (w 0x41b3821b05fa 0x42918330813f 0xde45af882c8143 0x41888355028a)) (q (w 0x296000849e8147 0x2a6000822d0d0d 0x2ee54288a912bd 0x2f64b786710152) (w 0x205c064c6710151 0x1a8c49640d380c2 0x3c0408b877081b7 0x26d438287970d26))))))) (q (q (q (q (q (q (w 0x1d843b180e301d2 0xe5c48585df0eba 0x18842bb80a11076 0x1754692895d0cce) (w 0x75c1f1860f0126 0x10cc10d896311fa 0x401280db0146 0x32447284b112e2)) (q (w 0x1eaa050c0010146 0x28406940a3821e 0x86c05240a1817a 0x1d1405e80a10002) (w 0x15ba050c0bd0192 0x9449680bd071e 0x246a050c6a30142 0xf0407e82e9093a))) (q (q (w 0x155c1bc8b5f0156 0x17f4472831106aa 0x2572052c0010436 0x410d80a51afa) (w 0x24ec03088170e8a 0x1262052c96f0142 0x183c44186e50782 0x2944b8896f0002)) (q (w 0x1a545f540a591fa 0xfec3988ab31bae 0x1c2c78a8f0302b6 0x3a142d9879b0eca) (w 0x258c2c3845b06fa 0x2f60eb80651232 0x2ac2f98d8712b9 0x20ec05e89711106)))) (q (q (q (w 0x4012892d0aee 0x28449d8061102e 0x1d1405288fd12de 0x2964b7815712de) (w 0xde4252823f1661 0x86c33983110aae 0x2a205ec001045a 0x257c2fe89730cda)) (q (w 0x23fa054cbd1150a 0x2f447380a9013e 0x18440c80a10082 0x2ec052409f814a) (w 0x42f2409f813e 0xdac73788028153 0x15a434485f7147a 0x2a1440885c701ae))) (q (q (w 0x18402080010152 0x2ee050809f014a 0x1141e384dd002d 0x116336860f1106) (w 0x29403080bb1036 0x2a405240bb813e 0x249c2fe88d6817b 0x2aa456840d39256)) (q (w 0x17cc46f812501af 0x151c06980a70b0e 0x15dc562836b155a 0x15a454280250d12) (w 0x2ec03080bd0002 0x27c05280a10082 0x2a4022809a80c3 0x27c0308a85004a))))) (q (q (q (q (w 0x15343d94045814a 0x150407b800b0112 0x4241b68013087a 0x86c22788170027) (w 0x410d801280c3 0x403080328027 0x431b801280c3 0x9c40f6886c8027)) (q (w 0x1dcc5ab826900ee 0x9410d809305fa 0x4e00083670026 0x40808cb107a5) (w 0x2d24199832f0626 0x114352810906da 0x205c00080778436 0x40468d3e813f))) (q (q (w 0x3a8a030c061013e 0x63c04480070102 0x421e8b4b0a2e 0x18406a84b7009e) (w 0x1da003c8170636 0x26ca027c001011a 0x18dc21e80950eaa 0x18600080330a2e)) (q (w 0x1de2938ddb028d 0x23447e8d090095 0x644ae404b8002 0x1d744c98b930462) (w 0x25c41f085270096 0x12dc04688fd00ee 0x88456440198002 0x6442e404b8002)))) (q (q (q (w 0x1c027897100c2 0x3f41974007902e 0xd9c3084019862a 0x4051404f8002) (w 0x1054780830280c3 0x240c00340778d26 0x24b423e88b2813f 0x562050c025000e)) (q (w 0x1c04fc1d7013e 0x188c03b40a18142 0x1c2c4da87630f36 0x1a3405987010e12) (w 0x10cc0eb83e30142 0x1c4968963066a 0x114049895d004a 0x13c12840779292))) (q (q (w 0xcd4022807711fa 0x13e000821b1292 0x113c04a867717a5 0x224203bc0010436) (w 0x2254065891b08e2 0x15c76780f3001e 0x5640aa801b00a2 0x24b400383350866)) (q (w 0x12640498517004a 0x86c41d810d077e 0x8cc142400f8002 0x2ad469a8b9f18e2) (w 0x75c78083350866 0x264c3b1879b10ba 0x3c38087090e16 0x24b44b1807719aa)))))) (q (q (q (q (q (w 0x19dc049895d004a 0x11410d844f012a 0x3e000800703ae 0x8ac42e8da91569) (w 0x1de02283ad000e 0x14476782ff1129 0x3c03b809f0002 0xfe203bc007004a)) (q (w 0x242c78083d907be 0x26643b1879b0d5e 0x1c0c384870b051e 0x75c00783ad00ee) (w 0x1c49680450b8e 0x2e408a400f804a 0x3c47e836705fa 0x13c4b88677012a))) (q (q (w 0x86c19a844f0126 0x2b4a007c0011292 0xeb4003814d0a9e 0x11419a801311fa) (w 0x24ec007856b1076 0x383c18483428027 0x19dc7398d171236 0x131c0098971108e)) (q (w 0x9410d844f0126 0x24ec00780610a2e 0x174079400f8002 0x262477c888f08b6) (w 0x75c19a84330b12 0x2524496885d0002 0x14c14886ae8027 0x1e6c3c987651332)))) (q (q (q (w 0x11f40718ccf119e 0x10cc0ac801b19ae 0x4940eb8cd5066a 0x3c042d5404f875a) (w 0xa3c4cc879b0d5e 0xeb402787030e16 0xc44ae84590026 0x258c19a84330b8e)) (q (w 0x3cfc4b8840f0a4e 0x75c0228d33198a 0x24b4003800f024a 0x62009c949004a) (w 0x38bc13440198002 0x6417e8b5704e2 0x23f4000821b06ce 0x2902009c0130063))) (q (q (w 0xf8442e404f9596 0x15ac604804e80a7 0x11640a6838d024a 0x940078045125a) (w 0x13e0098053000e 0x13c4ae803709fd 0x3e0188013001e 0x10fa009c0251d86)) (q (w 0x20ec009895d0ac6 0x1a742d286ce8063 0x19ec21f8629058a 0x62c19a8250806f) (w 0xc649d8031008a 0x2574018803712e1 0x24ec00783350026 0x257453388648063))))) (q (q (q (q (w 0x145c01889490026 0xd2c2e540139276 0x3704618801918a6 0x37a416283811c12) (w 0x25c414d86751eba 0x2fa4315804b0636 0x17cc4ae85c3066a 0x158c005892d001e)) (q (w 0x4c29385ad0aea 0x40128007029a 0xc6c009403181a2 0x165c2a48542806f) (w 0xa5c618404b87e6 0x37a41628381034a 0x25c414d86751eba 0x149c0a68335006e))) (q (q (w 0x1c00985f312ba 0xc4012892d001e 0x42404140078002 0x222007c0010cfe) (w 0x9c41348b57007e 0x1a414e88928027 0x411f835504d2 0x6417e80128063)) (q (w 0x246a009c0010436 0x155c00c8b5f0062 0x2394188821b06aa 0xd2018c001000e) (w 0x403c885d0362 0x24b42f98030806b 0x23940fd895d004a 0x1a8c003c001000e)))) (q (q (q (w 0x42f280068063 0x2a140588936806f 0xc60188037000e 0x2c44404837100b1) (w 0xfe00082311cde 0xdc40ed8d8d0fa5 0x43401f88110fde 0x225c1f18a850316)) (q (w 0x33dc3eb87510b0e 0x3844417403f8002 0x2e2c4e4404f9cde 0x1d9401f804f106e) (w 0x2a143528cf70fae 0x20442f98808807f 0x13e0008a8516aa 0x1c542856b01a5))) (q (q (w 0x3c4442c4053804a 0x14c030c5f300b3 0xdc012804f150a 0x3482029c031000e) (w 0x20bc5c6833d13de 0x1de09285f30462 0x335426682db1135 0x7247558acd0fa6)) (q (w 0x24ac41b8b8b00ca 0x13c092805300ee 0xdc54280310d4a 0x941f180450d1a) (w 0x318c04d4045800e 0x2a1401b8045004a 0x947964045800e 0x2a1402288df006e)))))))) (q (q (q (w 0x1643934045800e 0x2f242f988f718b2 0x1c5428025006e 0xc60008031008a) (w 0xde6bd83370f21 0x9400985f31791 0x23441b58a8511be 0x40228031000e)) (q (w 0x4c56280068027 0x1ec3fe40078002 0x12d402d40138112 0x1a4585823b0156) (w 0x96000806f04e2 0x1f3c034823d0155 0x94044801300f6 0x23c2009c00101ee))) (q (q (w 0x96000880b011a 0x76c6548c0d0111 0xcaa018c00110ea 0x419740458002) (w 0x14e000832c809f 0xf0a02cc00106a5 0x419840698002 0x20e000833280ef)) (w 0x3f2049c0010219 0x408240958002 0x137 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,74355948497810652570968104),(3,229),(4,38386973801432984857075734),(5,14631420108),(6,1040455223410761861),(7,139652406632601),(8,15101280465),(9,9334881263695034523688),(10,8523413693779380682884),(11,2072782),(12,12349374611),(13,1261025489527685125),(14,314463066697751510560448626696),(15,9408956497307482267801),(16,68627115231418841339888582564673454105),(17,140204645818569),(18,117653516058648),(20,14429528197),(21,77078319199900981972369448),(22,1035937877672247337),(24,828748653367804049),(25,14362001432),(26,614076596908425358171470766088),(27,47153715212065941819277343),(28,779210707002597512),(29,8301904129064732852369),(31,41376278165200789367625530392623521816),(32,136903559970902),(33,140200686117036),(34,103366442500260),(35,450648562306729051872702152729),(36,38388006850631809420746781),(37,38386604753948325640871944),(38,7416419867934143488040),(39,101167016476820),(41,103366442500244),(42,10330568516987066195975),(44,12953526455),(45,12483674284),(48,8486074278892725002281),(49,16711688264),(51,1013409975340638233),(52,12953559213),(53,79723788034088),(55,84121834545192),(57,110510113611816),(58,100609676443681),(59,103366039732372),(60,106115154313268),(61,84121834528808),(62,1148544912465666214),(63,140200551833772),(64,8523364151436311208068),(65,103366442385556),(66,226505905651744),(67,110511187370024),(68,9798992004),(69,16711868569),(70,12953264180),(71,1026920777511411766),(72,968387732828266536),(73,1286293),(74,1220755),(75,13423026248),(76,5131764097325038595745925822750749),(77,10268876933),(78,2039961),(84,2039848),(85,139100905914420),(86,1026930676136460420),(87,4422080338314117699579800034803847),(90,1687709),(91,1148557009845035184),(95,136902150512741),(96,140204377301116),(97,140204377038972),(98,110511187435653),(99,1139516820946296884),(100,16711868456),(103,15101255881),(105,4665508866430490215450297879765017),(106,14362550358),(107,2576098774456442327750068270211094),(108,1139548157161881652),(121,19949194611137382822494212),(122,3579091728798478155793),(132,10268876852),(133,1108012515416318085),(135,10000310324),(136,8523301065852458090536),(141,828760199649271860),(158,100615582834820),(162,968374534258720808),(164,117657945956485),(169,74958086852099517597581337),(177,138555177050236),(186,828750302635278469),(192,1148557006153965620),(196,1139516820946346144),(199,1040449725516685447),(211,86440004095051986280595478),(213,9408979023553499947060),(222,11806208971389683359769),(254,8301904129064263073949),(256,140202162593949),(265,95118829191208),(268,90718635196456),(270,140203236532439),(271,9408879927316784029736),(274,1026915284114505769),(278,136901613223976),(284,100617059360808),(287,100616522227752),(288,127005875298344),(289,1148544912062472232),(293,819750800901324841),(294,1035927981531652137),(300,8412152194057900466201),(302,91820295004200),(303,833265998501306502),(304,97317853143080),(306,136905708019752),(310,7416419876730840490024),(324,140204712976577),(329,136345952182359),(331,77078282130749906077515828),(332,139101711016071),(345,4685909891718997868566),(349,274854727617041208801543684126),(351,1035927981732978729),(364,1441187618040832017),(366,1139525068827107380),(372,11879702568),(375,12483698833),(382,12953460776),(383,11879456808),(388,13960208573),(391,8032601757908981983470255819898884),(392,12282388532),(393,12550823988),(394,12013690932),(397,136347965382711),(401,140202632208556),(403,74958086725998727829839904),(411,15237447501880391680031),(417,103365100068916),(419,855785096552431766),(424,74356022284786945529905204),(426,101717106917416),(427,101717107744820),(428,136901614297140),(435,106115287646248),(436,140203236048967),(438,101715093651496),(440,136901614051380),(446,8052730660229118212312928069328921),(448,9150449853405433364521),(451,828757448319205416),(454,136349642924065),(458,7785350241959946649652),(460,1139516820946157620),(464,69823399128566814393950340),(465,1148544913673625793),(480,139100906020916),(482,106115556941876),(510,9408708775685859410080),(518,1144019321397625006),(527,17114800311),(530,77076437460848885408071732),(537,1491011),(541,1013416028762390664),(544,5030513005692728290866909575946281),(548,12986944728737325260817),(560,12027736547755672788998),(566,824242853374230568),(576,6973441285738725826592),(579,472950223541218124266982146088),(589,9076667382909312073768),(590,56221839806623085169639464),(592,1107991623486570536),(593,1148556458747240655),(595,9408979023552627556404),(596,6789203543979815608381),(601,1148554258851373191),(607,138554371768492),(646,136903559790678),(656,1108009767845380243),(681,12483526811),(694,10330568530181138620436),(717,1040432680737505320),(718,140202833682592),(724,123160269340878),(727,136903559659574),(738,15436906723),(755,554655172828296330144885407784),(757,125357748543540),(765,103366375186484),(769,8052809885368284702762095335383058),(773,824250550828695592),(774,7932946729590055813172),(795,118211258556468),(796,7933005263191407755399),(797,15975173135897138012185),(798,38388006895679900658098205),(799,7121298999746991915048),(823,38386604821521011883319304),(833,869298094524981408),(843,905329640255578152),(844,479135186863242091029777826669338405732384),(848,140203236532443),(849,2040023),(870,963868736682508340),(879,1842008532686258180),(883,572025878662881311),(885,936859236700463144),(893,37783433323410446352719904),(900,3514649),(901,3547417),(904,3318043),(911,3514655),(914,38388006850631809420746777),(920,1783483730447679532),(930,16980574304),(938,1117010915356762244),(947,689131016531509288),(957,9298167939327006572692),(962,3514711),(965,16711688232),(971,3514721),(974,828752501121523752),(989,26296534901072136656592904),(991,112713431982120),(999,6936804518167793008680),(1011,9076834030390317596806),(1017,7379386761600534216744),(1021,6789122479188067000360),(1023,9298185948227756982471),(1048,7896071240446439505981),(1074,16644841678),(1077,136900204765236),(1092,240180014953576495066407682068),(1097,855785096552194183),(1100,105563586043937),(1104,76171108312835801694470319),(1110,1117016417075241001),(1120,127008492937414),(1124,2039991),(1129,846777896961876020),(1156,1144014365272825887),(1168,11806479192864682352657),(1187,3579091724402780667936),(1192,14093884496544365289527),(1213,154487894032416),(1214,1148524020133707828),(1224,3383639),(1225,3383607),(1232,37783433323428041827393568),(1242,3383679),(1246,115462210887732),(1249,12618009843414641926169),(1254,4686035980413466566685),(1256,4686022494356415168544),(1258,64987179143083960426365063),(1273,1112492474402766900),(1277,136349710721076),(1279,16711868600),(1280,103366442246196),(1315,7416419867934143488133),(1333,106115154288692),(1334,208915733127228),(1346,2040039),(1348,1135037963283595468),(1357,1135037963283333292),(1360,846777897297674292),(1363,828760199582089268),(1365,1022613434336321741398120587289),(1366,1139547607807819828),(1372,100061396803607),(1387,138546787024920),(1392,1126035161940942995),(1400,623979815286658157105034461236),(1402,255035295425001063863829135382),(1406,15238127580613328953409),(1408,19647073881740212246355976),(1419,118210789040275),(1421,1117010917370028164),(1424,139101174472756),(1427,314470321470415540720478142508),(1429,6789203547829985910836),(1441,115461875507252),(1445,118210654576692),(1473,1040455222470705287),(1475,9297978754048064987190),(1477,9298194926832661831741),(1480,14093884498192089202719),(1488,4686035998008270110752),(1494,7674777890300112208007),(1497,140202162643145),(1502,7268863942936511954996),(1508,136902620020800),(1510,136354877710377),(1514,1396146124343336982),(1518,108312969494662),(1520,1148555359436914878),(1521,968358592548855860),(1534,314473645684265489936201023517),(1538,136352864444457),(1539,3579091736498079531030),(1541,136347965202495),(1543,136345951674393),(1546,1026936177184374916),(1548,136354073288905),(1550,4686035998007800332320),(1570,309504657079770810867788259353),(1571,37781330218940159565733910),(1572,118210989957172),(1574,1035933474190000169),(1575,1035953271506206761),(1576,114362699792517),(1585,2089209),(1586,309514329740850458243520241686),(1589,16912449632),(1591,136905774383158),(1602,936859236700430472),(1604,475426708082676179631124676660),(1605,450657327019078901515644575798),(1607,8781614059370522738822),(1612,3579091736498884837398),(1614,127008023109798),(1622,37782510954693659118010390),(1634,436899197472735254),(1647,3579060208550902226973),(1648,1108012517094449353),(1650,140202833731774),(1659,115457101809195093984813111),(1663,38386973864487229474471958),(1675,135254830145734),(1677,999917328669024391),(1702,8523251547150365376678),(1705,140203236311206),(1710,84672462872628),(1718,846777896962039860),(1719,4612235510914549817373),(1722,1035953273653952553),(1735,1035911483957256216),(1738,1148524020133584948),(1739,9408974511706863960236),(1745,828746453270700084),(1756,15237433991081509568537),(1757,10330361345906179227665),(1759,968375085693083795),(1764,4685909891719199383577),(1765,100616321048628),(1766,2251609936497299083896645445173292),(1771,14905541226988472623148),(1775,55617340012335922936791142),(1778,3579060197555785949209),(1817,436896998113927193),(1818,1148554259522642124),(1831,127007486189734),(1836,136354743263273),(1848,1144040757645844521),(1852,114363102265519),(1855,936859236700463239),(1859,702645111263600673),(1861,1932183892480761888),(1869,10330505479785952755729),(1875,16980574236),(1879,4612122919273859915805),(1882,124825391327875843876003871),(1894,84628386433217748785111057),(1895,1117002668414541833),(1896,139650796011693),(1913,136354743509065),(1921,11806488200064071442464),(1943,32038674262801896899411984),(1944,126459138613289),(1951,38388006895679900658098201),(1957,136352864460901),(1969,1135032464383246447),(1987,12617996332615759814681),(1999,138553499181212),(2000,14130777965446639697951),(2003,4686035980411923062813)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2730340 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xc5204fc001021d 0x418840a18002 0x29600083128147 0x2c82053c0010781) (w 0x44fd40b18002 0x2e60008aa08167 0x2d0a05dc00112f9 0x45a540bd8002)) (q (w 0x1e600080788197 0x2bc2068c001154d 0x405540db8002 0x3760008b2a8157) (w 0xa5a06fc0010d99 0x406c40e58002 0x39e00085ea81b3 0x3ca074c0011379))) (q (q (w 0x412c40eb8002 0x3be000811a81db 0x602078c00111a5 0x45de40f38002) (w 0x3e60008be281ef 0x312207dc0011ab9 0x443540fd8002 0x4060008aac81ff)) (q (w 0x27ca081c0011911 0x46b641058002 0x4360008a00820f 0xd42087c0011b29) (w 0x46d141158002 0x4660008dca822f 0x2b5a08dc0010c19 0x41cc41218002)))) (q (q (q (w 0x49e00083948247 0x31a094c0010685 0x453540c78002 0x42600081088257) (w 0xd62096c00106ad 0x41b8412f8002 0x4d600083c48267 0x8b209bc00105b9)) (q (w 0x404641398002 0x4ee000836c811b 0x8620a0c00106cd 0x403a41478002) (w 0x52e000835480eb 0x17ea0a7c0010425 0x43e741518002 0x56e000863e82af))) (q (q (w 0xe1a0aec0010849 0x424e415f8002 0x59600087f282c3 0x5120b3c0010941) (w 0x424d41458002 0x5c6000846c82d3 0x6aa0b9c001094d 0x431b41778002)) (q (w 0x5e67d08b908003 0x53442e838d1601 0xc601887f082f7 0x20220bec0a500b5) (w 0x1a8c40b417f812e 0x60e351895c8303 0x2ba0c2c50d1275 0x7cc12682bf04f2))))) (q (q (q (q (w 0x1c631c807113aa 0x9f41c582250251 0x3e600380f90aa6 0x4fc68d84df00e1) (w 0x3f427a80f90112 0x4da000c0010212 0x19740f9807709f6 0xbc00287e70882)) (q (w 0x460a80290196 0x42428b8561002e 0x244724005800e 0x2bd4472400989ca) (w 0x39e406c402985a6 0x1dc33180a50052 0x1ad44848009026e 0xbc002811310ba))) (q (q (w 0x158400b8001182a 0x226408480cb0276 0x2600385d70a2e 0x7cc31984fb0c81) (w 0xa60b780ab0d62 0x24460a811702ae 0x1c00b81090a2e 0x46c08b802880e3)) (q (w 0x14000813f182a 0x4242b0801700e2 0x2172000c0070a2e 0x1609088fd0dce) (w 0x2447e40298aee 0x242404c883a8013 0x345c2be813b0d6a 0x217400b846f0cf6)))) (q (q (q (w 0x1400488fd12ba 0x5ba004c8170052 0x305408b8157032e 0x2d408485170122) (w 0xbbc0f94029800e 0x1ac40b784d10c8e 0x46c08b88c1014e 0x63c040862b08de)) (q (w 0x142bb80170002 0x2440b85170212 0x33fa000c9490066 0x21741f1811d0b1e) (w 0x447e81d711ca 0x3c404440019292 0x27c0444005821a 0x51c0274009812a))) (q (q (w 0x25408a4071813e 0x5140388b1b0112 0x3c40b80ed0296 0x1ad400080a30cfe) (w 0x452000c93b000e 0x1c404480950286 0x19fc051814b028a 0x600089488103)) (q (w 0x56a048c13b0bcd 0x20a04ac0b105fa 0x5a40024083828e 0x504051867f028a) (w 0x22404f8082800b 0xfcc5d04083821a 0x23440b81bf0b1e 0x2664b7894910ba)))))) (q (q (q (q (q (w 0x3b404c800511c9 0x23440b893b1292 0x15dc04cc0070002 0x158427d80ae813f) (w 0x3b4403580170ae6 0x50405880050106 0x48c0f8809505fa 0x24ec0a0808d0d6a)) (q (w 0x3b404f80010132 0x40468949102e 0x1ae0648001800e 0x24c34384810209) (w 0x202c02081d70272 0x23c42d7800101aa 0x1f2204cc00100d6 0x3a1c4188a6d1d16))) (q (q (w 0x1ac478804101aa 0x10600086b50132 0x10400080c91265 0x24d40008185017e) (w 0x203a020c00700d6 0x4cc076806b9b1e 0x1c0208001150a 0x2a146ba800113fe)) (q (w 0x600380410002 0x10406a80ed1015 0x600380011266 0x205a020c00712a5) (w 0x74419340998276 0x23f41f185771076 0x2a04fc1210002 0x306424680a78ffe)))) (q (q (q (w 0x2be00380870f7e 0x24b407384490061 0xc60038563015e 0x1e5c018863d1075) (w 0x2642c38cf70faa 0x23f440b86a50002 0x2940834031813e 0x166c0af80ab00b6)) (q (w 0x57c0be80ee813f 0x75c67f40a58b36 0x4942c388fd07c6 0x9b2018c0010062) (w 0x8e41748c150276 0x1c084812702e2 0xd1c07d860a815f 0x16c07781030716))) (q (q (w 0x544068813d015e 0x28c09d810902e2 0x16e01888e5102e 0x8e411f80ab0105) (w 0x47c15940ab8296 0xd1c057c85d07ae 0x2ac0a588fd03ae 0x2bf404240ab8002)) (q (w 0x23f40eb85870156 0xc44b788e50002 0xe5c60e408580b6 0x28c000809300a6) (w 0x75c6b7883b0296 0x21434688fd11ca 0x42c3803100b6 0x9e411240318152))))) (q (q (q (q (w 0x39fc09b824b00ee 0x393c23284f500b7 0x196c32e80e9002e 0x185c1124085800e) (w 0x199c628805a8157 0x393c2328ce109ea 0x16e0038085002e 0xcd44a985f112ba)) (q (w 0x2cc4a98c05000e 0x44c64c4085800e 0x9c05e816b0a1e 0x4640688225005e) (w 0x2394051812d00ea 0x23f440b80b3010a 0x401885870242 0x75c2d94027800e))) (q (q (w 0xb6c1d48946805f 0x1cc2042c1d70b0e 0x2ff205ec3e707ba 0x1e5c01740bf8d2a) (w 0x2fc3988f030ec6 0x2f404281d70b0e 0x258c2c3837d010a 0x23f4000896f1d4e)) (q (w 0x291a013c031004e 0x12a460e402f832e 0x23940518075025a 0x23f400088170636) (w 0x161c5d04075804e 0x843c8408583ae 0x862c38b270b66 0x23f40008c0b0109)))) (q (q (q (w 0x203a013c02700ea 0x89203ac007013a 0x2746c7408581a2 0x9c0188a8500ea) (w 0x1acc0558076813b 0x3a400b84f5026e 0xa640044017800e 0x195c32d865d002e)) (q (w 0x23246e488e70d02 0x49406b80d2802f 0x75c0008587066a 0x2a14464802c8157) (w 0x27400b80ab005b 0x9c54280310002 0x5c08088fe802f 0x4143434017804e))) (q (q (w 0x3a4112409d8266 0x3fc04e865b0542 0x1c08481330d0e 0x1c542806b013b) (w 0x2035c0270062 0xc4035802d007e 0x2742016c017004e 0xf746eb87110042)) (q (w 0x268437d86e71742 0x237447088df0316 0x3cfc34684331916 0x2324003858703ae) (w 0xc40168001150a 0xc46278017004e 0x5e0038027150a 0x31c0d880af0851))))))) (q (q (q (q (q (q (w 0x1644b780b10312 0x23440b831b11ca 0x205a010c001002e 0xed46e64027811a) (w 0x2e844e88c070706 0x72c6628cad1342 0x3052016c68d0b0e 0xc6c00040318cd2)) (q (w 0xe0c1da82ba807f 0x30744e88ba1023e 0x4ac41d81cb005a 0x24644b1895311ca) (w 0x84346803f004e 0x400b840f0b0e 0x1843c54021800e 0x840008063150a))) (q (q (w 0x23c6374001802e 0x18c00382650ce6 0x1c2f9894e805b 0x18c542802d0bea) (w 0x600b80210002 0x5e34485f10271 0x252454289431282 0x15a4000c0070002)) (q (w 0x42b489548043 0x1a8c4a9402d800e 0x201fc007126a 0x5e442b406b819e) (w 0x2a144a780a90462 0xfc4a9800707c6 0x2372016c007005a 0x1c4a9802d1192)))) (q (q (q (w 0x253c2f9878a805b 0x23d40318007150a 0xb60038953005a 0xfe0b681750ecd) (w 0x20ea010c0210241 0x22c000856b139a 0x86010808b10ba 0x22c35a800f11c9)) (q (w 0x3e01981810042 0x860348ed102b5 0x604046808b11f9 0x52007c00f004a) (w 0x11a41d08b170cca 0x7f2006c505001a 0x5040f281350d06 0x15a4635401585fa))) (q (q (w 0x2012c0010b5a 0x6cc7d340338ad6 0x60c31588648117 0x2a6c035892d0bde) (w 0x1a9435a82fd0042 0x20ec42e808b11fa 0x445680070002 0x24b4006818280d7)) (q (w 0x23f400285f50be2 0x21740d9806b1f4e 0x3c019883b0002 0x16351802d004a) (w 0x1449d80170309 0xeb40244005805a 0x20ec42e85690242 0x23447e80010ad6))))) (q (q (q (q (w 0x12006c005102e 0x5e472800f8636 0x24c41d40498296 0x54c1cb83ad00a6) (w 0x9400788e50146 0x3e002800d0092 0x428284bf0c95 0xb2c2064053800e)) (q (w 0x7b421d842f0862 0x14c02580511d9e 0x1a9435a83350042 0x20ec42e82fd004a) (w 0x20a00ac001002a 0xbf434b805300d2 0x3b3c22c80348043 0x19f44ae8021125a))) (q (q (w 0x54472803b02ce 0x1a9400788fd05fa 0x40068049004a 0xeb4392400f800a) (w 0xcc41d856912de 0x5647e885d0002 0x860038085009d 0x25bc3468f630d7d)) (q (w 0x159c28289b50ad2 0x7b43f88dbb0e02 0x5408f859700f2 0x340008017001e) (w 0x96003800510ba 0x941eb88931909 0x141407480210012 0x17c01a845500b2)))) (q (q (q (w 0x1c044c8852b0a1e 0x1e40f687f11b76 0x5c05180150002 0x217408f8597001e) (w 0xb46028005001a 0x3e054800d801e 0x2a14016809d1b1d 0x5fa00ac00f001a)) (q (w 0x3c01680150bea 0x20dc5c5863a802b 0xf8c4a885f10fae 0x5c5c38046802f) (w 0x58c544868d0c3e 0x14142b585670ad2 0x3c5428005005a 0x1c000800d002a))) (q (q (w 0x8c40bc8850802f 0x15a40b18a851256 0x2a1403083e30002 0x11643378848804b) (w 0x9446b88df00ca 0x345428005002e 0x313200bc015001e 0x2a14016847b00c6)) (q (w 0x960068017001e 0x15ac41b804b10b1 0x19454280010be6 0x2ae400e8848805b) (w 0xb403388df08b2 0x140128bc900ca 0x3c000800d150a 0x344648017002a)))))) (q (q (q (q (q (w 0x159c05386ea8003 0x1600385050ab6 0x1fea006c02711f9 0x36fc01f87550136) (w 0x5609c8098801f 0x2da00bc13b0099 0x21c0b781f305fe 0x25c42b485771e96)) (q (w 0x103c40b813b0166 0x7600081210082 0x4ec08381570061 0x30449d4025800e) (w 0x3792013c00112e2 0x21743a2802d87c2 0x9c00e88e512de 0x1dec0508520803b))) (q (q (w 0x12cc013c0090112 0x3f428b8bb3016a 0x24ec33b86a5019e 0x1052018c00112e2) (w 0xc2019c39d07b2 0x1c00e85d70b8a 0xeb40eb8c448063 0x1040188f4a806b)) (q (w 0x65c23380f68063 0x2c27a86eb091e 0x15d400b80870ac6 0x5e40b80930276) (w 0x5c41d8eaf19bd 0x2394018801d0b12 0x144a4401790ba 0x205c00e86a5002e)))) (q (q (q (w 0x217200bc0411e96 0x8c4a4802d805a 0x5c4b8801d0d4a 0x3d2c000803111ca) (w 0x39457040178082 0x101c001401d8112 0xe33c814b0146 0x7633c80090039)) (q (w 0x1fc0a784870171 0x8fc1a68349007a 0x28c03880ef003a 0x25c400186790296) (w 0x103c2eb85c5002e 0x2d2001c0070002 0x44400c825d1c9e 0x2b200bc001014a))) (q (q (w 0x76052807b00de 0x24ec40b80150051 0x2f743ce81f28047 0x59460a818f001e) (w 0x5428b80cb0212 0x24ec4b8821f043a 0x8c0008007102e 0x3e001895d081e)) (q (w 0xb6401989210d31 0x1c2438587630f36 0x3d474d85830b1a 0x3aa011c11d03ae) (w 0x17402b81a7019a 0x1d3c0bd88890e3e 0xeac7978bd5055e 0x75c20a8033037a))))) (q (q (q (q (w 0x217401183e1023a 0x8e219896311ca 0xcf41158c9d0169 0xf84011875d1326) (w 0x25bc472885d023a 0x62c33a862902ee 0x8744a48201125a 0xc4ae89711276)) (q (w 0x2172011c001001e 0x2394011883b006a 0x18a40bb896f001e 0x24ec10e89490cea) (w 0x4001895d12e2 0x37c06d8be0801f 0x39404f8f9f0b52 0x5c04382430122))) (q (q (w 0x205c084801512e2 0x5400e40178002 0x149c00b88170212 0x16b4207800312ba) (w 0x354a00ec007001e 0x1bc12e8261191e 0x4e314809f0026 0x16240098c6512dd)) (q (w 0x20ec0e8885d0262 0x25c42078017003a 0x149c001895d11ca 0x205c00a800f0b5a) (w 0xb447240138002 0x92009c00f0026 0x4400286c70612 0x42433a85690c52)))) (q (q (q (w 0x15ac08480e50ab6 0x25c42078015102e 0x4c4a4800312ba 0x3b3c3dd40058002) (w 0x192401582d305fe 0x1a84008817310ba 0x257433a88e50c52 0x252400789710006)) (q (w 0x4002814d0026 0x1ec2438156800b 0x121a007c14b027a 0x640228089007a) (w 0x2040a4814b0146 0x353403f814f001e 0x25c44ae82411bbe 0xc00280a30296))) (q (q (w 0xe0548001081e 0x10a002c00112e1 0x20c0ad807302be 0x24b40a082fd02ba) (w 0x3e002800311fa 0x3bca008c0f30129 0x5840414013800e 0x365c13e8069029e)) (q (w 0xbf4008801312ba 0x1400188fd0282 0x2192001c00f000e 0xa002c5bb175a) (w 0x2744b840038152 0xc000881b1262 0x1c03a8952801f 0x4e2f880028023)))))))) (q (q (q (q (q (w 0x25c4ae810900b5 0x440908013102e 0x460078c630006 0x2282009c0130081) (w 0x39fc010824b04be 0x338403e84650cce 0x18a460c800b0216 0x25742b185750cea)) (q (w 0x24c3528013125a 0x4e40b8003000e 0x12cc07e85c5004d 0x24ec00f85170cee) (w 0x1c00786a5125a 0x4c46234015902e 0x20ec42e81d107c2 0x4c00a8949001a))) (q (q (w 0x318c472800f0022 0x3140f9400d801e 0x8449680dd005e 0x234084812d02a2) (w 0x205c001800d0146 0x4409786868023 0x36007800d0cf2 0x159c00585690945)) (q (w 0x1c007800d0ab6 0x25c45428e708017 0x1c000800312ae 0xc00380ec8003) (w 0x34631802c801b 0xff2007c00b0002 0x1440f083010072 0x49476681590fe2)))) (q (q (q (w 0x460018135181e 0x4e115836912b9 0x26446dc8eb51f0e 0xa4c42e80110e02) (w 0xda008c00318c6 0xa244ae885d0462 0x5600188fd12de 0xa2c5e680071b2d)) (q (w 0x1c00189530d4a 0x16c42f88460802f 0x1d3c3c287971f0e 0x258c2c48017061e) (w 0x1fc4180800b024a 0x2174003800312a6 0x180c36f8769002a 0x15400d815501c6))) (q (q (w 0x72c092814d1d9a 0x318c47e80111076 0x46001800b0002 0xcdc75a80131385) (w 0x217400189910b12 0x10cc00780110e02 0x4631800b001a 0x360008c6311ca)) (q (w 0x34007cc631291 0x318c061400d8002 0xc71980ec8023 0x6c0758513000e) (w 0x24640eb80550ada 0x3b408f800118c6 0x25ec00380030016 0x2c07681d70b12))))) (q (q (q (q (w 0x62c42e80070006 0x32b2009c00118c6 0xeb442e811f0b12 0x75c63180131076) (w 0x4008800b01da 0x4600680070006 0x2401080fd0291 0x23f402c80bb021e)) (q (w 0x4e00180a318c6 0x340098011001d 0x36000800b029a 0x3e0008c631259) (w 0x33c49d400d801a 0x36c32e86c48023 0x38d44328ce50c5e 0x56631856701ca))) (q (q (w 0x1b43808b831555 0x5407080090ada 0x15a442e81ef07c2 0xe042b5801111ca) (w 0x2c0a68c630b3a 0xc207800d0002 0x23f41d18bcc8023 0x40088c6312a6)) (q (w 0x460038003001a 0x191c15282a900ed 0xc8c43282f90c5e 0x107c05185671c6a) (w 0x148c00240158a0a 0x7bc00a800900da 0x2c0a6859d0ad6 0x340008011083e)))) (q (w 0x5340088013081e 0x600780010016 0x2a140038f310005 0x1c72c8002800b) (w 0x1000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h28 h44 h52 h58 h59 h60 h64 h79 h106 h108 h110 h120 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2730340 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3924,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 (R u65 Z873 65) 85),Z1586,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z184,Z4001,Z184,Z184⟩,(R u85 Z1065 85),Z1848,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨Z497,Z4078,Z497,Z497⟩,(R u120 Z1228 120),(R u120 Z2051 120),Z3432⟩,⟨(R Z644 u5 5),Z1445,Z2385,Z3718⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3942,(R u1 Z43 1),(R u1 Z43 1)⟩,Z929,Z1640,Z2823⟩,⟨⟨Z289,Z4022,Z289,Z289⟩,(R u85 Z1107 85),(R u101 Z1895 101),(R u121 Z3150 121)⟩,⟨⟨Z520,Z4101,Z520,Z520⟩,(R (R Z1312 u28 28) u58 58),(R u121 Z2109 121),Z3467⟩,⟨Z740,Z1510,Z2414,Z3789⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3961 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,Z971,(R u101 (R u65 Z1704 65) 101),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z400,Z4041,Z400,Z400⟩,(R u85 Z1157 85),(R u101 Z1941 101),Z3251⟩,⟨⟨Z548,Z4133,Z548,Z548⟩,Z1372,(R Z2221 u108 108),Z3566⟩,⟨Z785,Z1533,(R u57 Z2490 57),Z3873⟩⟩,⟨⟨⟨Z159,(R Z3980 u79 79),Z159,Z159⟩,Z1027,Z1788,(R u121 Z2940 121)⟩,⟨⟨Z459,Z4059,Z459,Z459⟩,Z1199,(R u101 Z2000 101),Z3328⟩,⟨⟨Z602,Z4153,Z602,Z602⟩,Z1428,(R u110 (R u106 Z2361 106) 110),Z3616⟩,⟨Z817,Z1559,Z2639,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3928,(R u65 Z22 65),(R u65 Z22 65)⟩,Z897,(R Z1600 u79 79),Z2771⟩,⟨⟨Z188,Z4008,Z188,Z188⟩,(R u85 (R Z1075 u69 69) 85),(R Z1867 u116 116),(R (R (R (R Z3104 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨(R u106 Z501 106),Z4084,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u57 Z1242 57),(R u120 Z2056 120),Z3437⟩,⟨(R (R Z670 u69 69) u79 79),(R u85 Z1475 85),Z2389,Z3733⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3946,(R u65 Z65 65),(R u65 Z65 65)⟩,Z934,(R Z1654 u128 128),(R u120 Z2837 120)⟩,⟨⟨Z305,Z4027,Z305,Z305⟩,(R u85 Z1111 85),(R u101 (R Z1904 u69 69) 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z525,Z4106,Z525,Z525⟩,Z1328,(R (R Z2191 u44 44) u59 59),Z3500⟩,⟨Z746,Z1514,(R Z2430 u79 79),Z3821⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3965 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,Z982,(R u106 Z1752 106),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z405,Z4045,Z405,Z405⟩,(R u85 Z1168 85),(R u37 Z1961 37),(R Z3260 u128 128)⟩,⟨⟨(R Z560 u79 79),(R Z4138 u60 60),(R Z560 u79 79),(R Z560 u79 79)⟩,Z1389,(R u37 Z2291 37),Z3574⟩,⟨Z789,Z1540,(R Z2566 u58 58),Z3878⟩⟩,⟨⟨⟨Z172,Z3984,Z172,Z172⟩,(R Z1037 u116 116),Z1799,(R u121 Z2944 121)⟩,⟨⟨Z470,Z4064,Z470,Z470⟩,(R u120 Z1215 120),Z2020,Z3339⟩,⟨⟨(R Z614 u108 108),Z4159,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1432,(R u110 (R u106 Z2367 106) 110),Z3651⟩,⟨Z821,Z1563,(R Z2644 u116 116),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3933,(R u65 Z27 65),(R u65 Z27 65)⟩,Z906,(R Z1627 u28 28),(R u120 Z2791 120)⟩,⟨⟨Z262,Z4014,Z262,Z262⟩,(R u21 Z1080 21),(R u37 Z1875 37),(R u57 Z3112 57)⟩,⟨⟨Z506,Z4088,Z506,Z506⟩,(R u121 Z1265 121),(R u57 Z2076 57),Z3447⟩,⟨(R Z694 u46 46),(R u85 Z1490 85),Z2394,Z3758⟩⟩,⟨⟨⟨Z87,Z3951,Z87,Z87⟩,Z945,(R Z1658 u128 128),(R u120 Z2841 120)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4032,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u21 Z1131 21),(R u37 Z1915 37),(R u110 Z3204 110)⟩,⟨⟨Z531,Z4113,Z531,Z531⟩,(R Z1339 u122 122),(R Z2196 u59 59),Z3521⟩,⟨Z777,Z1518,(R (R Z2457 u44 44) u46 46),Z3830⟩⟩,⟨⟨⟨Z141,(R Z3969 u79 79),Z141,Z141⟩,Z986,(R u106 Z1758 106),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z417 1),Z4050,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1180,(R u101 Z1986 101),Z3317⟩,⟨⟨(R Z586 u28 28),Z4143,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1393,(R u110 (R u101 Z2310 101) 110),Z3579⟩,⟨Z793,Z1544,(R (R Z2591 u116 116) u122 122),Z3882⟩⟩,⟨⟨⟨Z176,Z3988,Z176,Z176⟩,(R Z1041 u116 116),Z1809,(R u121 Z3028 121)⟩,⟨⟨(R Z481 u42 42),Z4069,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1219,(R Z2034 u56 56),Z3378⟩,⟨⟨Z618,(R Z4166 u60 60),Z618,Z618⟩,Z1436,(R u110 Z2371 110),Z3665⟩,⟨(R Z825 u79 79),Z1571,(R u52 Z2651 52),(R Z3915 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3938,Z35,Z35⟩,Z923,(R (R Z1631 u28 28) u64 64),(R u120 Z2795 120)⟩,⟨⟨Z285,Z4018,Z285,Z285⟩,(R u21 Z1086 21),(R u101 Z1890 101),(R u121 Z3137 121)⟩,⟨⟨Z516,(R Z4097 u60 60),Z516,Z516⟩,(R u121 Z1277 121),(R u121 (R u106 Z2096 106) 121),Z3458⟩,⟨(R u110 Z717 110),Z1501,Z2402,Z3763⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3956,(R u1 Z104 1),(R u1 Z104 1)⟩,Z967,(R u37 (R u1 Z1678 1) 37),Z2858⟩,⟨⟨Z372,Z4036,Z372,Z372⟩,(R u21 Z1142 21),(R u101 Z1935 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z541,Z4128,Z541,Z541⟩,(R (R Z1364 u28 28) u59 59),(R Z2217 u108 108),Z3545⟩,⟨Z781,Z1527,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3854⟩⟩,⟨⟨⟨Z152,(R Z3974 u79 79),Z152,Z152⟩,(R u52 Z1008 52),Z1773,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z443 65),Z4055,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1190,(R u101 Z1996 101),Z3322⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4148,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1424,(R u101 Z2317 101),Z3610⟩,⟨Z797,Z1554,(R u52 Z2604 52),Z3895⟩⟩,⟨⟨⟨Z180,Z3994,Z180,Z180⟩,(R u85 Z1060 85),Z1817,(R u121 Z3038 121)⟩,⟨⟨(R u106 Z489 106),Z4073,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u120 Z1224 120),Z2046,Z3401⟩,⟨(R Z639 u5 5),Z1440,(R u110 Z2375 110),Z3689⟩,⟨(R u21 (R u1 Z847 1) 21),Z1577,(R u37 (R u21 Z2716 21) 37),Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3925,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z875 65) 85),Z1588,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z185,Z4002,Z185,Z185⟩,(R u85 Z1066 85),Z1851,(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨⟨(R u106 Z498 106),Z4079,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1229,(R u120 Z2053 120),Z3433⟩,⟨Z651,(R u21 Z1449 21),Z2386,Z3719⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3943,(R u65 Z62 65),(R u65 Z62 65)⟩,Z930,Z1644,Z2824⟩,⟨⟨Z290,Z4024,Z290,Z290⟩,(R u85 Z1108 85),(R u101 Z1896 101),Z3155⟩,⟨⟨Z521,Z4102,Z521,Z521⟩,(R Z1313 u58 58),(R u110 (R u106 Z2161 106) 110),Z3488⟩,⟨Z743,Z1511,Z2416,Z3810⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3962 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,Z972,Z1712,(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z402,Z4042,Z402,Z402⟩,(R u85 Z1159 85),Z1958,Z3257⟩,⟨⟨Z554,Z4134,Z554,Z554⟩,Z1375,Z2222,Z3569⟩,⟨Z786,Z1537,(R u121 Z2516 121),Z3874⟩⟩,⟨⟨⟨Z160,Z3981,Z160,Z160⟩,Z1029,Z1796,(R u121 Z2941 121)⟩,⟨⟨Z460,Z4060,Z460,Z460⟩,(R Z1204 u56 56),Z2009,Z3331⟩,⟨⟨Z605,(R Z4156 u60 60),Z605,Z605⟩,Z1429,(R u110 (R u106 Z2362 106) 110),Z3618⟩,⟨Z818,Z1560,(R Z2641 u116 116),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3930,(R u65 Z23 65),(R u65 Z23 65)⟩,Z898,(R Z1603 u79 79),Z2773⟩,⟨⟨Z189,(R Z4011 u60 60),Z189,Z189⟩,Z1076,(R (R Z1868 u108 108) u116 116),Z3105⟩,⟨⟨(R u106 Z503 106),Z4085,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u57 Z1245 57),(R u120 Z2057 120),Z3439⟩,⟨Z671,(R u85 Z1481 85),Z2390,Z3735⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3947,(R u65 Z69 65),(R u65 Z69 65)⟩,Z936,(R Z1655 u128 128),(R u120 Z2838 120)⟩,⟨⟨Z308,Z4028,Z308,Z308⟩,(R u85 Z1112 85),Z1905,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z528,Z4107,Z528,Z528⟩,(R Z1336 u122 122),(R (R Z2193 u44 44) u59 59),Z3505⟩,⟨Z747,Z1515,(R Z2432 u79 79),Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3966 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,Z983,(R u106 Z1753 106),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z406,(R Z4047 u60 60),Z406,Z406⟩,(R u85 Z1169 85),(R u37 Z1970 37),(R Z3261 u128 128)⟩,⟨⟨(R Z564 u79 79),Z4139,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1390,(R Z2299 u46 46),Z3575⟩,⟨Z790,Z1541,Z2586,Z3879⟩⟩,⟨⟨⟨Z173,Z3985,Z173,Z173⟩,(R Z1038 u116 116),Z1800,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z471,Z4065,Z471,Z471⟩,Z1216,Z2022,Z3341⟩,⟨⟨(R Z615 u108 108),Z4160,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1433,(R u110 (R u106 Z2368 106) 110),Z3654⟩,⟨Z822,Z1565,(R Z2645 u116 116),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3934,(R u65 Z31 65),(R u65 Z31 65)⟩,Z920,(R (R Z1628 u28 28) u64 64),(R u120 Z2792 120)⟩,⟨⟨(R Z270 u5 5),Z4015,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1081 21),(R u37 Z1879 37),(R u57 Z3117 57)⟩,⟨⟨Z512,Z4089,Z512,Z512⟩,(R u121 Z1268 121),(R u57 Z2080 57),Z3452⟩,⟨(R Z695 u46 46),(R u85 Z1493 85),Z2395,Z3759⟩⟩,⟨⟨⟨Z88,Z3952,Z88,Z88⟩,Z954,Z1659,(R u120 Z2842 120)⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4033,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R u21 Z1132 21),(R u101 Z1932 101),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z532,Z4124,Z532,Z532⟩,(R Z1340 u122 122),Z2209,Z3522⟩,⟨Z778,Z1519,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3833⟩⟩,⟨⟨⟨Z146,(R Z3971 u79 79),Z146,Z146⟩,Z988,Z1761,(R u57 Z2928 57)⟩,⟨⟨Z429,Z4051,Z429,Z429⟩,Z1182,(R u101 Z1987 101),Z3318⟩,⟨⟨(R Z587 u44 44),(R Z4145 u60 60),(R Z587 u44 44),(R Z587 u44 44)⟩,Z1421,(R u110 (R u101 Z2311 101) 110),Z3591⟩,⟨Z794,Z1550,(R Z2592 u122 122),Z3883⟩⟩,⟨⟨⟨Z177,Z3991,Z177,Z177⟩,(R u21 Z1048 21),Z1811,(R u121 Z3029 121)⟩,⟨⟨(R Z484 u42 42),Z4070,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u120 Z1221 120),Z2042,Z3380⟩,⟨⟨Z619,Z4167,Z619,Z619⟩,Z1437,(R u110 (R u106 Z2372 106) 110),Z3666⟩,⟨(R Z827 u79 79),Z1572,(R u52 Z2657 52),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3939,(R u1 Z37 1),(R u1 Z37 1)⟩,Z924,(R (R Z1632 u28 28) u64 64),Z2796⟩,⟨⟨Z286,Z4019,Z286,Z286⟩,(R u85 Z1103 85),(R u101 Z1891 101),(R u121 Z3138 121)⟩,⟨⟨Z517,(R Z4098 u60 60),Z517,Z517⟩,Z1288,(R u121 (R u106 Z2100 106) 121),Z3460⟩,⟨Z718,Z1503,Z2409,Z3764⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3958 u60 60),(R u65 Z115 65),(R u65 Z115 65)⟩,Z968,(R u101 (R u65 Z1692 65) 101),(R u120 Z2888 120)⟩,⟨⟨Z375,Z4037,Z375,Z375⟩,(R u21 Z1144 21),(R u110 (R u101 Z1936 101) 110),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z542,(R Z4130 u60 60),Z542,Z542⟩,(R (R Z1365 u28 28) u59 59),(R Z2218 u108 108),Z3546⟩,⟨Z782,Z1529,(R u110 Z2476 110),Z3861⟩⟩,⟨⟨⟨Z155,(R Z3976 u79 79),Z155,Z155⟩,Z1016,Z1774,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z446 65),Z4056,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1193,(R u101 Z1997 101),Z3323⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4149,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1425,(R u110 (R u106 Z2356 106) 110),Z3613⟩,⟨Z814,Z1556,Z2607,Z3896⟩⟩,⟨⟨⟨Z181,Z3997,Z181,Z181⟩,(R u85 Z1061 85),Z1818,(R u121 Z3039 121)⟩,⟨⟨(R u106 Z492 106),Z4074,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1225,(R u120 Z2047 120),Z3412⟩,⟨(R Z640 u5 5),Z1441,(R u110 Z2379 110),Z3696⟩,⟨(R u21 (R u1 Z849 1) 21),Z1580,(R u37 (R u21 Z2720 21) 37),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3926,(R u65 Z19 65),(R u65 Z19 65)⟩,Z883,Z1592,Z2753⟩,⟨⟨Z186,Z4003,Z186,Z186⟩,(R u85 Z1068 85),(R (R Z1865 u108 108) u116 116),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨⟨Z499,Z4080,Z499,Z499⟩,Z1235,(R u120 Z2054 120),Z3434⟩,⟨Z654,(R u21 Z1461 21),Z2387,Z3722⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3944,(R u65 Z63 65),(R u65 Z63 65)⟩,Z932,Z1646,(R Z2829 u56 56)⟩,⟨⟨(R Z295 u69 69),Z4025,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1109 85),(R u101 Z1898 101),Z3158⟩,⟨⟨Z522,Z4104,Z522,Z522⟩,(R (R Z1314 u28 28) u58 58),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3491⟩,⟨Z744,Z1512,Z2420,Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3963 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,Z979,(R u106 Z1749 106),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z403,Z4043,Z403,Z403⟩,(R u85 Z1166 85),(R u37 Z1959 37),(R Z3258 u128 128)⟩,⟨⟨Z558,Z4135,Z558,Z558⟩,Z1384,Z2276,Z3570⟩,⟨Z787,Z1538,Z2537,Z3875⟩⟩,⟨⟨⟨Z161,Z3982,Z161,Z161⟩,Z1032,Z1797,(R u121 Z2942 121)⟩,⟨⟨Z462,(R Z4062 u60 60),Z462,Z462⟩,(R Z1205 u56 56),Z2011,Z3333⟩,⟨⟨Z612,(R Z4157 u60 60),Z612,Z612⟩,Z1430,(R u110 Z2365 110),Z3619⟩,⟨Z819,Z1561,(R Z2642 u116 116),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3931,(R u65 Z25 65),(R u65 Z25 65)⟩,Z901,(R Z1605 u79 79),(R Z2776 u56 56)⟩,⟨⟨Z190,(R Z4012 u60 60),Z190,Z190⟩,(R u21 Z1077 21),(R (R Z1869 u108 108) u116 116),(R u57 Z3106 57)⟩,⟨⟨(R u106 Z504 106),Z4086,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u57 Z1248 57),Z2059,Z3443⟩,⟨Z677,(R u85 Z1482 85),Z2391,Z3739⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3948,(R u65 Z70 65),(R u65 Z70 65)⟩,Z941,(R Z1656 u128 128),(R u120 Z2839 120)⟩,⟨⟨Z318,Z4029,Z318,Z318⟩,Z1128,(R u37 Z1908 37),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z529,(R Z4111 u60 60),Z529,Z529⟩,(R Z1337 u122 122),(R (R Z2194 u44 44) u59 59),Z3517⟩,⟨Z749,Z1516,Z2435,Z3824⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3967 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,Z984,Z1754,(R u57 Z2924 57)⟩,⟨⟨(R u1 Z411 1),Z4048,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1170 85),(R u37 Z1972 37),(R Z3262 u128 128)⟩,⟨⟨Z565,Z4140,Z565,Z565⟩,Z1391,(R u110 (R u101 Z2304 101) 110),Z3577⟩,⟨Z791,Z1542,(R (R Z2588 u116 116) u122 122),Z3880⟩⟩,⟨⟨⟨Z174,Z3986,Z174,Z174⟩,(R Z1039 u116 116),Z1801,(R u121 Z3026 121)⟩,⟨⟨Z473,Z4066,Z473,Z473⟩,(R u120 Z1217 120),Z2026,Z3351⟩,⟨⟨(R Z616 u108 108),Z4161,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1434,(R u110 Z2369 110),Z3661⟩,⟨Z823,Z1566,Z2646,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3935,(R u65 Z32 65),(R u65 Z32 65)⟩,Z921,(R (R Z1629 u28 28) u64 64),(R u120 Z2793 120)⟩,⟨⟨(R Z272 u5 5),Z4016,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1083 21),(R u37 (R Z1888 u5 5) 37),(R u57 Z3118 57)⟩,⟨⟨Z513,Z4090,Z513,Z513⟩,(R u121 Z1271 121),(R Z2086 u42 42),Z3454⟩,⟨(R Z697 u46 46),Z1496,Z2398,Z3760⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3953,(R u1 Z90 1),(R u1 Z90 1)⟩,Z956,(R u37 (R u1 Z1672 1) 37),Z2849⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4034,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1133 21),(R u110 (R u101 Z1933 101) 110),Z3211⟩,⟨⟨Z534,Z4125,Z534,Z534⟩,Z1341,Z2213,Z3524⟩,⟨Z779,Z1520,(R (R Z2459 u46 46) u64 64),Z3835⟩⟩,⟨⟨⟨Z149,(R Z3972 u79 79),Z149,Z149⟩,Z989,Z1765,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z434 65),Z4052,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1187,(R u101 Z1988 101),Z3319⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4146,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1422,(R u101 Z2313 101),Z3602⟩,⟨Z795,Z1551,(R (R Z2593 u116 116) u122 122),Z3885⟩⟩,⟨⟨⟨Z178,Z3992,Z178,Z178⟩,(R u21 Z1050 21),Z1813,(R u121 Z3036 121)⟩,⟨⟨Z486,Z4071,Z486,Z486⟩,Z1222,(R u120 Z2043 120),Z3395⟩,⟨Z621,Z1438,(R u110 (R u106 Z2373 106) 110),Z3668⟩,⟨(R u21 (R u1 Z836 1) 21),Z1573,(R u52 Z2663 52),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3940 u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,Z925,Z1635,Z2804⟩,⟨⟨Z287,Z4020,Z287,Z287⟩,(R u85 Z1104 85),(R u101 Z1892 101),(R u121 Z3143 121)⟩,⟨⟨Z518,Z4099,Z518,Z518⟩,(R (R Z1310 u28 28) u58 58),(R u121 Z2102 121),Z3462⟩,⟨Z736,Z1504,Z2411,Z3776⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3959,(R u65 Z116 65),(R u65 Z116 65)⟩,Z969,(R u101 (R u65 Z1698 65) 101),(R u120 Z2889 120)⟩,⟨⟨Z378,Z4038,Z378,Z378⟩,(R u21 Z1145 21),(R u101 Z1937 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z546,Z4131,Z546,Z546⟩,(R (R Z1366 u28 28) u59 59),(R Z2219 u108 108),Z3563⟩,⟨Z783,Z1530,(R (R Z2486 u108 108) u128 128),Z3866⟩⟩,⟨⟨⟨Z156,(R (R Z3978 u60 60) u79 79),Z156,Z156⟩,Z1018,Z1782,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z447 65),Z4057,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1194,(R u101 Z1998 101),Z3325⟩,⟨⟨Z592,(R Z4151 u60 60),Z592,Z592⟩,Z1426,(R u110 Z2358 110),Z3614⟩,⟨Z815,Z1557,Z2613,(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z182,Z3998,Z182,Z182⟩,(R u85 Z1062 85),(R u52 Z1837 52),(R u121 Z3040 121)⟩,⟨⟨(R u106 Z495 106),(R Z4076 u60 60),(R u106 Z495 106),(R u106 Z495 106)⟩,(R u120 Z1226 120),Z2048,Z3417⟩,⟨(R Z642 u5 5),Z1442,Z2382,Z3703⟩,⟨(R u85 (R u65 Z862 65) 85),Z1583,(R u101 (R u85 Z2736 85) 101),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3927,(R u65 Z21 65),(R u65 Z21 65)⟩,Z894,Z1597,Z2770⟩,⟨⟨Z187,Z4004,Z187,Z187⟩,(R u85 Z1069 85),(R Z1866 u108 108),(R (R (R Z3102 u108 108) u116 116) u122 122)⟩,⟨⟨(R u106 Z500 106),Z4083,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u57 Z1239 57),Z2055,Z3436⟩,⟨(R (R Z668 u69 69) u79 79),Z1470,Z2388,Z3724⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3945,(R u65 Z64 65),(R u65 Z64 65)⟩,Z933,Z1653,(R Z2830 u56 56)⟩,⟨⟨(R Z298 u69 69),Z4026,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1110 85),(R u101 Z1901 101),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z524,Z4105,Z524,Z524⟩,Z1319,Z2170,Z3495⟩,⟨Z745,Z1513,Z2425,Z3820⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3964 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,Z980,Z1750,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z404,Z4044,Z404,Z404⟩,(R u85 Z1167 85),(R u37 Z1960 37),(R Z3259 u128 128)⟩,⟨⟨(R Z559 u79 79),Z4136,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1388,(R u37 Z2287 37),Z3572⟩,⟨Z788,Z1539,Z2541,Z3876⟩⟩,⟨⟨⟨Z164,Z3983,Z164,Z164⟩,Z1036,Z1798,(R u121 Z2943 121)⟩,⟨⟨Z465,Z4063,Z465,Z465⟩,Z1213,Z2016,Z3337⟩,⟨⟨(R Z613 u108 108),Z4158,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1431,(R u110 (R u106 Z2366 106) 110),Z3620⟩,⟨Z820,Z1562,(R Z2643 u116 116),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3932,(R u65 Z26 65),(R u65 Z26 65)⟩,Z903,Z1606,(R u120 Z2790 120)⟩,⟨⟨Z258,Z4013,Z258,Z258⟩,(R u21 Z1078 21),(R (R Z1870 u108 108) u116 116),(R u57 Z3111 57)⟩,⟨⟨(R u106 Z505 106),Z4087,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u57 Z1251 57),Z2064,Z3445⟩,⟨Z688,(R u85 Z1488 85),Z2392,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3949,(R u65 Z71 65),(R u65 Z71 65)⟩,Z944,(R Z1657 u128 128),(R u120 Z2840 120)⟩,⟨⟨Z333,(R Z4031 u60 60),Z333,Z333⟩,(R u21 Z1130 21),(R u37 Z1909 37),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z530,Z4112,Z530,Z530⟩,(R Z1338 u122 122),(R (R Z2195 u44 44) u59 59),Z3519⟩,⟨Z750,Z1517,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3825⟩⟩,⟨⟨⟨Z139,(R Z3968 u79 79),Z139,Z139⟩,Z985,(R u106 Z1755 106),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z415 1),Z4049,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1171 85),(R u101 Z1985 101),Z3263⟩,⟨⟨Z566,Z4141,Z566,Z566⟩,Z1392,(R u110 (R u101 Z2307 101) 110),Z3578⟩,⟨Z792,Z1543,(R (R Z2589 u116 116) u122 122),Z3881⟩⟩,⟨⟨⟨Z175,Z3987,Z175,Z175⟩,(R Z1040 u116 116),Z1808,(R u121 Z3027 121)⟩,⟨⟨Z476,Z4067,Z476,Z476⟩,(R u120 Z1218 120),Z2029,Z3375⟩,⟨⟨(R Z617 u108 108),(R Z4165 u60 60),(R Z617 u108 108),(R Z617 u108 108)⟩,Z1435,(R u110 Z2370 110),Z3663⟩,⟨(R Z824 u79 79),Z1570,(R u52 Z2650 52),Z3911⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3937 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z922,(R Z1630 u64 64),(R u120 Z2794 120)⟩,⟨⟨Z284,Z4017,Z284,Z284⟩,(R u21 Z1085 21),(R u101 Z1889 101),(R u121 Z3132 121)⟩,⟨⟨Z515,Z4092,Z515,Z515⟩,(R u121 Z1274 121),(R u121 (R u106 Z2093 106) 121),Z3456⟩,⟨(R u110 Z713 110),Z1500,Z2401,Z3762⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3954,(R u1 Z102 1),(R u1 Z102 1)⟩,Z959,(R u37 (R u1 Z1677 1) 37),Z2850⟩,⟨⟨Z371,Z4035,Z371,Z371⟩,(R u21 Z1140 21),(R u101 Z1934 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z538,Z4126,Z538,Z538⟩,(R (R Z1363 u28 28) u59 59),Z2214,Z3525⟩,⟨Z780,Z1524,(R (R Z2460 u44 44) u64 64),Z3840⟩⟩,⟨⟨⟨Z150,(R Z3973 u79 79),Z150,Z150⟩,Z990,Z1770,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z440 65),Z4053,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1188,(R u101 Z1995 101),Z3321⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4147,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1423,(R u101 Z2316 101),Z3608⟩,⟨Z796,Z1553,Z2594,Z3886⟩⟩,⟨⟨⟨Z179,Z3993,Z179,Z179⟩,(R u21 (R Z1059 u5 5) 21),Z1814,(R u121 Z3037 121)⟩,⟨⟨Z488,Z4072,Z488,Z488⟩,(R u120 Z1223 120),(R u120 Z2045 120),Z3399⟩,⟨Z622,Z1439,(R u110 (R u106 Z2374 106) 110),Z3670⟩,⟨(R u21 (R u1 Z842 1) 21),Z1574,(R u37 (R u21 Z2710 21) 37),(R Z3919 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3941,(R u1 Z40 1),(R u1 Z40 1)⟩,Z927,Z1637,Z2806⟩,⟨⟨Z288,Z4021,Z288,Z288⟩,(R u85 Z1106 85),(R u101 Z1894 101),(R u121 Z3144 121)⟩,⟨⟨Z519,Z4100,Z519,Z519⟩,(R (R Z1311 u28 28) u58 58),(R u121 Z2106 121),Z3465⟩,⟨Z737,Z1507,Z2413,Z3784⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3960,(R u65 Z117 65),(R u65 Z117 65)⟩,Z970,(R u101 (R u65 Z1703 65) 101),(R u120 Z2901 120)⟩,⟨⟨Z396,Z4040,Z396,Z396⟩,(R u85 Z1156 85),(R u110 (R u101 Z1939 101) 110),(R Z3237 u59 59)⟩,⟨⟨Z547,Z4132,Z547,Z547⟩,(R Z1367 u59 59),(R Z2220 u108 108),Z3564⟩,⟨Z784,Z1532,Z2488,Z3868⟩⟩,⟨⟨⟨Z158,(R Z3979 u79 79),Z158,Z158⟩,Z1020,Z1785,(R u121 Z2939 121)⟩,⟨⟨Z455,Z4058,Z455,Z455⟩,Z1196,(R u101 Z1999 101),Z3327⟩,⟨⟨Z596,Z4152,Z596,Z596⟩,Z1427,(R u110 Z2359 110),Z3615⟩,⟨Z816,Z1558,(R Z2620 u59 59),Z3899⟩⟩,⟨⟨⟨Z183,Z4000,Z183,Z183⟩,(R u85 Z1064 85),(R Z1840 u44 44),(R u121 Z3041 121)⟩,⟨⟨Z496,Z4077,Z496,Z496⟩,(R u120 Z1227 120),(R u120 Z2049 120),Z3427⟩,⟨(R Z643 u5 5),Z1444,Z2383,Z3716⟩,⟨(R u85 (R u65 Z868 65) 85),Z1584,(R u101 (R u85 Z2742 85) 101),Z3923⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
