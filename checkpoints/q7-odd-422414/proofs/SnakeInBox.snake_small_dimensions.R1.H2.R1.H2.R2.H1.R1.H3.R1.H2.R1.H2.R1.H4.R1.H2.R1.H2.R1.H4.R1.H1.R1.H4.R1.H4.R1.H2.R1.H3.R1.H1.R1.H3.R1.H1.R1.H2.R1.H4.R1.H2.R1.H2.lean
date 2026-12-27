import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit344456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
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
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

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
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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
private def s2521993 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15369502784) (lf 90119) (lf 90119)) (lf 11879653543) (lf 14027382927) (lf 14020102025498287898684)) (node (lf 25839664226315) (lf 26941189365777) (lf 14161600663) (lf 3440943)) (node (lf 17044108140551) (lf 170427658059798) (lf 6510338079) (lf 3441003)) (node (lf 18144022454295) (lf 1745097) (lf 68727060930605) (lf 128653061865496))) (node (node (node (lf 2617434119) (lf 138553095848026) (lf 2617434119) (lf 2617434119)) (lf 90067113590792198824411146) (lf 14027432081) (lf 8657969249)) (node (lf 96217938911371) (lf 132503030849709) (lf 123709622493337) (lf 3506491)) (node (lf 48932092846103) (lf 105565532881048) (lf 1859683) (lf 3342709)) (node (lf 53328528793625) (lf 5973352521) (lf 62129722695761) (lf 10604134430))) (node (node (node (lf 92919001325703) (lf 15704408170) (lf 92919001325703) (lf 92919001325703)) (lf 1417261) (lf 63228026200147) (lf 3514795)) (node (lf 792713258540826760) (lf 1466419) (lf 120960977617098) (lf 3293509)) (node (lf 32437673615371) (lf 12550750362) (lf 196819561496614) (lf 3408255)) (node (lf 1466531) (lf 1663051) (lf 63228563054643) (lf 15704809578))) (node (node (lf 10403045515) (lf 25841409253391) (lf 7852433429) (lf 3440927)) (node (lf 12013723795) (lf 7852171315) (lf 139103322218715) (lf 3359067)) (node (lf 120407194820755) (lf 11806492703664571351088) (lf 1630362445917470762) (lf 15369109520)) (node (lf 3154452519) (lf 6241755211) (lf 7852597337) (lf 11677876270)))) (node (node (node (node (lf 1204359) (lf 138551351017536) (lf 1204359) (lf 1204359)) (lf 11879653513) (lf 13960298638) (lf 16980476124)) (node (lf 25840603750411) (lf 62125695688745) (lf 1777753) (lf 3162419)) (node (lf 2080563207) (lf 4362543145) (lf 53332555800609) (lf 3309933)) (node (lf 10551960966121102983182) (lf 1876181) (lf 139104396091627) (lf 10603487262))) (node (node (node (lf 10134560903) (lf 131956428636256) (lf 10134560903) (lf 10134560903)) (lf 96218878664843) (lf 16175079633) (lf 3187075)) (node (lf 10671480967) (lf 106114751783057) (lf 52233044189211) (lf 3277117)) (node (lf 101715094462613) (lf 33539064487979) (lf 1876069) (lf 3424633)) (node (lf 35736342700049) (lf 7047028745) (lf 13577380161132188991536) (lf 12482723875))) (node (node (node (lf 900812294115631238) (lf 16912449650) (lf 900812294115631238) (lf 900812294115631238)) (lf 4094042157) (lf 14698586323) (lf 3211535)) (node (lf 936845489248239752) (lf 63225475784723) (lf 120410617757850) (lf 3260743)) (node (lf 50031738707979) (lf 35738222026797) (lf 925801) (lf 3539327)) (node (lf 1384611) (lf 14698520779) (lf 1666395090623021106) (lf 1335410))) (node (node (lf 13624369291) (lf 1360112928808026126) (lf 14832836821) (lf 3178785)) (node (lf 14161436819) (lf 12416622771) (lf 139103053766861) (lf 3318163)) (node (lf 120409073868947) (lf 12953518256) (lf 129758144512202) (lf 138548129792016)) (node (lf 3154436103) (lf 7315529805) (lf 1693423836420964440) (lf 119859250413626)))) (node (node (node (node (lf 1335443) (lf 16107044931) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 62128917192781) (lf 25636634718)) (node (lf 87420906365067) (lf 35737416605713) (lf 53332287234073) (lf 3424567)) (node (lf 87421443301511) (lf 466969) (lf 106390194929471084095471648) (lf 3408241)) (node (lf 87421510402190) (lf 1646791) (lf 139104127639725) (lf 105563719991326))) (node (node (node (lf 13355835527) (lf 15705350250) (lf 13355835527) (lf 13355835527)) (lf 102816082649227) (lf 123709085556881) (lf 3260675)) (node (lf 1187857) (lf 132504104607917) (lf 12765570287955625001034) (lf 3440961)) (node (lf 972861642219094152) (lf 1414163272303001642) (lf 958565) (lf 3187075)) (node (lf 10625756967207516225552) (lf 13490512009) (lf 132507057660081) (lf 14630469667))) (node (node (lf 5033287691) (lf 15906218155) (lf 1744981) (lf 3277077)) (node (lf 1812127763) (lf 92487031319405306755432466) (lf 68725987057755) (lf 3342667)) (node (lf 12550660251) (lf 68723839311925) (lf 860201) (lf 10939924496)) (node (lf 1482921) (lf 120410282221707) (lf 7852679221) (lf 105564793733166))) (node (node (lf 112709673787531) (lf 96218744414351) (lf 14832803989) (lf 3260709)) (node (lf 117108257235091) (lf 16443187381) (lf 15101305045) (lf 3539297)) (node (lf 14832328845) (lf 12953518256) (lf 1941613) (lf 95667712540696)) (node (lf 92370185240710) (lf 15906480331) (lf 2072701) (lf 128655343566906)))) (node (node (node (node (lf 2617319431) (lf 15369715802) (lf 2617319431) (lf 2617319431)) (lf 32438747488267) (lf 62128917192721) (lf 8658067521)) (node (lf 9731956871) (lf 62126769446929) (lf 14564368537) (lf 3359035)) (node (lf 10671546503) (lf 4362543129) (lf 123709823844560) (lf 3359091)) (node (lf 10671538318) (lf 1646665) (lf 8855504637150434525356) (lf 10604027934))) (node (node (node (lf 7305658333200028598407) (lf 1876082) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 6862972516324592599178) (lf 132505178546321) (lf 3350935)) (node (lf 114908697059465) (lf 7084346957107568115856) (lf 121510733439179) (lf 3178821)) (node (lf 972878684850651272) (lf 102816351084699) (lf 2007269) (lf 3416479)) (node (lf 417827) (lf 15638143177) (lf 132506722107568) (lf 1876003))) (node (node (lf 9597722763) (lf 1433647) (lf 6241853525) (lf 3490073)) (node (lf 5570453523) (lf 98968060313746) (lf 68725987057741) (lf 3293523)) (node (lf 12550627467) (lf 1581121) (lf 128108407095464) (lf 9664225296)) (node (lf 1876149) (lf 129207314768011) (lf 112434676543674628493180980) (lf 11677769774))) (node (node (lf 13758734477) (lf 96768768655502) (lf 1777863) (lf 3244331)) (node (lf 954862087250813074) (lf 3422871575) (lf 16980353237) (lf 3424615)) (node (lf 14765211796) (lf 811075) (lf 68726792478797) (lf 119856968712216)) (node (lf 3825606697) (lf 15906611405) (lf 68726792364093) (lf 12885450816))))) (node (node (node (node (node (lf 155659) (lf 128655746220096) (lf 155659) (lf 155659)) (lf 12416524455) (lf 13624729743) (lf 139104597410012)) (node (lf 17043571204103) (lf 62125695688749) (lf 1728663) (lf 3457327)) (node (lf 2080579607) (lf 1515577) (lf 6376087583) (lf 3457387)) (node (lf 18144022421519) (lf 1876169) (lf 110016382146554406048989228) (lf 131951596797976))) (node (node (node (lf 4764917767) (lf 15033213024) (lf 4764917767) (lf 4764917767)) (lf 90068884478223274941366282) (lf 15101206729) (lf 8657969217)) (node (lf 10671480971) (lf 106114751783081) (lf 123709622395033) (lf 3522875)) (node (lf 84628054252200188107210772) (lf 101716906541208) (lf 7718396003) (lf 3252619)) (node (lf 35736342749201) (lf 7047094345) (lf 62129722695729) (lf 138549069316126))) (node (node (node (lf 110511187370119) (lf 138554169589866) (lf 110511187370119) (lf 110511187370119)) (lf 3288703019) (lf 63227623530515) (lf 3547567)) (node (lf 936828446616682632) (lf 3959857203) (lf 990912328639266970) (lf 3342661)) (node (lf 50029859659787) (lf 102816283967642) (lf 196819561267238) (lf 3441023)) (node (lf 1859747) (lf 58829040082955) (lf 1666395641519816786) (lf 16107044899))) (node (node (lf 11476787339) (lf 1360113478899417126) (lf 14564368595) (lf 3473695)) (node (lf 14161207443) (lf 4094107701) (lf 15101305051) (lf 3391835)) (node (lf 102815008776331) (lf 11806492703664571351072) (lf 1630362445917274154) (lf 128652524994576)) (node (lf 335911) (lf 7315497035) (lf 7852597305) (lf 138550143057966)))) (node (node (node (node (lf 1335431) (lf 15033172035) (lf 1335431) (lf 1335431)) (lf 15637815465) (lf 13960265870) (lf 139104597410012)) (node (lf 25840603750407) (lf 35737416622097) (lf 6510288981) (lf 3309875)) (node (lf 10256524826167014998022) (lf 4362543129) (lf 53332287299617) (lf 3342701)) (node (lf 10551960966121102950414) (lf 125358554317000) (lf 132507057873101) (lf 10940039198))) (node (node (node (lf 13355786375) (lf 15033319520) (lf 13355786375) (lf 13355786375)) (lf 129204361732267) (lf 15101206673) (lf 3195139)) (node (lf 11745222791) (lf 132504104607919) (lf 51133398278219) (lf 3350935)) (node (lf 101715094462601) (lf 33539064487963) (lf 827491) (lf 3449251)) (node (lf 53328528744465) (lf 14027399367) (lf 13577380161132188794928) (lf 12483584058))) (node (node (lf 1138699) (lf 7315267629) (lf 14295916691) (lf 3244303)) (node (lf 1204243) (lf 3959840787) (lf 1810525) (lf 3342663)) (node (lf 10404369013426299748362) (lf 68723839311931) (lf 7584161865) (lf 83572547584016)) (node (lf 1417379) (lf 15772262603) (lf 2007157) (lf 16912449571))) (node (node (lf 13624500363) (lf 97318524510375) (lf 16443449557) (lf 3178789)) (node (lf 7748434236364146507923) (lf 12148170901) (lf 14832853197) (lf 3375457)) (node (lf 120409073868939) (lf 12953518256) (lf 129758144512170) (lf 86871619387416)) (node (lf 319495) (lf 7315628109) (lf 1693423836420964408) (lf 123157785346106)))) (node (node (node (node (lf 89070240874630) (lf 933955) (lf 89070240874630) (lf 89070240874630)) (lf 32438747504683) (lf 53331750395921) (lf 1056893)) (node (lf 9731956875) (lf 62126769446957) (lf 6510288921) (lf 3473719)) (node (lf 10671562903) (lf 35737953542169) (lf 106390194929471083827036192) (lf 3441009)) (node (lf 87421510402190) (lf 13490512007) (lf 130307900154029) (lf 10603749406))) (node (node (node (lf 11208417415) (lf 16107044965) (lf 11208417415) (lf 11208417415)) (lf 129205167055019) (lf 132505178579089) (lf 3285391)) (node (lf 82209907429028706310520840) (lf 106114751733905) (lf 12765570287955625000986) (lf 3473729)) (node (lf 972878684850667668) (lf 1414163272303001626) (lf 1876195) (lf 3219847)) (node (lf 1335331) (lf 14564335817) (lf 132506990739664) (lf 14631067738))) (node (node (lf 2885902347) (lf 11879686285) (lf 5973385299) (lf 3277079)) (node (lf 3422740499) (lf 102816485367955) (lf 68725718605909) (lf 3211601)) (node (lf 14698143899) (lf 68723839311917) (lf 7584161865) (lf 95667175669776)) (node (lf 1876137) (lf 15772377291) (lf 68727329415221) (lf 11677491246))) (node (node (lf 13758472331) (lf 792729753094504590) (lf 9003002018649834406036) (lf 3309861)) (node (lf 14295408787) (lf 16443154581) (lf 139103322218701) (lf 3342691)) (node (lf 14832279693) (lf 581699) (lf 68727060930667) (lf 102264782405656)) (node (lf 1384489) (lf 14832771277) (lf 68727329366109) (lf 131953878499386)))) (node (node (node (node (lf 1543626759) (lf 128657491050586) (lf 1543626759) (lf 1543626759)) (lf 58827831894059) (lf 12396716465226405969936) (lf 1056881)) (node (lf 96217938927759) (lf 91882494582086001678942224) (lf 15101272265) (lf 3391803)) (node (lf 711652314142883974) (lf 106115288703129) (lf 15101296856) (lf 3391859)) (node (lf 87421510402190) (lf 5436416071) (lf 9298226494919463764140) (lf 15369224222))) (node (node (node (lf 9740205152083657170950) (lf 16912449637) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 8633859947400709554314) (lf 132506252353681) (lf 3416479)) (node (lf 97316510998665) (lf 8855301943827497320616) (lf 121510733439131) (lf 3195205)) (node (lf 1269787) (lf 102816283967642) (lf 7047241767) (lf 3539325)) (node (lf 811043) (lf 14564270217) (lf 64329148555347) (lf 1335397))) (node (node (lf 10403029131) (lf 26941189349415) (lf 7852466261) (lf 3522841)) (node (lf 10403094675) (lf 1482805) (lf 12839492372788973043788) (lf 3342675)) (node (lf 14698111115) (lf 35738222010417) (lf 1925227) (lf 119856431841296)) (node (lf 1026919682631073954) (lf 1053962173263995018) (lf 139104664330421) (lf 15369355310))) (node (node (lf 918828891648401546) (lf 96218677297294) (lf 14564253847) (lf 3309867)) (node (lf 1237015) (lf 170428060811302) (lf 16980353229) (lf 3457383)) (node (lf 14765211788) (lf 630857) (lf 68726792478765) (lf 123155503644696)) (node (lf 7046832169) (lf 15906480269) (lf 14020102025498824900700) (lf 119859653066816))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131954281152576) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637749927) (lf 13960298694) (lf 16980541676)) (node (lf 25839664226311) (lf 35737416622121) (lf 1630359) (lf 3522863)) (node (lf 1677910023) (lf 4362543157) (lf 1843297) (lf 3178861)) (node (lf 17044242358287) (lf 1745101) (lf 110016824868412175078228012) (lf 10201481240))) (node (node (node (lf 4765048839) (lf 15369764960) (lf 4765048839) (lf 4765048839)) (lf 90068884532266470469812234) (lf 16174948553) (lf 8657838145)) (node (lf 11745222795) (lf 97318524493969) (lf 1794139) (lf 3178813)) (node (lf 84628054252200188107210760) (lf 105565532782744) (lf 106994141370980030466244642) (lf 3375481)) (node (lf 53328528793617) (lf 5436416009) (lf 62129454063665) (lf 11677319203))) (node (node (node (lf 92919001391241) (lf 16107061360) (lf 92919001391241) (lf 92919001391241)) (lf 4094009387) (lf 12470404363979179180050) (lf 3383707)) (node (lf 936845489248256140) (lf 7717953587) (lf 120960977617050) (lf 3162439)) (node (lf 50031738740763) (lf 102816283967642) (lf 196819158614054) (lf 3473791)) (node (lf 434221) (lf 12175256454401242972170) (lf 1666395641519816754) (lf 16107462768))) (node (node (lf 13624270987) (lf 1360113478899417102) (lf 14832804051) (lf 3490079)) (node (lf 12013756563) (lf 7852204085) (lf 139103053766869) (lf 3490139)) (node (lf 120407194820747) (lf 11806492703664571285536) (lf 1630361895557480490) (lf 131951059927056)) (node (lf 3154436103) (lf 5167996941) (lf 7852466233) (lf 105565599039546)))) (node (node (node (node (lf 1204363) (lf 1876035) (lf 1204363) (lf 1204363)) (lf 15637881001) (lf 13557612686) (lf 139104597410012)) (node (lf 9961376916589078724614) (lf 62126769446959) (lf 53332287332377) (lf 3359031)) (node (lf 87421443301523) (lf 532537) (lf 106390194929471084095537232) (lf 3285391)) (node (lf 10551960965571011592206) (lf 1630279) (lf 132507057873069) (lf 95668115193886))) (node (node (node (lf 10134610055) (lf 138553498501216) (lf 10134610055) (lf 10134610055)) (lf 102815948431499) (lf 16174948497) (lf 3219847)) (node (lf 11745353871) (lf 132503030849681) (lf 51133398212635) (lf 3375425)) (node (lf 119309428007061) (lf 33539064422427) (lf 860261) (lf 3506553)) (node (lf 53330676293657) (lf 14564270279) (lf 13577380161131920359472) (lf 12885426211))) (node (node (lf 1812062219) (lf 7315365933) (lf 14698569875) (lf 3375377)) (node (lf 1812111379) (lf 7718002739) (lf 53332555817045) (lf 3162443)) (node (lf 10671579283) (lf 68723570860085) (lf 7584161833) (lf 86871082516496)) (node (lf 1482915) (lf 13758980235) (lf 8389566579) (lf 16912769148))) (node (node (lf 7453250302387237781643) (lf 97318524510351) (lf 14564368533) (lf 3195173)) (node (lf 1243039680132456466) (lf 16443154611) (lf 16980353243) (lf 3490145)) (node (lf 8043618172539877081226) (lf 1581240) (lf 129758144315562) (lf 10200834072)) (node (lf 96218610196615) (lf 14027432139) (lf 1693423836420833336) (lf 12483076154)))) (node (node (node (node (lf 1105927) (lf 123159932829786) (lf 1105927) (lf 1105927)) (lf 58827026571307) (lf 62128917192777) (lf 8658067569)) (node (lf 87420906365063) (lf 35737416572945) (lf 12691792317210304249880) (lf 3506487)) (node (lf 10268893319) (lf 4362543157) (lf 123709890961617) (lf 3457393)) (node (lf 10671571094) (lf 13490512007) (lf 139104396091597) (lf 119857371365406))) (node (node (node (lf 13355901063) (lf 16108003440) (lf 13355901063) (lf 13355901063)) (lf 129204361715851) (lf 132506252353737) (lf 3293443)) (node (lf 79724190736521) (lf 132504104607913) (lf 12765570287955624935450) (lf 3522881)) (node (lf 7969822186296669536392) (lf 1414163272302936090) (lf 1908965) (lf 3375485)) (node (lf 319523) (lf 15638077641) (lf 132506990739632) (lf 15033172003))) (node (node (lf 5033385995) (lf 15906250925) (lf 6241820755) (lf 3293463)) (node (lf 5570224147) (lf 837768498751226002) (lf 68725718605901) (lf 3162451)) (node (lf 12550627475) (lf 11658900734477227950124) (lf 7584161833) (lf 102264245534736)) (node (lf 1482925) (lf 14698504331) (lf 8389566549) (lf 119858445107246))) (node (node (lf 11611021453) (lf 96768768688294) (lf 14564352199) (lf 3326245)) (node (lf 12147957909) (lf 3825623079) (lf 15101305037) (lf 3359079)) (node (lf 10335977612) (lf 614467) (lf 62129722712141) (lf 105563317338136)) (node (lf 3288670247) (lf 15906513101) (lf 68727329366077) (lf 12483182650)))) (node (node (node (node (lf 2617368583) (lf 131956025983066) (lf 2617368583) (lf 2617368583)) (lf 58827026554891) (lf 15101206733) (lf 1056865)) (node (lf 10671497359) (lf 106114751783085) (lf 15101272217) (lf 3440955)) (node (lf 1253401) (lf 106115288604825) (lf 15101296848) (lf 3424627)) (node (lf 18144022437905) (lf 5973286983) (lf 9298240007367613317292) (lf 128653464518686))) (node (node (node (lf 84122371432583) (lf 16913309820) (lf 84122371432583) (lf 84122371432583)) (lf 8633913990596238000266) (lf 8855446076609772716176) (lf 3449251)) (node (lf 114908697043081) (lf 8855234388183685070992) (lf 121510733373595) (lf 3227973)) (node (lf 32437673615379) (lf 12550815914) (lf 7047012391) (lf 3359103)) (node (lf 1368227) (lf 15638012041) (lf 64329148555315) (lf 1876131))) (node (node (lf 11476770955) (lf 26941189349391) (lf 7852499029) (lf 3244315)) (node (lf 12013707411) (lf 3825639475) (lf 123709890978005) (lf 3211609)) (node (lf 14698373275) (lf 35738221944865) (lf 59930565173291) (lf 123154966773776)) (node (lf 1368103) (lf 1679437) (lf 138554908639412) (lf 128654538260526))) (node (node (lf 1171471) (lf 1450033) (lf 1777815) (lf 3359023)) (node (lf 17044108140563) (lf 170428060811286) (lf 9298167940976811344076) (lf 3359083)) (node (lf 14765162636) (lf 11953940565911115726914) (lf 59930564993069) (lf 10201374744)) (node (lf 7046897705) (lf 14027415751) (lf 14020102025498824900668) (lf 123158187999296))))) (node (node (node (node (node (lf 1138823) (lf 12885835840) (lf 1138823) (lf 1138823)) (lf 12416589993) (lf 114362766901390) (lf 16980541660)) (node (lf 25840603766799) (lf 26941189333009) (lf 118761350283414) (lf 3211569)) (node (lf 2080563219) (lf 466997) (lf 53332555800657) (lf 3244397)) (node (lf 10551960966121102983190) (lf 1876173) (lf 110016824881924623227781164) (lf 138548666662936))) (node (node (node (lf 9597689991) (lf 128657893703776) (lf 9597689991) (lf 9597689991)) (lf 102816082665643) (lf 14027399313) (lf 3162371)) (node (lf 96217938911367) (lf 132503030849705) (lf 52233044189259) (lf 3244349)) (node (lf 84122774184073) (lf 1531963) (lf 15302680738) (lf 3408249)) (node (lf 53330676293663) (lf 7047159881) (lf 13577380161132188991568) (lf 11678277678))) (node (node (node (lf 110511187435657) (lf 138554572243056) (lf 110511187435657) (lf 110511187435657)) (lf 7315234859) (lf 12470512450370236071954) (lf 3326217)) (node (lf 936845489248256136) (lf 63225878454323) (lf 120960977551514) (lf 3211591)) (node (lf 50031738707987) (lf 35738222026805) (lf 1908841) (lf 3506559)) (node (lf 10773348927599370633250) (lf 12175328511995280900106) (lf 1666395641519685682) (lf 933923))) (node (node (lf 11476885643) (lf 1360113478899384334) (lf 16443416787) (lf 3522847)) (node (lf 14161240211) (lf 7852236853) (lf 14832853205) (lf 3244381)) (node (lf 120409073901723) (lf 11806492703664302850080) (lf 130307900137643) (lf 9664610320)) (node (lf 385063) (lf 6241787981) (lf 7047159865) (lf 12482797626)))) (node (node (node (node (lf 1335435) (lf 15704342595) (lf 1335435) (lf 1335435)) (lf 15637749897) (lf 1712209) (lf 1056863)) (node (lf 9961448974183116652550) (lf 62125695688721) (lf 6510288969) (lf 3408183)) (node (lf 10268893331) (lf 466985) (lf 106390194929471084095537184) (lf 3375473)) (node (lf 87421577519247) (lf 1468213065706651654) (lf 139104127639757) (lf 102265185058846))) (node (node (node (lf 11208351879) (lf 15704342629) (lf 11208351879) (lf 11208351879)) (lf 129205167038635) (lf 132506252353741) (lf 3227907)) (node (lf 6420178585566483398790) (lf 106114751766673) (lf 50033349713947) (lf 3408193)) (node (lf 828746454143238280) (lf 32439015923739) (lf 893029) (lf 3539321)) (node (lf 53330676293649) (lf 15638012103) (lf 132507057856689) (lf 12886237248))) (node (node (lf 2885804043) (lf 11879686315) (lf 119860996235410) (lf 3178773)) (node (lf 3422724115) (lf 7717937171) (lf 53332555817037) (lf 3244363)) (node (lf 10671579275) (lf 68723570860077) (lf 860233) (lf 9663963152)) (node (lf 1417385) (lf 129207314784459) (lf 7852679253) (lf 102266258800686))) (node (node (lf 9731940491) (lf 97318524477583) (lf 16443482325) (lf 3227941)) (node (lf 10268876947) (lf 12416622741) (lf 139103322218709) (lf 3514795)) (node (lf 14832328853) (lf 1581232) (lf 129207784521898) (lf 10939990040)) (node (lf 95668787273890) (lf 14832738507) (lf 1693423835615526968) (lf 15369453626)))) (node (node (node (node (lf 1006706695) (lf 14630559834) (lf 1006706695) (lf 1006706695)) (lf 58827831877675) (lf 53331750363153) (lf 8658067553)) (node (lf 96216999387271) (lf 62126769446953) (lf 15101272277) (lf 3522871)) (node (lf 10671546515) (lf 4362543145) (lf 123709823844560) (lf 3482023)) (node (lf 10671571086) (lf 1630343) (lf 139104396091565) (lf 123155906297886))) (node (node (node (lf 13356032135) (lf 933989) (lf 13356032135) (lf 13356032135)) (lf 129205167022219) (lf 123709085524113) (lf 3326211)) (node (lf 97316511015053) (lf 132504104607889) (lf 12765570287405265141786) (lf 3547567)) (node (lf 972878684850667656) (lf 1414162721943142426) (lf 1941733) (lf 3391869)) (node (lf 352291) (lf 14027399305) (lf 132506990543024) (lf 15033720928))) (node (node (lf 5033517067) (lf 15906218125) (lf 7852433491) (lf 3375385)) (node (lf 3422773267) (lf 102266662445218) (lf 68725987057749) (lf 3277139)) (node (lf 14698111123) (lf 11658900736126696718380) (lf 131957033566376) (lf 105562780467216)) (node (lf 1876141) (lf 15772246155) (lf 8389566517) (lf 123156980039726))) (node (node (lf 13758505101) (lf 96768768688270) (lf 1777875) (lf 3162411)) (node (lf 14295441557) (lf 3825524759) (lf 16980386013) (lf 3408231)) (node (lf 120956615032972) (lf 680003) (lf 62129722712109) (lf 10201096216)) (node (lf 3825541159) (lf 14027432077) (lf 68727329235005) (lf 138550948364346)))) (node (node (node (node (lf 4764852231) (lf 14630666330) (lf 4764852231) (lf 4764852231)) (lf 58827831861259) (lf 16174948557) (lf 1056833)) (node (lf 11745239183) (lf 97318524526737) (lf 14564270233) (lf 3473723)) (node (lf 31338296188951) (lf 105565532881064) (lf 15101264080) (lf 3309941)) (node (lf 35736342749209) (lf 7047028807) (lf 1974385) (lf 131951999451166))) (node (node (node (lf 110510650499207) (lf 131957099724906) (lf 110510650499207) (lf 110510650499207)) (lf 8633913991695749628042) (lf 1728595) (lf 3482023)) (node (lf 114910844559501) (lf 8855301943827363070096) (lf 120410684874907) (lf 3260741)) (node (lf 50029859659795) (lf 12550815898) (lf 196819561496646) (lf 3383707)) (node (lf 1400995) (lf 8560262142083443769480) (lf 64329148424243) (lf 15704342563))) (node (node (lf 13624254603) (lf 26941189316623) (lf 6241820693) (lf 3359007)) (node (lf 10403111059) (lf 4094074931) (lf 123709890977997) (lf 3342681)) (node (lf 102815008776339) (lf 35737953509409) (lf 1630362445917470794) (lf 9664503824)) (node (lf 3154452519) (lf 5436448843) (lf 134705476960436) (lf 131953073193006))) (node (node (lf 17043571204107) (lf 35737416622125) (lf 1728711) (lf 3408175)) (node (lf 1677910035) (lf 170428060712982) (lf 6510338139) (lf 3391851)) (node (lf 1302559) (lf 1679561) (lf 68727060930637) (lf 15369175064)) (node (lf 7046766601) (lf 14027415695) (lf 14020102025498824769596) (lf 12885729344))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x212e3ae828f0fad 0x213614782990fa1 0x21343a9828d0ead 0x6d40dd8540909b) (w 0x21461d9838a909f 0x214e20683ab0811 0x1bd242ac84d0b59 0x1cfc32f46f58e7e)) (q (w 0x2166395868090af 0x1e0a42dc73f0d59 0x102242ec8290926 0x218604f885f8842) (w 0xcfa35ac6430d69 0x1cac39448638276 0x1c4a433c6b110cb 0xd9a389c7290e56))) (q (q (w 0x5143f548698532 0x21b624f838a90d7 0x17a2437c73f0cf9 0x1cf430848718a92) (w 0x1cfc39248738c8a 0x21de39f873c90eb 0x21ee30888798dd6 0x1bd4392487d8a26)) (q (w 0x1524438853f10ff 0x220e39f86989103 0x22163cf84190e99 0x71c36086e90ce5) (w 0x18fc37d488786fa 0x1c92445c5451113 0x2236308887790ee 0x130243ac8750d19)))) (q (q (q (w 0xfb4428488f87a6 0x224e39f870e9123 0x109c1c548958e7a 0xedc01c48978842) (w 0x190c333403987fe 0x226e39187069133 0x1af244ec5850cde 0x16161be85851136)) (q (w 0x98a44dc23304f5 0x8441a0489f83ce 0x21be437870e9143 0x1842451c28d06cd) (w 0x190c3a447478e8e 0x198a333c6670c22 0x102a452c6830e2e 0x8cc3c748a7871a))) (q (q (w 0x4440cc48a98f1a 0x10640d585129157 0x22be0a28188915b 0x152442a48b1834e) (w 0x13fc280879490ab 0x205428187969167 0x86c13248b39166 0x69c0d1875c916b)) (q (w 0x22e62f385ac916f 0x1bac38783670a26 0x1cc434448bb8d5a 0x22f618682fa8d13) (w 0xd8245fc3af0ab1 0xd342fe48c18696 0xe2a461c6130bae 0x40c0c548c5883e))))) (q (q (q (q (w 0xba416a48c78342 0x2326128860485ab 0x2022441c8830d59 0x232e3fd87fd09c2) (w 0x2242466c5890b65 0x131428d851d08c6 0x16242b44463898e 0x234618d81da919f)) (q (w 0x147a469c4a30a3d 0x44c0ca48d58852 0x2366089819891af 0x65a46dc8d70f19) (w 0x28400948dd815a 0x1bb246fc7cd0fc6 0x10d428f48e18dde 0x239631e869091c7))) (q (q (w 0x239e0ab815b0025 0x1bac370c73f0dc1 0x23ae39c869a91d3 0x4a476c7b30025) (w 0x1ebc00948ef8f9a 0x23ce3db801291e3 0x53c47ac7ab0025 0x108c1c548f7829a)) (q (w 0x147c27984ef11f3 0x113400948fb8a36 0x23e626f88f891fb 0x184247fc49d0a35) (w 0x107428e47438e86 0x128c250838b09e6 0x13bc1c5490191f6 0x9541b7490389e6)))) (q (q (q (w 0xc7446849058c12 0x21b624c886c91a3 0x23b2483c0ad0fa9 0x18fc34149098146) (w 0x1ace35982671217 0x1f5a486c0a311e5 0x23f4264490f815a 0x244620e838a91fb)) (q (w 0x1ef400949139002 0x206248ac38b0f7b 0x208248bc82509fe 0x1a3248cc82d09fe) (w 0x21d417f491b8e7e 0x246c356491d8bda 0x1b7439986ba9237 0x180a36ec49506fa))) (q (q (w 0x197a48fc5370a72 0x2394330465f9126 0x248e38b87449243 0x99c341c6110d06) (w 0x1a163218684924b 0xe2a493c29d06dd 0x1ce439b492989d2 0x199632086649257)) (q (w 0x1442496c30d0ff9 0xe2a320c6410dda 0x28c0cb46ed89ba 0x76a498c163125f) (w 0x2b413b4933853a 0x24de35c837c926b 0x24e60df81c10679 0x24ee29b85390c09)))))) (q (q (q (q (q (w 0x76a49cc93911a2 0x24e449ec83d0f9a 0x19d249fc31b063a 0x131a31cc1c70c72) (w 0x2840cb467587aa 0x250e08681949283 0xcf2499c2a31265 0x251e1b58945849e)) (q (w 0x23b24a4c0a311e1 0x252e0b3816302be 0x4a4a6c23304e9 0x15b24a7c16302be) (w 0x2b40cd49518466 0x2556155836a92a7 0x4a44ec89d038d 0x5840ca495787aa))) (q (q (w 0x1b8e39c86e292b3 0x1ff24adc3910815 0xdba4aec61f0c3a 0x1edc41287d71266) (w 0x216642c86909267 0x2ba4afc2b106dd 0x2586205840500ca 0x147420283ef0715)) (q (w 0x13024b2c41d12c7 0x216c39e496787aa 0x150a39ec61106ca 0x1e9c009485b8a92) (w 0x25ae291879c92d3 0x148c413496d8f42 0x25b4280882b12df 0x1e6c280882492e3)))) (q (q (q (w 0x1edc280878a92e7 0x16d41da855892eb 0x199c0c549778b6e 0x186c30e88288ccf) (w 0xecc1dc85b892f3 0x1c5631f871492f7 0x25f629b83f50b39 0x25fe1c083850879)) (q (w 0xc8c4c0c20706dd 0x1bf24c1c2f10642 0x261e39289858e7e 0xc8619281d10641) (w 0xc960e781d50645 0xd9a4c4c28b06cd 0x1ace307828b0d66 0x262e1e0843f0991))) (q (q (w 0xe344c6c43f090d 0xd0407282d8931f 0x21bc2d44991867a 0x264e395871c90df) (w 0x26561fa82510b35 0x1f5c2dc85b504ea 0x15240ee81e71052 0x1a3c2f582fb0a8e)) (q (w 0x1c6c322863b0e4a 0x209430785c50e32 0x20b42e688270a46 0x10341f683da932f) (w 0x18c06049998816 0xaac3eb499b80ba 0xbec2a481e71052 0x18ec392868f0bd6))))) (q (q (q (q (w 0x265c38c871b0c8a 0x209c291860f0b8a 0x1bf24cec82d0b9a 0x15242b085a91126) (w 0x8ec15588290ae6 0xcfc19e821100ce 0x209c3db860f04fa 0x15cc2da88289127)) (q (w 0x224c1b7499f8ae2 0x20b44138523064a 0x267416687eb0582 0xdba449c82b0606) (w 0x1fac44988d1128a 0xc0c4ce82c1059a 0x224e41588250f6e 0x15242b089870bd5))) (q (q (w 0x1e5a468c60f0ae6 0x183c1b381a302a2 0x114c1d386dc928b 0x170c2f685eb0af2) (w 0x1bf438c87290ac2 0x1ab435886450c7a 0x20a4156875d128a 0x844033823b11a2)) (q (w 0x202c307833f067a 0x209c29187b71046 0x1b7613e882b0b9a 0x1ab4394c73f0e31) (w 0x1fac16688c10b8a 0xc7c0ea82e90dba 0xc0c307827d040e 0x20ac2e688270a46)))) (q (q (q (w 0xc86190811d0ffa 0x15c44cf820d12ed 0xc0c46885611052 0x57445946dd904a) (w 0x25161a281510e7f 0x151c2dc89950b69 0x1bf432287250bd6 0x84446886dd1052)) (q (w 0xb0416687eb128a 0x17344498321132e 0x20b4413882b0a46 0xc86181860f104a) (w 0x166a36ec5710b69 0x8342dc85b507ea 0xe5c205489383a6 0x132423f840c91a3))) (q (q (w 0x4a4cac8b3128b 0x45c0ca499d8152 0x26860f386b2933f 0x100c4d1c86d090d) (w 0x113408784c90792 0x1e344d0874c934b 0x268603e80ab0132 0x269e2b985490b4d)) (q (w 0x1094322879f0e1e 0x11242e1838b0e32 0x102c243840f087e 0x17343078397022a) (w 0xe2a4d4c86d0f42 0x6bc3a649ab89ce 0x268628080991342 0xb343c7815d0689))))))) (q (q (q (q (q (q (w 0x15942e282110582 0x1c9432286fd0e32 0x26a43b584930bda 0xe5c20683c10792) (w 0x14043d085cd0c1e 0x157c4c287349353 0x10943cf85730bf6 0x139c1c583910816)) (q (w 0x4c22684c50996 0x26541e083d50792 0x22cc30789a911ce 0x1e842e6897512e6) (w 0xd143c749a98a02 0x171410882c1059a 0x191437e87190aca 0x1dac24985ed0e4a))) (q (q (w 0xf041ea8013134a 0x26b628087a10c1e 0xe2c21289a70f3d 0x269e30783f3081e) (w 0x1c3c4d3847f12c1 0x1c6404980a50c8a 0x113422485c30026 0x26b426484c7087e)) (q (w 0x14043d085cd11ce 0x170c394870e935b 0x101421f8449134e 0x1e842e684c9098e) (w 0x15c42db879e934f 0x99c2af827d051e 0xe2a37ec67d0dfa 0x121c1df89af8892)))) (q (q (q (w 0x17b42f584890a8e 0xffc37e86450e4a 0x1f430783c10792 0x1c6c39c868e8dfb) (w 0xb342e282fb1363 0x269c0ae878f1367 0x1e343a681e70dfa 0x2ac04c8027005a)) (q (w 0x22cc4d489ad072e 0x1e842e6897512e6 0x11fc26446fd8a02 0xe5c20649a7934e) (w 0x1e744b686fc9353 0xc8428083030f46 0x26d60a988d6935b 0x4c0e481cd0646))) (q (q (w 0x28c19084ff1212 0x121a4dbc9ad0152 0x5340ca49b988d2 0x26b44db89bb822e) (w 0x26f610683be936f 0x4a4dfc7250bdd 0x270e08c89c1822e 0x22fa4e2c40f0815)) (q (w 0x14dc2cd48bf8a6a 0x59408c8012938f 0x27260cc819701be 0x272e0e481cd0645) (w 0x1c9a4e6c2e9067d 0x272c4e447279256 0x26b446c89ad136e 0x4644a549cb936e))))) (q (q (q (q (w 0x1fa44e7c199032e 0x191438c85c5059a 0x274624985ed0e4a 0x148c2e688d90ef2) (w 0x26dc4e5881b103e 0xc8427f83030c1e 0x1f344e44321935a 0x256608b89588f9b)) (q (w 0x26de05180a911de 0x26b419089190f9a 0x1f364ac80128643 0x1aca4d6c0a30152) (w 0x216417d46b3835e 0x272e166821b04d2 0x274e054894f067d 0x1cc431349d58f6e))) (q (q (w 0x71c002866b13af 0x276e10a821d13b3 0x1fac19f89d50e7d 0xb0403e882b1396) (w 0x27562e785ec8e7f 0x15941e1837d091a 0x194c002810b043a 0x18b431986b90c56)) (q (w 0x1b1436386c90c52 0xdcc1cf8023071e 0xbfc2a085450a5a 0x1c9437f86910df2) (w 0x1a04322863b0c7a 0x1404307867d0cfe 0x2743aa43c38a46 0x2543ad462d8f1e)))) (q (q (q (w 0x4a319c1671296 0x25d43a681690132 0xd1403086331166 0x18ce28084ff0c5a) (w 0x1e4c057801513b5 0xdc43fd465384b2 0xd14030865302ce 0x194e10882c10372)) (q (w 0x1fa43c787ab1359 0x1e62364c50109fe 0x1b2432987bb13a6 0x18cc05886b3050e) (w 0x9a4133821104fa 0x272c16782c50786 0xb040dc807d0642 0x207a1e1c50109fe))) (q (q (w 0x18ce3e487a1135a 0x1cfc27f85010786 0x1e744e987f08787 0x1f044208501059a) (w 0xf0e16083c3104e 0x20aa329c4930bd9 0x1a04133827d132e 0xf0c17d86910c7a)) (q (w 0xffc2dc46b380fa 0x2a44a583408e7f 0x9a435984ff0422 0xbec348863d0d02) (w 0x206a3ddc07d0786 0x265e27f87c1135a 0x265c10d87bb0d91 0x1a4431e868104d2)))))) (q (q (q (q (q (w 0x1acc03e83c305f6 0x1e842e685c48d93 0x140436487a312da 0x1a3c31d871b0d66) (w 0x1e721e1c3c305f6 0x1ace28087a30dfa 0x122424380e1067d 0x1dec2018103123a)) (q (w 0x183c0b489a50992 0x1b26226882b0b9a 0x1faa3ddc7390e35 0x29447986c91366) (w 0x1e5c41585cd0156 0x25c4359882d0fae 0x1b261e188b312e6 0x2b405487a70f99))) (q (q (w 0x243c27f89070146 0xf0e1e186c90f9b 0x1b262e289b105f9 0xb04166833f0fd5) (w 0x26943bd81030d92 0x20ac41685cd12e6 0x1e5c05280ab11e6 0x22cc4b886b30fae)) (q (w 0x239c1e181e70f9a 0x25c435987d70156 0x79c3e688b312ea 0x86c13443c38786) (w 0x243e188877a8d67 0x19fc134491d91ae 0x26c613e836a92db 0xc844d9c36d1259)))) (q (q (q (w 0xdb43c849d38786 0xc34280832102a6 0x1224eec9d30786 0x4bc09982090776) (w 0x274009837101b6 0x1fec3bc818f0152 0x1844ee87950f66 0x274c28084ff0642)) (q (w 0x27761e18311061a 0x24244d688d70edd 0x26944ab49df933e 0x25cc4ba876b134e) (w 0x4da4abc9df1166 0x1dac4d383c910da 0x148c28088b312e6 0x255c013802d032a))) (q (q (w 0x140427f832113ba 0x148c1e1831113a6 0x24644db87a28787 0xf0e4e985010786) (w 0x200a4abc9b71231 0x26b43ce49a5861a 0x255a4d3c7c11036 0x17343d149578b9a)) (q (w 0x269a4abc957135b 0x274c27f85010786 0x274c28084ff0c66 0x18a431380048787) (w 0x18a60a981968c4f 0x102a319c92b0e21 0x17342e34711806a 0x26de127823c934f))))) (q (q (q (q (w 0x9e24e9c7390cfd 0x9ea4eec27b136e 0x27744efc1bd037e 0x7be0de81ee93bb) (w 0x1f424f0c3c30c51 0x1ac26449e3861a 0x1de418889d093cb 0x207c2e6860f11b2)) (q (w 0x206c40f852309fe 0xdb43fe49d189fe 0x12a419949e78696 0x1cd434e89e70bfe) (w 0x1c6438e86450c7a 0x12a630782cd0b8a 0x129c2b281511141 0x148c2e684a90fd6))) (q (q (w 0xc844158815104e 0xf0c4f0891913a2 0x3ec48e86c8894f 0xf6a364c82b0336) (w 0xe5c206840b083e 0x20a4364894f02c6 0x1c0425385fb0ae6 0x1c74322863d0e6a)) (q (w 0x1edc30785c50e32 0x148c2e684a90fd6 0xc844158815104e 0xf0c4f0891913a2) (w 0x58c1cb8998894f 0x1ac47946c9929e 0x121408c8117081a 0xb04364819b068a)))) (q (q (q (w 0x173425487eb094e 0x209c41588150a46 0x278448c89d10f6e 0x1592253c3c30642) (w 0x1c7431e87011142 0xf0419f82c10b8a 0x15cc41444a98992 0xe2c38084250abe)) (q (w 0x1c741e083c90c7a 0x11242e1840d0816 0x20ac2e6843f08fe 0x21b448785ec8d93) (w 0x79c17f490f8912 0x12a60ae84a8923b 0x2746364882b0b9a 0x27741cb8033090d))) (q (q (w 0x86c3eb88e702b6 0xb34413813b066e 0x1f5a4f0c82b0fd6 0x86c3fe882912aa) (w 0x17ec2b2834b0ae6 0x132426583c10bfe 0x10324f3c60f098a 0x278423c890f0792)) (q (w 0x1cd434e870113ce 0x1c74322863d0e4a 0x1fac16685c50e32 0x20ac2e686c913a2) (w 0xc84307882d104e 0x25d44b988b30786 0x1bf2190c4a712e2 0xf24436876b0622)))))))) (q (q (q (q (q (q (q (w 0x25cc4598479081a 0x12a43c746c98a02 0x1bf628084a9859a 0x7740f3827b0f19) (w 0x3ec1c684868e33 0x1a3c37b83010a8a 0x171438d863b0e32 0x14043d085cd0dfa)) (q (w 0x26541cb88e68dfb 0x8442b283c1081a 0x25d445987010dfa 0xc443b546c98d92) (w 0x1c7425485c48dfb 0x173445986c90c7a 0x1e7a254c5010f42 0x1c04212855f0ae6))) (q (q (w 0xf041e4863d0716 0x170c206840b0e3a 0x12a421f847f0892 0x1e8c3ce87a10b9a) (w 0x25cc4b883210a02 0xc861e184a71166 0x57447380ab0471 0x1cd42fd84cb098e)) (q (w 0x1e843d185cd0c1e 0x18c2b482510ae2 0x149c45983d30ade 0xc844b989750a02) (w 0x129e212838a8787 0x11241fc84050b3a 0x12a626484c708fe 0x1b2601680df0025)))) (q (q (q (w 0x9a238cc2cd066d 0x1c64454890f83ce 0xf0c322867d0d32 0x4ec10887a100fa) (w 0x15a42b782510952 0xc841e989750a4e 0xf0e45989730a02 0x1c64321c6430d45)) (q (w 0x17ec3c786998e76 0x130400984cb02d2 0x19c206847f072e 0x844254813b0786) (w 0x15bc2e6857104a2 0xf4c29387a10ad2 0x22cc4b989750f46 0xf0e28083210c1e))) (q (q (w 0x662351c5cd0bfd 0x53447688a98232 0x19c0a983c309fe 0x65c1e149958786) (w 0x243c4834995932a 0xf4c26449d180fa 0x255c2e3843f13c3 0x23f24abc5010642)) (q (w 0x255a47ec3d30152 0x1a7431e871d059a 0x18ec33f899513a2 0xf0c27f82110d36) (w 0x1a740b0899c8d3b 0x26544e88063037e 0x84434d863b0cfe 0x194a34ec3c309fe))))) (q (q (q (q (w 0x18c47e46538622 0x23f61e181bf0642 0x45c24189e50025 0xf0c47e819b0232) (w 0x2a44e048fd837e 0xf0c0cb819500c6 0x1a7438c813b037e 0x2a44d4469d8422)) (q (w 0x584009895787a6 0xf0c19088fd00ce 0x2a44e748fd837e 0x66a4cac4ff1296) (w 0x1a344e882ff01f6 0x194c39286450cfa 0x265446b87790622 0x173411987d503ce))) (q (q (w 0x1a7447e89190fd2 0xf0c27f83210c1e 0x23f440f469d8422 0x151234ec4ff0d3a) (w 0x14cc29348fd83ce 0xf4c2b749198386 0xc8434e8919132b 0x273e05481989383)) (q (w 0x1ecc4e1814d11da 0xf5c4e1819509fe 0x245c3d985270ade 0x13fc1e1869d1382) (w 0x65445943c38642 0x24341eb840c8d3b 0x121408c81171386 0x1a42b749c18f6e)))) (q (q (q (w 0x53447949d180ce 0x15c42b549e59166 0x22cc4e0819893cf 0x279405483c30642) (w 0x24644e0869d13a2 0x1a761e183211166 0x23ca4f2c3d30819 0x173441549e98232)) (q (w 0x1fac34c85fa93d7 0x23cc26081690996 0x4ec307839708fe 0x2744415882d13d6) (w 0x15a42b8856f0422 0xf0c48c869d07a6 0x26e426046998642 0x25f4212838b0892))) (q (q (w 0x103420286c907ea 0x15bc2b482510d32 0xc8448c89d107a6 0x1a741e188250f6e) (w 0x15a412884a88d33 0x12a648c83d30ade 0x12a2364c9c30329 0xc84412869d0d32)) (q (w 0x1942b743218786 0xc341b343c380c6 0x106414785ac8d33 0x25f62a485ee8d3b) (w 0x20a44dcc5890ad5 0x99c134884b0422 0xbec348863d0d02 0x27ae19087d703ce)))))) (q (q (q (q (q (w 0x20724f6c9c10329 0x151c2a4827d0b72 0x1c9434085ef04ce 0x1a3434886450c7a) (w 0x13fc3d986c893df 0x1b261e983d713da 0x180a4f6c3d31165 0x8cc13b49f18b96)) (q (w 0x27d616687ea93e7 0x27405489eb129e 0x24640cc807d015a 0x1a43db89c31056) (w 0x26ca4fbc9ed0d92 0x1de24d9c9f70606 0x23b418880e71346 0xf2c0548403122e))) (q (q (w 0x27b4364806907a6 0x270c0cc89b309fe 0x268e4f686c900d2 0x27ba4fbc3d30f65) (w 0xb3424382fb0912 0x23b40f387e901ce 0x100c40f89071296 0x183c1e980a907fe)) (q (w 0x270c0cc807d1346 0x1a44d984ff13ee 0x181a364c9ed0d92 0x10642d649a38b96) (w 0x27b62c486029367 0x27be3b585010ef5 0x14044fbc30d0f21 0x1f413249f9925a)))) (q (q (q (w 0xc0c1b689f893f7 0x8e4053801293fb 0x270c0ca816702c2 0x6fc2c889c900c6) (w 0x27fe48c856f0ad2 0x27f2500c2cd0b91 0x27f6364832113fe 0x149a501c30306d9)) (q (w 0xc343fd45278386 0x27f4501892d09fe 0x2b44a5823893fb 0x19c4e181990152) (w 0x28c4e14a05837e 0x6fc5028197032a 0x16442b788b309fe 0x1b2448b85270ad2))) (q (q (w 0x253c11c4a058642 0x66403380a9015a 0x28144e08a07832a 0x16442b781bf1166) (w 0x1b2448b85270ad2 0x6fc50349178642 0x10241c8843c9383 0x13944944a05881a)) (q (w 0x992503c4c11253 0x183c3eb884b10de 0x5a422684c890df 0x26411c80131413) (w 0xe2a505c063013e 0xe442c784c109ca 0x149c206856908fe 0x245c364832112e6))))) (q (q (q (q (w 0x245c364832113fe 0x1b244ff8320941b 0x26843c849ff922e 0xdb44f589a18a02) (w 0xcfc16082d905d2 0x282c00980ab0472 0x245c4fe84c9089a 0x15bc031897500fa)) (q (w 0x149c2b48591141a 0xc8436489ff12e6 0x20a42a4886e93d7 0x177c178836d1342) (w 0xecc24384bb0c0e 0xb4202843d12fe 0x27f41cb80990156 0x15bc108807d122e))) (q (q (w 0x163c2c48571141a 0x27fc4b985270ad2 0x21be4f583210d92 0x121a4d0c9750025) (w 0xe2c1c884050766 0x113406f84c109ca 0x163c4f5886f1342 0x149c2b7856900c6)) (q (w 0x245c50689ff12e6 0x2322364c3210d92 0x177a437c1d50bbe 0x754464891788d6) (w 0x5a406f823d090e 0x13b419049eb889a 0x239c26249fd9166 0x43c24348e789da)))) (q (q (q (w 0x79c4e549ff90da 0x268422688e69397 0x239e19088b312ea 0x101427284e910a1) (w 0xbb43034a0b8982 0x264619e8991141b 0x18244c882510475 0x28460ae84c4941f)) (q (w 0x754179807b02f9 0x27f404c8607122e 0x25cc1cb8a0b0792 0x22cc23b88e70642) (w 0x243c4e9871a85e7 0x1c6e166821b0b92 0x1e743d0878f0f1a 0x1fac38d87d693a7))) (q (q (w 0x274c28088271056 0x84419e471b92e2 0x170c2b889f093a7 0x282e437823a93e3) (w 0x282c4c884bb0681 0x121c21f84490e36 0xe5c055802d05e6 0x22cc364832111ce)) (q (w 0xbce03e897512e6 0x132421f83410e35 0x18403180a500ca 0x22cc364807d05e6) (w 0x12e4505899085e7 0x11fc224840d07aa 0x180c21285988e37 0x1e32473c5df0716))))))) (q (q (q (q (q (q (w 0x268a4c8c7d70a02 0x5a42624a138996 0xe5c1c589a109ca 0x102420583c90722) (w 0xbcc4b988b30642 0x121c08a89a0942b 0xf241fe886d13fe 0x268250bc9731166)) (q (w 0x13242068169072e 0x282a50cc2f31166 0x282e262834109ca 0x286450584bd141d) (w 0x25cc4ba82f30e36 0x282e19086c91166 0x282c0b583d50991 0x22cc36483210e36))) (q (q (w 0x5ae179897512e6 0x11fc1c8892912cd 0x24a238dc3d5081a 0x282e20684c10722) (w 0x1504507c549107d 0x18fc37f86fb0abe 0xbfc34786930c76 0xdb430289f90ae2)) (q (w 0xc840ea83250bbe 0x2866364897112e6 0x286e41385010f39 0x159410d86530fd5) (w 0x191431d87250dfe 0x27e417f868d0d1e 0x18142e5898306da 0xc843078a190b32)))) (q (q (q (w 0x79c3648a1b12e2 0x10941e0816b1322 0xe2c17983910816 0x27bc45983c912e6) (w 0x285c448848701f6 0x13941c583910816 0xbcc50583c90e36 0x27be459832112e6)) (q (w 0x1a7c381c7170e05 0x1a7e10d87190aca 0x1e3a38bc82b0fd6 0x1c5c28087a10d3e) (w 0xf044f784c50276 0x25cc45983211416 0x1b2450d82f312e2 0x239a0b5c16b1322))) (q (q (w 0xe40f781cf03a2 0x26841e484b90716 0x1134224840d0816 0x1b240b5848308fe) (w 0x22cc4b982f30e36 0x166430440398642 0x180a0b5c38b084a 0x21bc2ef827704aa)) (q (w 0x5ae205816b03aa 0xf2423f84490972 0xe2c1c8816a83df 0x94412a827682d7) (w 0x182419047178c12 0x181c235848691cf 0x9e44f589a10066 0x239c2cc85b104ee))))) (q (q (q (q (w 0x131438d897507fa 0x22cc1e4816b03de 0xe438b86c912e6 0x9da0b5c32105e6) (w 0x8f40f888e78402 0x102c50a839713ba 0x1c6c4ba871702d6 0x25cc179803903de)) (q (w 0xe619086c91166 0x9ec100803303e1 0xbb42ef416b84ee 0xe64fe803883df) (w 0xe4206847f1415 0xc84459897305e6 0x1edc27f87b28073 0x2774033827a8403))) (q (q (w 0xe4242819885e7 0xfbc1f886088e2f 0x1c6e364832107b6 0x121c448846b0c0d) (w 0x247c01c81190f67 0x12f425f840b0642 0x1ede38b80690e36 0x1edc00989df12d1)) (q (w 0xe4034871b02c2 0x1a7c3d589c88f6f 0xe40b3813b0f6e 0x1a7e1e080690e36) (w 0x1f043d9c9c30f65 0xe4364869f0f6f 0x12fc2058321123e 0x1c5c034871b097a)))) (q (q (q (w 0xe436487b70a46 0x12fc2058321123e 0x1c5c034871b097a 0xe43e487b28d3f) (w 0x12fc2058321123e 0x1c5c034871b097a 0x1a7e01c81970d3e 0x1a3c37fc7390dfd)) (q (w 0x1c5c34f840c8d1f 0x1c5e212840a8d3f 0x182238dc5b10b31 0x1cac38047b38ae2) (w 0x190c19847018e3a 0x1ede4cf80388e3b 0x1edc0b0894b0fd1 0x2246004803909fe))) (q (q (w 0x22443f5894f0329 0xe408b80110012 0xe405180129123 0x59c1a248b38d3e) (w 0xe40e082010f56 0x243427f89088403 0x2a445947ab8152 0x806100869f0072)) (q (w 0x157a459c039133e 0x224410049098ae2 0x1fa427f87ea9123 0x2242486c16102be) (w 0x20fa448c2110436 0x265c413494b8b72 0x1a7c01c86c91122 0x20ac27f881e9123)))))) (q (q (q (q (q (w 0x19fc31d869b0e32 0x1edc09d8161121e 0x224434f807d0072 0x1edc48688b28f6f) (w 0x11bc30447b78072 0x2324128886f1167 0x443db823b03ae 0x9643648321001a)) (q (w 0xcfc0ea82d88643 0x18c11f823b02ce 0x267434f423f837e 0x120c0ca47b78072) (w 0xe403080650992 0x4ec38c486f8d3e 0x18ec3b7869b11ae 0x243c4e5867f0622))) (q (q (w 0x21bc3db87c10f92 0xc843d5823f0402 0xe436482591122 0x1b52100c69f00fa) (w 0xc8635c823f8e62 0x1a7c01c82010f99 0x80639886cc8073 0x18ee1be83c50d72)) (q (w 0x147c34dc4dd11f1 0x10a428b469f8a36 0x2a405689688d93 0x18448381610d9b) (w 0x22aa36ac199032a 0x183c43447198152 0x1ede13e85aa8f57 0x1d923e6c5b91009)))) (q (q (q (w 0xa34434c7df0516 0x2134434486f84b2 0x2246307897c90d3 0x1be2455c5730b55) (w 0x108c48946f98e56 0x23e603084088e57 0xe2a26fc4df0715 0xe44202490788d2)) (q (w 0x244e0548948921b 0xafa4a4c1610335 0x119428d42bf83aa 0x15042ae85a8929f) (w 0x1bb428b455d84c6 0xf2423c83fd0722 0x102c24b872a8ddb 0xe440086ed090e))) (q (q (w 0x140c0cc87908ddb 0x1caa376c6ed0ff6 0x11fc01c840b129e 0x1562376c6ed08ee) (w 0x253e2d985b70416 0xe2a4b8c46b0715 0x16da4b9c4970936 0xeb41c549758852)) (q (w 0xdfc1c2896492fb 0x259637684031002 0x25944c8c9730a3d 0x1bb637683ff1002) (w 0xe24b2c973090d 0x11dc28d46ed8dda 0x11de01c86ed0982 0x101243fc87f0a81))))) (q (q (q (q (w 0x1034489844b0e56 0x1e4437684ff0ffa 0x265e23b87fb0a06 0x265c4b2841d0809) (w 0x11dc3fd84ff0ffa 0x25924cbc6ed1002 0xfcc400872b08ca 0x1bb420289970072)) (q (w 0x1cae23a84c08ddb 0x147a26fc4dd09bd 0x6624b2c6ed08f2 0x1fec28187910802) (w 0x25943768477132f 0xe2c26e899688ef 0x25941d5847707e6 0x11de01c86ed1002))) (q (q (w 0x157a26ec5231005 0x1bec2ae46ed93e2 0x18f431f870f0d02 0x1a3434886930c8a) (w 0x183c188854905fe 0x270a2aec28f03ce 0x21c2b7879107ae 0x19f413182670422)) (q (w 0xa3c42a870f0c8a 0x10ac2148757100a 0xe423b87af0c1e 0x103c0f382591232) (w 0x11dc23e80390a3e 0x18fe27180388c7b 0x2004322c69f0ff5 0x19f623b847d0072)))) (q (q (q (w 0x10a43ab855d1009 0x28c3ba840b0856 0x140c3c889c30226 0xe407d87af0cfa) (w 0x18f44018477090a 0x5ac035840c8abb 0x18f63d789c30142 0x15743e88477090a)) (q (w 0x1e4428186448abb 0x200401c847d0aba 0x108c488447788ee 0x1576056840c88fb) (w 0x4a322c4290809 0x275c35c467d8ede 0x2762340c37d000a 0x4a346c2c30596))) (q (q (w 0x81c19141c98392 0xe2a348c36f06da 0x2440cb4693886a 0x147c1f9851a8d3f) (w 0x1dbe06f81988d73 0x1ebe28e83b30a35 0x144a42ac46b0c05 0xf4c20249118832)) (q (w 0x265e30387e292cb 0x17b24cec4310a39 0x173443bc61110ee 0x21ee43d850e9343) (w 0x12c44e4c6e30e81 0x24840c549cb8c22 0xfe42cd49d785fa 0x159419785c88b37))))))))) (q (q (q (q (q (q (q (q (w 0x120423d847293d7 0x27be15a85b48903 0x61a4f8c5730abd 0x12841c549f9828a) (w 0x151c2dc49fd8946 0x10be2178692942b 0x16e42d982550b35 0x1a4e176833c8b37)) (q (w 0x9ea50bc4d10969 0x1a447c48e791ce 0x12cc474850e91f3 0x18dc35586d091d3) (w 0x15a2368c005078e 0x286e1e58a198b1e 0x169a50ec09d0815 0x64250fc54b082a))) (q (q (w 0x53c3c641918122 0x6843b84a218342 0x28963a086109447 0x21ea4cbc4d1132d) (w 0x132c4cb4a2789a2 0x1cdc39c8740932f 0x1ce62fd87378c22 0x17f2361c6c306f9)) (q (w 0x248c37d47418e6a 0x1f7c2a4853f0c22 0x248e32187488df7 0x169a514c611066e) (w 0x1a5a389c8710e26 0xbf43a486978d6e 0xc42024a2b8c22 0xc0c1b84a2d8812)))) (q (q (q (w 0x22364468870945f 0x1c7a44ac8950c21 0xdf42ec86c10dd2 0x28c62a4853e8e3f) (w 0x17ea35ec6bd06f9 0x1e32319c5a70c66 0x270c0878a239446 0xcda519c7a70026)) (q (w 0x51425a4a35828a 0x1b06360837c946f 0x161251cc5030c21 0x25400945858496) (w 0x53c4e18199029a 0x6bc46d878d0ea6 0xdf23d3c7a7034e 0xadc3a943218642))) (q (q (w 0x270e0d381a50fa2 0x1842372c6ef0dc9 0x22343ef49239246 0x248e49183329477) (w 0x134451c88790a21 0x18444e484b290f3 0x1474234851e8967 0x177e29c85de9393)) (q (w 0x8e216cc1c105b1 0x6fc11e4239837e 0x8ee0df823a847b 0x17720f8c1bd03e1) (w 0x70416b45dd8a72 0x166629b859885af 0x16722abc5350aad 0x14d42ac459d8a6e))))) (q (q (q (q (w 0xb560e082d48ab3 0x1b32434c35910d1 0x14e448b46cd8146 0x26de0df89b6922f) (w 0x88a0f7c53903dd 0x186c4384223836e 0x176629885d890e3 0xf121e3c375078d)) (q (w 0x6dc11243c586ea 0xb460dc82d0844b 0x160a2c3c52f0b0d 0xddc22245838a5e) (w 0x111e1bb8446888b 0xe3a110c1b70441 0x6ec292438f86e6 0x231e28088c68a4b))) (q (q (w 0x1c6a329c61d0ca5 0x140c4fc471b8a6e 0x285e27f8a1693f3 0x2202456c6211159) (w 0x277c0b548818c36 0x2446310891082d7 0x1b42458c5011161 0x6dc4ed46d186ea)) (q (w 0x277e27f8a2693b7 0x21e2474c4ff11d1 0x187c45d48798a02 0x18d631a80049177) (w 0x1231bc6370009 0x18bc002462b8c56 0x1631880048c5f 0x71a318c66b038d)))) (q (q (q (w 0x19bc0e3466b8cda 0x19be33881c68cdb 0xdf20e3c673038d 0x1afc1be46718d76) (w 0x19ce3a4861086fb 0x1962308c7450c21 0x1adc32d46598dde 0x1ade39886c48cb7)) (q (w 0x18aa33bc7310ced 0x1ccc335462b8e66 0x19c639986708cd7 0x19b2317c7230c5d) (w 0x1c8c35e466d8e46 0x1638680048d77 0xdf2337c70d0cdd 0x1ba432a437d8e1a))) (q (q (w 0x1af637486d88cab 0x1b0231ac6e90c69 0x1aac32346bf8dd2 0x18de35586368c8f) (w 0x4a0dec1bd0025 0x70c00941cd839a 0x6ce0d980128387 0x4a0dfc1bf0025)) (q (w 0x72c00941c18382 0x1aae3c580128397 0x4a360c7c90025 0x1f0400946c58f8a) (w 0x4e3a880128db3 0x76a005c00b03b5 0x440ed400f801e 0x14ac1bc85248023)))))) (q (q (q (q (q (w 0x149610288be83b7 0x1c6a0f7c46703dd 0x186446046e987ea 0x1c3630b89de8ddf) (w 0x101238dc61710f1 0x15642dc4723871a 0x1cc64e38255039e 0x2c0e04733929e)) (q (w 0xe844434745801e 0x153c2a888868e93 0x1e2e033823a8ea3 0x16aa3e0c8730d59) (w 0x18d434547c5912a 0x21e62ca894e8f93 0xf6a45fc1890f19 0x2306205840500ca))) (q (q (w 0x16cc2dc8255138d 0x27c4381861093bf 0x18e2513c7dd0fbe 0x13d44ce4a3986a6) (w 0x28fe031823a947b 0x25a2520c7c106cd 0x290e00780110016 0xdbc18e831b0562)) (q (w 0x1f12522c7db06da 0x19940c347c58ae6 0x9f41b74a478e8e 0x292e278838a9493) (w 0x1ad41b14a4d8fb6 0x29463e08362949f 0x181a3dbc5710f6d 0x61c3c64a5388ce)))) (q (q (q (w 0x295e128859c94ab 0x146a52cc5690ade 0xbc0de4a4d949a 0xe2c24b8a4c94b7) (w 0x1afc3844a4d8fb6 0x66252ec24d0b06 0x261c4f84a5f812a 0x261e2e6852310e2)) (q (w 0x12fc47c8a2d12d1 0x27fc08a896894c3 0x299624b851a94c7 0x299e2c0857f110d) (w 0x2962534c8950b4d 0xfe44a74a5987a6 0x29b6160833e94d7 0x161a537c3f50c11))) (q (q (w 0x29c62b2855f048e 0x111a521c7db1485 0x132c3044a738642 0x13e427d838a94eb) (w 0x1f4227dc60909f3 0x16b43d3827d06de 0x1c2e31c870a94ef 0x17aa42ac46910a9)) (q (w 0x29e62aa85ad03f2 0x17ea53dc5490bd5 0x1e9c3b84a7d8ae6 0x29143e84a7f835a) (w 0x29163b887a78f4e 0x17ec2ff824d0b05 0x160e38385829503 0x290a541c2b706dd))))) (q (q (q (q (w 0x16ca542c31d0636 0x16d2543c3af0756 0x136a1dac5b7076a 0x111226dc6bb0dce) (w 0x1b9e2e285c301b2 0x288a544c2b706e1 0x288e5198119022a 0x28ce07d811314a9)) (q (w 0x169c2d683eb0b09 0x162430445858a92 0x156c2c287df14ab 0x1f8c26587d30fb2) (w 0xfac1f0855e9517 0x1afc3848a80951b 0x2a3e3d385109503 0x121a548c3210dcd))) (q (q (w 0x18244948a8714c6 0x12e43044a638fb6 0x15a41e783d914c6 0x29f225cc5891232) (w 0x57419f4a638b9a 0xecc1dc88cc94fb 0x8dc0ac83409527 0x2a5e3568366952b)) (q (w 0x2a6608a810f12d1 0x1cf254dc42f0a39 0x17942ff4a9d8696 0xc5c14b8360953f) (w 0x17fc2eb85d514ce 0x15fc2d343618c02 0x17565328a9a8aff 0x131a532c7370bfd)))) (q (q (q (w 0x16543044aa18782 0x2a964d188769547 0x26aa553c27d0db9 0xfe452b49ab89d6) (w 0x88a52bc5690ade 0x1d4a33cc66d0cf2 0x288c3b880910356 0x1e340ca88db032e)) (q (w 0x1906320874691b7 0xf042e185f30abd 0x54c26284c7087e 0x10fc1e086ec9553) (w 0x15a2376c4c5098e 0x19c11c4aab8b16 0x164e2b4856f0b26 0x214623483f310a1))) (q (q (w 0x1822556c58b0b65 0xd2c1b14aaf8b22 0xf3e1e78a189563 0xcf41a080e505b1) (w 0x18c433b82209433 0x1d0c4c985c29567 0x2ade2a38542956b 0x293215cc24f0571)) (q (w 0x29d2526c381070a 0x2aee2af8ab98ae2 0x2ab255ec40f0b71 0xfcc1c54aad885e) (w 0x2b062cb8604957f 0x1c8a561c0d10c69 0x2740cb4ac58782 0x2745118198958f))))))) (q (q (q (q (q (q (w 0x1e3446d87531442 0x2b1a46dc1a10356 0x1e343a98a2182a6 0x18ea511c1a10356) (w 0x1b3445f463b80ae 0xf2c1c548bf80fa 0x2b2e12882389593 0xa6e14d866b0d0d)) (q (w 0x1a1e04c809312d1 0x80649b8201078d 0x223a1e3c5910c09 0x22fa2c8c46f08ce) (w 0xb142e24acd8276 0x43436645d38ba6 0xe2c2c786088d9b 0x2b460318408959f))) (q (q (w 0x2b32555c3cb1555 0xf4c44784c7089a 0x29860738a60959b 0x2b4e1e9888f098e) (w 0xe3a56ac0f101d5 0x150433880250d8e 0x152420a84110b9e 0x1f643ef86fb1476)) (q (w 0x2b5e3a186f90fa6 0x2b6636384110ce1 0x15dc2d482430ac1 0x150435f81f7038e) (w 0x10442e785d10bde 0x1f7c51d8549082a 0x148c3d287d30fb2 0x1be443987250e1e)))) (q (q (q (w 0x2b6e51286ff0e86 0xe3a56ec6710d8d 0x1f4256cc51115b2 0x1c9453f85ef1406) (w 0x1f7c2a4887310f6 0x21ec46d8a4495bf 0x2b7e3eb8a4595be 0x17ac171830f14cd)) (q (w 0x2b862e685ff0bf6 0x278e181836d13c5 0xc7418d83c71485 0xa5c31c43c786da) (w 0x1f441b38a438526 0x144420886c3078e 0xf1e3d287d30fb2 0xf1a53bc50b14ed))) (q (q (w 0x278c2f585cb0ba2 0x1cd457087e314ee 0x1ab4375870f0e4a 0x1e943e987d910e6) (w 0x124c3b8848b091e 0x2a3a1e3c7df0a92 0x1cd42fd8a8107d2 0x167c3e987d90dd6)) (q (w 0xe441fe894e93c7 0x173443989e29503 0x272a4f1c7e30ab6 0x2a645408487087e) (w 0x15a43ea83c107ae 0x12244f185890972 0x124c3b8848b091e 0x1f5c3f08adf078e))))) (q (q (q (q (w 0x2b621e3c7db0a4e 0x15242a0802514ee 0x1f4c3ec87df0df6 0x21cc38786eb0a46) (w 0x122c24787430df2 0x12e652284930ee2 0x149e2a881e30a81 0x272e2a082f50bd5)) (q (w 0x16cc2b889d30ac1 0x151c3d38511081e 0xb0416687cf1396 0x1bfc39286eb0b8a) (w 0x12e42498771144a 0x1d0c4c98a450df2 0x1d4a3d3c52310e6 0x1034216807d0166))) (q (q (w 0xf7c1f28243080a 0xec2af85610782 0x19c433586470afa 0x941c786c70d96) (w 0x178429f8541071a 0x12e429387a70ba2 0x2914247848b0926 0x289432686f90dfe)) (q (w 0x1f7429188730e86 0x1e943e987d9078e 0xdb201dc7e10fae 0xfbc48340b3950a) (w 0x4ec0b488be878f 0xdbc157893e87cb 0x1f420444b986da 0x191e1eb84088afb)))) (q (q (q (w 0xe4c326c68712d2 0x19ae34384270816 0xe2c3d3c3cb10bd 0x19ae3ed866b0d0e) (w 0x217e2a08025071d 0x101249fc3f10b65 0x107c25349698796 0x272e212890c894f)) (q (w 0x162454988550715 0x278e1c888c090ab 0x277a398c3f10e61 0x1cc44a7493f927e) (w 0x158450f863a8e63 0x184451386ff0e2a 0x1f4c3ec8523144a 0x18ee3ee87df0ae6))) (q (q (w 0xf2429f854713bd 0x289e2058409071a 0x57448c859314b1 0x164e31d83d3098e) (w 0x1f5426c84d70996 0x1f5c01d87e309a2 0x10944d74a458fc2 0x1f6c569888f083e)) (q (w 0xec26887d50996 0xe8c19049af8fae 0x144c2e685e90dce 0x289437587250f76) (w 0x1f4c3ec852310e6 0xec26884d909ae 0xc863ee87e30fae 0x1eec2e6848f1521)))))) (q (q (q (q (q (w 0x1f641908523144a 0x134426c84d70fa6 0x1f743f187d70076 0x1f8c3f08a45135e) (w 0x1bfc3dd8aa88643 0xf4c3ee8523144a 0x1f542658153098e 0x26be3eb803b09a2)) (q (w 0x1936326868711a1 0x1dc4468c0ef02f1 0x1f404e878d118e 0x172c23c8472948b) (w 0xe2c22580f31476 0x102420583cb0722 0x132c3ed864d148a 0x103c3a386650076))) (q (q (w 0x1bac48887530a26 0x11ce3eb87df10e6 0x2b5a51dcadb0fad 0x13c25b83370b82) (w 0x6c20486370782 0x1e340c489f900fa 0x5540a6813b0f9e 0x1f7432684730196)) (q (w 0x10543a986c31476 0x23ac2898911081e 0x289437586650dca 0x1f643ef88730e8e) (w 0x133426787a50fa6 0x29d2239c7d70076 0x165453a464d8b12 0x53407547a59182)))) (q (q (q (w 0x172c16080af0902 0x1724006844b01e6 0x2c420488bf0b86 0x106c1e084ad0956) (w 0x1654369855f0716 0xe8c2d986710ae2 0xe441cb853f0a8e 0x144c20787a5071a)) (q (w 0x199437f87bb0df2 0x1d1c51287430dd6 0x19343ee852310e6 0x1f643ed84730b3e) (w 0x1f8426684cf0fa6 0x132c19087d70faa 0x123c2c2441b8076 0x1f7c439870f0a0e))) (q (q (w 0x1f4c3ec855b0c9a 0x1f5c3ea84cd0be2 0x148c37d44738076 0x942a485408903) (w 0xe7449b86b7071e 0x1f4c3ec87df0902 0x1f5c01d84cd099e 0x12063a186f90a46)) (q (w 0x12b651984ad1575 0x12b42438467132d 0x10941c584930ee2 0x1f543ed87a5083e) (w 0x12b63ee85230912 0x170c255c4ab14e1 0xe9c35f87090bc2 0x167c256838d0a7e))))) (q (q (q (q (w 0x1bfc3dd86f90902 0x1d1c51287430cca 0x106c23987dd0a46 0xc842f887d30fb2) (w 0x1f543f084cd099e 0x1e3220dc7d70076 0x4ec45f818902c2 0x16cc3ef447380fa)) (q (w 0xe3429f85470b42 0x157c207840b0ae2 0x1bfc37c851308e6 0x28943a186eb0cca) (w 0x1f7429188730e8e 0x1304262888f0782 0x106c01d84cb0fae 0x103c53044738fc2))) (q (q (w 0x1bfc3dd85130dda 0x148c4398a250dd6 0x22641f244818fba 0x11fc3788239081a) (w 0x131c2b7851313a2 0x2b4c1e98aaf081e 0x106c01d84cb0fae 0x120423989190642)) (q (w 0xec26587d708e6 0xf963f0841b0642 0x2814545865f1599 0x16441c5866b0732) (w 0x15a407385890c0e 0x223c1e983cf098e 0x106c2f884cb0fb6 0x1f5c28389190642)))) (q (q (q (w 0xc8601d83e508b2 0x1b9c2f0885f0a7d 0x123c49b86b7047e 0x1be454687d30fb2) (w 0x28943a186ff0f76 0x1f5c19087dd0a46 0x11643f0841b094a 0x1662190c03b07ca)) (q (w 0x16941b343e5870a 0x219435685130bde 0x1d1c3a1887311c2 0x18a436681948837) (w 0x1dc40d2878d02a6 0x55c55044739446 0x289c2b886870abe 0x270c37c86ff0b6e))) (q (q (w 0x148c3c68743144a 0x2b4c3ee863b135e 0x1f8426c84d70996 0x13443ea84730ea6) (w 0x1f5c190803b0fc6 0x120421685928903 0xc8426584730ea6 0x13443ea84d909ae)) (q (w 0x1f843eb803b0fc6 0x64e0a6819288e7 0x1f443b889050165 0xec2658a7f11b6) (w 0xee3eb832108e6 0x4c2059c5490b59 0x11f428e4321821e 0x11ce3ed803b149a)))))))) (q (q (q (q (q (q (q (w 0x1f6c526847d1321 0xee01d847309ea 0x2b3a239c44f090d 0x240c28e44819206) (w 0x16461d688c0895b 0xdfc1d68a931181 0x170e30e87d68b27 0x18ee01d86130fc5)) (q (w 0x1f7a326c10313ad 0x25ca32fc03b0c36 0x19ae3ed83b910f2 0x19ac2d9859512e5) (w 0xec2e1851f0fb6 0x10ba2cac65f0c76 0x13bc28d87db092e 0x18ec32f8595085e))) (q (q (w 0xee01d85c30fb6 0xcd22cac49b1205 0x95430245c38c86 0x197e04e81988c77) (w 0xd12335c92d0bd5 0x155453346718466 0x8dc1a245538aa6 0x4f40a086368aab)) (q (w 0xc541a883628d9b 0x9fc14286308da7 0x4fc0a186348ddb 0x1d4e27a8a4a8df7) (w 0xd8a3d2c3e90b0d 0x71a189c3470626 0x21823e7c27f050a 0x16c420547d18796)))) (q (q (q (w 0x1f7627786088fb3 0x9d23f1c15d0681 0x25c13c485f8556 0x22fe156827690c3) (w 0x11f246dc2330681 0x24642b74997892e 0x239c0f8827a935f 0x131c07384c09387)) (q (w 0x28162c5897293af 0x102a511c151032d 0x10ac28e4a27815a 0x28ee18e83709467) (w 0xc6c1b64a458566 0x2936157836e9497 0x102420583ef12f9 0x29860aa817892fb))) (q (q (w 0x5f2538c09f04f1 0x182206dc17b01b6 0x8140f84a7784aa 0x2a062f085fa94ff) (w 0x2a161a080e50679 0x102a545c1dd04f5 0x1312547c3970132 0xb342e249299252)) (q (w 0x2a4e17682d89523 0x702367c66d0d9d 0x25da54cc0e1005a 0x2312550c1cf0542) (w 0x2522462c4051396 0x3840e04949822e 0x131c2328abe9553 0x73c11e4aaf8992))))) (q (q (q (q (w 0x19c4ee89c303e2 0x15ec2fe4abb9386 0x2b3612289d8957f 0x9ea567c2310681) (w 0x270a569c1bf037a 0x1eaa56bc40900d6 0x2b2c2b447ab8352 0x45c33e4acb8ade)) (q (w 0x2b6e1c6854495b3 0x103420483ab155d 0x2b7e0b28196955f 0x7a60f481e113b1) (w 0x18c2570c28f0ea9 0x2b741c74ae38cee 0xfcc21e4add86e6 0x2b9620684090722))) (q (q (w 0x98a2e3c7bb0b8d 0xb3417d4ae78d0a 0xde429589d895d3 0x2bb6158836a95d7) (w 0x1722577c7270bd5 0x1bfc3dd85651316 0x2bc620c88449317 0x102a38bc3930e2d)) (q (w 0x2bce21289df075e 0xe042728a531251 0x294e03e819a9253 0x2bd6161834d0661) (w 0x147c57bc4f108f9 0x2bee29185c495f3 0x2bf62b583f10add 0x1ff43c881a50ead)))) (q (q (q (w 0x2c060a8819495ff 0x19ca581c58d0ad5 0x2c161a5871d8e3a 0x88611086350cf5) (w 0x2c1e3b382a9100d 0x20e4007800b0d81 0xa8c14e800a9613 0x2c0df82749617)) (q (w 0x3c00581bd001e 0x3c00588f4961b 0x29c0cc4b0f8fde 0xbc0f84b118222) (w 0x89c589c27704ea 0x9d40308a5a962b 0x445874a5b84ee 0x2c5e5428a5a961f))) (q (q (w 0xd02586c0111619 0x11942274b17962e 0x3c35544bb8976 0x1e6c008879b0016) (w 0x3c00888f09633 0x23c258dc8010016 0xfd44e34b1d814e 0x2c7258fc5b50b72)) (q (w 0x22cc2ef4b1d8142 0x2c8602181309167 0xcf2550c5971541 0x22cc2ee4b2385d2) (w 0x75c2c689768bbb 0x14741fb817c8b1b 0x57c4cf48b389ea 0x464053819a933f)))))) (q (q (q (q (q (w 0x2c9e0568948964b 0x2ca63b485cd0ecd 0xcfa595c0630681 0x2a6649881971532) (w 0x1662596c0a71151 0x18141198b2f87f2 0x2cc61788b230c0e 0x15ba599cb2306d9)) (q (w 0x260c1b64b358466 0x2cbc30349838c0e 0x2cde1788b2f8c0a 0x2182598cb3106d9) (w 0x10dc1c5486183da 0xcc13c44318862 0x8ac5814b39805a 0xb8c1f387489677))) (q (q (w 0x17ec2d3824903f2 0x1d2630a85a90bfa 0xf6459ec15b098d 0x24c04c86aa967f) (w 0x9e4031823c9683 0x2d162a485a89687 0x11c0984b47851a 0x1ade35b86309693)) (q (w 0x15825a5c5890c09 0x10e41c54b4d8dfe 0x18542b98a688873 0x2d3e10d856094d3) (w 0x10225a8c4d10f29 0x18744164b5387a6 0x222c3084b558c26 0x124c3b5488b8a46)))) (q (q (q (w 0x2d66031827496af 0xe1427785990c19 0x2d761db804896b7 0x9e256bc0a515ad) (w 0x27f44714b5996b2 0xac458c4b5f86fe 0xdfc5794b61856a 0xdfc1ed885295e7)) (q (w 0xd041188aa896c7 0xec40244b65867e 0x1d340d7879696cf 0x138c23148b7916e) (w 0x265e4cb851c88c7 0x2da621784310579 0x12ea374c2550dd1 0x27c34344bb81ce))) (q (q (w 0x22de45b8afe8d0f 0x2d0257fc03703e1 0x140c51b4b41813a 0x22ae30a88aa946f) (w 0x1a8a3a2c0110e89 0x44452f46a38c26 0x2a860eb8aa096d7 0x164a457c503115d)) (q (w 0x184c36943b38766 0x1b4e0dd8aea8b27 0x29ca575c61b168d 0xdd41004a7386ee) (w 0x2b5e0038ad68403 0x8824bec46912f9 0xe244944221836e 0x2cc60ea8b309253))))) (q (q (q (q (w 0x22322c6c1cf0b19 0x184c4d0488d8c36 0x18ce30a86329343 0x299a53cc61b14f1) (w 0x14b42a94a678a5e 0x7a60da81e88aa7 0x287a3a8c52d0ea1 0x186c5314a1f8c42)) (q (w 0x2d1e428897c94c7 0x2c1254ec6191539 0x186c2c24b058c32 0x2db612885988b0b) (w 0x23e317864b011d 0x192e03484bd07b5 0x662587c7ef161d 0x19c4e14b6f8066))) (q (q (w 0x2dce291854096e3 0x8f25bac3d3155d 0x2dde2b3806b04a2 0x9e24e3c37f138d) (w 0x16d25bcc07d03ba 0x15625bdc5350a6e 0x53c0cb49c7938e 0x8e25bfc0a116fb)) (q (w 0x8e62b5856900d6 0x6625c0c0a90e2d 0x2943554b838136 0x2ac3884b858156) (w 0x15ac57e859c970f 0x2e260088ad28b3b 0xa741518b0b001e 0x2e2e23c84049617)))) (q (q (q (w 0x102a4bbcb7b12ed 0x2b025c6c2790a4a 0x25ca560c5970bba 0x173441e4b8f89ea) (w 0x17345844b919072 0x2c007801111de 0x440e14b939722 0x2e56299800b001e)) (q (w 0x21120dec0110379 0x1aa25cbc8470b9a 0xf244b9466f8cde 0x2e661198b168d53) (w 0x1b0a5cdc3c10ad9 0x75459b4b9d9486 0x2e7e2ee8604966f 0x7be0f784bb0c0d))) (q (q (w 0x2cbc5cf83e50bbd 0x167412a856a87cb 0x2e8e147874c9743 0x13224e3c9c7163d) (w 0x1cdc3514ba58782 0xad44ba47378c26 0x2e9e16682fc92eb 0xe25d4c77f171d)) (q (w 0xe45d48bab8a3e 0x2bde01c877f15ee 0x2e3256cc11915b1 0x4433e4ba9815a) (w 0x1dfc005877f001e 0x3c00586d8975b 0x6fa5d7c8310022 0x17125d8c0110016))))))) (q (q (q (q (q (q (w 0xb342918b4f0e02 0x2d3c34782fa8e03 0x1a3e166852303ce 0x23ca5d9c61d0c81) (w 0x2ed600780110016 0x5f40bc805b00f5 0x2ee630e887c976f 0x2eee0ce81a10eb9)) (q (w 0x2ed25dec00f0025 0x21645744bb5904a 0x209c10d81e704c6 0x2c2242cc82b0fd6) (w 0x2b9c3394b098022 0x2efe21685b895cf 0x2b325e0c6150c21 0x2f0e1338263009e))) (q (q (w 0x6525e2c21104c5 0xa341b24bc7805a 0xccc02982229793 0xb940e34bcb8662) (w 0x6fa5e6c53103ee 0x1225e7c10f022a 0x201205cc3b70172 0xaea426c86f109a)) (q (w 0x2f4606280c30412 0xdba520c30d1481 0xadc2db4bd38552 0x135c35f4bd58b12) (w 0x28e61a88a3897af 0x15fa54cca990329 0x13c112457f8822 0x136426b86c297b3)))) (q (q (q (w 0x98c5ec826697b7 0x2f5e26c8bd697b3 0x14325eec09b1445 0xc1c31c4a819502) (w 0x5445634bdf861e 0x2a660a88a9897c3 0x65a4a1c14d1285 0x1c0c2b04be38136)) (q (w 0x2f9e268851097cb 0x2b725f4c3d313ad 0x1a7a5f5c48b091e 0xf4c516469f829e) (w 0x2fbe0a0862697db 0x10222c1c66d0b05 0x2f945e0466d8ace 0x10ec2db4be58ae6))) (q (q (w 0x170e2e1867297e3 0x140628081a714a1 0x15b236ec5470db9 0x10ac28f456d8796) (w 0x146c278843094a3 0x28f44fe8bf38a3e 0x64e086819297eb 0x9ca5fbc2ab06dd)) (q (w 0x10645f34bf983ba 0x4243134be78c2a 0x2ff620e89fc97f7 0x2e725ffc25302e9) (w 0xbc53f4b9d8822 0x300e236817c9803 0x146c28e8431017e 0x301e30d8a7a980b))))) (q (q (q (q (w 0xe2a604c38d156d 0x25ee2db897b07f2 0xbea605c2b7177d 0xc02606c30f03be) (w 0x2fba607c269030a 0x30463188bef827a 0x303c1a781e503be 0x1a14514833115ea)) (q (w 0x304e33986430d2e 0x2fea60ac30f0da5 0x77c3464bfb820e 0x796109821903ca) (w 0x151238ec21b0e39 0x305e379801f03b6 0x30665fd83070c61 0x306e04580890c69))) (q (q (w 0x147260ec5890b6d 0x11a44bd4c1f8876 0x25ee5fd863088d3 0x146a610c4290b71) (w 0x22941324c239206 0xf0c0338aae914b 0x10cc21c43c38ade 0x10e610d83308867)) (q (w 0x1762612c2f10c09 0x17662f585ef08b6 0x1fea385c70b0b0d 0xb42613c8090e1a) (w 0xa2c34c47c98f92 0x18bc32e814a9853 0x18be05582788297 0x77412f82790075)))) (q (q (q (w 0x1f2232ec27d00fa 0xd9a3e4c1b901ae 0x19bc1aa4c2b852a 0x19be26885fe86ab) (w 0x226a616c3050c61 0x2ac13d4c2f83ba 0x29962688a649863 0x30ce18683110ee9)) (q (w 0x2ec261ac28d0e79 0x163c2b64bb1801e 0x163e56485688adb 0x249244ac8950b59) (w 0x20e4584492583ce 0x2af62a38abc9593 0x2c263b484d10eb5 0x1c125a8cb510f45))) (q (q (w 0x5145234c378c4e 0x17fc1f48a5c9873 0xf7c25a4a5d8bf6 0x133c51286410dc6) (w 0x30f620780c29877 0x2f6a61fc07502f5 0x445de4c419472 0xbb43a24bbd8016)) (q (w 0x139c07b81769887 0x187c1468a40988b 0x312603780c2988f 0x248a61ac6231869) (w 0x1140974c4b859a 0x6460a78190989b 0x1b12627c0f70265 0x3146007800b0022)))))) (q (q (q (q (q (w 0x1f0c4198811110d 0x9f403e80c498a7 0x28d610d8a3498ab 0x23c262bc5730c65) (w 0x93c5d84c5982b2 0x31760f38b7298b7 0x1fca62fca7b107d 0x7545974c6194f6)) (q (w 0x2e8e5d1879e98c7 0x1a1444c82670312 0x319e0d2875498cb 0x31a63f9821b107d) (w 0x31ae3fb88af0f45 0x31b60e881d50579 0x1dd2570cae10fe5 0x1daa637c1a70342))) (q (q (w 0x23b2638c1a7035a 0x23b6008800f0016 0x6843a582af1759 0x20d46284c73834a) (w 0x23b640c88ec98a3 0x2ef263acbb10679 0x124c3c34c778ec2 0x31ee249877298f3)) (q (w 0x31f615782b718a1 0x31fe0d281ab0ed5 0x31fc3a681a10e95 0x1de4268878698ff) (w 0x3e2640cb090356 0x3e60ba817b08e2 0x8e2641c2af06d1 0x31ac4104c858b12)))) (q (q (q (w 0x1fdc0a2882098d7 0x32261f984fc990f 0x21c3ad81450ea9 0x130a645c18b030e) (w 0x26844224c8d82b6 0x2c0de4c8f908e 0x21cc4df41bd801e 0x324631d8b2e937f)) (q (w 0x2ef2649c549137d 0x2ef60d287611496 0x1a7215ec2550579 0x152444a469d8a92) (w 0x1d942b98b44912b 0x2bea64ac7690ec6 0x325e422883f172e 0x15ba64cc5730e71))) (q (q (w 0x53c4974c9b837e 0x2b7e0488ade925f 0x2e2325c3ef0c95 0x2b45c24027804e) (w 0x213612c884c8173 0x2f3256cc11315b1 0xacc63e4b85836a 0x2ab61c38aac979b)) (q (w 0x228a63ec31d06d9 0x18542bf48a38c46 0x2d1630d8b448aff 0x31ba5f3c4ff17cd) (w 0x186c34e4c7398e6 0x2b060ea8ac08d3b 0x160a559c1b71565 0x6e40f245838a5e))))) (q (q (q (q (w 0x1c2e297870a83cb 0x1a32280c6250a01 0x185c532468d8372 0x2a0630e8a8094cb) (w 0x2d7a1b0c62306c1 0x185c3374b5f8706 0x30a630f8c288cdf 0x1f12520c61f1481)) (q (w 0x2dec23447c58c2a 0x13fe27f8a6488d3 0x2ec2532cb451039 0x1d1463a4c9d84a2) (w 0x327e2b9882698eb 0x1d8a650c577038d 0x328e10d8c69051e 0x146a652c69f11e5))) (q (q (w 0x147a601c4f11806 0x128454d4ca793fa 0x245c3034ca98a36 0x11f42c849178a36) (w 0x13bc270890311f6 0x271e4e389768b23 0x2d7628f8b5d0271 0x1d42655cc93191d)) (q (w 0x212c4144cad85be 0x15040128adc9097 0x31445c98a7a995f 0x32ce20c8b089963) (w 0x18223a4ca670e91 0x2d0c13a4cb59206 0x32de15183709687 0x245a65cc1dd13b9)))) (q (q (q (w 0x694488491789ee 0x32ee15983689223 0x325265ec38d1461 0x16724d9c5491366) (w 0x31c43c84c95837e 0x6ac3ab4cbf98de 0x1f940d687729983 0x33161718a669987)) (q (w 0x331e1e98a5713ad 0x182a62cc15518b1 0x24c323460b8ae2 0x332666087748c8f) (w 0x2b2a665c0ef025d 0x13b42624ccd87a6 0x33460d386aa999f 0x23c2669cc5902aa))) (q (q (w 0x34c3134cd199a2 0x1f063e0898899ab 0x200a568c06b15a1 0x30aa66bc8071116) (w 0x21e41c54c2b862e 0x33665608c8490f3 0xdfc1c383f1129d 0x21e2460c8c1080a)) (q (w 0x4d266dc385083e 0x1d2a1d6c3ad0762 0x334a66ec1af035a 0x10b43234cd382b2) (w 0x338604f88be99bf 0x338e3cd81a71001 0xcd20f4c2c703d1 0x246456548839106)))))))))) (q (q (q (w 0x208428187a29597 0x1e6c281881899cb 0x33a60568ad299cf 0x33ae40e85030f3d) (w 0x1f563ea85030f19 0x145a676c0650815 0x1e72677c0391206 0x2d62678c81b0a06)) (q (w 0x140c3d04b5983ba 0x2b144404cf3903e 0x20c45c88523130e 0x15cc38948819072) (w 0x183c418883d1722 0x126c43c47138a92 0x1cac3224879892e 0x14d449f46458072))) (q (q (w 0x14d4399472b8e62 0x10a443c473193be 0x253c1fc87308e67 0x16ca1fcc8c10722) (w 0x33ba29ac5350a6e 0xe421485350e66 0x146c5378972930f 0x3ec1818ba693bf)) (q (w 0x1c4e389883494df 0xe432285350d51 0x20d4440883c8c8b 0x220601c84890d52) (w 0x130626084750809 0x322c6451102 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(19,114910240563337),(28,1835103),(29,11677712430),(71,163421989087055435124835434502),(89,1657395039200477232),(92,96217066496030),(109,14765154444),(124,810732605523771532),(165,222849156487367540645478612998),(181,96218677174414),(200,87421241925771),(201,87421443268750),(217,80273610948643),(222,1026919682631073959),(223,94018043199622),(224,98416089710726),(225,124804368777350),(227,14905419600110310195234),(228,92918531571846),(229,95117554827398),(230,99515601338502),(237,194621209395299),(242,30225580726323877744304167),(244,19109680843794449563323722176403750922),(247,139102382350491),(248,11275657350),(256,32040223946946570214768650),(272,163425616307353245215308726278),(273,10994736874783114616842),(274,10994736881380184383498),(284,8707921672960638042284),(285,1053937981860438154),(286,1053944578930204810),(287,3187027),(333,2271877479334687806636249575604240),(348,7084346957107501006992),(350,8855504605810728960144),(351,8855301946026721869968),(360,11289920815357093109778),(362,102266997989522),(363,12483723443),(364,12081062034),(377,8633913992245169840270),(393,96718788228419618550841369),(400,972861642084868232),(402,12416557208),(426,307039355139028688265558687778),(432,517282369375238866231122870084985850134562),(446,14794739153262386675778),(455,179225227747334),(470,7416487435122425118868),(473,1139543211507392713),(474,132506990485680),(481,8670996659618042167435),(482,1486237360156401674),(483,1026942225639629000),(487,1139539913509396685),(498,1139542662825017516),(508,76171219020332837973475536),(525,316946805790553200695861248032),(535,1085492869623087313),(536,1026944424327389329),(537,1085492868750647441),(540,11585037196439035723823),(546,1522266157712302098),(547,1522279351851835410),(561,125359426855066),(564,1085489020795486384),(569,8043753310218397859986),(571,12885680192),(574,125359426797777),(576,9335110972568891982024),(595,132506453704913),(596,1135036314016243866),(597,60487216347533177735584843610320429132),(598,1139536065151500488),(601,4722789871818260496410),(604,869297542688546940),(605,14832787611),(608,990912329109078218),(621,307039356319764441765379637314),(622,1053947873639292992),(623,1026944424931451080),(636,139103523545288),(637,139104060473544),(639,563013731606028348),(640,436884902009831455),(658,15637995687),(659,24025776169),(666,16175112400),(681,309519165997612314212440637474),(682,1058448728715903115),(683,16108036264),(684,15638003880),(686,111063963394207),(694,139103993176234),(702,13960298511),(703,13577366650333038387277),(705,277331515939561726010775109666),(706,61147003104703472063191119724500549698),(707,13429788193594314162220),(710,132506923172013),(711,8707921674062834335944),(712,9335106468969264685260),(713,1441220604597805088),(714,1139536065151607001),(716,1080994218401956012),(717,76171219020335037466517712),(718,9298240006267967209642),(737,4722789854223926640666),(739,1878064824006098994),(745,1666400589322141749),(746,132506453811420),(748,931043344366755119139970809908),(750,16443605172),(751,16443408564),(773,139104597278829),(776,28455207006),(787,14351864145614343323654),(788,14698143886),(789,14499438098204019736582),(790,837748149664858128),(791,96768768655495),(792,14315123789751604543522),(793,37783212016548400826384464),(794,14942159955973048975366),(795,15089733908562725388294),(796,15089887040847405711394),(797,139104596926637),(798,7305775440535376552000),(799,14832853087),(800,4722803383716721328160),(801,3547451),(802,76170960702860463185723487),(803,129206576095371),(805,128657693171867),(806,28411823021477616710524942),(809,206715971444761),(810,3318039),(812,3514649),(813,3547417),(814,51680335159311),(815,10671538321),(818,3514655),(819,4722789838828884639758),(821,113647292049881669286297696),(822,1067482318263115918),(823,14020088509750865256508),(824,1058448728716075162),(825,28992077918),(826,120960977158283),(827,3186987),(828,2150183021712667094620374800023562),(830,684627416971264024),(832,2028448957264014187361744988487686),(833,20335034462),(834,3547439),(835,80274080784430),(836,3186995),(838,247607957310045204831870730246),(839,4243237584540784853039),(840,12953485464),(841,134702725243050),(843,3547447),(844,1441222253865205792),(845,1026944424931451089),(846,1657386791789256721),(847,10671497355),(849,1711436585595797564),(852,1026944424797216971),(853,711649014735487006),(857,11142315338119445266446),(858,3547457),(859,12064621012759039246370),(860,15101264077),(861,14647165200672710262850),(862,3318099),(863,14942313105852063088706),(864,80273610948722),(865,15052993570294320398402),(866,1080944184179867760),(868,132506252443864),(870,123615100291544634567647238),(871,12212194965348715659298),(872,32039338462675541940060166),(873,29922832695026112912244742),(874,87421241475118),(876,1053922586415644778),(878,132502963200105),(880,3383643),(881,3416411),(882,3514715),(883,111838108835827811588194388),(884,130307833077937),(886,117269494144196338226946082),(887,11806479192865622130736),(890,3383655),(892,3449191),(893,122407096840658888262115334),(894,86871619608606),(895,3416427),(896,4280162598438572613679),(897,3481963),(901,307042983687456028022492430370),(902,563003285842886688),(904,114359343890567),(905,76171182126845231853404240),(906,3481969),(907,132504641192071),(908,10671562887),(909,4612122917624390877215),(910,38689574254271261716135983),(911,2515308503280075497729613917339700),(913,13960298567),(915,3121529),(916,3383667),(917,9298244509316631060680),(920,9298244509316631068872),(921,1139543212178546905),(923,563013181648896060),(924,4722929496601989464156),(926,4722789856972772868128),(927,1085495067169652879),(928,15200693646216236204092),(929,28186771550),(930,1026919683100868776),(931,28723642462),(932,2329668603827925542803029412029136331589442111276283396130),(936,31737402160198258094604322),(937,125359426871496),(951,87421577486478),(965,1053937981860438171),(978,13429788193594314203180),(979,129206374768782),(981,96718234961208694821560337),(983,15101296841),(985,16980344941),(987,13577871088677286715472),(989,3416435),(990,125903880405126),(992,38689094508318756245340177),(994,4612194984015461744688),(996,282270278373146871828672757766),(998,8560226104488653357120),(999,122105197422654854925770786),(1000,129206375014545),(1002,981880386882363438),(1004,1085497815613186190),(1006,139104060448981),(1009,14698373290),(1061,8855446057364291846193),(1062,1080969473349263407),(1063,24025825315),(1064,125359158403281),(1065,13557637262),(1066,9335137998015148269772),(1067,3383583),(1068,70730425426523139606970415),(1069,196820165247014),(1070,1080987066072694873),(1071,1085473624813813926),(1072,792729753027223687),(1073,12550815771),(1074,3449209),(1075,3088705),(1076,1080959577744744497),(1077,8264979067335235330075),(1078,125358889861273),(1079,1080943079768596527),(1080,206715971575896),(1081,27717009502),(1082,3088695),(1083,576524530286788664),(1084,9335137994166656245968),(1085,4722803383716721393696),(1086,4722803383716452892704),(1087,207264921960486),(1089,1445688469694529562),(1090,8855148803293056737310),(1091,2028448957264014187371642338213922),(1092,3481959),(1093,4722884455656973713446),(1094,63779258482776),(1095,129207382008018),(1096,1693415588674338872),(1097,76171219020309195453202601),(1098,576522881019281456),(1099,125358554357905),(1100,3547423),(1101,1058448728514674830),(1102,2515288693821595256373964144181282),(1103,166029477404714),(1104,12550619179),(1105,11806425149669892284448),(1106,1292559484488859662),(1107,13959807047),(1108,10671472775),(1109,13577366650333239574576),(1110,106389641527148872540037137),(1111,10551947470165694996494),(1112,86441775180659589822799886),(1113,15101173908),(1114,11142315338119512449038),(1115,1008911880251637793),(1116,111225898279984445247660080),(1117,1020096748104649192440517230624),(1118,170428664791078),(1119,1085463728873414798),(1120,1085496167688175814),(1121,1711436585125765173),(1122,1085492868750590150),(1123,1288082821822488590),(1124,139104596893867),(1125,8154325639884241059904),(1126,1139543212648366288),(1127,1139543212648317130),(1128,120956615073939),(1129,123709018415257),(1130,16175079640),(1131,10671571097),(1132,10671562894),(1133,129205167055002),(1134,11745353882),(1135,76168193357941247314985006),(1136,3514721),(1137,132506252411081),(1138,3449143),(1139,96218677321870),(1140,316941969902793790644325449754),(1141,3416379),(1142,981883686357368922),(1143,1134987379708313724),(1144,864771402066083904),(1145,1008886590141939808),(1146,837749804301860922),(1147,837756952268292154),(1148,13959913611),(1149,139103523578072),(1150,196819158614063),(1151,15101296793),(1152,139103523578009),(1153,1139536065151606984),(1154,139102986444973),(1155,1026942225639637192),(1156,1630433364417462346),(1157,3481903),(1158,13960298697),(1159,166029410254862),(1160,106389641527148872540086289),(1161,864778549428609088),(1162,7822338331537795268742),(1163,16980385972),(1164,227),(1165,2629943),(1166,170428060786710),(1167,16980418780),(1168,2547999),(1169,4722789854223926706202),(1170,576512432571539470),(1171,12953444525),(1172,139102919499930),(1173,3416445),(1174,123158187999289),(1175,1302667),(1176,12550660235),(1177,1008912431483453486),(1178,96768768688287),(1179,14315123807345938333762),(1180,9334921798841869369497),(1181,2072805),(1182,1135006073687965820),(1183,9298244509318241714379),(1184,96217939001483),(1185,10671562899),(1186,120410080493710),(1187,869297544769192109),(1188,120407194755214),(1189,8634121175970641477738),(1190,1058448728581857446),(1191,1085497267870892232),(1192,1062978718233223343),(1193,96217939001494),(1194,132504104665263),(1195,129207314407559),(1196,14698143891),(1197,13960290446),(1198,15033958529),(1199,16174817453),(1200,7674737343057508827270),(1201,8412728724089906725062),(1202,129207314809030),(1203,120960977617035),(1204,129206576586950),(1205,1053929181941620766),(1206,1873523286328262670),(1207,1053965465825337440),(1208,1103507267595632840),(1209,125359426838732),(1210,1085497267669442729),(1211,132506990280872),(1212,16107962497),(1213,2028404384168011861222356397776906),(1214,1026942225639669902),(1215,1080987070167130256),(1216,12953526441),(1217,139102986444952),(1218,3383659),(1219,139104395788383),(1220,96718788228417968880746513),(1221,1032508187134746197703323435050),(1222,118760544583763),(1223,118757322809415),(1224,125359426765004),(1225,3449203),(1226,129207784661162),(1227,125359426863321),(1228,1053962172860842122),(1229,792727552393306248),(1230,123709823754385),(1231,12550660243),(1232,563013181648863288),(1233,16980344949),(1234,128655746220089),(1235,1666400589322010674),(1236,13557153927),(1237,125359158419656),(1238,1134993975368638494),(1239,15772237994),(1240,12953518129),(1241,7464550728467797449364106854015024),(1242,14698143897),(1243,1053944579265749130),(1244,1139543212648317098),(1245,1302675),(1246,65289669010057027776749704),(1247,576517933217022008),(1248,94569476907158),(1249,96218677100678),(1250,13288718417),(1251,9298244509314483323048),(1252,15101239504),(1253,16174891209),(1254,102816753819802),(1255,10671538311),(1256,129207784136843),(1257,12550815787),(1258,13872528067409711112248),(1259,120960977551507),(1260,2028404384168011861222355525255174),(1261,2170465435547780508135207559380998),(1262,8633913992245169733770),(1263,1139536065151598801),(1264,129207314825370),(1265,1053962173532438729),(1266,129207314727054),(1267,129207784259693),(1268,8264857500385557954656),(1269,7505387856700126030729720984199195),(1270,1139544862318485724),(1271,1085497268139204777),(1272,13356005721448725102666),(1273,1058448728581857422),(1274,1008908578830680115),(1275,105563719933982),(1276,10551947470165694996502),(1277,1360165705768886314),(1278,1026944424662892697),(1279,8412661165696778182803),(1280,1666395090623021115),(1281,1581113),(1282,8892398125847609614553),(1283,9335079442422691348680),(1284,120410080764051),(1285,9335079442422691348622),(1286,139102986346675),(1287,131957099675753),(1288,120960977617083),(1289,16979501149),(1290,132505111232617),(1291,12765709902292852490266),(1292,12550832298),(1293,139103993348301),(1294,114362498146449),(1295,1657386792527863881),(1296,14698143889),(1297,12550660238),(1298,27918336094),(1299,114362498277535),(1300,4722789853673566847002),(1301,576512433108434966),(1302,13960298631),(1303,12953452601),(1304,196820165476422),(1305,15101296785),(1306,94904624852840169098043423),(1307,12765561280205473407007),(1308,123617277192009961460531234),(1309,106114684625049),(1310,15101173905),(1311,1053937981860438159),(1312,51681408974880),(1313,123616834470152191827386402),(1314,106114214731921),(1315,4722789838828884672534),(1316,1581105),(1317,12953493657),(1318,12953428113),(1319,15975456864322930016288),(1320,15101264017),(1321,87421510402063),(1322,139104396075228),(1323,9298240006267967611082),(1324,9298240006267967594700),(1325,792729753094414482),(1326,4237315833064222388369022851401518292576829506),(1327,87421241925767),(1328,120958829625491),(1329,14020088509202183315548),(1330,13577884622014814830640),(1331,2535581007851665260734022372622370),(1332,4612194984016132948048),(1333,8892357585753039544520),(1334,12550619187),(1335,1396217599444803643),(1336,96768768655505),(1337,34458075586179676921987090),(1338,16980475997),(1339,139102986313901),(1340,13873608931871713525801),(1341,1693423836421038136),(1342,14698373298),(1343,15637733510),(1344,7708187196958208501421860941693008),(1345,16174817425),(1346,12550750355),(1347,132506990485703),(1348,132504104665233),(1349,96218677100583),(1350,1630361895557636173),(1351,13959831687),(1352,1666395641519816763),(1353,16443138194),(1354,15772115083),(1355,15200693613226860347424),(1356,1532063),(1357,1085492869623152852),(1358,4612109392530448449568),(1359,114852675792873178171670585),(1360,139104395583661),(1361,139104395952333),(1362,9335043363590107758648),(1363,132506721296433),(1364,98416425255046),(1365,132506923581645),(1366,8892389116998885998797),(1367,1026941125120966798),(1368,96718788498638895130804256),(1369,247605539200129040543652315146),(1370,4722888963654916227154),(1371,196828218310694),(1372,16979435613),(1373,8633913992244431536262),(1374,132502963167313),(1375,114852675792886373519163437),(1376,16980517037),(1377,122406174359336165880971270),(1379,10671571089),(1380,98967590600818),(1381,1058456975590146186),(1382,16616688737389691836617105506075492358),(1383,102816082509963),(1384,13960044683),(1385,788210208669253766),(1386,64383048328715367900954771),(1387,13960077451),(1388,87421308977176),(1389,196825936838694),(1390,3689727158896883720198),(1391,120407194738827),(1392,8855274904080005603375),(1393,11031603344631304355874),(1394,8855446083206707806350),(1395,4722789847626051567654),(1396,1396179110363332646),(1397,1657386792527601711),(1398,132504104665261),(1399,1715941834557816888),(1400,1080926589241925649),(1401,1135039612953632910),(1402,1414199006430928938),(1403,121506236194840),(1404,125359426871512),(1405,1666395641519890482),(1406,129207784546474),(1407,13356040359),(1408,12550660246),(1409,1085496717980573866),(1410,4612109392530448465962),(1411,797233348962942992),(1412,9298140877039728304144),(1413,8412584591307564245134),(1414,8412526042313250930856),(1415,837768498281513018),(1416,96217938993287),(1417,96768768688296),(1418,842269899086995624),(1419,102816149790890),(1420,810742502202261534),(1421,864790096045736000),(1422,7084337941660231131200),(1423,9298244509318241452204),(1424,7969898747490334834823),(1425,102816753819818),(1426,96217939001479),(1427,120408268595347),(1428,138548129734672),(1429,102814673133707),(1430,11745353863),(1431,1139544862251368620),(1432,9335133471323024957615),(1433,106115422920874),(1434,1058470170803527855),(1435,1139542662825058485),(1436,96768768532615),(1437,1085496717980590253),(1438,120960977551499),(1439,129207382007947),(1440,80274080784414),(1441,8633913992795529773222),(1442,202317723697200),(1443,125359158403214),(1444,7969898747490334834833),(1445,139104597450987),(1446,1878060425422848042),(1447,13355929156955920621615),(1448,9298140884736309698590),(1449,129207314808974),(1450,16913268865),(1451,711652310518538270),(1452,96768768434215),(1453,76473561182725834091962540),(1454,557138306461838821665126088838),(1455,132506252288153),(1456,8892199937224012447774),(1457,1053962173062168714),(1458,842269347921715334),(1459,896308694488260742),(1460,564568667813847565138505597096),(1461,87421443252359),(1462,1080994218401956011),(1463,91819892392071),(1464,788215156471586950),(1465,1612351895698735142),(1466,1058471271455735950),(1467,130305752514731),(1468,96768767614991),(1469,16175112368),(1470,10671472779),(1471,11745353867),(1472,132504641331335),(1473,96217938968721),(1474,1819518574713471015),(1475,114360954577031),(1476,564555066033151200969620537478),(1477,14564327626),(1478,1049453074199208078),(1479,125359426871513),(1480,16913309813),(1481,1135006073687965813),(1482,124806650757288),(1483,138554572185712),(1484,129205167063215),(1485,129758144053323),(1486,153824247165813226898073070772647151149090),(1487,16980476084),(1488,9298240006267967250602),(1489,8855148803289835233310),(1490,120410617364555),(1491,1396179110363332630),(1492,1049453074199208095),(1493,14497218655),(1494,810742502202212376),(1495,1053941280395296874),(1496,1026919682631098536),(1497,436900847076114464),(1498,1008905284121591904),(1499,990904079751479440),(1500,436900846807679008),(1501,1008885483583037465),(1502,477896845173195353846318374943),(1503,132506721845393),(1504,233104854622302),(1505,3367548648892260790728930442054176270729756678),(1506,1360181098931675174),(1507,87421510344839),(1508,96718788444595699669393440),(1509,777516413555760094553181634604),(1510,869293696008462448),(1511,94018513068170),(1512,594274090083935937876026572940),(1513,12953444497),(1514,9335137998013805895825),(1515,122408351372412926619615298),(1516,747805852612901954708832616486),(1517,123315045737123898500644930),(1518,102816082550929),(1519,1842027227001487394),(1520,12550660241),(1521,96217939001489),(1522,4612194984015730294826),(1523,106390084321065885076029457),(1524,129207382007955),(1525,3689785712839133552646),(1526,129207314808967),(1527,117570471193471488694116358),(1528,1085497267669303441),(1529,125359426830481),(1530,125359426314385),(1531,16174817455),(1532,792729753094307879),(1533,14351864145615215845386),(1534,1026944424662933657),(1535,97318390153364),(1536,15637733519),(1537,15101239436),(1538,1026944424863998097),(1539,206715971575864),(1540,196828219367462),(1541,132506721984657),(1542,170427658133545),(1543,767614100101202774585883484187),(1544,16616688732437931716369072554770653190),(1545,174245343079428345645767579524690188976159),(1546,29923017198497846049980422),(1547,123323641982917586045755399),(1548,2028404385679169135740642866159626),(1549,122406174417886809864421391),(1550,1139543212648169648),(1551,132506252443793),(1552,132506722246832),(1553,1139536065151566024),(1554,139104060121269),(1555,76170370280882236046180384),(1556,1441187618040840209),(1557,11806492703663296086033),(1558,117269494144199086670413858),(1559,1058448728514478119),(1560,96218677297287),(1561,12886147129),(1562,4169387534761486311456),(1563,13466420430076284846086),(1564,38689094625413994817773590),(1565,38689205319406831163146266),(1566,653100020690649169),(1567,120957890150545),(1568,20771215915288153484462613428554760226),(1569,1103507265045233832),(1570,986405426718515340),(1571,508958439301832736),(1572,936828446616674440),(1573,4722884448507866341402),(1574,6789163011584847675537),(1575,972894629849669782),(1576,1080962878159519856),(1577,594245071879327059109264850984),(1578,936828446481719311),(1579,37783212016547851070570576),(1580,864793943195304000),(1581,1026919682966642856),(1582,1612351895698735151),(1583,113647882534843212341526584),(1584,113647882318670430227349560),(1585,1139544862251368629),(1586,71949333441396025233706173929145712654),(1587,6862837367096501084191),(1588,8855491099955487432747),(1589,708177872841491411418101317646),(1590,1080963428250927248),(1591,864774697848676383),(1592,711652310518341665),(1593,54408192786748712834834463),(1594,1026923531458674856),(1595,810742502202146832),(1596,1134990677303369817),(1597,837753100084912186),(1598,12953395353),(1599,711652313672720417),(1600,76170370100764090078830625),(1601,106115221528721),(1602,76473450479738993033724076),(1603,9298140900131283918875),(1604,9298167940976811344081),(1605,5801308944721869864786460504481814),(1606,990912328639266955),(1607,9298239938639143043128),(1608,1139544862251368625),(1609,576522881019347000),(1610,623994324019996159026714984582),(1611,13651725653608265285682),(1612,38690238436166247341867100),(1613,8670987639219748421766),(1614,1067478468093370536),(1615,8634085101539662078048),(1616,1000289707918863523600560095266),(1617,594281947880267333963476230187),(1618,8264857497636711743584),(1619,1026944424058912921),(1620,1085492869623152793),(1621,9298239947435236065336),(1622,259992798496344135259270774818),(1623,886396503889432470876297166919),(1624,931007080724489586244934697016),(1625,76170370064718250629636177),(1626,1139540463399477448),(1627,106115221545129),(1628,8633913992243559088167),(1629,106115221495953),(1630,196825936961634),(1631,864778000075071521),(1632,7084198295981418356761),(1633,7084387477404552478753),(1634,20771479616320841815933116225465679906),(1635,9298240006267967594643),(1636,7084234350619175419937),(1637,828746454143230088),(1638,8670987648568281907338),(1639,139102919475354),(1640,58034269170230913495998497),(1641,58035339135439730027274273),(1642,117570471157442691138142214),(1643,70729244573692545236205606),(1644,9335137998015013798062),(1645,1139543212178383048),(1646,684626314707607585),(1647,132506922918027),(1648,132502896590993),(1649,1031429878388105249),(1650,1135026963469008991),(1651,125908712407135),(1652,788217355763269766),(1653,1080983767940464735),(1654,114362834010251),(1656,1053962170176192607),(1657,119857371562079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521993,get4 s2521993 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521993 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x191448f86a90981 0x11d444744c18072 0xe428b84c112ca 0x14cc52c871288eb) (w 0x146c01c848912e6 0x11d42078429083a 0x247c4ef44c18072 0x11d601c84750982)) (q (w 0x253a260c3cb12e5 0x1916364849b140a 0x1e3a260c4c11715 0xe2281c7e90a06) (w 0x107428d8ce712e6 0x1aa428e80388d53 0x298a23ac4750072 0x20e44188cb10e4e))) (q (q (w 0x74c0eb8835107a 0x18fc23a46a983b2 0x20c42a48c568c7f 0x1c9e41a883d1722) (w 0xf0417a8adb0809 0x261439489f10b8a 0x183c2fd87350dea 0x2ec217ac5730a46)) (q (w 0x10a41fc46f58562 0x18fc67384750072 0x1ca643a8ba687f3 0xfe446083911205) (w 0x339c23a80390852 0xbd457743f98c7e 0x132c30785cd14c6 0x278a17ac54908ea)))) (q (q (q (w 0xbd4672890309e6 0x33c467384750072 0x173462b42f58c7e 0x103c20e859119ca) (w 0xfe4675854905ea 0x11d4265803919e2 0xbd631f8cf319ce 0x2aac1fcc97311a9)) (q (w 0x18fc48c8ce70072 0x295c1e3851e8b23 0x339c23a80391206 0x126c28f483d8c7e) (w 0x246401c883d10eb 0x1f5241ec2f50b22 0xbfc28181e70466 0x17ac3978697174e))) (q (q (w 0x3ec5e78af70622 0xff42b884870ad6 0x295c2e6863307ae 0x11f447d846519ca) (w 0x152441e840f0a2a 0x246417a859119d6 0x132c01c860f19e6 0xbd631f8ce708ea)) (q (w 0x297a23ac1e71179 0x5340bd45038232 0x18ce16288bc8b23 0x258a31fc1131705) (w 0xe428f89c908f2 0xc4429a86a888f3 0x147424e84cb15ee 0xe430784790a3e))))) (q (q (q (q (w 0x254c0af8aba88f3 0x2b5c1cb847b15a6 0x57e17a80ad144e 0x12b623c84ad0071) (w 0xc440f3887f0bdd 0x12740af8af70fb6 0x152428f851d0912 0x20e44c388350a46)) (q (w 0x183c23c84ad1062 0x464243415f8072 0xe223cc2f5072e 0x11ec32f44ad8982) (w 0x11ee17a809d0816 0x1d843d5836d08ed 0x224439786b508f6 0x1dfc62883230622))) (q (q (w 0x7640e981d70a6a 0x2eac244849d095a 0x32520afc15f0072 0xe5424344778396) (w 0x11de0e1847688f7 0x57e0af88750071 0x4a23ac4750fbd 0x112c24344ad8352)) (q (w 0xb5616a836c8c1f 0x103c244871312e5 0x57c01c8429083a 0x25cc3a9851a8d53) (w 0x57c01c8423083a 0x1aa428d84cb0e4e 0x57c01c8429081e 0x1c4e27b851a8d53)))) (q (q (q (w 0x247c4b947278072 0x57c20e87270a2a 0x1aa635480390e4f 0x11da3b0c2311385) (w 0xffc1eb8199022e 0x11f42328a5708f2 0x10a435482f50a36 0x10744b9815f0072)) (q (w 0x245223cc03902be 0x27041eb81170232 0xe2429b859d0ad2 0xbd448c847903ae) (w 0x108c214841d0d52 0x273a0afc15f0072 0xfd42b442f58232 0xe4393815e87eb))) (q (q (w 0x211a0afc8730073 0x1e5a20ec61b0c26 0x11e663f877b1776 0x1aa641381a71005) (w 0x1c9e3ca81a70ff5 0x1d4a354c6a90f39 0xe0427e47ab91c6 0x6a43ae47d586fe)) (q (w 0x2a7a3edccdd0ef6 0x289443d85011256 0x1a0c13445018072 0x2052341c03903ce) (w 0xfcc53547278e4e 0xc3c0f182fe8fbf 0x21ce64f8828907b 0x147a43ac31d196d)))))) (q (q (q (q (q (w 0x187c4024437886e 0x30cc515487f8c36 0x24406148818072 0xc860778320911f) (w 0x1ff2448c5890769 0x20fa4b1c7db1992 0x18745da49858c36 0x270630e8826930f)) (q (w 0x272601c803b0436 0x11e24efc61d1029 0x187c40449e397a6 0x6fc52d4a058c26) (w 0x8ea513c15902aa 0x235a52fc06f00ea 0x127428f4a6b82a2 0x21ce439882c953f))) (q (q (w 0x2c5a562c231037d 0x9f45e24ad784fa 0x2bbe094817495b7 0x12ca56bcad706cd) (w 0xad437a44b38072 0x2bde2c484fa8deb 0xe40c34b919276 0x62e01c818a830f)) (q (w 0x143a289c0390a25 0xe40c4450f8072 0x63601c818c8313 0x12d2456c0391159) (w 0xe425844b58072 0x144601c85108963 0x12da286c0390a19 0xe445d44b78072)))) (q (q (q (w 0x199e01c86669177 0x268243dc03910f5 0xe451549a18072 0x21de01c88769457) (w 0x1d0a339c0390ce5 0xe451247438072 0x1d1e01c8746944b 0x28a2308c0390c21)) (q (w 0xe45234a298072 0xee01c803a948f 0x21f254ec0391539 0xe4582487d8072) (w 0x29a601c8a68960b 0x2ad2445c0391115 0xe43204ab58072 0x223601c888c8c83))) (q (q (w 0x1cda39cc0390e71 0xe449147378072 0x290601c8a409247 0x2eca5d5c0391771) (w 0xe45e04bb38072 0x2eee01c8be49773 0x1f1238ec0390e39 0xe439e47c58072)) (q (w 0x2f0601c8c128e7b 0x2b9a540c0391501 0xe44924ae78072 0x197601c865c924b) (w 0x170a5e2c0391875 0xe463245c38072 0x304e01c8c4697cb 0x30d2326c0390c99))))) (q (q (q (q (w 0xe46254c358072 0x311e01c8caa9877 0x323a625c0391925 0xe464c4c578072) (w 0x31fe01c8c8a98cb 0x1f024dfc039137d 0xe466b47c18072 0x106e01c841a9917)) (q (w 0x30e244ac0391129 0xe44884c398072 0xe601c8aa49223 0x2a9613a8c0104ed) (w 0x123624684910d85 0x124608c81170d81 0x147a600cb7d0332 0x324e2ea8c8f88d2))) (q (q (w 0x1c3c28883eb0b55 0x62a64ac4110dd6 0x1a02452c087114a 0x2b3222fc45f019a) (w 0x344029802103ee 0x62c0c4826704ca 0xd9417188990d0a 0x61a1b2c6b506ce)) (q (w 0x33607e8123019a 0x2dac0ca814d0d81 0x24436046818322 0x1a043b34091812a) (w 0x1e840d68785035e 0x1e843c28113034e 0x1e1204ac1a7035a 0x1a7c3b381ab0226)))) (q (q (q (w 0x44408686c0959b 0x1d9c0488c008223 0x2b3408887850356 0x115c4384acd822e) (w 0x1436b844708a6 0x22c0f383010596 0x199434b8725031a 0x12cc3a3867302be)) (q (w 0x1e8407d87c71026 0xdc2165c6210276 0x2c1c095c0c10256 0x2b22438c767100e) (w 0x3d40608c830566 0x5f2093c1270252 0xadc42282cb0996 0x4ac4038785024e))) (q (q (w 0x1fd440f88710fc2 0x1bc030815902b6 0x1d9c3c288070096 0xb2e18d8ac88257) (w 0x214415782b30272 0x49c06180c102fa 0x292c56442af9072 0x326603a82b310e3)) (q (w 0xda4165c31d0595 0xabc03a8c99193f 0x4ac360802d0052 0x1d9c3c2880701be) (w 0x45408786c08257 0x49c0ba42af80de 0x3d40ba4127855e 0x2dc1598ac9055f))))))) (q (q (q (q (q (q (w 0x2bbc64140b7993e 0x4ac09380b700ea 0x6840d287850ece 0x2544038acd0f42) (w 0x3d465d8ac8816f 0x2934095c2cb024f 0x2ec1b44acd82ea 0xb2c566812b025e)) (q (w 0x1e840d28767149a 0x2dc04a8807032a 0x4bc02288708177 0x49e16581270596) (w 0x4ae09888510191 0x2b22093ca4d024d 0x49c3b34369989a 0x2dc04a8807034a))) (q (q (w 0x21141478924824f 0xdb4165895f0c3a 0x1b043b380a70fc2 0x18403e814d0d02) (w 0x2ec09387a10332 0x25605b8095100e 0x6540a680910331 0x6840d587a10ece)) (q (w 0x25605b80950f0a 0x19ca05bc0bf02f9 0x2fe0c680bb9132 0x49e51e897317e5) (w 0x63604a882b1072 0x20ac41c8b8f0a39 0x16443604681812a 0x25cc05080a707ee)))) (q (q (q (w 0x1e8404a882b1802 0x1e140c68767033a 0x164641c868110a2 0x300403e861b1249) (w 0xa3c3c2819d0f42 0x6343b385910fc2 0x211441c85d4831b 0x2e3c04a882b031a)) (q (w 0x63604a882b1072 0x6342c8caf90a35 0x63604a882b1072 0x1a0628d816f0261) (w 0xdb22aac1630aa9 0x22cc4fe48718596 0x4b404a882b1072 0x20e42c8836d031a))) (q (q (w 0x20aa096c0951056 0xd820c6c09509ee 0x19cc0af86b50e6a 0x15521b0c6190696) (w 0x1f1451588410582 0x65407d8111061a 0x20dc1b087f502a2 0x186426587c71026)) (q (w 0xe640d187a11092 0x2d7c4228299031a 0x25441588390ea6 0x234c207812d100e) (w 0x25441588390ea6 0x24c624418d8ece 0x20ac41c8bf48aab 0x201a0c6c18d012a))))) (q (q (q (q (w 0x2ff428d48d3861a 0x25441588390a3a 0x2ce4360418d831a 0x1e845c18be301be) (w 0x1e140d48767033e 0x4b4403827d031a 0x307c23487aa959b 0x1f8414688450876)) (q (w 0x20ac41c827d159a 0x1e140d48767012a 0x2b360968807031a 0x38413282110675) (w 0x288c580807d0122 0x242c37787f502a2 0x1d9c0af86110d5a 0x1e140cf87a10352))) (q (q (w 0x4b44038619031a 0x201c0c687850632 0x182c2d54091825a 0x11ac311815f0e1e) (w 0x146c422840f0862 0x212427b8c1f0a3a 0x25441588390122 0x6343c281a90ece)) (q (w 0x3012048c12d100e 0x220c377446b89ee 0x84423588490696 0xcc59c830b04f6) (w 0x37c3fa813b0d82 0x26c5c18bdd17c6 0x20e456680910076 0x67c3d081a90ece)))) (q (q (q (w 0x4b4403818d0f0a 0x223a048c0951056 0x14541dd809100de 0x6a43b38bf30ea6) (w 0x6343c2819f0f42 0x254415812d100e 0x53c0bb446b9072 0x10c4236809100de)) (q (w 0x1d9c5f9846b0a3a 0x1e140cf81a90f42 0x20ac0968807031a 0x239a048c839012a) (w 0x86c51440958466 0x30c405281c0825b 0x7062e68808831b 0x23c2235c4bb090d))) (q (q (w 0x32d2236c119022e 0x161a25dc5891122 0x2c5c44515986e 0x2c8c50c46ef801e) (w 0x223e30f8b1a9107 0x145610f82170a29 0x288e12682470669 0x223a566c97312b9)) (q (w 0x223e0ec81d303ae 0x2b34577c4f31545 0x21fc4ae8a05111e 0x2be61668300959b) (w 0x223c5c4c8e31845 0x2814566887f12ba 0x223e0af8a9690ff 0x150a4aec0870311)))))) (q (q (q (q (q (w 0x264c3a14a0583ce 0x8cc56b4a978b8a 0x2f7638a8610959b 0x184444787151171) (w 0x171e2e38a249173 0x2c5a5f9c42d0b6d 0x19ca5fec2330556 0x1d4c6544a4f949e)) (q (w 0x13442874c0596be 0x308e03e8c3c983f 0x30de113829d162d 0x1d0261ec7030c21) (w 0x1d062b9861502be 0x600180010215 0x12da001c4190a21 0x1a4c30245c18b82))) (q (q (w 0x307456d89b88d27 0xcfc3c5833c95b7 0xece1d9851e8f17 0x2b82624c9730d91) (w 0x313613382691946 0x13c00d821713b1 0x19945238189066a 0x276651288eb0e8e)) (q (w 0xdbc1b6820718b5 0x1094136840a9933 0x2e22212c3911122 0x173439c47338e66) (w 0x25462c489509947 0x289259bcb3707c9 0x30f42b24cab90fe 0x30f618687e48acb)))) (q (q (q (w 0x32c643f888f0f21 0x72e0e581c90575 0x1fca15dc49d14a1 0x1ff265ac81d028a) (w 0xfac2c14c6f98de 0x8de11b8340996f 0x32ee43f895f12f1 0x75450c4cc98aca)) (q (w 0x171406c81e899af 0x22d42e68051156a 0x18143dd890b105a 0x1774512861115ce) (w 0x202c12081d51976 0x1fac10d8cc91046 0x9f412a824f19ae 0x20aa0f4c82b104e))) (q (q (w 0x209c3eb81e90a46 0x93e1278cd683d3 0x20b42e6834b0e81 0x1fac41585dd0c0a) (w 0xa7441487fd049e 0x75412a81e90542 0x2d3c3eb41e9904e 0x232430282750ae2)) (q (w 0x17142e585cd105a 0x77429187bb0dfe 0x289416688bd049f 0x7a465d86730d2e) (w 0x93a2eec7fd104e 0xdac1818ae9059a 0x289433986970bba 0x93e41381e91976))))) (q (q (q (q (w 0x93e1278cd70fd5 0x25dc29188730ac1 0x9445cf8a250dfe 0x75465d824f0422) (w 0x20ac0f48827039e 0x93e1668a2883d3 0x2ac22eec28d04c5 0x2b9a3a0cba71236)) (q (w 0x1f5e3fa88410436 0x2fec19983470c61 0x2fbc61648c9830a 0x1a344648a471456) (w 0xd6443f86730c86 0xf5c11a856e9193 0x30b648c8cd89237 0xd8a65bc24b196d))) (q (q (w 0x7d40fc82fb0652 0xf0a65dc35910fe 0x24644e843c387a6 0xac415a8ac89993) (w 0x81c1788ac899bb 0x2332564c36f06da 0xea105cc1d0416 0xf4c4294ce584f6)) (q (w 0xdb44e68c9899cf 0xdb2675c1510682 0x24644dc4cef9106 0x33ce27b851c99e3) (w 0x33c410582b91839 0x22464488af68573 0x4bc09983bb120d 0x241e0aa81748777)))) (q (q (q (w 0x120625084a30901 0x2d2c2378b810b1d 0x11a2237c5890c12 0x199c355446990a2) (w 0x163e15087448943 0x31ba54bc523152d 0x1dec3cb8af7833e 0x2bec40d4c6f997e)) (q (w 0x21fc3a34afb903e 0x33c6233844e997f 0x209267acb510f2d 0x8cc2b54ce399c6) (w 0x28942918b4c99ef 0x22be05d88ae969b 0x1c544c989b3192d 0x1faa67cc6110e86))) (q (q (w 0x27264e48cfb8c3a 0x237267ec2a906e1 0x13ea3b7c0ad0ede 0x1ba642984090dd2) (w 0x192c30483f116d9 0x2c2c176833f0dd2 0x30dc1198b2f04f2 0x10341f6840a8dd3)) (q (w 0x2db630d8c5087db 0x212261bc6131279 0x21e447d4c518c26 0x102a43cc4290a6a) (w 0x10a429a48fb813e 0x200c54b880699ff 0x283416c4a9790fe 0x13a62748aa29a03)))))))) (q (q (q (q (q (q (q (w 0x2ab229bc5371939 0x47457b4aad870a 0x2c0e1178b0295ef 0x2f22558c6191561) (w 0x188400146238c46 0x2f2630b8c1e8007 0x30aa60fc6211929 0x2dec2344c2b8c3e)) (q (w 0x166e29a859a88d3 0x13ea5bdc535129d 0x10a432244fb9276 0x1f7e1bf87de8c8b) (w 0x1d0233cc1b70cf1 0x185463246198c32 0x225630d88948e83 0x220220dc6250835))) (q (q (w 0x6dc28a488190fe 0x140631285008a2b 0x311a312c61d1365 0x187c01c49b3883a) (w 0x187e30e8cf88073 0x322a623c61b1895 0xe1c3ef4c4b90fe 0x31963098ca28fbf)) (q (w 0x2a62fc98518bd 0x652645c31d0636 0x41c1684c9582a6 0x328e44b8a8e993b) (w 0x251a67cca4b1931 0xd3c55f4947864a 0x340e30987f6957f 0x3e263ac93b18e9)))) (q (q (q (w 0x177c64840f980b2 0x341648284ef06de 0x1faa683c61b0fe5 0x28343a24cc39986) (w 0x342e5d082769a13 0x28aa686c1030ef1 0x1e5c3bd83110206 0x5b402d817c9a1f)) (q (w 0x344e18587729a23 0x2c4a68ac31110ed 0x33d4320422b8456 0x346626887409a2f) (w 0x346e3a1886514f5 0x25e441485490cd5 0x347618688048cd7 0x1ede30487b706d5))) (q (q (w 0x2ac268fc8e10e8d 0xa643a64d21861a 0x43c6654d238f3e 0x349643683209997) (w 0x1fea68bcd170f2d 0x1c6e3fe88090e36 0x3aa68fc87f1a3d 0x34440bc4d27821e)) (q (w 0x163e153858e9a23 0x11e20c6c18d04f5 0x275c4784d299496 0xf4c5a98b3f0062) (w 0x132c26887fb12ca 0x15a429b856e8063 0x123c662866e8a6f 0xe342a1466f8916))))) (q (q (q (q (w 0x21fc5a68806967f 0x30cc07d891c969b 0x27944ee4cc58336 0x59c4e78033006a) (w 0x23c20b3c0ad164a 0x59e05681671292 0xf54557494982ca 0x2b4400894902ce)) (q (w 0x2b431e819882cf 0xd45b888f08c7b 0x6640cb876f0c7a 0x21fc127463d815a) (w 0x27b440449498fca 0x30124f6c4cb09a2 0xb344244aaf8a6a 0xcd619a83370696))) (q (q (w 0xcc402982430cf1 0x33b44e543318666 0x1c4a199c391094e 0x3bc48346798912) (w 0x1c4c3d78970964b 0x1e6c3a947af89ee 0x2dc6003899892e3 0x201234cc6991005)) (q (w 0x1812676c87f0166 0x9540ea8d2b8bbe 0x4c212aca7709de 0x240a53bc13705de) (w 0x86c2e14d2d9002 0x23945178ba69a5f 0xa342d546618cc2 0x32be657853e9a63)))) (q (q (q (w 0x152422284d10955 0x32bc06c823f0e12 0x2a342e289370d7e 0x1d0c37f87bb0df2) (w 0x18742918ab5144a 0x45408984a081b3 0x100c24380fb021e 0x181a11fc07d00ca)) (q (w 0x10fc25844a185e2 0x10141e0823f0957 0x8fe51286e30816 0x34ce1ef83e90abd) (w 0x7f60fe81f70a81 0x1fc239cc6170e71 0xdc5b84d358a46 0x2dc6056827b1386))) (q (q (w 0x1f9269bc21b113d 0xbfc617c07d185e 0x226434b88c713f2 0x2bdc619887f0ce6) (w 0x27e63ba81030a0a 0x2e9c00e804d0295 0x231c0c380cd05fe 0x1cbc44c865b0d2e)) (q (w 0x233440485cd0bda 0x1fe443f8513081e 0x141457b84930f5a 0x2e9c61740cd8206) (w 0x226434b88c705fe 0x275c34345ed8206 0x22b41e98b530eae 0x132c2a380cd100a)))))) (q (q (q (q (q (w 0x144c28785ef081e 0x1fec2f686f10e5e 0x124c43f825913f2 0x1dd42828af71866) (w 0x17b643f8672819b 0x224343c3a508bd 0x49409182ff003a 0x196c34b88c7030e)) (q (w 0x143c1f385ed1132 0x1fe43ff887f0a26 0x141457b84930f5a 0x33401d8d1f0206) (w 0x2312066cc330eea 0x1cbe43684990796 0x1b9421f89ed0961 0xf043a3848708ce))) (q (q (w 0x10343fd886d0716 0x21fc38b89e507da 0x8fa233c3971002 0xffc3fd8cf113da) (w 0x1c6a11fc87f07a6 0x15a420784490b12 0x246411f8405118a 0xe5c0048801090e)) (q (w 0x141405488b70f22 0xe5c39784670132 0x107c4a7423f9002 0x4d220fc37f0b16) (w 0x16e42ac820f041a 0x1004341803b04da 0x6fc22580f1090e 0x8440318bcf047e)))) (q (q (q (w 0x107c1c5807d10fe 0x183c47840f19002 0x8fc4d780650806 0x3c4400841f0716) (w 0x337c45b866681e3 0x44c08a88f10f22 0x21fc07880fb021e 0x23c2078c07d0a0a)) (q (w 0x1a0a107c10f022a 0x2c741a0803b0422 0xea11fc07d10fe 0x21fc341840192a6) (w 0x894011888a883f 0x195433b810b0002 0xc1c18881c70c62 0x1a5c606830105f6))) (q (q (w 0x79c49286730486 0xd1416089530076 0x8fc065841f0422 0x5fc3d687ff10fe) (w 0x60cd807d064e 0x514065c67b0449 0x2fc12181430df6 0x2085c683124a)) (q (w 0x50c3f2879108da 0x609d804b0292 0x8fe2a385490f99 0x132c01886450ff9) (w 0xc6400880718ca 0xd1621584291099 0x1034108807d0d05 0xbfa20fc87f0ade))))) (q (q (q (q (w 0x2b7406c80230bc6 0x201c0f38c5d073e 0x22243fc87ff1006 0x133433986970c22) (w 0x1d1c470850d099e 0x3663fe840f10fe 0x129c66c80f314c1 0x161400a880511e2)) (q (w 0x1fe43ff880115ba 0x156c40484cb081e 0x83c4368c4e81e7 0xe2c4df83031866) (w 0xf5c07983990a9e 0x36448c841f0796 0x184438a82591002 0x143426784cd09a2))) (q (q (w 0x1d1c47083450ffa 0x3661c6840f10fe 0x3ce0ca814d11e1 0x6ac45b88d90ee9) (w 0x1f43fe875710fa 0x33b44928429085a 0x184438a840f01b2 0x456140d990fe)) (q (w 0xc0425b81c70046 0x16f42dd85d1061e 0x8fc2a085e9137e 0x1a0c492824304fa) (w 0x101420583c100fa 0x1eb43fc87ff01b2 0x22240f38807071a 0x1c943a386e50c22)))) (q (q (q (w 0x21fc339869702be 0x36607d81988003 0xf2e166823f8602 0x1a5c46c81511989) (w 0x267c48943d78bda 0x228434143d787ae 0x119e03e887f083f 0x2ba46068c190601)) (q (w 0x249434b82430432 0x1f9416686730d06 0x1eb43fc87ff10fe 0x119c258c1e7100e) (w 0x2aba233c79100fa 0x26445b884d068a 0x2bc15d87fc8b77 0x6243ba85bb19a6))) (q (q (w 0x249405f86650206 0x119c09d80610e8e 0x96443f807d0962 0xd1454f40af8f22) (w 0x40c66987750ffa 0x12c449280bf0312 0x21fc3a386650f22 0x41c5e140bf8276)) (q (w 0x9746068301060e 0x25241668ae91876 0x2fc0458c590fca 0x1eb43fc87ff0276) (w 0x1a5c342879103ce 0x2fe403887f0ce6 0xc04183824512f5 0x2ba461d824f181a))))))) (q (q (q (q (q (q (w 0x19cc34b82cd028a 0x2b6c0188808868b 0x20145a6842d1006 0x228457382830496) (w 0x1ffc1878307038e 0x19cc34281e71232 0xc63d687e510fe 0x306c0188a6d05f5)) (q (w 0x1d5c3398697020e 0x2241a287e5010e 0x1eb440381e70ff6 0xc643f87ff0ff2) (w 0x1f940188a6d0601 0x1fe43ff8089068a 0x19cc34b81e70f5a 0xc6403887f0ff6))) (q (q (w 0x2fc018841f0961 0x12da018c87f0f22 0x1dd409d886d131a 0x84407d81030682) (w 0x200425886830216 0x1d1c37287ad0ff2 0x12ac24340bf90fe 0x2b7408a886d099e)) (q (w 0x216c0668001073a 0x10ac22888050ffa 0x21c3ab8ca3085a 0xf6c1e0855b017e) (w 0xe5c1f6840d0816 0x22240188007002a 0x1fec3a386110dca 0x201c3ff880110fe)))) (q (q (q (w 0x6057879103ce 0x201400ac54918b9 0x2a3c4f2842d1006 0x10b44024031872e) (w 0x31741c685490816 0x79c403887f1116 0x33340b488f0817f 0x2fc4018b7513a2)) (q (w 0x201c48c88010062 0xf04484403184b2 0xe342a3840d0b6a 0x200c625852318ba) (w 0x84413e884d132a 0x1d5c0438683124a 0x184444487030062 0x201c48c887f0002))) (q (q (w 0x6057879103ce 0x3172018c09d0795 0x201c4018a970bc6 0xe440788198815f) (w 0x235421f87fd090e 0x2aac404886d134e 0x96448c880119b2 0x3ec6198a250f76)) (q (w 0x1a5c57480af0602 0x184444481e70ce6 0xf5c3f282cd10fe 0x2362057c8070002) (w 0x2bc426892500fa 0x1a5c5748c330062 0x41eb87e50ce6 0x6403887f03ce))))) (q (q (q (q (w 0x20143b281a30f3d 0x2be0a788d68063 0x2fe0a98bc70c51 0xf12066cbdd0b59) (w 0x14bc1f1824d0d9e 0xa2c043836481e3 0x5a648f8d088217 0x155c2ac83b911a9)) (q (w 0xee64d68a7a868b 0x22521e2c869111d 0x69c41443cb851a 0x28b21e5c3cb0f3e) (w 0x42c33943d787de 0xf5e1f983d68217 0x23021f7c02d0e21 0x10c1df43f3894e))) (q (q (w 0x37c4f040438726 0x115422340e381c6 0x1b4437284b7096a 0xe4e3108bc50e8e) (w 0xefe00380a50ec1 0xf340388ad100d9 0x223a036c09311f2 0x74415f4071851a)) (q (w 0xa3445c8baa857f 0x107e5ef8a7a879b 0xc5418b85e70e91 0x14342d08c64888f) (w 0x1a0a233c15f0dd6 0xa0c14481c71836 0x4a255c21b1a6e 0x45c08c8ad90356)))) (q (q (q (w 0xaac48c8d0a8963 0x2c52286c23313e6 0x20c5f74557839e 0x1b02041c18b030e) (w 0x6640cb811902c6 0xcf42378a3e8b43 0x186c628884512be 0x1a0a237c0a71072)) (q (w 0x1f8403e846f13a6 0xce4599446f814e 0x1b0448c846f05b2 0x267c2d0819502c6) (w 0xb459586c088df 0x267c2d0846f031e 0x300c03a8b5a831f 0x147451e84310f5e))) (q (q (w 0x9d401d443189ee 0x16862a48a6888df 0x2e62189c3131821 0x24642ddc2331742) (w 0x17b64cf82d88bc7 0x17b4307c2e906d9 0x183e30782d88bdb 0x1e1410881031149)) (q (w 0x20ac42489010682 0x20e449286210c2a 0x1e1230ac28f010e 0xdc418182cb0c9a) (w 0x18544228cdd12be 0xdc230ac091010e 0x18543b342098412 0x17b43d082c10fc2)))))) (q (q (q (q (q (w 0xb2a2f6c2d301ca 0x320c1b442cb949a 0x3742f686910596 0x38630780e105a6) (w 0xda644c861b0ce5 0x17b61b5827d113d 0xcf44af89390422 0x198c48580e10fc2)) (q (w 0x212430986728c2b 0x22641b488450c2a 0x1856526887086d3 0x18543b3809112b9) (w 0x38443187e106d2 0xda453587a086d3 0x1856177817486d3 0x40c0708863148d))) (q (q (w 0x1e140c787a10122 0x4ec523418f86d2 0x211430d818e86d3 0x1e2c42a8b888c43) (w 0x20ac628895f15de 0x384310818f0c3a 0x2b2430340e19072 0x31444af84f7031f)) (q (w 0x2112310c61d1056 0x188631086458c36 0x195633986851a6d 0x22ba367c27d1a6d) (w 0x207c3d080870122 0x280c51546fb8ece 0x1a14132826703ca 0x1b020f2ca490ce6)))) (q (q (q (w 0x6540a6814f139e 0x20dc40981e501f6 0x1f460041e58df6 0x18843fa86fb03ca) (w 0x1e820f2c7e101c2 0x25f403e809d115e 0x10ac5288a330122 0x3843fa883903ca)) (q (w 0x21120f2c621103e 0x9f415b8d370726 0x204c3e380050dae 0x6c044810706de) (w 0x19cc4578a470d0a 0x18843f081450122 0x1fd43d081e51056 0x22ba1c9c81f01c2))) (q (q (w 0xe4c3b381a5010e 0x3843fa87e10f42 0x7944158621103e 0x1bee4a186c08727) (w 0x1c4646c87190146 0x21242658905031d 0x244249870d10f6 0xe4c40f87110f0a)) (q (w 0x7960f2882b0c42 0x21c420821b121d 0x18861e18ccc8727 0x242c1c9871b9232) (w 0x40c043818b0cc6 0x3843fa87e11072 0x1c6a1c9c1e50122 0x198e0f280e11072))))) (q (q (q (q (w 0x1fd4147861b0ca9 0x1f4314472f9082 0x86c415861d0d06 0x19523a4c7f51082) (w 0x14742348c5104fa 0x1d24214851f10f2 0x21043fa872f108a 0x1f841c987a10cc6)) (q (w 0x63a1c9c1e501c2 0x12aa0c7c4ed149a 0x4f40c7884915ea 0x2894523890b11d6) (w 0x1e84081861b0c22 0x204c3e388451442 0x210410d8091106e 0x31442708a32831f))) (q (q (w 0x63a255c61d1056 0x4ec03e8b751506 0x24441c81870316 0x1d9c51081e48317) (w 0x2ec0c5418f8726 0x12ac0c787a10206 0x1fd43f083930ece 0xdc205dc1e501c2)) (q (w 0x1a1444f827d0596 0x1c6c42086730436 0x1fd43f088390956 0x2ec3c281e501c2) (w 0x1e84346823e8317 0x1f404380850102 0xa1c140821b0d06 0x1d0c3eb884111ca)))) (q (q (q (w 0x204c48c81e70c42 0x1fd43f08839106e 0x62c3b381e501c2 0x20ac4808c508103) (w 0x2ec3c280810c3a 0x21668f80819072 0xb9c124845d0ea1 0x293c4478877137e)) (q (w 0x214287851307ce 0x6b443f88130f8e 0x124c04088070632 0x165c30440858f0a) (w 0x21fc3e087e08177 0x20440387850352 0x201c3c2830b0ece 0x21fc44740e18102))) (q (q (w 0x63e03888448317 0x244040818b100d 0x796647851c8317 0x21441588391925) (w 0x20ac21d818b04fa 0x1f840c780e1010a 0x204403809110fe 0x20440387850616)) (q (w 0x26245fa8766810b 0x21440387e11072 0x20443f815f0d5a 0x20446940e18122) (w 0xd02070c0e10317 0x63e0ae817b14be 0x122406181730271 0x26ac43d8897008e))))))))) (q (q (q (q (q (q (q (q (w 0x2dd40c784cb09ce 0x103c1e6418f82ba 0x21441c818e847f 0x1f403883031056) (w 0xa34409867306ca 0x20dc3e380e10122 0x1f84040880710fe 0x20ac43f823e831f)) (q (w 0x201c3f080e10122 0x3354096423f8102 0x7dc3188bef148e 0x8fc5a988410fae) (w 0xb8c0c787f50692 0x22403e8071186a 0x204c33983650116 0x20dc3e38091051a))) (q (q (w 0x1f84040880710fe 0x291c06a84b6831f 0x4fc0838a46847f 0x207c040809110fe) (w 0x10c07781ca8503 0x11c2448139018e 0x1144266838b10f6 0x2f44361807700de)) (q (w 0x34c42d484150a8e 0x20dc4098241049a 0x30d42cf80851072 0x57c60f86110e2a) (w 0x1c4181882b051a 0x201c07080910fc2 0x71a021c08110fe 0x30d41718043062e)))) (q (q (q (w 0x22431b881f00e2 0x63c1408c1b0116 0x204c339836500fa 0x21fc41b8091051a) (w 0x1f1c3f08081100e 0x11441d389368087 0x103c44b80cd10fa 0x63c14086270086)) (q (w 0x307c1b280890116 0x1f1c146815f0ce6 0x1f8441c88371026 0x384048882b10fe) (w 0x8fa021c081100e 0x31e3a386e5027e 0x21fc048818b111d 0x2812066c081100e))) (q (q (w 0x102c1c687e1142a 0x1be4066827d085a 0x2114040887f0e86 0x2d448340438086) (w 0x22c43fa80ef0262 0x1d1c332882b010a 0x3ec04980990d82 0x244021807d0cce)) (q (w 0x20443f880701c2 0x2d44d58176819b 0x207c07781311692 0x1b040428839019a) (w 0x199c07d80930132 0x10c03e81890276 0x21fc3a386650122 0x132c46840b58102))))) (q (q (q (q (w 0x4ec05a84890a1e 0x26404981890d82 0x20ac042804300fa 0x238433280e10122) (w 0x10e040887f0e8e 0x20dc40987c70215 0x204403809110fe 0x10e3f080430ece)) (q (w 0x201c048887f0e79 0x132c32040998102 0x20ac43f85890c12 0x103c04080e10122) (w 0x2d41e68844816b 0x244415887f0fc2 0x103c040880701c2 0x7dc53587d6816b))) (q (q (w 0x1e843f0808110fe 0x1b0a066c0850086 0x204c3e38639091e 0xb8c070882b106e) (w 0x2a643fa40cd819a 0x116426780cd0692 0x2d43e0864110fa 0x21fc3f0828b0132)) (q (w 0x20440380911056 0x103c02187a101c2 0x1a7c37d40999092 0x10c3d0808516d6) (w 0x26604c8767016b 0x10c3d089b50109 0x1fd204cc099103e 0x1d9c1458a9d14d6)))) (q (q (q (w 0x201c04887e1016a 0x10c3d080850102 0x212204cc099019b 0x62e26580cd0f66) (w 0x2b44132811114a5 0x1e8404283410422 0x19cc34280990086 0x5443f0808110fe)) (q (w 0x1b02088c0430f42 0x1f438c819316fa 0x21408887f5116a 0x1a1442080430f42) (w 0x1f84040887f0ce6 0x201c05a87670516 0x34c2021c7e10102 0x57c320870f0316))) (q (q (w 0x10c15c88450832 0x33442480b50ece 0x38441580910132 0x1f84040887f100e) (w 0x8d400389c28087 0xfa444e40818142 0x10c0038b64810b 0x10a04cc49102c6)) (q (w 0x2b3c02140a196ca 0x3ec0488369016b 0x33604c87a10c3a 0x9ec0198aa90675) (w 0x291c333813b00fa 0x38630e80fb0086 0x44636080df0141 0x103c5c34163819a)))))) (q (q (q (q (q (w 0x187404880430c82 0xf043d985628317 0x62c265818f898e 0x184452387030276) (w 0x844420861d01f6 0x2643d080cd01c2 0x201a0c9c1630122 0x17e4422873d0556)) (q (w 0x21241e085630ae6 0x132c4cc8193098e 0x291c0c587030276 0xb459c827d0c22) (w 0x3ec0218163006a 0x38410888410c3a 0x24404c87a1019a 0xcc016889a8133))) (q (q (w 0x2aa406f867081c3 0x26406fc0e10d82 0x10a04cc043019a 0x332405a80cd81be) (w 0x56405040b5819a 0x22ac42440a18222 0x10a4374827d108a 0xfbc6188b39081e)) (q (w 0x10c41c815f0e1e 0xb405a80331082 0xce04c882b0142 0x10c59c82ab0c89) (w 0x2902019c0a10066 0x10c59c809984fa 0x2440508033100e 0x28613e8b448067)))) (q (q (q (w 0x147a05ac13b14d9 0x108c4c840cd92fa 0x3861da84fa81bf 0x201c58382ab15e1) (w 0x1ac4cc41118086 0x8441394163881a 0x1b0c2e5841e8317 0x15c42bb85750c06)) (q (w 0x1f1c2a4848f0b4e 0x1d0c43288371026 0x1164265815f0e1e 0x24430e887d0c82) (w 0x168442441939082 0x1fd20c9c8410326 0x9245cc81c7069a 0x1f1c0fd85a30bfa))) (q (q (w 0x154a0e5c043106e 0x178c3fa8bcb0586 0x1f1c2d585f90b02 0x1c3c02182591026) (w 0x167c51288eb02be 0x72a11fc8490ab6 0x57c39a823f0bc2 0x19ec0c9887d08b2)) (q (w 0x244320881317ae 0x72e42488370c3a 0x178c3fa82c31795 0x23ac2ad804304b2) (w 0x29e431c423f944a 0x17e412585f3047e 0x19ec0e585a70b5a 0x204c3e38bd717b6))))) (q (q (q (q (w 0x1c3c3a18865106e 0x1874048864102be 0x123c42481930b3e 0x72e30e809110fa) (w 0x1c3c41b88130b09 0x123c2f8855b02be 0x190422c81930396 0x64e048861d10fa)) (q (w 0x10c5668ab10fe9 0x201a0e5c30d0122 0x2cec0e5823f993e 0x10c24987851232) (w 0x24443e815f0d5a 0x9060c988450c3a 0x132c1208a551091 0x211430e80910c82))) (q (q (w 0x268c2f542418326 0x151c64f8807061a 0xf8465688bc8503 0xa1e2b085630a76) (w 0x7743fa83291179 0xa1c1088275162e 0x92430385cb0bd6 0x1f1c1868a4106c6)) (q (w 0x219404880431026 0x57c356874311ca 0x8fc26586110e06 0x219414085b50ae2) (w 0x190422c84cb0e86 0x64c42282411082 0x187443e84930f0a 0x21140218aa10122)))) (q (q (q (w 0xc3452741938326 0x327417d423f9472 0xc3441e81e31562 0x20dc3e38593047e) (w 0x1ab43a188e50122 0x249c64f424182be 0x1a2c3d08241100e 0x1e145eb8bdb0e22)) (q (w 0x64c4248493091e 0x21f402188371026 0x64e30e80910c82 0x211204cc0910132) (w 0x26440382ab0166 0x18740af870f0086 0x290204cc19304fa 0xe3442d41938122))) (q (q (w 0x29c420581dd0483 0x10c20c8767013e 0x9c45894281881e 0x10c10285250816) (w 0x1be414088450b72 0x264207861d0e86 0xf042078722840b 0x8442b1854304e3)) (q (w 0x1c0c021820504ea 0x21042db85710c22 0x21142dc8547183a 0x18743a186f90502) (w 0x64c13e8099081e 0x122c1738886840b 0x26fc2f582490742 0x1ab43a1886506c6))))))) (q (q (q (q (q (q (w 0xf7c186828782be 0x7d413a82110ac6 0x21042a3820503ba 0x16dc60e85b90ae2) (w 0x204c3e38281108a 0x1be40488043106e 0x187430887030e86 0x64c13e8099081e)) (q (w 0x106447d8766840b 0x10a140c40f0086 0x122c43d42b9813e 0x104c0e38bd70d7e) (w 0x164c6158291082e 0x150a161c15f0d5a 0xd8c124829b03f6 0xae413c81dd061a))) (q (q (w 0x9f43a186f904b2 0x1ab42c980430b3e 0x2124161876702be 0x187404c8193040a) (w 0x1f1c40988370122 0x62402782208573 0x41c2fa80b50ac6 0x17ac45e82ff0212)) (q (w 0x2c040fd81f50f42 0x1fd412480330536 0xc344208ab106c6 0x20dc40987c70396) (w 0x2394432804304b2 0x199430887030e86 0x1ab404885930e8e 0xb0c15c827102be)))) (q (q (q (w 0x20dc40987c70b3e 0x64c04c861d0122 0x150a019c2051092 0xe3404f827903ba) (w 0x10642d282810ece 0x64c13e8033108a 0x18743a186f90086 0x231c3c240338132)) (q (w 0x16e442d88448123 0x102c0ee838d0a4a 0x1be4021809f04f2 0x444207861d0e86) (w 0x327a05ac0990066 0x16dc53f827504a2 0x10c2dc8b8d0156 0x1e845c6807d0122))) (q (q (w 0x106442285b91752 0x201c08880b50ece 0x199404c840f0066 0xce30e80430e8e) (w 0xf4c1cb80ab0819 0x24610889ae8087 0x1cfa04ccb8d0b71 0x27cc59a802f14fe)) (q (w 0x1d4c2ea402f929a 0x44623487aa816b 0x291c527832b1455 0x1d4a0c9c35910fe) (w 0x146c019882b1072 0x26420e5c0331056 0x20e4019882b06fe 0xcc211882a840b))))) (q (q (q (q (w 0x12240e58205840a 0x20e405a41cb988e 0x2114019882b040a 0xdb440340338396) (w 0xce0198303061a 0x146a05ac5af1549 0x17d42e241cb89c6 0x3e607c8196840b)) (q (w 0x131c138c3c113d5 0xa0666784ed087e 0x1aec16484430b91 0x1c2c38287070c4e) (w 0x92c0fd85a30b0e 0x2b9c1cf8051003e 0x19cc3428b7304d2 0x28943dd86111112))) (q (q (w 0xae6291856507c6 0x28c2164c77f0981 0x186c30888890e46 0xb2e24b877f08fa) (w 0x158417182450ea1 0x1cd438185e90bfa 0x57c30884550e4a 0x184c4d08c65156a)) (q (w 0x2dec3c385710b9a 0x1dfc3bb876d19b6 0x11ba19dc52307ba 0xe6c059827d04b6) (w 0x1504518821103ba 0x1c3c4448caf0aca 0x57c30885cf0782 0x186c2a4888d0596)))) (q (q (q (w 0xcc291833b0f06 0xf7424d84890efa 0x125c3bf847d12e6 0x1dfc23e82c90f02) (w 0x1734019425b892e 0x96c3bf87aa8593 0xca165c25b0a36 0x1c4c3c3433b859a)) (q (w 0x1d0c4328a7b0b9a 0x30cc019887f04b6 0x16b21b4c2cb0f06 0x2ca1c9c5eb06be) (w 0x57c3878a490c36 0x186c12d851f081e 0x2ce1b482cb0f06 0x5360a7814d037d))) (q (q (w 0xb2e26684cf126d 0x1a7c28189bb0cf9 0x1f6c3bd8c710737 0xed6276817a874f) (w 0x31ca1e6c21b1781 0x181c1eec2f10566 0xf7e276836d06de 0xf761b683dd06dd)) (q (w 0xcc18185cd1a35 0x1dec3c3861706da 0xf861d387750f06 0x142424585531501) (w 0x17344d085eb0a16 0x57c39a87250dd6 0xf7c1f043e98c2e 0x2a0c3bd839b0ed6)))))) (q (q (q (q (q (w 0xc021efc3a70eea 0xb3434b83e183ce 0x185c3b98673082f 0xed43c380330682) (w 0x250402c80fb0ee2 0x54c33e8063032a 0x11e405f89590c52 0x308a05fc77b07be)) (q (w 0x99433e85ab007e 0x5542b884f902e2 0x30943038a950422 0x1e0c591827d139a) (w 0x1a441ee8771165e 0x2934541836d06de 0x18743bf847913c6 0x1dea01fc17f0ef6))) (q (q (w 0x2eac3cb41718166 0xed630e877a84cb 0xf761b78c6d0d21 0x1cca1efc61d0a25) (w 0x20fc30e88271062 0x107c3098842883f 0x107c2cf8984883f 0x108e12c89c8883f)) (q (w 0x86c3f787331a0d 0x84443f8cef083e 0x7640e98c368887 0x844677887e88b3) (w 0x107c10d84431a06 0x2c8c1038c74883f 0x257c5aa836d06de 0x107c211897910fe)))) (q (q (q (w 0xac024441f8422 0xae2438135075a 0x310a09ac3c10819 0x31d416b43ad8a72) (w 0xad4158836d05d2 0xba461b442390fe 0xdb443f82b1056a 0x2ca211c87f0846)) (q (w 0x108c20e44438206 0x3745ff8b6c88df 0xb54174820701ca 0xb56211887f06da) (w 0xdb434882551271 0xb5464882ed10fe 0x108c4bc846f0846 0x108e1b7887e85ab))) (q (q (w 0x138426242d585aa 0x1246214840888df 0x10a41a2859b0a39 0x21fc2118b55056a) (w 0xd142ca8b88868b 0x1cca24bc4290a6a 0x125e1a28497123e 0x1e2a255c661030d)) (q (w 0x172c38040bb8176 0x182430385710066 0x12de24b83451382 0x15641c083af07e5) (w 0x257c18d8986875f 0x33ea1f9c87f06da 0xb5412c80bb096e 0x2a9a05dc345092e))))) (q (q (q (q (w 0x209442c868f075e 0xed44e0861d0622 0xebe24b832707e6 0x102c4c5807d12d9) (w 0xe440f385230c96 0x24ec253838b1396 0x107c1d784e509d2 0x125c16680bb1382)) (q (w 0x251c3c540bb868a 0xfcc01980bb19f6 0x21fc24b82d504b2 0xe464af878a8177) (w 0xebe43f82b501c1 0x1e2c181868f19f5 0x27041d7857106d6 0xcc43f82b5039e))) (q (q (w 0xb541a284970176 0x148c2b040bb84b2 0xbc41b642d58e06 0xebe43f834596da) (w 0x2ec4bc81d1122d 0xebc1788d04876b 0x32444bc887f06da 0x2ec1da887f06de)) (q (w 0xfe205dc0bb083a 0x76420e85d50fbe 0x240c21783b2875f 0x162452a87dd09c2) (w 0xece1d780bb03b2 0x13cc2778b691321 0x108c12c81d903aa 0x26744b943af875e)))) (q (q (q (w 0x31b40ec83af0a36 0xebe21182590766 0xece43f82b717e1 0xdaa0f2c43b03c9) (w 0xebc1918b6d04aa 0x31d4642425590fe 0xed605d8259172a 0xed40eb82b11121)) (q (w 0xebc05d887f04aa 0x30dc158858c84ab 0x21fc1d78255083a 0x4442ea42558176) (w 0x744348887e8223 0x13dc47f425584aa 0xfce12a841d075f 0xdba1fcc1d708b1))) (q (q (w 0xfe443f8ca70b62 0x10ee15a8a3a883f 0x4cc09c802916b9 0x11c443f8c370636) (w 0x32a44fe838b0766 0x2d7c21d83f9083e 0x292c1da402990fe 0x1564556895f0052)) (q (w 0xfcc21d80bb16be 0x277a014c87f04aa 0x1b8c09d84bd096a 0xeb411c867f067e) (w 0x9f415882b5113e 0x18244488b4b0996 0x162443f82591276 0x233c1e089b90422)))))))) (q (q (q (q (q (q (q (w 0x2ec0148b5512f2 0x2fdc4bc40299232 0x2ee43f80290076 0xaac14e82a30689) (w 0x21fc014803b0846 0x4e427b86068273 0x9b442940bb8176 0x44209cc99507a6)) (q (w 0x10741558b5507f2 0x21fc014803b0176 0x1e446918cb08053 0xc3c53340bb93ee) (w 0x8e61d387748223 0x2eda12acbbd1631 0xd16177817d07ee 0xeb63a6819f0e95))) (q (q (w 0xeb40d481a30ed5 0xece5188804875b 0xcc21daca310fe5 0xc160fc82cd060a) (w 0xcc61ea89ab1919 0xdbc13e89fb032d 0x3454509887a87e7 0xd9a1fbc0290926)) (q (w 0xa428743678052 0x107601485ee87f3 0x17aa20fc0290bd1 0xa42d544238052) (w 0x11c601485a688b3 0x180224bc0290bf5 0xa42d444b78052 0x130601485fc897b)))) (q (q (q (w 0x17fa272c0290a21 0xa41b144e78052 0x13be01485ac86c7 0x2752279c0290ccd) (w 0xa443d450f8052 0x144e0148a2a8a23 0x57a292c02911d1 0xa443b415f8052)) (q (w 0x154e01486728a73 0x28922b0c0290e85 0xa43a345878052 0x165601486108b1b) (w 0x291a2cbc0291451 0xa4445459b8052 0x169e0148ab48b43 0x1c722d4c0291245))) (q (q (w 0xa439e45ab8052 0x16be01485d88b5b 0x24922e7c02915cd 0xa452e45d98052) (w 0x17a60148bc48bc7 0x31822e1c0290b85 0xa461d45eb8052 0x17ce01489be8bdf)) (q (w 0x30e22fac0290f81 0xa434145f98052 0x17f60148ad68bf7 0xd92259c0290965) (w 0xa444743658052 0x93e014824e8bff 0x1592300c02913b1 0xa456645658052))))) (q (q (q (q (w 0x171e01485c68c07 0x293a308c029157d 0xa409646138052 0x185e0148d14825b) (w 0x22ba30dc0291a1d 0xa468b461d8052 0x190601487b68c53 0x42a322c0290d31)) (q (w 0xa4697410b8052 0x1c601480708cab 0x119a1e2c0290789 0xa41dc44678052) (w 0x19860148d308773 0x31a189c0290625 0xa411f40c78052 0xa1e0148286847f))) (q (q (w 0xae2161c0290585 0xa41c942b98052 0xa601483cc8727 0x33021e6c30d0ead) (w 0x73c4494663835a 0x19c663c882c8ccf 0x2372339cbf71661 0x1734211467d82a2)) (q (w 0xb5616a85948cff 0x1fc2341c34b0981 0x221422c468b8b42 0x2d3a347c79f0f2e) (w 0x5ea34cc79d12d6 0x2dca06dc0db02da 0x31743f8416d8a92 0x1b8e20a8b9c8d83)))) (q (q (q (w 0x2a5a1d3c1ad074d 0x140c47946fb859a 0x1c162818ca48e03 0x144a383cc5d1005) (w 0xb340964711859a 0x119e233841e825b 0x1c6e18f82070191 0x146a38ec25306dd)) (q (w 0x13d406f4723932e 0x130206fc7230ea6 0x2eca391c6af1256 0x1f42ec472f89a2) (w 0x1cf604385d88e67 0xc34211886706c5 0x1c5426586408e87 0x22da3a3c5951766))) (q (q (w 0xc7400847499a52 0x3a3b0c3bb0636 0xdc43b3c31b063a 0x23cc0d2801286e3) (w 0x1dde34b891c8ee3 0x21d458c47858aa6 0x1d2449389e30f43 0x2ba23a4c78d17a6)) (q (w 0x1a5c3c6c1e71406 0x1ebe3c787ab8aa6 0x9f44418211113d 0x1a143d7836f06da) (w 0x1d2601987490aa6 0xdb42a983030eed 0x31bc4f1803b0206 0x1e023bbc17f09ee)))))) (q (q (q (q (q (w 0x28d412783c10122 0x1dcc1668145146e 0x190c38786e5007e 0x154c0af858d0d0a) (w 0x13b426587770ef2 0x13dc63789e30076 0x140c478477782fe 0x1ff433189bb0d3e)) (q (w 0x198e27b8c6f0472 0x1a5c3d7c1e715d1 0x33ac47a87b38aa6 0x1a7c281803b0f7a) (w 0xdb418189bb17a6 0x1ef62ec803a8f6f 0x2e613e807d0172 0x22a40cc84b111e5))) (q (q (w 0x13dc3bb80b90f83 0x2e63db89bb06de 0x2df402c861501f1 0x26ec1b680b9029e) (w 0x2e627b87770e92 0x1d260c880fb0a25 0x1c023bbc11713d1 0xc2c16687491376)) (q (w 0x1f6c54c8cc3035a 0x2e463782390cc6 0x17c425c40b989ee 0x77c14482668973) (w 0x60e0c18bfb0c62 0x154a331c2cd07c1 0xb8c3d74417882e 0x93c10982190306)))) (q (q (q (w 0x1a5c20b81810bde 0xb620c0c5530d0a 0xcfc0bc82eb01ba 0x60e4c9856081bb) (w 0x4c47981af11e1 0x106020812e882f 0x23d2380c30d06c5 0x20020b2c16102ca)) (q (w 0x1d26181830d06da 0x33fc41a47b7980e 0x2e4c2b088650f6e 0x1ede0ec81d703a6) (w 0x247a3e3c67d0075 0xb523dbc7b709ee 0xb8c08845738ae6 0x122c60386a30e72))) (q (q (w 0x2234432892b0a0e 0x1ee45c985610b0e 0x74c49d893d101a 0x20d420a81d903ae) (w 0x1edc412840f0a6a 0xf4c29b41118066 0x1b5c37385231062 0x13644c9848f06fa)) (q (w 0x2ecc2b08bab09ae 0x203429485331726 0x1edc412872f1032 0x75c088893b127a) (w 0x44601981d903a6 0x6444dd8b6b1229 0x338c0d7811318ee 0x74c1c181d91636))))) (q (q (q (q (w 0x20941c4838703ae 0x1c643bf41918f6e 0x20942b088650ca6 0x76449d8b930f6e) (w 0x2f32283c1d303ae 0x7641b78749180e 0x194c3bf8191177a 0x1edc412856110ca)) (q (w 0x75c0ec893b1726 0x2452088c11103a6 0x236446b850700c2 0xe0c088879b1376) (w 0x194c3bf8389070e 0x1edc412856110ca 0x75c0ec893b1726 0x103c238411183a6))) (q (q (w 0x74e3718bb28323 0x23ca0ebc28f0e79 0x22dc04981d999a2 0x17c03481768707) (w 0xe1e0d3880480bf 0x13921c4c46502f1 0x1aaa232c75d1612 0x6843b945078ee2)) (q (w 0x75c00945298f1e 0x1e8a299c6ab0d8a 0xdb229acb510e82 0x266229bc1750252) (w 0x27dc03846a3805a 0x34da038c79f0f22 0x1d743f58829051e 0x154c5d98685104e)))) (q (q (q (w 0x1b8e57c868a851f 0x4445268a4b001d 0x23940f386e28e33 0x33e41a046e38ac2) (w 0x56408d87398222 0x2d8c21e4741800e 0xd401683ef07da 0x32240be43ef8a66)) (q (w 0x3244094876704a6 0x292c2ef836d06de 0x1b8c1c6896112fe 0xfbc00387410236) (w 0x4a6088825901f6 0x4c3bb869d0d89 0x1c3c0948119125e 0x2dfc674412982be))) (q (q (w 0x1f456941198232 0x1aac47981a509e6 0xd435142538026 0x5ea129c0fb04a6) (w 0x2aec02e806b15ca 0x1c05287411386 0x4a401d811904a6 0x8a43b38cfc80bb)) (q (w 0x17401941198222 0x1c4e182350232 0x17608880a501be 0x4444af82ab06e1) (w 0x214c198805c8233 0x2944e1806b0232 0x1760888483000e 0x4661ea815b0991))))))) (q (q (q (w 0x103403080590a6d 0xb3463387ea80c3 0x199463f81e70602 0x4a62b088e50b1a) (w 0x239409486630f1d 0x121403041298ac2 0x1c62030c0070236 0xd040198129148a)) (q (w 0x1a408c80df01f6 0x46c02e803b00d6 0x444003848300c2 0x18613e87bc80bb) (w 0x2c32035c111024d 0x271a08cc111124e 0x253a08dc9770b16 0x2a0c1a2817d07f6))) (w 0xc941bf832305de 0x162c4f741278222 0x83610682b50cce 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12885426223),(1,12987016787981905428497),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(10,1612351896101412911),(19,114910240563337),(20,2535566149850446600695562811752479),(21,534853572365972554773314044048),(23,8892389113697800683695),(24,8855301933380123099169),(25,114),(28,1139531657909903416),(29,1425454),(31,61150613720271799803629464322828394520),(32,6789163011584847675527),(33,129207314538631),(46,869281599635734667),(47,120959903367307),(48,11879694350),(53,1843345),(54,114362967793803),(56,8855301933373612883998),(64,129204361617547),(65,7890565457472423925014783756255249),(66,2515288693821595278891962281033762),(71,163421989087055435124835434502),(72,15772237867),(74,1058448728514699406),(76,1085481871218172046),(80,202322018705516),(87,10671562891),(89,15100739608),(90,1085497817961980074),(91,990906828866093201),(92,1139532211961094177),(93,8855301933380122443806),(95,1008926723255050264),(99,409868250168680467),(101,14905446625006609326090),(102,1026944424931360910),(108,10671472663),(109,8117549279416155209866),(110,14765482138),(111,1868001),(112,139104396083376),(113,129207314342035),(120,269898132162440588308129267722),(121,7084265879117853933632),(124,6641544023548787572875),(133,247607957531388113819781029905),(136,229),(140,869293695941599400),(141,9298244493371564720296),(147,72845898122517878878306456),(148,554663030919919803778461982742),(149,4624936612328326437093035213947016),(150,517972784979501082),(154,13288718411),(156,8670987648569288564911),(165,222849156487367540645478612998),(166,94018915754118),(175,413),(177,1053962172861079694),(178,8080511661237051899962),(179,986393883255758912),(180,1139531664017686696),(181,96218677174414),(182,1612351896101412902),(184,10201333784),(192,2332756909094401321017738948517919),(193,371),(195,1288047087694594070),(196,1288047087694594062),(197,792729752825872427),(198,806240551976616082),(199,109417121718537562224418858),(200,1657439569421631592),(201,2398342472748729884694),(217,80273610948643),(222,1026919682631073959),(223,94018043199622),(224,1135012667066310720),(225,124804368777350),(227,14905419600110310195234),(228,92918531571846),(229,15101288664),(230,99515601338502),(233,153824247165833034845174636128386249146400),(235,62125561339921),(236,67706930159792552986853409),(237,194621209395299),(242,132506252083345),(244,128657894252640),(247,139102382350491),(248,11275657350),(254,196819158507561),(256,32040223946946570214768650),(258,111830250518345513156714546),(260,106115221495945),(261,1139543212648169641),(262,9298244493372705677481),(263,864775251229229120),(272,163425616307353245215308726278),(273,10994736874783114616842),(274,10994736881380184383498),(277,1058442681200779432),(283,129205166882955),(284,1008911879848075288),(285,1053937981860438154),(286,1053944578930204810),(287,123617277192009960051195936),(288,196825936961574),(295,63225878364186),(298,3914950763908924189811467533164577),(301,123709621993496),(306,8264852962146884255774),(312,7505387883296789250697935456788507),(320,61484137663792735275636012979342237723),(323,1159774879388893291002079090014089106992414752),(327,4868357728521495195499576080850976),(333,2271877479334687806636249575604240),(343,99516138332300),(348,168799163856272482235711170389340238168098),(349,15100747921),(350,8855504605810728960144),(351,1080969475833340048),(353,20771215915284526485638328258983624721),(356,1024117),(357,117269494288334069109948482),(360,11289920815357093109778),(362,63229167231018),(363,12483723443),(364,12081062034),(377,8633913992245169840270),(378,1302663),(386,52174531574135881825911143057185972270),(393,29231147873723330936595397665455919958160799113222),(400,118757524660360),(402,12416557208),(409,1085492868750581899),(410,11585690221133783449626),(413,483379),(426,307039355139028688265558687778),(432,2535581005131877314506286954930210),(433,1441187618913452064),(434,71946493676246668789299004826024402958),(435,1441187618644951072),(436,123707944271896),(446,14794739153262386675778),(449,67706930159792553322397729),(451,8855301908088200896543),(452,117112149590164),(455,179225227747334),(456,8892384591956231471278),(457,931042134998164101646697111585),(461,87421376143384),(467,1008889885924794401),(470,711652313672458273),(471,16980385945),(473,13208949726246301384768),(474,13208949722947766501434),(476,113648324914420262663290910),(477,68916926097749931902288020),(479,12550791307),(481,1058471271926030475),(482,8855220860884946976800),(483,1026942225639629000),(485,72543814029835498313605153),(486,105562780409872),(487,1139539913509396685),(491,14832738439),(494,1080970025119187088),(495,1585320401054597152),(496,170427658133526),(498,1139542662825017516),(500,2535585960821227810188572269756449),(502,13758939278),(505,11142702702670161240106),(506,1058470171273437386),(507,139094730735641),(508,1585320401323098144),(512,87421510402094),(523,67706930105748257946779681),(525,4169401058205087760416),(526,206715166064696),(527,206715971502168),(529,206715971502136),(530,9335137998013335986347),(535,1085492869623087313),(536,9335133493865765150865),(537,1085492868750647441),(539,123709555286161),(540,11585037196439035723823),(541,132504104542361),(545,123705258926103),(546,1522266157712302098),(547,34714767393885933500563570483212995619966648000546),(556,1657386792527724592),(559,16617236399593237087901235419493253126),(561,125359426855066),(562,871585958248666644077842006032),(563,930968692754631525072531849304),(564,132505983983792),(565,995414278193504406),(566,864778549764112448),(567,1139534415481421978),(568,1657386792527921232),(569,8043753310218397859986),(570,11438062285275519262770),(571,9298240006262598221958),(572,1008893188151312417),(573,972892981723054215),(574,125359426797777),(576,9335110972568892022937),(582,123314123386405014953541657),(584,132506252296334),(587,1711436585663037532),(592,139102986379445),(595,132506453704913),(596,1135036314016243866),(597,477898052143236696720227385366),(598,44131105699797613446176793),(600,5866744738157469376545),(601,50583642456090),(602,1558296054712582170),(603,1711436585126035516),(604,1139516821147426961),(605,9335137998015148335280),(606,1657386792527921200),(608,1711436585663037500),(621,307039356319764441765379637314),(622,1053947873639292992),(623,1026944424931451080),(626,1585320401323032608),(627,1711436585662906428),(628,139104395944141),(631,1657386792259289136),(633,17594266599438),(636,139103523545288),(637,16980476104),(639,563013731606028348),(640,37782510945674365235363871),(641,10671497351),(643,67705675727151245697269793),(646,9298217465177468952718),(647,1693416687716180024),(648,53332488683552),(649,3758506006),(650,20605305834445075151186452002658992134),(658,29319845736440270149648410),(659,24025776169),(660,6862900447730471485473),(666,623987672086694262817761796126),(668,7785349176),(681,432),(682,114358941212808),(683,102816149790893),(684,15638003880),(686,111063963394207),(688,420),(690,58830449360938),(694,139103993176234),(697,563013182924087338),(702,13960298511),(703,13577366650333038387277),(705,277331515939561726010775109666),(706,61147003104703472063191119724500549698),(707,416),(710,428),(711,8892357563211104788655),(712,15302664408),(713,1441220604597805088),(714,424),(715,32438948806682),(716,1080994218401956012),(717,17594266632214),(718,9298240006267967209642),(720,63229099819046),(723,63779392733266),(724,32989308665882),(725,481918149437308975),(726,35738154827808),(727,113652751979875015265288244),(733,9298240006267967332527),(736,104576326593708772664172570),(737,32989308600346),(739,63779392602162),(743,26391433527334),(745,1666400589322141749),(746,132506453811420),(748,3221610510),(750,11142342363015744405542),(753,517249969260297448407461202620828797698114),(756,436899196801646618),(757,13873032509602518220856),(758,1360193202686386218),(759,63225945612314),(761,6980042808),(762,292764765259038737),(764,409860003831472150),(765,3154460686),(766,96720965439677298989531168),(767,35737886392352),(768,1193225992035504769351963476334033625973735442),(769,96722736381154319414001696),(773,139104597278829),(775,12953477266),(776,14020088509751536082989),(777,35738154893344),(778,101716973535372),(779,7785349145),(780,37783174906860530036899862),(781,1008893188150919218),(782,409860003831472142),(783,76171182126798502743130160),(784,8670996659618042036398),(785,11806425149670160719904),(786,911200040096166680829572685872),(787,14351864145614343323654),(788,76170591758938245439946782),(789,14499438098204019736582),(790,837748149664858128),(791,96768768655495),(792,14315123789751604543522),(793,1396179110765961254),(794,14942159955973048975366),(795,15089733908562725388294),(796,15089887040847405711394),(797,139104596926637),(798,105564861620288),(799,96217938993297),(800,111230510447945214348632144),(801,3547451),(802,11806970155047147929632),(803,129206576095371),(805,128657693171867),(806,2066260533831104929806),(809,206715971444761),(810,481918149437284378),(812,3514649),(813,3547417),(814,3288653839),(815,10671538321),(816,13577312604387119996975),(818,3514655),(819,9298244509315087335593),(821,13873032530498339897440),(822,1067482318263115918),(823,4237311748180376987190259328016845738881646626),(824,1135030261601239129),(825,1139516821147656367),(826,120960977158283),(827,3186987),(828,16980385881),(830,12550791327),(831,1693422187086413880),(832,8302007695911230292104),(833,14020088509751603241019),(834,3547439),(835,136128400686889749762659555718424179056646),(836,3186995),(837,8633913959253377761318),(838,247607957310045204831870730246),(839,911196412728069753011326812190),(840,12953485464),(841,1139540460647653546),(843,3547447),(844,896339316432751875460639875102),(845,1026944424931451089),(846,1657386791789256721),(847,10671497355),(852,8634085138376321482785),(853,711649014735487006),(857,11142315338119445266446),(858,3547457),(859,12064621012759039246370),(860,15101264077),(861,14647165200672710262850),(862,3318099),(863,14942313105852063088706),(864,108207494769468566795665455),(865,15052993570294320398402),(866,1080944184179867760),(868,132506252443864),(870,123615100291544634567647238),(871,1360184401426079791),(872,32039338462675541940060166),(873,29922832695026112912244742),(874,87421241475118),(876,1053922586415644778),(878,132502963200105),(880,3383643),(882,3514715),(883,111838108835827811588194388),(884,5132043909858622603306270062854286),(886,117269494144196338226946082),(887,8412526041763293757582),(890,8892357570357997478059),(892,3449191),(893,8633940981403917746235),(894,86871619608606),(895,3416427),(896,175926223011872),(897,3481963),(898,1008893737504481376),(899,108207494796490164559937583),(901,307042983687456028022492430370),(902,563003285842886688),(904,63225878478870),(905,16980386008),(906,3481969),(907,132504641192071),(909,62871227002949918394515592),(910,12953428109),(911,2515308503280075497729613917339700),(913,1445724207648178236),(915,8265123235304366096417),(916,1697920285397155862),(917,9298244509316631060680),(919,563003285842821152),(920,9298244509316631068872),(921,9596960815),(923,68727195009084),(924,106115422699673),(926,26391433437201),(927,1085495067169652879),(929,522474735742189600),(930,1026919683100868776),(931,76471679362562207540445216),(936,31737402160198258094604322),(937,125359426871496),(944,4624936620792283013003277117849747),(947,8412584594056007590027),(951,11745353875),(955,1008893737839968352),(962,3758481430),(965,1053945129088696492),(966,1396221995074936879),(976,58337312412496896512434206),(978,13429788193594314203180),(979,129206374768782),(981,106110590083119),(983,1396179110363332655),(985,63225878478895),(989,3416435),(990,11677335566),(992,67705712620639393384841249),(994,563012083009585200),(995,12550660142),(996,282270278373146871828672757766),(999,122105197422654854925770786),(1000,129206375014545),(1002,1135030266232520905),(1004,1085497815613186190),(1007,16175046861),(1009,14698373290),(1061,8855446057364291846193),(1062,1080969473349263407),(1063,24025825315),(1064,125359158403281),(1067,3383583),(1069,196820165247014),(1070,1080987066072694873),(1071,1085473624813813926),(1072,792729753027223687),(1074,3449209),(1077,8264979067335235330075),(1078,125358889861273),(1079,1080943079768596527),(1081,9298240005718076661856),(1082,106114617516185),(1088,105563317223446),(1089,12550873258),(1090,8855148803293056737310),(1092,3481959),(1094,7785554008),(1096,1139543212648333488),(1098,7583957040),(1099,125358554357905),(1100,3547423),(1101,1058448728514674830),(1103,166029477404714),(1104,12550619179),(1105,11806425149669892284448),(1107,13959807047),(1113,15101173908),(1115,1008911880251637793),(1117,124523528821360612035919904),(1118,170428664791078),(1119,1085463728873414798),(1120,1085496167688175814),(1121,1711436585125765173),(1122,1085492868750590150),(1123,1288082821822488590),(1124,1115127105272572521701011130259565041342824454),(1125,8154325639884241059904),(1127,1139543212648317130),(1131,10671571097),(1132,10671562894),(1133,129205167055002),(1134,11745353882),(1135,76168193357941247314985006),(1136,3514721),(1137,132506252411081),(1138,3449143),(1139,96218677321870),(1141,3416379),(1142,981883686357368922),(1143,1134987379708313724),(1144,864771402066083904),(1145,1008886590141939808),(1146,837749804301860922),(1147,837756952268292154),(1149,114362498277521),(1150,196819158614063),(1151,15101296793),(1154,139102986444973),(1157,3481903),(1158,13960298697),(1160,12987016787981636984849),(1164,227),(1165,129207784300683),(1168,2547999),(1171,12953444525),(1172,139102919499930),(1173,3416445),(1174,123158187999289),(1175,1302667),(1176,12550660235),(1177,1008912431483453486),(1178,96768768688287),(1179,14315123807345938333762),(1182,1135006073687965820),(1183,9298244509318241714379),(1186,120410080493710),(1189,8634121175970641477738),(1192,9335137998013403193519),(1194,132504104665263),(1195,129207314407559),(1196,14698143891),(1197,13960290446),(1198,10551749296938616569873),(1199,16174817453),(1201,1008911879848984609),(1202,129207314809030),(1203,120960977617035),(1204,129206576586950),(1205,1053929181941620766),(1207,1053965465825337440),(1208,1013431425616298014),(1209,125359426838732),(1210,1085497267669442729),(1211,132506990280872),(1214,1026942225639669902),(1216,12953526441),(1217,139102986444952),(1223,118757322809415),(1224,125359426765004),(1225,3449203),(1226,129207784661162),(1228,1053962172860842122),(1229,792727552393306248),(1230,123709823754385),(1231,12550660243),(1232,68727194976312),(1233,16980344949),(1234,128655746220089),(1236,13557153927),(1237,125359158419656),(1238,1134993975368638494),(1240,12953518129),(1241,138554571948088),(1242,14698143897),(1243,1053944579265749130),(1244,1139543212648317098),(1245,1302675),(1246,65289669010057027776749704),(1250,13288718417),(1251,9298244509314483323048),(1253,16174891209),(1254,102816753819802),(1255,10671538311),(1259,120960977551507),(1261,2170465435547780508135207559380998),(1262,8633913992245169733770),(1264,129207314825370),(1266,129207314727054),(1267,129207784259693),(1272,13356005721448725102666),(1274,1008908578830680115),(1275,105563719933982),(1279,8412661165696778182803),(1280,1666395090623021115),(1281,1581113),(1283,9335079442422691348680),(1284,120410080764051),(1285,9335079442422691348622),(1286,139102986346675),(1287,131957099675753),(1288,120960977617083),(1291,12765709902292852490266),(1292,12550832298),(1293,139103993348301),(1294,114362498146449),(1295,1657386792527863881),(1297,1414190210337841178),(1299,842269899086848134),(1303,12953452601),(1304,196820165476422),(1305,15101296785),(1306,94904624852840169098043423),(1307,12765561280205473407007),(1308,123617277192009961460531234),(1309,106114684625049),(1312,4362469408),(1313,123616834470152191827386402),(1314,106114214731921),(1316,1581105),(1317,12953493657),(1318,12953428113),(1320,15101264017),(1322,139104396075228),(1323,9298240006267967611082),(1324,9298240006267967594700),(1325,792729753094414482),(1329,14020088509202183315548),(1330,13577884622014814830640),(1335,1396217599444803643),(1336,96768768655505),(1337,34458075586179676921987090),(1338,16980475997),(1339,972877035583225992),(1342,14698373298),(1345,16174817425),(1346,12550750355),(1347,132506990485703),(1348,132504104665233),(1349,96218677100583),(1350,1630361895557636173),(1352,1666395641519816763),(1353,16443138194),(1355,1053947873706115122),(1356,1532063),(1357,1085492869623152852),(1358,562985691509030944),(1359,15101198489),(1361,139104395952333),(1362,128104917229738),(1364,98416425255046),(1365,132506923581645),(1368,11806479192865622130720),(1369,247605539200129040543652315146),(1371,196828218310694),(1372,16979435613),(1373,8633913992244431536262),(1374,132502963167313),(1376,16980517037),(1378,842269349062525062),(1379,10671571089),(1381,1058456975590146186),(1383,102816082509963),(1384,13960044683),(1386,64383048328715367900954771),(1388,87421308977176),(1391,120407194738827),(1392,8855274904080005603375),(1393,11031603344631304355874),(1396,1396179110363332646),(1397,1657386792527601711),(1398,132504104665261),(1401,1135039612953632910),(1405,13651644576712425685042),(1406,129207784546474),(1407,13356040359),(1408,12550660246),(1409,1085496717980688557),(1410,562985691509047338),(1412,9298140877039728304144),(1413,8412584591307564245134),(1415,837768498281513018),(1416,96217938993287),(1419,102816149790890),(1420,810742502202261534),(1423,9298244509318241452204),(1424,7969898747490334834823),(1425,102816753819818),(1426,102814606057612),(1427,120408268595347),(1428,138548129734672),(1430,11745353863),(1431,1139544862251368620),(1432,9335133471323024957615),(1435,1139542662825058476),(1436,96768768532615),(1438,120960977551499),(1439,196825936887846),(1440,80274080784414),(1441,8633913992795529773222),(1442,202317723697200),(1443,125359158403214),(1444,7969898747490334834833),(1447,13355929156955920621615),(1448,9298140884736309698590),(1449,129207314808974),(1451,711652310518538270),(1452,96768768434215),(1456,8892199937224012447774),(1457,1053962173062168714),(1459,896308694488260742),(1463,91819892392071),(1464,1053962171317567647),(1465,1612351895698735142),(1466,1058471271455735950),(1467,130305752514731),(1468,96768767614991),(1469,132506990543048),(1470,10671472779),(1471,11745353867),(1472,132504641331335),(1473,96217938968721),(1474,1819518574713471015),(1477,14564327626),(1479,125359426871513),(1480,139104396075208),(1482,124806650757288),(1483,138554572185712),(1484,129205167063215),(1485,129758144053323),(1487,16980476084),(1488,9298240006267967250602),(1489,8855148803289835233310),(1490,120410617364555),(1491,1396179110363332630),(1493,53332220182560),(1494,810742502202212376),(1495,1053941280395296874),(1496,1026919682631098536),(1497,53332488618016),(1498,1008905284121591904),(1499,990904079751479440),(1500,28455182449),(1501,563012083009732650),(1502,477896845173195353846318374943),(1503,132506721845393),(1508,12987070831177367224352),(1511,94018513068170),(1513,12953444497),(1514,9335137998013805895825),(1515,122408351372412926619615298),(1516,747805852612901954708832616486),(1517,123315045737123898500644930),(1519,1842027227001487394),(1520,12550660241),(1521,96217939001489),(1522,8782877617357913024862267493269518),(1523,106390084321065885076029457),(1524,129207382007955),(1525,3689785712839133552646),(1526,129207314808967),(1527,117570471193471488694116358),(1529,132506990280849),(1531,16174817455),(1532,792729753094307879),(1533,14351864145615215845386),(1534,1085496715766096047),(1535,97318390153364),(1538,132506453811353),(1539,206715971575864),(1540,196828219367462),(1541,132506721984657),(1542,170427658133545),(1543,767614100101202774585883484187),(1545,62126769430560),(1546,29923017198497846049980422),(1547,123323641982917586045755399),(1549,122406174417886809864421391),(1551,15200626076826045120544),(1552,132506722246832),(1555,76170370280882236046180384),(1556,1441187618040840209),(1557,1441187617638187025),(1558,1139543212647989422),(1561,12886147129),(1562,508942496047685664),(1566,105565598990393),(1567,120957890150545),(1568,20771215915288153484462613428554760226),(1570,986405426718515340),(1571,7584022584),(1572,1085492869623152844),(1573,1053947870619107366),(1574,747788327911460538984306098190),(1577,594245071879327059109264850984),(1578,936828446481719311),(1579,1135039055009611832),(1581,1026919682966642856),(1582,1612351895698735151),(1583,13873032535990797680696),(1585,1139544862251368629),(1586,68727195140188),(1588,8855491099955487432747),(1589,708177872841491411418101317646),(1591,1008911880251703329),(1594,1139513522142937256),(1595,810742502202146832),(1597,837753100084912186),(1598,12953395353),(1600,76170370100764090078830625),(1601,106115221528721),(1603,9298140900131283918875),(1605,8412584594056007590023),(1610,14698143894),(1611,13651725653608265285682),(1612,125357279051947),(1613,8670987639219748421766),(1616,1000289707918863523600560095266),(1619,1026944424058912921),(1621,3408064),(1623,108202698228690487167516744),(1625,76170370064718250629636177),(1626,8855419042361449373723),(1627,277331515939638287204775952418),(1628,8633913992243559088167),(1629,792375319292005978597656698912),(1630,196825936961634),(1631,3506368),(1635,9298240006267967594643),(1637,101165338615944),(1639,139102919475354),(1643,12550774954),(1644,9335137998015013798062),(1648,132502896590993),(1650,93469629595694),(1651,129207314751630),(1652,788217355763269766),(1653,125357279109279),(1657,16980386000),(1658,9298167939323516395550),(1659,1062978719843836079),(1660,125357278978201),(1662,106115221545105),(1664,139102986330258),(1670,981868287690530839),(1672,8117549279416155275410),(1673,837753097937174585),(1676,4612208498113751294043),(1678,131954281152569),(1680,1441220604597854240),(1682,1026932875495366792),(1683,7748434236364347834515),(1684,8265010639266368323617),(1685,139104060342452),(1686,9335065932722649694272),(1689,1630361895557537869),(1690,1053944575104409658),(1691,1360145915297792047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521993 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a658c873d0075 0xec096813b11ad 0x1e2c63b8b0f0452 0x2bf413e82b7175e) (w 0x1d140de811b10be 0x49c18d895f1762 0xcc5518919041a 0x46e3ef836d0222)) (q (w 0x21b2093c1110715 0x44425441bd8222 0x8a60888a0a841b 0x11f211ac11113fd) (w 0x4444b942538222 0xcc6088842e8647 0x3a008c1110021 0x444005400f8222))) (q (q (w 0xd1608885d48017 0x21421b8c1111535 0x4444d5438b8222 0xfee08884f887df) (w 0x1d12217c111168d 0x444503443d8222 0x12a6088869a88fb 0xf1a253c111094d)) (q (w 0x44458543c78222 0x14ce0888bb089f3 0x137a29bc1111189 0x4445c744df8222) (w 0x175608886f48b17 0x10ca2efc1110ea5 0x44409544338222 0x198e08886ee8257)))) (q (q (q (w 0x33aa25dc1110975 0x444602469b8222 0x1b8e088897c8d47 0x118a377c1111321) (w 0x44464c44638222 0x1c660888c5a8deb 0x225a1ddc1110775 0x4441e1473d8222)) (q (w 0x1d060888cf88787 0x1202374c1110dd1 0x44464544818222 0xcce08883328e8b) (w 0x2dd22c7c1110b1d 0x44406647498222 0x10c60888430819b 0x2242310c1110c41))) (q (q (w 0x44465347538222 0x37e08880de8ee3 0x31222c8c1110b21 0x444692477f8222) (w 0x1d8608887608f37 0xdc2088c1110ecd 0xdc61c2837f0bbe 0x173a3b3c1e91769)) (q (w 0x2ba401947b783ce 0x77406c82fe8f73 0x2b42b088e505e6 0x36650188dd0cfa) (w 0x19ce019867313e9 0x21cc1b780a11051 0x57c30d870f0ce6 0x26043b380d90636))))) (q (q (q (q (w 0x271a050cbf706da 0x1a1c09240d98cce 0x1e8230dc3e70246 0x462333c9271496) (w 0x1d4a08cc8751496 0x19ce186836704fa 0xdde1bb83791401 0x19f601981838306)) (q (w 0x17fc0d18a990f25 0xaac15687f90eb2 0x33dc05a85b904fa 0x246433e87e70466) (w 0x33dc2d8802e8cfb 0x60c3f3402f9232 0x60e019867d005e 0x15142d8c8890b29))) (q (q (w 0x1a1e3e9867d83ce 0x60e1bc83730306 0x19f61bc83730cf9 0x8cc552802f0b71) (w 0xaac18687f8805f 0x60c33e87d3005e 0xc344aa87f8805f 0xca0c1c1830606)) (q (w 0x151437b87bb06ee 0x1f9c0c187d303ce 0xbe1bc8373005e 0x1ad418681af06cd) (w 0x1d642da827d0aa6 0x16cc214880b085a 0x158437c853f0a8e 0x1c0c2af857106e6)))) (q (q (q (w 0xbc40783790b2a 0xaac3fc418386ea 0x151c2b885b50306 0x1be4381853f0abe) (w 0xdd41b985610b2a 0x1a1c017880f06f2 0x28c2017c37906e6 0x20441bc83730b62)) (q (w 0x13742b2402f805e 0x40c2cd41838ab6 0x17fa0d7c77b0f2e 0x17220d1c2990346) (w 0x2fb21b9c53f131e 0xdd652c83d307ea 0xf4c206847f0451 0x226c04a81f08453))) (q (q (w 0x49c224847c812b 0xdde2258ad483e3 0x1c9405c89ad0ca5 0x1dac5ab815f0a22) (w 0xc444d943798996 0x19bc23343f58926 0x31941a683e9061e 0x1db43c185cd0e6e)) (q (w 0xfd43b987790f0e 0xbc0af87250e6a 0x73e0e7822a861f 0x1dd43ab819d0f21) (w 0x32cc423422b875a 0x1bac1ef870d0a22 0x173468c434d82be 0xeb63fd88091006)))))) (q (q (q (q (q (w 0x74e017835d03a5 0xfd6149829706a9 0xbc26784cd0e3d 0x292c522893c88cf) (w 0x1ac3b445b3949a 0x1e8c0d0819d105a 0x201469087f28cdf 0x3474309467d908e)) (q (w 0x1a1e0af86ad0c46 0xbfc07d865f0789 0x158447281e71a3a 0x6221e2c25906b2) (w 0x2fec60d826900a6 0x1bb43e783c500e2 0x11d417f80d305be 0x2904472890b0cca))) (q (q (w 0x15842ca858d0d0e 0x1f0c419825903ce 0xf1601783591a3a 0x2acc08481fd05f9) (w 0x15942af82470442 0x1bfc29185bf095e 0x158437c88e50b0e 0x11d6017813f0286)) (q (w 0x153c29f839d083d 0x153e0a984628a7f 0x1bde17e8921030d 0x315a38fcccf108d) (w 0x181464b47599a3a 0x13241e0855f0ae2 0x161c29187030f76 0x20fc01982c10b2a)))) (q (q (q (w 0x1d9e074815713c2 0x1f0c3cf80290e3d 0xa601787f31066 0x211c58283f31009) (w 0x11342ca890b199e 0xb34014803b02ae 0x20fc019803b18d2 0x1fcc0ab844d13c2)) (q (w 0x34743884029964e 0xfce01980fb0fe6 0x1866081819f0c31 0xb5e3b382ed05ad) (w 0x3bc3c1830b0c31 0xcc40283f301d6 0xb5c014879f0fe6 0x55c2268ccf108e))) (q (q (w 0x1fcc38880328617 0x3ac07787830206 0x1e7c0ab844d05ae 0x3bc3c183110052) (w 0xb5c226815701d6 0x1c44501830a8053 0x1fcc019802901f6 0x148c45085648053)) (q (w 0x20fc01484c90782 0xcc0ab844d13c2 0x3ae291883e8053 0x164447f84a30bbd) (w 0xc2e01789da85af 0x18d2002c02f0009 0xbc31b43f3805e 0x161601785848947))))) (q (q (q (q (w 0x1aea26dc02f09b5 0xbc1be4619805e 0x18d601786be86fb 0x1b0a31bc02f126d) (w 0xbc31346bb805e 0x18ae017862a8c4f 0x88235fc02f0d99 0xbc3a84221805e)) (q (w 0x1b360178bd68d87 0x306a38fc02f17b5 0xbc5fd4751805e 0x1a36017868c8ecf) (w 0x52a3c9c02f17dd 0xbc2f1414b805e 0x1e8601787c88bc7 0x12321b2c02f06c9))) (q (q (w 0xbc1b0448d805e 0x1456017851486c3 0x180222fc02f08bd 0xbc4644601805e) (w 0x23e017808e8f93 0x111a085c02f0215 0xbc1894447805e 0x20e01780828627)) (q (w 0xae2143c02f050d 0xbc16142b9805e 0x1f360178c408587 0xfa2165c02f0595) (w 0xbc0c043e9805e 0xbe017861a8303 0x1b1230dc3530d85 0x3402e47d3814a)))) (q (q (q (w 0xe9e28283a680bb 0x3e2312c59f0c49 0x103c3e240f9801a 0x1f40498c4c8faf) (w 0x1f762f787e48fb7 0x24644a283c31575 0x2941ea8007077e 0x1f861ea8944814b)) (q (w 0x210c4018d210fe1 0xccc0f387da8fcf 0x154c34284c707de 0xd0462289190c42) (w 0x24c052803b08f2 0x1f84051805900c6 0x112412940a387aa 0x28c27184c30a3a))) (q (q (w 0x12a448640a387aa 0x94e1ea867509be 0x10142078341051d 0x112403180930a6e) (w 0x131c26589190786 0x1f84051825307aa 0x132423f80a50076 0x4b43aa409387aa)) (q (w 0x1634332895d0ec6 0x4b401940a38076 0xb3c18040a58f1e 0x24e0ad809284a7) (w 0x70c0498be91935 0x18da147c9d70126 0xbf428782cf0c4e 0x1e1c24e86b88667))))))) (q (q (q (q (q (q (w 0x16cc3c343c38cde 0x69c0d087691012 0x1e8c1e1882d034a 0x69c528882c8787) (w 0x6f43d185b31012 0xf561e1866f0f0e 0xedc1d5832108e5 0x1dc427185df09e2)) (q (w 0x1da40d2882d0a36 0x19bc3c381bd07aa 0x2dca190c7a30786 0x33428e43ab8b62) (w 0xec05388de819b 0xd4c18b86308787 0x1ab42c985ad0bfe 0x173460343d582be))) (q (q (w 0x20a415d878288e7 0x1e7c01881a7033e 0x133c22f4031900a 0xfe41ef83a5002e) (w 0x196447081250246 0xbf437b804d0d2a 0xaee08181a10c9a 0xf7c00b8143005d)) (q (w 0x4940c388c707f2 0x68432c866511c2 0x16fc29240178206 0xdf41688143099e) (w 0x193c32886890c4e 0x64067846101da 0x68409281230752 0xccc3d0401985c2)))) (q (q (q (w 0x50c00e84cf0746 0x61c46383f907be 0x195c32d88570de2 0x107417f82e10032) (w 0x5c39686950ca6 0x124c0d081030576 0x663138630802f 0xbe5f683d3051d)) (q (w 0x33a2067c36f0471 0xaac08c418796de 0x292c21d82548233 0x8e6282847912be) (w 0x9563b281a50f3d 0xea079cb1101e5 0xe1c3cf42bb8c7e 0x1f940d3878e85a3))) (q (q (w 0x1e8c0d3880885fb 0xe1e43285608667 0x31921d1c2b905a9 0x15c416a443b89a2) (w 0x81c1788b1888bf 0x118629d85c485e3 0x9d418181dd05f5 0x1a8419b821106d6)) (q (w 0xe213ac2cd0d2a 0x5143f243378996 0x7d414d447f8ff6 0x290445e83470692) (w 0xa7445b44a98e02 0x2ef4333429f853e 0x21d41b782a9053e 0x45401e8a76853f))))) (q (q (q (q (w 0x2e44d186168987 0xcc18889a10cde 0x260a0d0c1a116ae 0x124c30b40b98172) (w 0x173430b44df9652 0x1a7c47784930a1f 0x26ec05c84df0a06 0x68601981a10356)) (q (w 0x6ae226815713c1 0xb34574811f0601 0x137e67e803a823f 0x14961668a030a25) (w 0x12c60cc8b7d0961 0x320a29bc6970601 0xacc1b74325864a 0x11e40d08325175a))) (q (q (w 0xaa406742b38a0a 0x1db43be81810076 0x1dac282803308f2 0x2a0c3c140cf8342) (w 0x6842828479019e 0x1a1401f8786819f 0x57c2a983e90e1e 0x33c2948a830f06)) (q (w 0xacc16d836d0606 0x1db423c876b0066 0xc3a01fc5050342 0x1ef2067c59f1532) (w 0x1e0c1b7827d0556 0x2fc05c8c81019e 0xe6c258807d0a0a 0xfe019803f0342)))) (q (q (q (w 0x23ca05cc9bb0e09 0x26ec4978777139e 0x16430a80f8817f 0xdb40ca81970eee) (w 0x1a5c08f8032819f 0x29c01d81e70aa6 0x53c3f588f30f82 0x2e44dd817102a2)) (q (w 0x29e01f80cf007e 0x171431385310c61 0x6dc16682130432 0x3fc31340cf8da6) (w 0x93c2928219020a 0x6c40d986690066 0xd6409d89bb11ee 0x2c40bf803f02e2))) (q (q (w 0xc4428940f98a06 0x3fe47a8033059a 0x3e40ca80fb022e 0x3e6281803f02e2) (w 0x140c4cf81bf0681 0x3e634f80f902a2 0x5ea082c5250065 0xdc41ee411f8b16)) (q (w 0xf720d0c2590646 0x146c28f84f10662 0x3e412c80a70342 0x2cb40e68690814f) (w 0x29c01d8b7f1376 0x1bbc2078894814f 0x31dc3b282ef1166 0xdb413e82a30556)))))) (q (q (q (q (q (w 0x5c4493819d06de 0xee207cc06b007e 0x2edc01984f7070e 0x2c643cf82ef1166) (w 0xdb415182ab0606 0x1ac07c892706de 0x4143f540f9814e 0x28415481031732)) (q (w 0x5c407c84790f2e 0x154a07cc0a7007e 0x1e12082c1e70a6e 0x5c418887970206) (w 0x29c07c803b00d6 0x25c44ce41a1807e 0x25c20d8c49b0646 0x6c60d8851b086e))) (q (q (w 0x177c2c588e307b9 0x29c07c81a108f2 0x6ce31586c681f3 0xc440ce8c470ec9) (w 0x674623879e833b 0x146c1a284890622 0x29c0d0847901f2 0x2c3a01fc03f02e2)) (q (w 0x286401d83030f66 0x29142998bd306da 0xfc0198a4b149a 0x3e606f8d29014f) (w 0x4543a280410015 0x43c02e85068083 0x17606f80a7007e 0x4ba020c71d0081)))) (q (q (q (w 0x8d2097c31d0412 0x4403c879b16ce 0x17428380e7025e 0x5e40be805b0082) (w 0x3e406f80a7007e 0x56c0ab85068083 0x127c08a8b2080b7 0x141c5ff811080f3)) (q (w 0xec4243844d06de 0x17402d83bb0262 0xfbc275849f00f2 0x10406f80a7007e) (w 0x113c12b876080b7 0x11ac24381751a56 0xe0424f87d50762 0x4bc02440e786fe))) (q (q (w 0x37c053803f01ce 0x17402d804101f2 0xf1c1c58b8a8093 0x1240208131093e) (w 0x2ed2024c03f00ba 0x121a02ec2b10472 0x6f427e846b0712 0xfec08a839707ae)) (q (w 0x10402d804900f2 0x172020c0df007e 0x3c2834049856a 0x1241b7405b8016) (w 0x12606f80a701f2 0x20b43b481a50f45 0x39e36681c680bb 0x268413e850b1129))))) (q (q (q (q (w 0x12412a803306de 0x446053836d0606 0x7a41b787411741 0xc7402d81111232) (w 0x1242f880f901de 0x1041b680df014e 0x5bc482405b807e 0x44663e8c750e72)) (q (w 0x208c3da81810065 0x17408887970fd6 0xfc07c804100b6 0x37c0248829014e) (w 0x44606f80f91266 0xa7c1b782bd1a55 0x3e4024831d0222 0x16c02e836d01ee))) (q (q (w 0xfc02080df014e 0xec52485d88083 0x104024c8d900fa 0x10446c80ad007e) (w 0x277401d403f807e 0x2c1ca89bc8083 0x2e03b8075024e 0xf4261871b026d)) (q (w 0x22da02dc115007e 0xbd401f805b0a3e 0x17628f8c6e80b7 0x16e17a803f00b6) (w 0x17617a803f00b9 0x14642ef817300f1 0x4c407b800a80f3 0x22dc01e84c3026e)))) (q (q (q (w 0x16c02e811500f2 0x1faa005c2f5007e 0x25c030405b85fa 0x1dc06180c900fa) (w 0x12740de88b7007a 0x2e00582f5007e 0x31bc02ec06b0455 0x2e17a803f0016)) (q (w 0x22dc24e85df0a35 0xedc17a803f0456 0x1ac63740618016 0xfc030803d00f3) (w 0xfc02e403d85ea 0x113c23d406185ea 0x3dc28d84e30bbe 0x127408a81310012))) (q (q (w 0x2030c03d00c2 0x81c430803b0796 0x4dc261840f063e 0x45409880f70866) (w 0x18445b8c6f007a 0xf6005803f05ea 0x2c45b84990e79 0xbd40308c6f007a)) (q (w 0x2cf40ec400b807e 0xf601f800b13ae 0xfc005809303b1 0xfbc0de8b4880c3) (w 0x18404bc10f01de 0x22dc637803d09d6 0x333c190403d807e 0x31bc087844d02ae)))))))) (q (q (q (q (q (q (q (w 0xccc4164061807e 0x81c2418136814f 0x49c00780470182 0x3d407b8c3f037a) (w 0x56c03283d112ce 0x764276806f00be 0x31bc0058061014e 0x17e01e803f116e)) (q (w 0x10cc13e87c50061 0x11c06180c1081e 0xf4462286a9024e 0x31bc03783d900ca) (w 0x25a030c03f116e 0x764077817909d6 0x22dc637800b00c2 0x55c0ec4061807e))) (q (q (w 0xf402f806102b6 0x72a01ec00b007e 0x1aac0cf8369093a 0x17e005803f11e2) (w 0xf402f815b08c5 0x1860ab84c480bf 0xf402f844d09c6 0x6b456c8c94807b)) (q (w 0x2c01f88f311e2 0x17e01e854f12b2 0x17c4da8adf12c5 0xf601e854f007e) (w 0xfc08983a708d9 0x2740cc80b90d3e 0x2c4dd841680bf 0xfc4b180af007e)))) (q (q (q (w 0x6a43f2405f80be 0x1cdc01940658eaa 0x132c0d487690696 0x47a032c03f00ca) (w 0x23c2039c14f00e6 0x127412d8073095a 0xfc27a89bb0a32 0x1a02039c6ef0016)) (q (w 0x127446b88d9004e 0x7240d4836915b2 0x2c01f88f10026 0x19400040139376) (w 0x2cc08f871302f6 0x2df401d88d700b2 0xfc0098b7f029e 0x17a009c05f00e6))) (q (q (w 0x154a009c01300d6 0x2e6c50b40278d6a 0x1ff439380a7075a 0x5f405e879a80b3) (w 0x84402c83fb1a22 0x1524238824f0ae2 0x57c2c6870f0dca 0x1e4423f88050066)) (q (w 0x10b402d840f007a 0x108439e80f7084e 0xfc0098c6f116e 0x29c1fd860c80b3) (w 0x301c1b085710b96 0x1c94284848f08e2 0x15240af85f30e1e 0x69c3c4879913ee))))) (q (q (q (q (w 0x216a02fc03f05a2 0x1b7c0ee8495073a 0xb841088a4304e6 0xd7c2d485c30be6) (w 0xe4c04f827d06ba 0xf2c2a4803b09de 0x158438787250df2 0x1e5c414814502be)) (q (w 0x16402f87b51046 0x10b4213873d08a2 0x22dc02d8727023a 0x4c01e803f18de) (w 0xb5c1154059881e 0x4c01f80590856 0x8ac54f88b680b3 0x16428f405f807e))) (q (q (w 0x1ce670803a80cb 0x22fa04bc09f0075 0x29e04f8b7b16ee 0xba4693813b049d) (w 0x49c01981330896 0x1c640ec87d101ea 0x8445688bcf136e 0x2c13c827b054a)) (q (w 0x17c04f803f00b6 0x216c0ee80590026 0x102c1c680a70062 0x158437c809f0812) (w 0x4c032805900be 0x79c3dc4031807e 0x43c07781330606 0x1a5c0058383014f)))) (q (q (q (w 0x2ce01d803f0aa6 0x1aa2053c0a70075 0x1bc32380c50d9e 0xec05980a703b2) (w 0x154c34286970062 0x16c02c805f0016 0xc601f801300ca 0x11c2aa879b03b1)) (q (w 0xfc032803106fe 0x4c02c805f0016 0x8442908afc8063 0x1f41c685fb0a8a) (w 0x158437c87a712d2 0x3154359404783ce 0x79c02386a91a6e 0x16c01d85530d0a))) (q (q (w 0x127c24c812700ee 0x127401f805900be 0x36a023c0130062 0x1b4023809f0dc6) (w 0x12640938077007a 0xc402c805f093e 0xfc02f80790026 0x1aea009c0590026)) (q (w 0xab401d40318c72 0x5641168340807b 0x2c03a8b2503b2 0xfc45b8c6f0026) (w 0x5641a08012808f 0x9f43db40598026 0x8c44cd803b00b7 0x3c02280590422)))))) (q (q (q (q (q (w 0x31bc0098159055e 0x3e023803f116e 0x11466582070255 0x3bc15781770022) (w 0x3c0ec8155021e 0x22dc63780130016 0xdda007c047007e 0x114093801105a6)) (q (w 0x55408780ef1692 0x1dc0ec81bd0f36 0x22dc023800f00de 0x4c005803f18de) (w 0x461608512801f 0xfc007811d00b9 0x11416b8368808b 0x2b62007c00f007e))) (q (q (w 0x23c45808be1095a 0x4c007899f1262 0x2b62005c00b007e 0x26ec34f80fb01fe) (w 0x3e5f0865f0a06 0x4e03484bf07b5 0xea01fc5d701cd 0x257c5d7404597ee)) (q (w 0x11e181831d18be 0x210c2e68a4b06da 0x18ea02cc15f0e4a 0xc740238baf0b96) (w 0x1c94525836d06de 0x11e019805902be 0x1a5c03e8cb90601 0x1e0202cc55309e6)))) (q (q (q (w 0x2eaa02ec0470926 0xaa441f87630832 0x17ca02fc00b0556 0x20fc032cbab157a) (w 0xc44005805f188e 0x17602e80470f02 0x170a02fc0470d21 0x84c076851301ae)) (q (w 0xdf401f85f70ca2 0xf9c22e81ff09b6 0xfe4329841d074a 0x1c94091812507be) (w 0x124c18886570dd6 0x20bc3df84a502be 0x1e0402e803b0016 0xfe02f82db008e))) (q (q (w 0x10741d4871108cd 0x4945e483f90ca6 0x57c32b86eb0e4a 0x2c417803f1036) (w 0x11c3c084930622 0x1e7201fc05f05b6 0x1efc40d80170d36 0x11c3c08311105e)) (q (w 0x4453e40178fe2 0xc4401f87f1002e 0x1b62008c0470f02 0x26ec0ca814f05ea) (w 0x4407d81030f3a 0x210a008c0470f02 0x132c2e585cd0c0e 0x1b9c29d8ae8802f))))) (q (q (q (q (w 0x1af431a84cf06aa 0x118445e403f838e 0x7ec3e6803f058a 0x20bc3df80170846) (w 0x161c3dd815f0e4a 0x122c24785530d2e 0x5e12480111006 0x108c2a385a51295)) (q (w 0x150201fc40f04fa 0x154c34b88bd0b7a 0x4440185610df2 0x79c14d40478bc2) (w 0x11c0fa82870826 0xfc2f085d103a6 0x184c12480171766 0x4424588030c8a))) (q (q (w 0x1c94356882f0f7e 0x4fc2cd401782be 0x7400f85a0807f 0x14c02a8564808f) (w 0x7e40fb826280ab 0x17e113803a80bb 0xea036c3370a21 0x236c01d406f8bfa)) (q (w 0x1de301878e80eb 0xea03cc0550311 0xa740e740a78c06 0x2e643588148167) (w 0x2e9c05ec35b0609 0x27dc20d879e8183 0xa842ab40c38f22 0x32620a8baa818b)))) (q (q (q (w 0x1ab454e80bd1561 0x2f62c388eb02be 0x35e0db81b504d1 0x12a203bcd2100ed) (w 0x26843fb40e7859a 0x1d9c31840ed987a 0xa6420c88ba81df 0x30f420d87ea81f3)) (q (w 0x14b429784bc81ff 0x44605587d2821f 0x19ea089c4f71465 0x476111811587e6) (w 0x39e3e5883b01cd 0x47e0da85dd0f85 0x19ca091c32f0601 0xb7c2e24125804e))) (q (q (w 0x149c12483550ba2 0x1ea469a8a410e02 0x57c35685f10fda 0x4ae2b089930df2) (w 0x26e452a842507f5 0x4be48c8cd91232 0x272c0f8412b8256 0x157c06385148263)) (q (w 0x17e430e801b0aca 0x4fe2af8a3707d6 0x1f40a7c18b0075 0x51430e8a35049e) (w 0x55e2a98643059a 0x2bec29185e106e5 0x774244801702ae 0x9f407d88bd00ca))))))) (q (q (q (q (q (q (w 0x64c47286f91326 0xc3416685611482 0x23a032c12b025e 0x87c35687c91856) (w 0x57c0238107042e 0x18742fc824f025a 0x2e441387b51046 0x4ac0978065102a)) (q (w 0x566276860880cb 0x157c2b1821f0da5 0x41c2b881310782 0x840fa80e1002e) (w 0xd1c1a4806d0326 0x1c0418688bd04fa 0x239437f82cd1482 0x57c2b08cab0d5a))) (q (q (w 0x4bc095806509d2 0x56e21f82708263 0xea0b7c13b0501 0x2ba411e827d17f2) (w 0x24b45608a41025a 0x1bfc0b7818900fa 0x32ac33288e51326 0x25bc413858d0ac2)) (q (w 0x4ac03280930262 0x17441fa4065825e 0x30f452087010bd6 0x1fcc0af86ad0e4a) (w 0x17c4095c7ed0f52 0x205c318412f80ca 0x53a098c1450f26 0x624127807d04be)))) (q (q (q (w 0x6d401081f50262 0x64c1a3834903ba 0xc3438088bd04fa 0x57c35682cd1482) (w 0x1584472858d0cca 0x26a43624021825e 0xf4c04980290222 0x103c276802e8223)) (q (w 0x15c4088854908e2 0x1c3c31083d30ad2 0x194010891902be 0x5c2918372805f) (w 0x4be20d80fb0912 0xa4c17386b7071d 0x1c042f5848f004a 0xed40b685271482))) (q (q (w 0x1fcc69a8c3d01fe 0x1ab43f687a90fe2 0x158437c815f0e4a 0x2ba40558cb881ff) (w 0xf1468e86c50076 0x24c2b088e50052 0xd1c04480f08053 0x64a078c1e10aca)) (q (w 0x1524166830d025e 0x264c37c80ff0052 0x84032802f0ac2 0x86c0788c348053) (w 0x1040af870f15d6 0x6240ee807d0126 0x1ed4414816f02da 0xa44b788270fd6))))) (q (q (q (q (w 0x264c37f8021094a 0x158465586650df2 0x86032802f0b1a 0x139c2608317196d) (w 0xd2c5588a9d0b26 0x1fac3da882d0b9a 0x122c24785e28053 0x1cd4268872f0e1a)) (q (w 0x15443e6402f82be 0x123c380842318ca 0x15a40768c3d0ae2 0x173401787e907a6) (w 0x24643f687a90fee 0x57c39286ad0ab6 0x13c65d80ee80cb 0x1c0419a83470692))) (q (q (w 0x1f2c63585f91482 0x5fc4108c871076 0x1634332815f0d5a 0x154c321856111ca) (w 0x92c3d8858281e3 0x130427f831709b2 0x2a7455885930a02 0x1ab407885cd0696)) (q (w 0x18c207fc15f0e6a 0xa441a381090f26 0x1c0406083351856 0x30641d87cb01ce) (w 0x84406085cd0d05 0x15a42b78a410ae2 0x3fc31083d304b2 0x1ab42ad891900ca)))) (q (q (q (w 0x1584472815f0e6a 0x1cd401485530c86 0x156c010815f0d5a 0x10c47a40298b3e) (w 0x108a032c0930356 0x1cd4245848f088e 0x57c446870f0e4a 0x1fcc3fb85490b9a)) (q (w 0x11da060c7ed0f52 0x331c31080930086 0x10e060891901e2 0xd2c073c30d0c25) (w 0x84060804301e3 0xd2c3a140438052 0x20a441685cd0a92 0x8401480430fd6))) (q (q (w 0x1b0c6998bb28053 0x108c1a987cd0916 0xc34380852701da 0x1be437f85930a7e) (w 0x158465586b50e4a 0x34d42a985cd02be 0x1fb43d487f10fee 0x55c36d84448087)) (q (w 0x77408384570c72 0x17242e283470692 0x2ba4293827d0a26 0x2904166830d0e02) (w 0x1ad434b86f91326 0x210c2a985230ac2 0xa4021883b0f96 0xa402180f10042)))))) (q (q (q (q (q (w 0x115401840438042 0x14fc30881f9151a 0x1bfc30987370b26 0x1ab439287350df2) (w 0x32ac1a58a9d0b4e 0x20b42e6815f0ac2 0x209c3f587b51046 0x84014804312de)) (q (w 0x10d4543840a8043 0x162425d8b9104da 0xa648c8cd91372 0x1fc0c440438042) (w 0x40407e831307e6 0x71c318829b0106 0x1da42448a508107 0x154414a85f30183))) (q (q (w 0x3fe0f2876881fb 0x9f407e80830216 0x1a8c3c383190bfe 0x1fdc2cf83470692) (w 0x57c35687cb1076 0x1e1a07ec58d0cca 0x3f430983190d46 0x4062218ba681fb)) (q (w 0x10e010804301f9 0x110c1aa82df0a25 0x1fb42b086f90a4e 0x17fc1248d350f52) (w 0x1d5207ec6a31a26 0x30f4309406b80d6 0x10e021802101fa 0x8418c86a306d1)))) (q (q (q (w 0x1584472810081fb 0x10c01080fd0d46 0x13bc12680848087 0xc5418b835b168a) (w 0x19e462340858a92 0xc340d1806a81fb 0x1ae02180210fe6 0x1e0c3be876d0109)) (q (w 0x120438941018632 0xe2080c55b0202 0x40401cc4f70cf2 0x642080c15f0e1e) (w 0x182428e810b8ae2 0x1c3c3c1854909ee 0x184c1d7831902be 0x40601080430202))) (q (q (w 0x4be18c83af06d1 0x21bc3b282950105 0x1f0c41987830862 0x145c085860c8107) (w 0x311c60384890b96 0x1ab427b80830a92 0x19940af87250e1e 0x17fc1a483470b1a)) (q (w 0x40438083af025e 0x1ab4021802100d6 0x68c060406b82be 0x57c38780851366) (w 0x156c42387cb1076 0x57c35680210e02 0x11c2041c04300d6 0x1aea042cd330aea))))) (q (q (q (q (w 0x301c521845b073a 0xd1c18685ff1366 0x20ec3fb815f0e4a 0x210c2918a310f96) (w 0x1c0442385610df2 0x20c4218523010a 0x1bfc03588470a92 0x57c65586ad0e1e)) (q (w 0x151c61040438086 0x344c2ff842304fa 0x57c2e687250042 0x1ae01086a30086) (w 0x16d42c18547109d 0x7e42b8824b07d6 0x2ac439b84c104fa 0x164c035834b153a))) (q (q (w 0x1ab439a86f90b9a 0x167c021815f0ac2 0x1c8c1b1406b8ab6 0x3063518d128107) (w 0x1b0c2bc8a8d18c9 0x2684211835308a6 0x1bfc2c980c10c26 0x32ac2d386ad0e4a)) (q (w 0x1ea43f88d3502be 0x23fc1b440c18b9a 0x184c39b83190996 0x8403580c10696) (w 0x30f421140218086 0x1fcc0af85490e4a 0x10c01080f10b9a 0x28dc09c87fa8043)))) (q (q (q (w 0x1d4c5c886090996 0x336446783c10b12 0x163437287e51232 0x3bc2cd40438042) (w 0xb5402b832d048a 0x158437c81fd0abe 0xfac5d9406b85c6 0x1ac126870b1a66)) (q (w 0x1f943ff87ad05c6 0x1be40fe8cab0dfe 0x1bea060c0210ac2 0x3c63f285110bca) (w 0x40609d84c708fd 0x3c4085c4cb0fba 0x32ac37f855f0782 0x402097c80309ba))) (q (q (w 0x91c51181830782 0xb1c54b41318fca 0x2a34098870b0ba2 0x30409780f10996) (w 0x10c26e880303fa 0x167c40487e50f5a 0x154c32185610df2 0x3060108cab0dfe)) (q (w 0x28dc078c8cb0c11 0x93438583eb07c6 0x1eb4171806b0ae2 0x163437288090ffe) (w 0x1be40fe8cab0dfe 0x1384080406b8ac2 0xb1c300412f88fe 0x4e62cd85a901a6))))))))) (q (q (q (q (q (q (q (q (w 0x11fc097815b08dd 0x1ac09c812f8276 0xa426e880303fa 0x1ffc3d680c10ffa) (w 0x1be42cf88090fca 0x32ac37f85611326 0x149c0e340298042 0x6c2e880d507e6)) (q (w 0x166c0c48a970b92 0x15c19682450652 0x1ffc3d6855f05aa 0x1be42c686650fca) (w 0x32ac37f85611326 0x11fa035c80309ba 0x18d438440c182b2 0x34cc1d087a50916))) (q (q (w 0x29d40a7cbb30a22 0x1ffc0358571049a 0x32ac37f88090b3e 0x2e9a035c80309ba) (w 0xe8424586370ece 0x1eb45d985111a66 0x1f942b088e50ffe 0x32ac37f855f00ae)) (q (w 0x157c1e0810b05aa 0x200c26e8cab0dfe 0x4c4276847e80af 0x2022085c7e51446) (w 0x42c0a784cb0c12 0x1ffc03580570ae2 0x1bfc2a986430b3e 0x200c26e80291956)))) (q (q (q (w 0xa601088090086 0xcb40c4807d0921 0x19942af82d50782 0x137465586ff0b1a) (w 0x3c440440579006 0x4fc1e0849080d7 0x3040c4807d00d6 0x167c3f280570ae2)) (q (w 0x1bfc2c686e50cca 0x10c40184dd1956 0x8401487fd1012 0x264c09787e480af) (w 0x30665586ff0ac2 0x1f42a88a8b0755 0x62409c803b0422 0x15c06086550b86))) (q (q (w 0x137440180290ffa 0x1eb42c686650086 0x8440487e50ffe 0x1f430e87fa8053) (w 0x2faa021c40b12ca 0x2ecc5d5847107d6 0xe340128043081e 0x15243ff83b30a82)) (q (w 0x1be40af870f100a 0x1882012c7fd0ac2 0x4ec23f8749013e 0x306266861880af) (w 0x1fec23f85c10b2d 0x15ac1e083d30422 0x163437287e50ad2 0x216c32e818881e3))))) (q (q (q (q (w 0x10c3ab838d00ae 0x2d14238840f0832 0x1ff401280f10ae2 0x20142a487e51232) (w 0x1634332815f0e1e 0x8401485610df2 0x846798808804b 0xea021c40f004a)) (q (w 0x10c238405784f2 0x57c38788050a92 0x1822021c0210052 0x802085c47f09c2) (w 0xe64220805107c6 0x132c69684b3146e 0x20243ff806b0c12 0x15c4282858d0dca))) (q (q (w 0x10c2b8810b0312 0x20243f2855b004a 0x96010858d0cca 0x13b4667815b0201) (w 0x264c3f2813b08fe 0x10e65586ff0ac2 0x1ae03e81350305 0x1ac108821b19c9)) (q (w 0x10c0c4807d071a 0x15040ee858d0cca 0x13742b086f90a92 0x13741d988030fca) (w 0x20142b086f9004a 0x9601088090052 0x1f92014c57101e1 0x15844c985cd1522)))) (q (q (q (w 0x123c5ef871e8087 0xd3c3618423083e 0x130446184d909ae 0x1f943ff87ad18ca) (w 0x57c39a87250b9a 0x2464021802900d7 0x131a014c021004a 0x4ec23f84e307a6)) (q (w 0x166c35184428087 0x8401487fd0086 0x16045ef86ba8053 0x1ac2bf848b091e) (w 0x152438787ff0f5a 0x22340af8725180e 0x8401285cd100a 0x10c2c887fc8087))) (q (q (w 0xa4402888d0912 0xa601080250b9a 0x1bea021c4d70d85 0x1f9401285cd0052) (w 0x102a010c0330042 0x256c0934025894e 0x1c842d740298e7a 0x1cac248406b8c72)) (q (w 0xf52078c42915e6 0x2243a886270f9e 0x4060af86ad0b26 0x1612085c07d0e91) (w 0x82097c37b07ce 0x35c1b240218016 0xa5c1b341318d0a 0x1fa439787f68273)))))) (q (q (q (q (q (w 0x4e61848138827f 0x210a0a7ca57098d 0x1f2a05ec82f017a 0x6dc0dd87bf1776) (w 0x56e050803a82af 0x1db20b7cbd30075 0x194a0b8c7c30232 0x20842e683110e52)) (q (w 0x171a0b9cd0d0ef2 0x4441341758b96 0x4b40f38c0e8023 0x1584472821b059a) (w 0x440bbc5530d0a 0x5ee276818e82f3 0x5f614482830d19 0xca0bfca2f05fd))) (q (q (w 0x11120bcc03b02f2 0x6062e485c508ae 0x1afc36d818b8a46 0x15844c98109031f) (w 0x55c166813d028a 0x15dc10b82d48323 0xfcc29185c5170a 0x13cc5d38301003a)) (q (w 0x264c47281570322 0xb3409e81410ac2 0x15844c982cd192e 0x216a00ec0110066) (w 0x4240f584f3003e 0x1436b818a8323 0xb3412781b7043e 0x15844c984a50066)))) (q (q (q (w 0xb9c29386308317 0x87c2e287670a62 0xb341278523048a 0x15844c986f90bde) (w 0x440ab80330b36 0xf04207840882af 0x211c40e8a170e5e 0x42403e818b02ae)) (q (w 0x742cd8189020e 0x19940bc80a10022 0x166200ec58d0dca 0x56426383f1124e) (w 0x301a0abc13b09da 0x181c32085cb0606 0x1d6c20c80030996 0x5140ab8cb517a6))) (q (q (w 0x57c392870f0dd6 0xb9c352835682af 0x6dc10f85c50ece 0xb341278523048a) (w 0x166c2b089930bde 0x742f881570066 0x5e4050801106b2 0x10fc0ba401d8016)) (q (w 0x55e2768ccf0c0e 0x53e09d83d3029d 0x5ca0acc01d1232 0x74059859d0e82) (w 0x5660a281591232 0x6420b9c48b195d 0xca0bac5610df2 0x4bc5d9415982b2))))) (q (q (q (q (w 0x116c31b812f8822 0x14ac17b8c07188e 0x1b6c1c7818110b6 0x213c3b386bf0d96) (w 0x5040a281090a92 0x1c9438785f1027a 0x15844c986f902be 0x42c2794179859a)) (q (w 0x44409d855b02f2 0x4ec49481270732 0x7448c8159079e 0x23b418e8d0c8223) (w 0x132c18184a1174e 0x1d6c20c80030e8e 0x2cc0888cb517a6 0x23940af86eb028a))) (q (q (w 0xcc00e81590ac2 0xb340ab814e8223 0x2e4019813b1232 0x472088c01d0222) (w 0x41c0db804f048a 0x62400d85ef049e 0x16342cd811d8cca 0x44400e82590ab6)) (q (w 0x3034318401d8066 0xc0c4d885d88223 0x79c1808ae9030a 0xb342b088e50076) (w 0xb8c60680ce829f 0x224109826115d2 0x17bc12781070212 0xb340a7859b0312)))) (q (q (q (w 0x23942c686650076 0xcc00e85611326 0x32624780c8803b 0x33e0f381230bf5) (w 0x63a00ec00b0039 0x167c084810302e2 0x48e09e8145059a 0x48c02c8b590601)) (q (w 0xaac2b088e51326 0x48e00e8011059a 0x1f413b82110b2d 0x48c13a86650312) (w 0xcc00e82ab059a 0x53e08c8d0c8247 0x2620abc6dd05a9 0xca0acc42d013e))) (q (q (w 0x44091803b02ee 0xaac3a9820c8247 0x4ec091801d029e 0x2de4180414f828a) (w 0x5c62b088e509e6 0x5c20bcc3031511 0x7415582cd029e 0x47413a414f8066)) (q (w 0x964091855b0956 0x4760a7801d0556 0x115428841238066 0xb942e3844508a6) (w 0x2ba410981f9038e 0x14ac0f385fb0bb2 0x1afc1f986db0302 0xb34084818501ae))))))) (q (q (q (q (q (q (w 0x239409e8141028a 0x154c34285611326 0x4f41f0803a827b 0xb3401d856111ca) (w 0xadc3af8110827b 0x2ba418182e306d6 0x25740c4876704c2 0x23940db82190426)) (q (w 0x158412785ef0cca 0x7401d82cd0b1a 0x4f42cd8123027a 0xea088c0330246) (w 0x28600880a102ee 0x4643bd810302e1 0x246405c86210556 0x7408880a1059a))) (q (q (w 0x2ba40bc875c8143 0x158433288e512ba 0x47401d81e70b1a 0xcc088801d0142) (w 0xe7c1c7401d8016 0x2863f8868b16e6 0x12bc0e282210ac9 0x17142e4818108ea)) (q (w 0x1b5c36380a105f2 0x42408380050c56 0x264c37c87a90fda 0x1fc469a80550ac2) (w 0x164167814a800b 0x1543d484a50126 0x1fc427980471a6a 0xc24782ca80b3)))) (q (q (q (w 0xfc04786271222 0x13cc02380590fd2 0x1fb469a8055000a 0x1bac3f887eb0f52) (w 0x96400e87f302be 0x5b43f840038066 0xb541f98ca0800b 0x13e4108804b05b6)) (q (w 0x78c13c827b13ba 0x1ea43f6800503ba 0x1fcc2b086f90fe2 0x1f42cd81070212) (w 0x163433280030312 0xe3a001c033003a 0x12e08481070366 0x22c16782c50615))) (q (q (w 0x158447284f30602 0x158437c800480b3 0xc01d803303ce 0xe005801d0fe6) (w 0x302c02580550145 0x96469a87f10f52 0x79c345839f0a8e 0xc2b086f90d82)) (q (w 0xea002c01d0066 0x40c3b980050232 0x1d52002c01d0006 0x1b0404385471816) (w 0x8440ab8b7280ab 0xaac13c827703ba 0x13cc03e80550076 0x1be43f88033000a))))) (q (q (q (q (w 0x2c001801d0ac2 0x90c1f980ca8007 0x6142fd85d900a6 0x18da002c1070212) (w 0x1fa422885e90192 0x1e9c3b386210052 0x140c4807d0112 0x1fb412c81d70eaa)) (q (w 0xc2ad87eb0f52 0x163433287f31232 0x12c42d4053803a 0x1562b086f90192) (w 0x1960a180650fd1 0x1fcc3f587a900aa 0xc029803b003a 0x292c5228b0e8143))) (q (q (w 0x1ea402a807f0eaa 0x40c3b987f30fd6 0xc029803b0166 0x163433280a10312) (w 0x1c3c0974055803a 0xaa43aa40a182be 0x62403e807f04f2 0x28431b876700ca)) (q (w 0x324623845b0b9a 0x1fac3d487ed0bd6 0x1c943f980330ab6 0xec2c6866502be) (w 0xbdc0ee800300a6 0x1dca029c01d00aa 0x307c488848d0e82 0x197413d808f0946)))) (q (q (q (w 0x1ea43f681dd03d6 0x1f4375801d0fd6 0x280c17f405584b2 0x1fa401f805500cb) (w 0xc03e813b0e92 0x57c279859b009a 0x742b088e50fe6 0x79c032405580a6)) (q (w 0x239402a803b00cb 0x14e00580530ac2 0x7408187730232 0x285c04486d080ab) (w 0x1fa43fb81890bd2 0xec3108cd9000a 0x156c3f587a900aa 0x199402989190006))) (q (q (w 0x41c084858d0dca 0x7740bf4003803a 0x239402982ab04f2 0xc279807d0ac2) (w 0x151c59f840a80ab 0x21c3aa8c0b085a 0x1f402a803b03ce 0x158437c800309e6)) (q (w 0x37c0058053003a 0x764aa803a8007 0xf4c3a4809f1595 0x28bc17d40538126) (w 0x17642fd827d065e 0x1560f385530d2e 0x6c046862b0c91 0x2f4c01d8055011b)))))) (q (q (q (q (q (w 0x1e243c787950292 0xc07d80d1032a 0x305a02ac13b0162 0x174141817d0c72) (w 0xb74166832f113e 0x33c0f382ff0602 0x1e7c5e981490076 0x1e643c4878f0f2a)) (q (w 0x1a5c3428003158e 0x4ec2b086f90aa6 0x1e3c316819680bb 0xcac180408f8006) (w 0x1e8c67a81e7096e 0x2fcc5ea803b0ae2 0x1745e982b7085a 0x154c34b8003158e))) (q (q (w 0x4ec047815f0e6a 0x14c02a855b0162 0x34404640538276 0xcec180404d809a) (w 0x9f4026817e80ab 0x86c0f38d370bf6 0x1a5c3428bd30076 0x1e24058808f0aa6)) (q (w 0x2b1c00180530f3a 0x80c57f404d8276 0xaa453884df13ca 0x2eca029c259013e) (w 0x103c5f4805d8996 0x23e4f289651682 0xec310852111f9 0x14c1c685610df2)))) (q (q (q (w 0x14e0018797011e 0x11f4216803508ed 0x38c5a98ce713ca 0x14c32f809d0906) (w 0x30201ac09307a6 0x15c435384b5143e 0x15bc2b583570782 0x84410982e30f3e)) (q (w 0x17bc1278ae919b2 0x1e3c3cc83591232 0x17c4001803b03ce 0x1a5c2c686e50066) (w 0x2f4c0af870f0aa6 0x86412740538bd2 0x114c06a820114e6 0x285c5e484b30742))) (q (q (w 0x14c3d18cf50c52 0x156c2c688e10dca 0x1e5c2f4878f0f32 0xec02680350f2a) (w 0x79c02a800317a6 0xec3c785530d2e 0x19201ac00317a6 0x2f4c01d865f01f6)) (q (w 0xd4029c5530d2e 0x4400180a4806b 0xd4026805302de 0x2fb422686aa806b) (w 0x131c2658bb3081e 0xf4c001809313c2 0x1e3c048824e809b 0x13409d803307a6))))) (q (q (q (q (w 0xaac2db404d8006 0x2ecc2b8840f110a 0x13141e084cb0abe 0x264c2e4843f0992) (w 0x25ac2c386ff0ac2 0xc3c782cd0076 0x14c10d817a80a7 0x1e3c09d85870dfe)) (q (w 0x26b42e240538006 0xc2b089930a46 0x194c333876a80ab 0x1540084065935a) (w 0x156001878f059a 0x24634c85230409 0xc3cb805300a9 0x1e5c02680330022))) (q (q (w 0x2d5a029c0350006 0x221458c8bab1496 0xdbc155829d0546 0x14c019812d0076) (w 0x1e3c3cb804d0022 0x1572026c0350006 0x14e01d86d5090a 0x1560b080e30329)) (q (w 0x188402a89570385 0x12941e9805304b2 0x61c17940538126 0x15646e80ad0ede) (w 0x23d204fc2f502c9 0x27c0cb80a912b2 0x29bc1b6409f8126 0x28e096813b032a)))) (q (q (q (w 0x442a98697013e 0x24c02980550076 0x36a026c04d0066 0x1ec001866706f2) (w 0x249c48c8a1b1236 0x1c9401d80650076 0x1162029c00302be 0x1e7c5d18bb31572)) (q (w 0x30b40af870f110a 0x1ee12c80030f2e 0x49c5b083bd0b71 0x4dc09980f701ea) (w 0x2ba418181210ed6 0x1e3c09481e701f6 0x103c08d84890006 0x2f9c5e4872f0f3e))) (q (q (w 0x2384029807b0f46 0x1e5c2a986970b1a 0xc3a6804d0f2a 0x182a029c033006a) (w 0xaac178868f06f2 0x1e5c1b7836d04fa 0x19401d89270cce 0x19600187970076)) (q (w 0x148c0f382b911f9 0x1bfc2b086f90d32 0x86c3c487990b0e 0x1ee001878f0be2) (w 0x10e403d80910f45 0x154c32182cd00ca 0x264c0af87250e1e 0x1e3c2c386ff0ac2)))))))) (q (q (q (q (q (q (w 0x14c01980110006 0xbd40df4003806a 0x14e056816b0102 0x14c02a80071575) (w 0x2374056876f0332 0x8444f38458800f 0x2b843f9889f0832 0x1d5401d891919b2)) (q (w 0x57c38785530d0a 0x1a5c3c6803a80a7 0x14e00380530aa6 0x3ec42587330331) (w 0xec48c810519b2 0x1c02987eb059a 0x1962e6802e80a7 0x1d5409f87f70832))) (q (q (w 0x1eac2ad87ed0fd2 0xc02980070076 0xc05f8035009a 0x2eac0248c7a806b) (w 0x5b43f988c1081e 0x1b0447e853d071a 0x28c2b086f91a6a 0x1fac2a986970076)) (q (w 0x1c01d80110146 0x13401a85530d2e 0x152001c0330006 0x1e46e8b7100ce) (w 0x246431080ad0451 0x1dac5ab850e806b 0x10fc5d285648093 0x1362b089930b92)))) (q (q (q (w 0x317416a827d0db9 0x108a029c21b1a6e 0xb342e68ae908c2 0x3ec1b940678066) (w 0x1a5c4b582cd174e 0x15844c986f90aa6 0x1fcc2a486c080f7 0xe06f80028123)) (q (w 0x1e3c4b589ad1521 0x28e154803a813f 0x1f7c37784350bbd 0x8cc01d40a5868a) (w 0x2ae055803a8153 0xea058c1ed0075 0xaac01d40b3854e 0x2fe12c823a8173))) (q (q (w 0xea060c2310075 0x26c01d40cb8546 0x33e137803a8137 0xea056c0ad0075) (w 0xa9401d40d184da 0x36e135803a81ab 0xea071c55d0075 0x29c401d40f591ce)) (q (w 0x416567803a81ef 0xea088cb110075 0x2c5c01d41199662 0x47652d803a8237) (w 0xea090cb390075 0x96466c41239706 0x4b6513803a8253 0xea097c6630075))))) (q (q (q (q (w 0x2ff401d4133926a 0x4f65cc803a826f 0xea09fc9510075 0x59c01d41418dd2) (w 0x5160c6803a8287 0xea0a5c63d0075 0x2dc401d414f8b1e 0x5861df803a82af)) (q (w 0xea0b2c5bb0075 0x18bc01d41678a1a 0x5be5f1803a82d7 0xea0b8c2590721) (w 0x26401d40b5816a 0x5de12c878a8133 0xea0bccac50075 0x20401d40c5818a))) (q (q (w 0x5ee179803a8103 0xea0becb430075 0x1dc01d4095812a 0x3ce079803a80ef) (w 0xea0acc1590075 0x15401d417f91f6 0x1e003803a80ab 0x1e003809300a9)) (q (w 0x71a001c00b0005 0x28431a829305ce 0xd9c09c84230e02 0x1c94005848b091e) (w 0x1e240af8c470d5a 0x152400187910f32 0x1e5c4fb85f10f3e 0xee2ad80030042)))) (q (q (q (w 0x19cc3a9803d116d 0x2464094815f0d5a 0xec00180210f22 0x184c28489a08077) (w 0x1e3c3d1834b0e6e 0x1e5c4fb803b0f22 0xee01980030042 0x4cc50e81e70481)) (q (w 0x103c20c827d0eae 0x15ac2b88471097a 0x23418040558a92 0x52c0f3869d0bf6) (w 0x8441278149028e 0x1c3c34b86f900aa 0xb340af85530ac2 0x1eb43fe88050ff6))) (q (q (w 0xec00180210fca 0xc09540559232 0x79c0568056811b 0x1a5c13e88bd03ba) (w 0x28616685531482 0x154005803b011a 0xd601d80350be2 0x17fc0ee827d00ad)) (q (w 0x1562a9869715d2 0x4ec3a980d10335 0xc3f2846d049e 0x4a44dc82110102) (w 0x2c092408d9232 0xd601d8035011a 0x31ec60982bb0ea9 0x57c623800b01f2)))))) (q (q (w 0x30f43f287f30fd6 0xd401941298006 0xa4c1a3806a806b 0x29043098725052e) (w 0x1dd2035c30d02be 0x2f9c24987570576 0x20240a187fb184e 0x1fec207872e8257)) (q (w 0x1d5c1c6808f143a 0x4ac0f3869d0a86 0x1c54444815f0dd6 0x20144048bb90a92) (w 0xd405080030ffa 0xec09480030042 0x47c00b0066 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12885426223),(1,1581242),(2,32038674253788099702382615),(3,128655344001070),(5,33),(7,1302673),(8,128657894416490),(9,1053958324973297819),(10,1612351896101412911),(11,70726403676027652705550368),(12,247603725516224686323537100806),(14,132504104665134),(16,12886425631),(18,132505379848334),(19,321),(20,116561923940494),(21,534853572365972554773314044048),(23,309520072802662002024380063776),(24,247613398103517349159771635746),(25,114),(26,139103993331898),(28,139103320940600),(29,129207650173086),(30,132503030603822),(31,409845160357314579),(32,8633913987295756763182),(33,309516747703197179590547439650),(34,16174817326),(35,63229099368455),(36,5829855743162773676062),(37,2656650920881496973322),(38,66194370739048437453832234),(41,108210003774360571001397295),(42,42921109640222704029515808),(43,96768164479022),(44,19109822904837970723784270937030123542),(45,11878653994),(46,121502545084448),(47,102815948431406),(48,120960977617043),(50,309519770571207098367086387232),(51,13873618045724401295416),(53,2515301075337755976548442756628512),(54,9334489398843762212896),(55,96720965417101575888158752),(56,8855301933373612883998),(57,132502560841774),(58,129205166882862),(59,6490952952744180517953367980638238),(60,86442144147048117584379915),(61,579421226209506257056154714142),(64,129203287711790),(65,37783211994006760236449824),(66,111234531356220838533414989),(70,76473450479717000988745792),(71,131957167751354),(72,108207716346609266825052207),(73,1794187),(74,1058448726299820078),(75,9731956782),(76,1085481871217901614),(77,87420906364974),(79,111834936527310926264557598),(81,106114751537198),(82,1974497),(83,96722736381093845670412320),(84,129205167022126),(85,9597673518),(86,10671480878),(87,10671562891),(88,92919940833326),(89,132503030800430),(90,1085497817961938990),(91,990906828866093201),(92,132504104607790),(93,8855301933380122443806),(94,623992506203507668607664767008),(95,1053936882281431087),(96,102815813951534),(97,72542633438224128294518814),(98,132503701921838),(99,409868250168680467),(100,62128917127200),(101,106114751733806),(102,15101198478),(103,97317987409966),(104,97318255845422),(106,97318121644078),(107,166029410197518),(108,9298244509315087335596),(109,97318256042030),(110,14765482138),(111,225),(112,139104396083376),(113,111063963263022),(115,4362567712),(117,1080992561147805795),(118,9298023806540368773178),(119,247603725516224686324409622538),(120,1135039612953829518),(121,58034306095250855644626990),(122,93469830922286),(123,96768164503598),(124,15200626076825239683089),(126,139103321333816),(127,9298244504366680604688),(128,20771215836046086921167016915661611014),(130,102814673100846),(133,129207314366479),(135,202317723639856),(136,87421443170350),(137,16980385937),(138,1346594981489491974),(140,9335133471323024957486),(141,102816149749806),(142,792727003308638254),(143,11142914320168420458531),(144,96767157788718),(145,87421241925678),(146,1139543212646998048),(147,14228750536),(148,1080987068354781242),(150,842269897744498734),(151,810742502202130478),(152,1072086299564922611997035716622),(153,96768433053742),(154,13288718411),(155,1085496715766095918),(156,1441214007527940128),(158,129205167063086),(159,9335137998013403193390),(160,626470202548864776451029844014),(161,986393882181238830),(162,806237802928947246),(166,94018915754118),(167,1085466478256726062),(171,1053962170981933102),(172,132502963494958),(173,1053965471059804206),(175,413),(176,12550496302),(177,1053962172861079694),(178,9298240006267967332398),(179,9298217465177468682286),(180,1139531664017686696),(181,96768164421678),(182,1612351896101412902),(183,87421510361134),(184,8892384591956231471151),(185,886396503889432478023995195464),(186,62124554706951),(187,1053945129088679983),(188,842267148361449518),(189,8633913987296629211182),(190,8633913992795328397358),(191,114362498031662),(193,7084067697090454093866),(196,1288047087694594062),(215,8264852997332330086426),(216,123705662513182),(222,14564294809),(223,94018043199622),(224,1135012667066310720),(227,14905419600110310195234),(230,99515601338502),(237,194621209395299),(242,132506252083345),(247,139102382350491),(261,1139543212648169641),(262,138554237477018),(263,864775251229229120),(274,10994736881380184383498),(283,129205166882955),(287,123617277192009960051195936),(295,63225878364186),(297,1396179108953767955),(306,8264852962146884255774),(327,1058466873409618054),(351,1080969475833340048),(353,2535548817783755670004000765509649),(356,1024117),(362,63229167231018),(364,12081062034),(389,264949393471234821048244518918),(422,623994323392437524115768410144),(426,307039355139028688265558687778),(442,9298240006267967594631),(465,2515303549404298113320173177192482),(469,63229100097574),(471,16980385945),(473,13208949726246301384768),(476,113648324914420262663290910),(481,9297875165764312334382),(482,1080925487582535712),(486,105562780409872),(498,1139542662825017516),(502,13758939278),(505,1823976541990764550),(507,139094730735641),(509,16980353224),(512,87421510402094),(529,206715971502136),(535,14832836750),(541,563013182588461147),(542,98968060395688),(559,130299846287402),(562,871585958248666644077842006032),(564,132505983983792),(565,995414278193504406),(568,1657386792527921232),(569,1693422187086487608),(584,132506252296334),(587,1711436585663037532),(595,16174973137),(602,1558296054712582170),(604,1139516821147426961),(608,1711436585663037500),(622,1053947873639292992),(626,1585320401323032608),(633,17594266599438),(637,16980476104),(659,24025776169),(665,98967590625448),(666,623987672086694262817761796126),(668,7785349176),(671,1693550280258109513),(681,432),(684,15638003880),(688,420),(690,58830449360938),(694,139103993176234),(697,563013182924087338),(702,13960298511),(707,416),(710,428),(713,1441220604597805088),(714,424),(717,17594266632214),(718,9298240006267967209642),(720,63229099819046),(725,481918149437308975),(743,26391433527334),(745,1666400589322141749),(746,1085473625149415595),(748,3221610510),(750,11142342363015744405542),(758,1360193202686386218),(762,292764765259038737),(765,3154460686),(767,35737886392352),(775,12953477266),(777,35738154893344),(781,309516747223505266433723891746),(783,76171182126798502743130160),(785,11806425149670160719904),(786,111230473617480518912974896),(792,14315123789751604543522),(793,1396179110765961254),(796,15089887040847405711394),(802,11806970155047147929632),(805,128657693171867),(814,3288653839),(816,13577312604387119996975),(818,3514655),(821,13873032530498339897440),(822,1067482318263115918),(824,1135030261601239129),(825,11807055750386760032288),(827,3186987),(830,96723363809152959758860320),(831,1693422187086413880),(834,3547439),(835,8855301882247194730528),(841,1139540460647653546),(843,3547447),(849,16175079577),(858,3547457),(861,1837523629186318408),(865,3874194599632636837922),(868,132506252443864),(870,14942425704640249831496),(873,29922832695026112912244742),(880,3383643),(882,3514715),(886,117269494144196338226946082),(890,12953485483),(892,3449191),(893,8633940981403917746235),(894,86871619608606),(895,3416427),(896,175926223011872),(897,3481963),(899,108207494796490164559937583),(907,132504641192071),(911,15053106169082507141192),(919,563003285842821152),(920,9298244509316631068872),(927,1085495067169652879),(932,129207314366606),(936,14942074387581001416719),(937,139104396075184),(940,1135039060378517592),(947,1751918948825358346),(959,132506252443852),(983,1396179110363332655),(987,3221610538),(989,3416435),(995,12550660142),(999,122105197422654854925770786),(1003,941321049181347888),(1004,1085497815613186190),(1009,14698373290),(1011,96723363782131361994588192),(1062,1080969473349263407),(1067,3383583),(1069,196820165247014),(1070,1080987066072694873),(1074,3449209),(1081,9298240005718076661856),(1088,105563317223446),(1089,12550873258),(1092,3481959),(1094,7785554008),(1100,3547423),(1103,166029477404714),(1105,11806425149669892284448),(1107,13959807047),(1115,1008911880251637793),(1118,170428664791078),(1131,10671571097),(1136,3514721),(1138,3449143),(1143,1134987379708313724),(1144,864771402066083904),(1147,837756952268292154),(1150,196819158614063),(1157,3481903),(1164,227),(1173,3416445),(1174,123158187999289),(1183,9298244509318241714379),(1186,120410080493710),(1198,10551749296938616569873),(1199,16174817453),(1205,1053929181941620766),(1207,1053965465825337440),(1210,1085497267669442729),(1211,132506990280872),(1225,3449203),(1226,129207784661162),(1228,1053962172860842122),(1234,128655746220089),(1238,1134993975368638494),(1241,138554571948088),(1244,1139543212648317098),(1245,1302675),(1250,13288718417),(1251,9298244509314483323048),(1253,16174891209),(1254,102816753819802),(1272,13356005721448725102666),(1275,105563719933982),(1284,120410080764051),(1286,139102986346675),(1287,131957099675753),(1288,120960977617083),(1292,12550832298),(1293,139103993348301),(1303,12953452601),(1304,196820165476422),(1308,123617277192009961460531234),(1309,106114684625049),(1312,4362469408),(1314,106114214731921),(1316,1581105),(1317,12953493657),(1323,9298240006267967611082),(1329,14020088509202183315548),(1330,13577884622014814830640),(1342,14698373298),(1345,16174817425),(1346,12550750355),(1353,16443138194),(1355,1053947873706115122),(1364,98416425255046),(1365,132506923581645),(1368,11806479192865622130720),(1369,247605539200129040543652315146),(1371,196828218310694),(1376,16980517037),(1393,11031603344631304355874),(1396,1396179110363332646),(1398,132504104665261),(1401,1135039612953632910),(1409,1085496717980688557),(1412,9298140877039728304144),(1420,810742502202261534),(1423,9298244509318241452204),(1425,102816753819818),(1428,138548129734672),(1431,1139544862251368620),(1435,1139542662825058476),(1447,13355929156955920621615),(1448,9298140884736309698590),(1456,8892199937224012447774),(1457,1053962173062168714),(1472,132504641331335),(1482,124806650757288),(1483,138554572185712),(1487,16980476084),(1489,8855148803289835233310),(1493,53332220182560),(1497,53332488618016),(1503,132506721845393),(1508,12987070831177367224352),(1516,747805852612901954708832616486),(1522,8782877617357913024862267493269518),(1529,132506990280849),(1539,206715971575864),(1540,196828219367462),(1545,62126769430560),(1546,29923017198497846049980422),(1552,132506722246832),(1555,76170370280882236046180384),(1556,1441187618040840209),(1557,1441187617638187025),(1561,12886147129),(1562,508942496047685664),(1566,105565598990393),(1573,1053947870619107366),(1577,594245071879327059109264850984),(1582,1612351895698735151),(1585,1139544862251368629),(1586,68727195140188),(1597,837753100084912186),(1611,13651725653608265285682),(1621,3408064),(1630,196825936961634),(1631,3506368),(1643,12550774954),(1658,9298167939323516395550),(1664,139102986330258),(1678,131954281152569),(1689,1630361895557537869),(1691,1360145915297792047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521993 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x50c3fd80650065 0x19640487ff0ab6 0xec03280030001 0xd43fe808f0b3e) (w 0x159c2da40658006 0xdc05880e30ab2 0x3ec200814d1702 0x4cc02b81dd05fe)) (q (w 0x29042a9827d0d2e 0x2b4032830d011e 0x76c47e40578076 0x18e4574838d0de6) (w 0x1a5c37c83470816 0x10b404e827f050a 0x29042a985610c26 0x20ec2fa81e70ed2))) (q (q (w 0x27618687f70f96 0x17d4007c00f0ea9 0x2c61a586128143 0x156c02b809d0142) (w 0xc3404780350076 0x26ec1e1403580ca 0xd201dc30d00aa 0x3f43cf40358016)) (q (w 0x15e4fb8791024a 0xd402b80b10f45 0x844fb87910f1e 0x30ca02bc00b0006) (w 0x19640280fd075e 0xc032830d0071 0x2340194039806a 0x57c35680390ce6)))) (q (q (q (w 0x434478403980ae 0x19a032c11101e6 0x154c34b815f0e4a 0x20243f285611326) (w 0x19461940678006 0x15c040800300ce 0x5bc09088f68103 0x152046c7550246)) (q (w 0x15243b4806b0136 0x23455887cb1076 0xc34520827d0532 0xe4001867d0102) (w 0x29402b815f0d5a 0x304c0004055806a 0x30ca02bc0550006 0xd400180670d46))) (q (q (w 0x1ae0f2875480cf 0x9f40358ab101fd 0x19c18685f51482 0x1ab402a80570cfa) (w 0xe401a800302be 0x14ac2e240358016 0x34c08a40398a62 0x6c0db8245044a)) (q (w 0x2ba417d82ff009e 0x13e0f385d9113e 0xf4c1ba8a57051d 0xf601e815880ab) (w 0x19202bc0c30f2d 0x44447b4065815e 0x152403d406791ae 0x27dc02b879f0912))))) (q (q (q (q (w 0xd400180210f1e 0x1ae09480578016 0xc0407d81530801 0x1a5c049804103ba) (w 0x2b416680350aa6 0x4ec24284008083 0x55c1088163049e 0x10601a80ad0082)) (q (w 0x26b202bc06b00ae 0x148c2e280030042 0x82035c5611326 0x1c3c7407b8006) (w 0x2ea03dc03500f6 0x10400180210226 0x1bea020c07b00ae 0x2f202bc8090b9a))) (q (q (w 0xc166805700d6 0x1c03d80350082 0x242003c00b006a 0x1c01a85610df2) (w 0x34dc2d18b4e8083 0x201440184dd0e0e 0x15c609883e80af 0x161c37f80070082)) (q (w 0x154c34285610df2 0x2ba2035c003006a 0x16ac0f38d3706b6 0x15c035807b859a) (w 0x1a5c34280030082 0x1bfc2b086f90aa6 0x2c00380350b0e 0x1060db811e800f)))) (q (q (q (w 0x15e41f828d0c89 0x1002003c0070065 0x3ec0ee80ad02f6 0x194619888115d2) (w 0x1e4401a85530d2e 0xc3f282cd0042 0x1a1402940658066 0x1c2b086f90aa6)) (q (w 0xd440180650fca 0x31ea029c0330006 0xa541aa406580ce 0xb1407d81230eaa) (w 0x5f40ee82fb05fe 0x184c34b827d0492 0x17c42a9800b1482 0x1ea400380531582))) (q (q (w 0x1e3c61e80350fda 0x5f2033c0030042 0x22f452081dd04fa 0x1a5c0298ac1006a) (w 0x1c03382cd0aa6 0x18ca033c0330016 0x1ea43f6835503ce 0xc3430985f10f5e)) (q (w 0xa1413f85530d2e 0xcc02980671482 0x1943f540538016 0x196029800301da) (w 0xea033c1c1152d 0xb3403380e70696 0xc010809f00ca 0xd402985611326)))))) (q (q (q (q (q (w 0x1f94614800e8077 0x1ec033400f8006 0x27c01d800f059a 0x1ab400180210fce) (w 0x154c34b868502be 0xd402985611326 0x226403f80788007 0x2c001400f8aa6)) (q (w 0xc05280068007 0xe3455b893e8007 0x1e25380250812 0x332001c0030065) (w 0x103c2be40218852 0xd62bd8c52804b 0x1f8a01dc3270005 0x502029c0030152))) (q (q (w 0x2cdc1b580d101b6 0x2cba032c00300be 0xcf4542806b9526 0x196001806519ae) (w 0x101420781731755 0x15241e0838d010a 0x13740c183b30192 0x200c3ff88050ffa)) (q (w 0x1c0c444815f0e1e 0x28341f240798b2a 0x17c0018a7d09da 0xc3f1800300a6) (w 0xb04291804c80f7 0x1fe001815d14fa 0x103450480ab037d 0x159451883c1071a)))) (q (q (q (w 0x8442ca88890a46 0x42040c0030182 0x19fa03fc21100fe 0x1c944218a0f134a) (w 0x15e4629408582be 0xb542c9852706a6 0x3ac380848b091e 0x2043ac8829108e)) (q (w 0x1ab403f8079010a 0x8442ca888902be 0x21cc16a407f8016 0x2363f180028103) (w 0x23201ac48b0069 0x14e029807b00fe 0x1e8a03dc3410005 0x204413407f8ae6))) (q (q (w 0x23e16980028103 0xa048c22f0005 0x57400140938152 0x27619c80028137) (w 0xa04fc1510005 0xcf400140a182aa 0x2a61a18002814b 0x892056c33f0005)) (q (w 0x17c00140af8076 0x2c6060800280bf 0xa05dc9cd0005 0x41400140bd950a) (w 0x30e08c80028183 0xa064c11b0005 0x2c8c00140cd9422 0x36e01d8ab281a7))))) (q (q (q (q (w 0x2f62071ca090005 0xec1aa40e78076 0x3ce096800281db 0xa037c06f0005) (w 0x286400140fd9106 0x1d603a800281ff 0xa082c6930005 0x4f4001410d826e)) (q (w 0x44e09f80028223 0xa08ac2370005 0x335c00141199606 0x29e05380028237) (w 0xa090c1610005 0x59c001412382ca 0x4a60b88002824b 0xa095c1770005))) (q (q (w 0x374001412d82f2 0x316062800281bb 0xa099c4b90005 0x25400141378f8e) (w 0x1601d80048007 0xca01dc0f5025d 0x103c02e405380a6 0xe5c224840b098a)) (q (w 0x1c5c4a283c9024e 0x184c3fe405d8156 0x2b204ac15b125a 0xff404c409b8136) (w 0x53c23484870806 0x3a404780e300c2 0x2c4029812d1552 0x26c04e805d0136)))) (q (q (q (w 0x25bc026405380a6 0x24c1088053104e 0xcc04d809d0582 0xf92026c00b011a) (w 0x1d402f80ad011e 0xdc4cc4053825a 0x186055816b00bb 0x13403a80c100a6)) (q (w 0x2d8c1fd80dc80a7 0x1d4060805301a2 0x19c2029c07b009a 0x28bc4d9408d8ae6) (w 0x23c2998a3b011a 0x2c402f8061025a 0xb0464b82110022 0x48c2b08993015a))) (q (q (w 0x28c30f40999232 0x2b4160809904fa 0x48c1088081009a 0x298c3b440999232) (w 0x23c096409b9612 0x266406a8397087a 0x77404d809701ee 0xb0464b80f902da)) (q (w 0x2640428079015a 0x1654444815f0e6a 0x17c02685611326 0x48c10880810162) (w 0x14ca029c91900a6 0x2172047c31b063a 0xc0c4d9808f011a 0x104c01a408d8422))))))) (q (q (q (q (q (q (w 0xd3439781e30a7e 0x3ac42382d50b42 0x189440e8b970eca 0x14cc4cc82db071a) (w 0x9f405180cb01a2 0x1c3c008808d06d6 0x1654444815f0e4a 0x84404080b100be)) (q (w 0x186a01ac9190246 0xb14211848b1a66 0x1d6407588470e5e 0x20745cb8d1d192e) (w 0x1c0c0af87250f86 0x1c042b089930b2a 0x17e2a986b5010a 0x2b2029c00b00a5))) (q (q (w 0xb0405440818582 0xcc029807a811b 0x9f403080f280a7 0x1e404981211482) (w 0x14c108804d00ca 0x32f44cc40618126 0x22640c4807d0a46 0x1962ca88890aa6)) (q (w 0x192047c9ad0a69 0x1e402f808f0242 0x1340308035010a 0x24c02982110276) (w 0x3fa01ac00b0066 0x132c05b405f8186 0x299401b84b502fe 0x5140e682bf05d6)))) (q (q (q (w 0x29405e80ff04fa 0x163438786e50222 0x15ac2b8812102be 0x48c2b7805f0782) (w 0x17201bc13b1232 0x3240a281cd019e 0x48405280bd01fe 0xd4029804d006e)) (q (w 0x2f403580a4806b 0x340405240378236 0x6f4004839708d6 0xe049856d0006) (w 0xe342ff865d10b5 0x56c4cc892d0ffa 0x3ec0c4807d0006 0x6bc2cd88991112))) (q (q (w 0x4ec02685530b2a 0x48a001c1210f2e 0xb2433540099232 0x57c392800902b6) (w 0x20a40298003105a 0x1d2001c00b006a 0xffc10540098276 0x44c0828b950076)) (q (w 0xd604989b90b12 0xee05c873f0249 0x125c21184d90085 0xd4c1a8892b10ca) (w 0x29c04186af0d62 0x20843fd85cd061a 0x2425a40438f62 0xe5c3ec40098782))))) (q (q (q (q (w 0x624477811d00fa 0x215c03a813b0142 0x202418680a70d5a 0x1b8400440538126) (w 0x173426884970e6a 0x2d401d804300a6 0x24642b5856f0ae2 0x24c06280350242)) (q (w 0x2602680030066 0x27dc3c886b500ed 0x2d424b803b0e76 0x15ac4d6856f0ae2) (w 0xd43d180931232 0x245a88033018a 0x13400180c5006a 0x135426986c28013))) (q (q (w 0x24ac43284970846 0x1abc358835306a2 0x24b43fe80a70106 0x15bc2b880b50076) (w 0x1ed448c856b0b9a 0x20540628035105a 0xc00480330126 0x1cc45b4009809a)) (q (w 0x24c0018009021a 0xd602280028013 0x13ea01dc45f01c1 0xb541e085711396) (w 0x5a021c8030306 0x2904036827d0076 0x5e1088043061a 0x33c217820f0055)))) (q (q (q (w 0x5140b482eb0eea 0x2f407e80b303de 0x1ec05280ff07ee 0x31401e81210192) (w 0xc34013806e8057 0x2401a80170056 0xca00bc0330006 0x384108857105aa)) (q (w 0x290435a827d00de 0x1ff449688270aa6 0xc0048035002e 0x2e406c801c802f) (w 0x14fc38f8bb2803b 0x173461582c31472 0x1d6c52087010a46 0x205c40d88210ff6))) (q (q (w 0x1c942a986b50f62 0x9e2ca888902be 0x122c2bd85790061 0xb5429382c5091e) (w 0x13740338809184e 0x22243ff87ad1006 0x1f2c076402b8b2a 0x108c29885cd05ce)) (q (w 0x2c7c4e3854703e6 0x1c0413e82490063 0x844015830d1482 0x57c39285530d6a) (w 0x15ec06d4035818a 0x149c162843b001e 0x19c40487570056 0x22243ff880309ba)))))) (q (q (q (q (q (w 0x1ba007c0270b2a 0x1ad401a800f061a 0x31400e803d0aa6 0x1aec11f8790801f) (w 0x114293853f0916 0x25ac5e484970af2 0x1e545a887a3135a 0x22243c487990f3a)) (q (w 0x3c37587250e6a 0x5c001815f0b2a 0x3e019804d0012 0xd4c13e80310065) (w 0x31404a892d1482 0x1c940ad87fd105a 0x2400b800f02be 0x11445b40098006))) (q (q (w 0x4dc001803d0012 0x2603f879c8007 0xdaa001c0df0005 0x243cf400f8176) (w 0x62400d859a8013 0x210a00bc58d0cca 0x1bd403d401b802a 0xc08585fa803b)) (q (w 0x19840128130804f 0x15c42b38001051a 0x57c3878553173e 0x1eec05682c10072) (w 0x7400180711956 0xae1e28804804b 0x2c00e8003004a 0x2e7c12883e4804b)))) (q (q (q (w 0xa3444f4025804a 0xd648c80548063 0xc1c025803f0da5 0xa0c4468c07073a) (w 0x5d4044854110b6 0x15240f3889f0b9a 0x1eb440487fb0bf6 0x2224485815f0e4a)) (q (w 0x165448580310b2a 0x2c018c0710056 0x24429981f3006a 0xd6108801d0006) (w 0x21401585730035 0x2c00dc5951112 0x84400e8003006a 0x140c4401d804a))) (q (q (w 0x11c41c689c4800b 0x15240f3807d0a86 0x22240af870f0bf6 0x962b8802b0b2a) (w 0xa002c00509e5 0x7403d40358002 0xe657180e6803b 0x19dc057403b848a)) (q (w 0xfe0258058807b 0x16842a5854d043a 0x200c38381e70ae6 0x22243d687ff1012) (w 0x3405f40438b2a 0x257c2ea82d90ea6 0x2e7a006c07b015a 0x2a5a022c01d0b12))))) (q (q (q (q (w 0x42418582c50ba2 0x16841d18059020e 0x200c38381e70aa2 0x22243c887ad0ffe) (w 0x79c001404d8b2a 0x22f4167875080a7 0x1563df882f0f9e 0x16842b2838d0269)) (q (w 0x227c03e80550a46 0x18cc2ca890b0bf6 0xc2a02ac56111ca 0x42414283ab0a5a) (w 0x13cc2ec8005020e 0x2394319858d0cca 0x290202ec1b70ac2 0x15402e805f84ba))) (q (q (w 0x14e001805300ab 0x18616a8571173d 0x18417d82110119 0x14c3ce89f703ce) (w 0x1142b088e5009a 0xc00e800d0be2 0x1165418768801b 0x1d6c01780210eb9)) (q (w 0x156c2cf87491506 0x114541875f1652 0xc2fd807d010e 0x116108807a8043) (w 0x8600e800d0042 0x1e5c4ba85670921 0x167c1068795005e 0x1f43d187990ab6)))) (q (q (q (w 0x2c6403d82110bf6 0x340018021135a 0x8600e89190232 0xbfc04487670dd9) (w 0xc3452080050c66 0x19943e5883b1012 0x79c2b088e50b1a 0x199406b8004805f)) (q (w 0x162ca890b0b1a 0x4029c0811179 0xc2b088e503ce 0xc1c17d40218042) (w 0x3bc02c4061858a 0x149c1d1821d042a 0x20ec42185230b42 0x1842ca88890f96))) (q (q (w 0x1962b088e503ce 0xfcc293852d038d 0x87410a852318ba 0x17ec00281070212) (w 0x222448584f301ae 0x23940f380610b2a 0x2042e240678ac2 0x264c07880110a46)) (q (w 0x1734033807d0ac2 0x12a035c00300ca 0x1b626e8c4b0a7e 0xc34080852d0845) (w 0x57c392810700da 0x17340f385951112 0x1b603380890116 0xf34625842d114d)))))))) (q (q (q (q (q (q (w 0x6e4036406f861a 0x21c03782ff05f6 0x2394032806700fa 0x1ac032c1e70ac2) (w 0x14400c40678006 0xb542b280470af6 0x103c13240198bf6 0x9f461085e70b72)) (q (w 0x7c01185d905fe 0x151c16780190616 0x149c47e85c500c2 0x1e8c4b581e718ba) (w 0x1e243cc89ad0f3a 0x23942ca888900ce 0x6600185611326 0x36006801d0042))) (q (q (w 0x103c214842d08c9 0x7603e87490816 0x17b2006c00b0019 0xdb200fc5951216) (w 0x1812010c00d0176 0x286c01485db004a 0x1f4001884d04ba 0x9402285ce804b)) (q (w 0x79c00680211232 0x96001855b000a 0x173c14482851009 0x9c018402983be) (w 0xa403d82110006 0xc012807b0422 0xf431840258042 0xc2401d85dc804f)))) (q (q (q (w 0xa61468c351146 0x1e643cf879103ce 0xb6c01080250f12 0x242c0af86ad001a) (w 0x962ad80030b2a 0x75409582ed18c5 0x114524889e8063 0x12a01dc5951216)) (q (w 0x168410e803d873e 0xd6c087805918ba 0x10418480570bba 0x13434383c51146) (w 0x57c38786ad0be2 0x79c2ca88891216 0x6dc2a6803e808f 0x31741cf852d043a))) (q (q (w 0x79c2d085951112 0x21400d802b007f 0xfc04480268037 0x177402e810f048a) (w 0x30d445180410612 0x1c3c3568043051a 0x79c2ca890b02be 0xec023801a804f)) (q (w 0x1e7c00a879c8037 0x942ca88890036 0x302400e40158006 0x305200dc757177e) (w 0x91402788fd018e 0x1d24260838d0ff6 0x163447085cd003a 0x2224485815f0e6a))))) (q (q (q (q (w 0x1f42b088e50b2a 0x1404380890116 0xc3db855b005e 0x15bc2b883c11482) (w 0xc3db82110ad6 0x23840f3801a804b 0x21c2ca88890b1a 0x54010802504fa)) (q (w 0x1448c800d05b6 0x94a00dc0030ab6 0xe3400e402b820e 0x9fc01586d30a8a) (w 0x21c012801b050a 0x2464002808b0112 0x156c00a800d05b6 0x163447081e70042))) (q (q (w 0x158447285951112 0x10b4336401b8006 0x14c3c8401d97e6 0x23940f380210036) (w 0x16a00dc0030ac2 0x864dc87530422 0x5448c80030036 0x9633d80e68037)) (q (w 0x5600d80190029 0xc2a00cc0450f6d 0xbfc1d182cf0046 0x1e744fb85a1117a) (w 0xa1402a87890f32 0x6413e800f009a 0xb6c0f380150be2 0x6c2b088e5001a)))) (q (q (q (w 0xdb2006c00b0006 0xc3db821101a6 0x40c00e874a801f 0x1b2200ac07d010e) (w 0x14e43cb84cb0912 0x1e8c4d6804918ca 0xbfc10885fb002a 0xc0c07e831b0ae2)) (q (w 0x3c13e836b12ee 0xc0f3856111ca 0x28ec00a400f83a2 0x46407f85d50a66) (w 0x6242cd8919001e 0x4ec001858d0cca 0x2d841b74015801a 0x1e1a007c00f002a))) (q (q (w 0xc0c18d878308e6 0x1674108801e802b 0x2464081801503aa 0x3c2cd815f0e4a) (w 0x56001800d0276 0xee41888a4b0ed5 0x57c39280150f3e 0x11cc3c14015801e)) (q (w 0xc743c38303063a 0x14cc3db827d06d6 0x1c9407f82110122 0x166c00a810302be) (w 0xc006813b001e 0x291437e83b88033 0x2443db85331746 0x57c392879f0422)))))) (q (q (q (q (q (w 0x3c00a801901fe 0x1d7c080400f8006 0x40200ac0870e9e 0xe3447e81bb0a56) (w 0x400a842d0816 0x1403e8017005e 0x41c2ca88890ab6 0x3409d80030b36)) (q (w 0x1dfc67a4005801e 0xf043ca84b50996 0x3409d856f132a 0x1d3200ac9191556) (w 0x9f4145807d003a 0x5410887b70bf6 0x1e4465f86e50006 0x92002c00f000a))) (q (q (w 0xf143a88353051a 0xbc01a80410d0e 0x41c2ca890b0ab6 0x32fc33281890b36) (w 0x3400181e70276 0xe200ac005001e 0x188c146813906a6 0x1e443cf81e70c66)) (q (w 0x543c487990f46 0x57c356800f0ab6 0x158447285951216 0xa002c003000a) (w 0xdb2007c9190042 0x29243db401581fa 0x5600180150422 0x540008c130789)))) (q (q (q (w 0x60018005001e 0xf2002c1b10f2d 0x10b462e85a10e9e 0x79c07887310022) (w 0x2224003838515e6 0x1e00181e70b2a 0x31742d0854b0095 0x79c3b1874f001f)) (q (w 0x23f401e8540802b 0x165444487c301d6 0x5b4008401783ce 0x2224003801701be) (w 0x1f42cd895d0b2a 0x163433281890112 0x3400081e70276 0x403280078006))) (q (q (w 0x18cc01340118006 0x79c00880170086 0x166c0c48089000e 0x1634332800d0276) (w 0xc000856111ca 0x1714167830a800f 0x174c2fd85cd0a4e 0x165444485611326)) (q (w 0xbfc1818aec8023 0x4413e8023163e 0x16842b088e50bb2 0x222462e854703ce) (w 0x3341ed40198b2a 0xfb4034864b0026 0x64009c07d081a 0xe343d1896b0f32))))) (q (q (q (q (w 0x660f3879d0b42 0x169400286cd09c9 0x3409d85d917ca 0xe7c2c688e10aa6) (w 0x8540e381e70b42 0x25ac2e987990012 0x1e242b089930f46 0x1e7462e879f0a9a)) (q (w 0x1c00085951112 0x1f5c20340058006 0xf04002807d04ba 0x643cf800913e2) (w 0x25ac2ca8703001a 0x1e742d0838d0f46 0xc00381e70002 0x27dc01182fe800b))) (q (q (w 0x15843cc88e50022 0x25ac00981e70b42 0x1e742d0838d0f46 0x34003800503ce) (w 0x183a002c0030002 0x1682003c12901ca 0x1df43b680098746 0x3fc09982110f02)) (q (w 0x1c00b8031002a 0x40c2f885951112 0x200a008c1e70112 0x1d3a009c1e700aa) (w 0xe7c205804b085a 0x4c62e85a1071a 0x4e0f385951112 0x560db811f0f59)))) (q (q (q (w 0xa2007c1e7001d 0x3c41788030c66 0x440098017002a 0x62403e808903ce) (w 0x1ab409d859b12ba 0x1a5c44c868502be 0xc2b086f90aa6 0x79c02f8008801f)) (q (w 0xb3c01183f28023 0x1f3c18688bd05fe 0x1a14319801104ce 0x2410e85530d2e) (w 0xda008c1e70b42 0x8440088791000e 0x1e643ce81e70012 0x142f8800f0f12))) (q (q (w 0x2c0008003001a 0x160df807a8003 0x1ec16c81d5017d 0x4540024007815a) (w 0x1c031807a800b 0xb44dd8004800f 0x160008195032e 0x65c0018117000d)) (q (w 0x27c0028001032a 0x330002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h27 h31 h51 h55 h60 h61 h78 h80 h94 h95 h97 h103 h107 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u43 := (R u107 Z2170 107)
  have u115 := (R u51 Z2594 51)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have good : Claims4 f s2521993 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4072,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z997 82),(R u103 Z1991 103),(R Z3201 u61 61)⟩,⟨Z303,Z1185,(R u107 Z2211 107),Z3539⟩,⟨Z517,(R (R (R u27 Z1367 27) u31 31) u59 59),(R u63 Z2392 63),Z3805⟩,⟨Z725,(R u98 Z1736 98),Z2768,Z3935⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4132,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1044,(R u103 Z2041 103),(R u63 Z3272 63)⟩,⟨Z340,Z1212,Z2262,Z3595⟩,⟨Z575,(R (R Z1443 u91 91) u124 124),Z2488,Z3849⟩,⟨Z784,(R u34 Z1810 34),Z2871,(R Z3978 u121 121)⟩⟩,⟨⟨⟨Z175,(R Z4159 u121 121),Z175,Z175⟩,Z1076,Z2070,Z3337⟩,⟨(R Z400 u80 80),Z1235,(R (R Z2323 u111 111) u125 125),Z3639⟩,⟨Z632,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3882⟩,⟨(R u82 (R u65 Z864 65) 82),Z1852,Z2932,Z4008⟩⟩,⟨⟨(R u65 Z231 65),Z1141,(R u34 Z2137 34),Z3463⟩,⟨(R u65 Z446 65),(R u18 Z1297 18),Z2358,Z3733⟩,⟨Z657,(R Z1628 u31 31),(R (R Z2722 u55 55) u61 61),Z3911⟩,⟨(R u51 Z924 51),(R u34 Z1910 34),(R u60 Z3085 60),(R Z4031 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4078,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1008 82),(R (R (R u103 Z2008 103) u111 111) u119 119),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z314,Z1189,Z2223,Z3553⟩,⟨(R u27 Z529 27),(R u27 Z1399 27),Z2448,Z3816⟩,⟨(R Z748 u31 31),(R u98 Z1742 98),Z2781,Z3961⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4137,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1052,(R u103 Z2045 103),Z3318⟩,⟨(R u103 Z344 103),Z1216,Z2280,Z3602⟩,⟨Z594,Z1452,Z2541,Z3860⟩,⟨Z794,(R u34 Z1815 34),(R Z2881 u55 55),Z3985⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4166 u121 121),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1087 18),(R u107 Z2091 107),Z3384⟩,⟨(R Z405 u80 80),Z1245,(R (R Z2328 u111 111) u125 125),Z3647⟩,⟨Z638,Z1502,(R u60 (R u51 Z2652 51) 60),Z3886⟩,⟨(R u82 Z901 82),(R u103 Z1880 103),(R (R Z2938 u59 59) u61 61),(R Z4012 u121 121)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1155 u31 31) u55 55),(R u98 Z2154 98),Z3469⟩,⟨(R u65 Z452 65),(R u82 Z1316 82),Z2363,Z3756⟩,⟨Z663,(R (R (R Z1653 u80 80) u94 94) u95 95),(R (R Z2747 u119 119) u125 125),Z3917⟩,⟨(R u51 Z936 51),(R u34 Z1917 34),(R u60 (R Z3092 u59 59) 60),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4095,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1023,Z2025,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z328,Z1196,Z2241,Z3575⟩,⟨Z543,(R u60 (R u27 Z1404 27) 60),Z2459,Z3827⟩,⟨(R (R Z771 u80 80) u95 95),(R u107 (R u103 Z1777 103) 107),Z2788,Z3966⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4144,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1063,Z2052,Z3323⟩,⟨Z353,Z1223,(R Z2297 u61 61),Z3616⟩,⟨(R Z613 u80 80),(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3866⟩,⟨(R Z801 u14 14),(R u98 Z1829 98),Z2901,Z3997⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1109 82),Z2117,Z3417⟩,⟨(R u1 Z417 1),Z1260,Z2332,Z3670⟩,⟨(R u78 Z647 78),Z1513,(R u60 (R u51 Z2656 51) 60),Z3899⟩,⟨(R u82 Z907 82),Z1887,(R u60 Z2969 60),Z4019⟩⟩,⟨⟨Z277,Z1167,(R u98 Z2161 98),Z3493⟩,⟨Z489,(R u82 Z1329 82),(R u78 Z2368 78),Z3764⟩,⟨(R u78 Z706 78),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2753,Z3922⟩,⟨(R (R Z967 u91 91) u115 115),(R u98 Z1937 98),Z3177,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4126,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1037,Z2031,(R u63 Z3268 63)⟩,⟨(R u103 Z333 103),Z1202,(R u107 Z2253 107),Z3589⟩,⟨(R u107 Z556 107),(R u60 Z1413 60),(R (R Z2483 u80 80) u111 111),Z3833⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1799,Z2802,Z3973⟩⟩,⟨⟨⟨Z139,(R Z4148 u121 121),Z139,Z139⟩,Z1070,Z2056,Z3328⟩,⟨Z386,Z1229,Z2307,Z3632⟩,⟨(R Z617 u80 80),Z1490,(R u98 (R u82 Z2587 82) 98),Z3875⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1839 98),(R (R Z2910 u119 119) u128 128),Z4002⟩⟩,⟨⟨(R u65 Z221 65),Z1129,(R u34 Z2128 34),Z3437⟩,⟨(R u1 Z426 1),(R (R Z1285 u91 91) u121 121),Z2343,Z3704⟩,⟨(R u78 Z652 78),Z1606,(R (R Z2697 u115 115) u124 124),Z3904⟩,⟨(R u82 Z914 82),Z1898,Z2990,Z4026⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z1180 u95 95) u119 119),(R u123 (R u107 Z2204 107) 123),Z3521⟩,⟨(R Z509 u66 66),(R u27 Z1355 27),(R u78 Z2374 78),Z3787⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R u34 (R u1 Z1669 1) 34),Z2761,Z3930⟩,⟨(R u18 Z981 18),(R u98 Z1948 98),Z3197,Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4074,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z998 82),(R u103 Z1997 103),(R (R Z3224 u125 125) u128 128)⟩,⟨Z305,Z1186,(R u123 (R u107 Z2212 107) 123),Z3540⟩,⟨(R u27 Z518 27),Z1394,(R u63 Z2398 63),Z3806⟩,⟨Z729,(R u98 Z1737 98),Z2776,Z3936⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4133,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1046,(R u103 Z2042 103),(R u63 Z3273 63)⟩,⟨(R u103 Z341 103),Z1213,Z2267,Z3596⟩,⟨Z588,(R (R Z1444 u91 91) u124 124),(R u51 Z2499 51),Z3854⟩,⟨Z785,(R u34 Z1811 34),Z2872,Z3980⟩⟩,⟨⟨⟨Z176,Z4161,Z176,Z176⟩,(R u18 Z1077 18),Z2074,Z3339⟩,⟨(R Z401 u80 80),(R u27 Z1236 27),(R Z2324 u111 111),Z3641⟩,⟨Z633,(R (R Z1498 u94 94) u125 125),(R (R (R u51 Z2619 51) u55 55) u59 59),Z3883⟩,⟨(R u82 (R u65 Z866 65) 82),Z1862,(R (R Z2933 u59 59) u61 61),Z4009⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1151 u31 31) u55 55),(R u98 Z2145 98),Z3464⟩,⟨(R u65 Z447 65),(R u18 Z1299 18),(R u78 Z2359 78),Z3735⟩,⟨Z658,(R Z1629 u31 31),(R (R Z2724 u55 55) u61 61),Z3913⟩,⟨(R u51 (R u27 Z926 27) 51),(R u34 Z1911 34),(R u60 Z3086 60),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4085,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1009 82),(R (R (R u103 Z2009 103) u111 111) u119 119),(R (R Z3228 u94 94) u125 125)⟩,⟨Z317,Z1190,(R u60 Z2235 60),Z3560⟩,⟨(R Z534 u43 43),(R u27 Z1400 27),Z2453,Z3817⟩,⟨(R Z749 u31 31),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2782,Z3962⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4138 u121 121),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1053,(R u103 Z2046 103),Z3319⟩,⟨(R u103 Z345 103),Z1217,Z2281,Z3613⟩,⟨Z599,Z1453,(R u34 (R u18 Z2551 18) 34),Z3861⟩,⟨Z795,(R u98 Z1826 98),(R Z2883 u55 55),Z3986⟩⟩,⟨⟨Z194,(R u18 Z1089 18),(R u107 Z2094 107),Z3385⟩,⟨Z406,(R u27 Z1247 27),Z2329,Z3651⟩,⟨(R Z643 u14 14),Z1504,(R u51 Z2653 51),Z3895⟩,⟨(R u82 Z902 82),(R u103 Z1881 103),Z2965,Z4015⟩⟩,⟨⟨(R u65 Z239 65),Z1156,(R u98 Z2157 98),Z3488⟩,⟨Z455,(R u82 Z1322 82),(R u78 Z2364 78),Z3758⟩,⟨Z664,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2748 u119 119) u125 125),Z3919⟩,⟨(R u51 (R u27 Z937 27) 51),(R u34 Z1922 34),(R u60 (R Z3093 u59 59) 60),Z4056⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4097 u121 121),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1025,Z2026,(R u63 (R u60 Z3265 60) 63)⟩,⟨(R u103 Z330 103),Z1197,(R u60 Z2242 60),Z3577⟩,⟨(R u107 Z545 107),Z1406,Z2460,Z3828⟩,⟨(R (R Z772 u80 80) u111 111),(R u103 Z1779 103),Z2789,Z3967⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4145,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1064,Z2053,Z3324⟩,⟨Z376,Z1225,(R Z2299 u61 61),Z3617⟩,⟨(R Z614 u80 80),(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3868⟩,⟨Z830,(R u98 Z1836 98),(R (R Z2906 u119 119) u128 128),Z3998⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1114 82),(R u34 Z2119 34),Z3427⟩,⟨(R u1 Z420 1),Z1267,Z2335,Z3690⟩,⟨(R u78 Z648 78),Z1515,(R u60 Z2664 60),Z3900⟩,⟨(R u82 Z909 82),(R u103 Z1892 103),Z2972,Z4020⟩⟩,⟨⟨(R u78 Z282 78),(R Z1176 u95 95),Z2166,Z3495⟩,⟨(R u78 Z492 78),(R u82 Z1334 82),Z2369,Z3774⟩,⟨(R u78 Z715 78),(R u34 (R u1 Z1663 1) 34),Z2755,Z3924⟩,⟨Z970,(R u98 Z1942 98),Z3194,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4128,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1038,(R Z2034 u39 39),(R u63 (R u60 Z3269 60) 63)⟩,⟨Z334,Z1205,(R u107 Z2254 107),Z3591⟩,⟨(R Z559 u91 91),Z1432,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3835⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1800 34),Z2804,Z3974⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4151,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1072,Z2057,Z3331⟩,⟨Z391,Z1230,Z2309,Z3633⟩,⟨Z618,(R (R Z1494 u94 94) u95 95),(R u51 Z2598 51),Z3879⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1840 98),Z2920,Z4003⟩⟩,⟨⟨(R u65 Z225 65),Z1130,(R u34 Z2131 34),Z3439⟩,⟨(R u65 Z437 65),Z1288,(R Z2354 u14 14),Z3706⟩,⟨(R u78 Z653 78),Z1617,Z2700,Z3908⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1903 u97 97),Z3010,Z4027⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1181 u95 95) u119 119),(R u107 Z2205 107),Z3524⟩,⟨Z512,(R (R (R u27 Z1363 27) u31 31) u59 59),(R u78 Z2375 78),Z3789⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R u34 Z1719 34),Z2762,Z3931⟩,⟨(R u18 Z983 18),(R u98 Z1950 98),(R Z3198 u61 61),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4075,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1000 82),(R (R (R u103 Z2005 103) u111 111) u119 119),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z306,Z1187,(R u123 (R u107 Z2216 107) 123),Z3543⟩,⟨(R u27 Z520 27),(R u27 Z1395 27),Z2435,Z3810⟩,⟨Z735,(R u98 Z1739 98),Z2778,(R Z3937 u121 121)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4134,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1048,(R u103 Z2043 103),(R u63 Z3274 63)⟩,⟨(R u103 Z342 103),Z1214,Z2276,Z3598⟩,⟨Z590,(R (R Z1445 u91 91) u124 124),Z2513,Z3858⟩,⟨Z786,(R u34 Z1812 34),Z2878,Z3981⟩⟩,⟨⟨⟨Z184,(R Z4162 u121 121),Z184,Z184⟩,(R u18 Z1081 18),(R Z2086 u43 43),Z3341⟩,⟨(R Z403 u80 80),(R u27 Z1239 27),(R (R Z2325 u111 111) u125 125),Z3642⟩,⟨Z634,(R (R Z1499 u95 95) u125 125),(R (R (R u51 Z2620 51) u55 55) u59 59),Z3884⟩,⟨(R u18 Z894 18),(R Z1874 u39 39),(R (R Z2934 u59 59) u61 61),Z4010⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1153 u31 31) u55 55),(R u98 Z2148 98),Z3465⟩,⟨(R u65 Z449 65),(R u18 Z1303 18),Z2361,Z3739⟩,⟨Z659,(R Z1630 u31 31),(R (R Z2726 u55 55) u61 61),Z3914⟩,⟨(R u27 Z934 27),(R u34 Z1912 34),(R u60 Z3087 60),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4088,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1011 82),(R (R (R u103 Z2010 103) u111 111) u119 119),(R (R Z3229 u94 94) u128 128)⟩,⟨(R Z322 u39 39),Z1191,Z2236,Z3572⟩,⟨Z539,(R u60 (R u27 Z1401 27) 60),Z2456,Z3823⟩,⟨(R Z750 u31 31),Z1746,Z2783,Z3963⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4140,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1057,(R u103 Z2047 103),Z3320⟩,⟨(R u103 Z346 103),Z1218,Z2285,Z3614⟩,⟨Z607,Z1455,(R u34 (R u18 Z2557 18) 34),Z3863⟩,⟨Z796,(R u98 Z1827 98),(R Z2884 u55 55),Z3987⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1094 18),(R u107 Z2103 107),Z3392⟩,⟨(R u1 Z411 1),(R u27 Z1248 27),Z2330,Z3661⟩,⟨(R u78 Z645 78),Z1507,(R u51 Z2654 51),Z3897⟩,⟨(R u82 Z903 82),(R u103 Z1882 103),(R u60 Z2966 60),Z4016⟩⟩,⟨⟨Z244,Z1158,(R u98 Z2158 98),Z3489⟩,⟨(R (R Z484 u2 2) u14 14),(R u82 Z1323 82),(R u78 Z2365 78),Z3762⟩,⟨Z670,(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),(R (R Z2750 u119 119) u125 125),Z3920⟩,⟨Z949,(R u98 Z1932 98),(R u60 (R Z3094 u59 59) 60),Z4057⟩⟩⟩,⟨⟨⟨⟨Z88,Z4124,Z88,Z88⟩,Z1027,Z2028,(R u63 Z3266 63)⟩,⟨Z331,Z1199,(R Z2245 u43 43),Z3578⟩,⟨(R u107 Z547 107),(R u60 Z1407 60),Z2472,Z3829⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u107 Z1781 107),Z2793,Z3971⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4146,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1065,Z2054,Z3325⟩,⟨Z380,Z1226,(R Z2300 u61 61),Z3619⟩,⟨Z615,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3873⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1837 98),(R (R Z2907 u119 119) u128 128),Z3999⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1115 82),(R u34 Z2122 34),Z3428⟩,⟨(R u1 Z421 1),(R Z1282 u91 91),Z2337,Z3697⟩,⟨(R u78 Z650 78),(R Z1525 u14 14),(R u60 Z2665 60),Z3902⟩,⟨(R u82 Z910 82),(R u103 Z1893 103),(R u60 Z2977 60),Z4024⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z1177 u95 95) u119 119),(R u107 Z2198 107),Z3496⟩,⟨(R u78 Z497 78),(R u27 Z1343 27),(R u78 Z2370 78),Z3784⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R u34 (R u1 Z1666 1) 34),Z2756,Z3925⟩,⟨(R u18 Z971 18),(R u98 Z1943 98),Z3195,(R Z4062 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4129,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1039,(R u103 Z2039 103),(R u63 (R u60 Z3270 60) 63)⟩,⟨(R u103 Z335 103),Z1210,(R u107 Z2256 107),Z3593⟩,⟨Z565,Z1437,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3837⟩,⟨Z782,(R u34 Z1801 34),Z2805,Z3976⟩⟩,⟨⟨⟨Z172,Z4152,Z172,Z172⟩,Z1074,Z2063,Z3333⟩,⟨Z392,Z1231,Z2311,Z3635⟩,⟨Z630,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u51 Z2604 51),Z3880⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1841 98),Z2921,Z4004⟩⟩,⟨⟨(R u65 Z226 65),Z1132,(R u34 Z2134 34),Z3445⟩,⟨(R u65 Z440 65),(R u18 Z1290 18),Z2356,Z3726⟩,⟨(R u78 Z654 78),Z1620,Z2707,Z3909⟩,⟨Z917,Z1905,(R (R Z3013 u121 121) u124 124),Z4029⟩⟩,⟨⟨Z300,Z1182,(R u123 (R u107 Z2206 107) 123),Z3536⟩,⟨Z513,(R (R (R u27 Z1364 27) u31 31) u59 59),Z2376,Z3801⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R u34 (R Z1729 u2 2) 34),Z2763,Z3932⟩,⟨(R u18 Z985 18),(R u103 Z1985 103),(R Z3199 u61 61),Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4076 u121 121),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1007 82),(R (R u103 Z2006 103) u111 111),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z308,Z1188,(R (R u107 Z2218 107) u111 111),Z3546⟩,⟨(R u27 Z524 27),(R u60 (R u27 Z1398 27) 60),Z2446,Z3813⟩,⟨(R Z747 u31 31),(R u98 Z1740 98),Z2779,Z3939⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4136,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1051,(R u103 Z2044 103),Z3317⟩,⟨Z343,Z1215,Z2278,Z3601⟩,⟨Z593,Z1447,(R (R (R Z2538 u97 97) u115 115) u121 121),Z3859⟩,⟨Z787,(R u34 Z1813 34),(R Z2880 u55 55),Z3982⟩⟩,⟨⟨⟨Z185,Z4164,Z185,Z185⟩,(R u18 Z1083 18),(R Z2088 u43 43),Z3359⟩,⟨(R Z404 u80 80),Z1242,(R (R Z2326 u111 111) u125 125),Z3644⟩,⟨Z637,Z1501,Z2647,Z3885⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1875 u39 39),(R (R Z2935 u59 59) u61 61),(R Z4011 u121 121)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),Z3467⟩,⟨(R u65 Z450 65),(R u18 Z1306 18),(R u78 Z2362 78),Z3745⟩,⟨Z660,(R Z1631 u31 31),Z2736,(R Z3915 u121 121)⟩,⟨(R u51 (R u27 Z935 27) 51),(R u34 Z1916 34),(R u60 Z3091 60),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4093,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1012 82),Z2011,(R u63 Z3235 63)⟩,⟨(R Z323 u39 39),Z1192,(R u60 Z2240 60),Z3574⟩,⟨(R u107 Z542 107),(R u60 (R u27 Z1403 27) 60),Z2458,Z3826⟩,⟨Z761,(R (R Z1768 u39 39) u43 43),Z2787,Z3965⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4143,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1058,Z2051,Z3321⟩,⟨Z347,Z1222,Z2294,Z3615⟩,⟨(R Z612 u80 80),Z1464,(R u34 (R u18 Z2560 18) 34),Z3864⟩,⟨Z797,(R u98 Z1828 98),Z2898,Z3988⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1103 82),(R (R Z2115 u97 97) u121 121),Z3412⟩,⟨(R u1 Z414 1),(R u27 Z1251 27),Z2331,Z3665⟩,⟨(R u78 Z646 78),Z1509,(R u60 (R u51 Z2655 51) 60),Z3898⟩,⟨(R u82 Z906 82),Z1886,(R u60 Z2968 60),Z4018⟩⟩,⟨⟨(R u78 Z275 78),Z1161,(R u98 Z2160 98),Z3491⟩,⟨(R u78 Z486 78),(R u82 Z1328 82),Z2367,Z3763⟩,⟨(R u78 Z704 78),(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),(R (R Z2752 u119 119) u125 125),Z3921⟩,⟨(R (R Z965 u91 91) u115 115),(R u98 Z1936 98),(R u60 (R Z3096 u59 59) 60),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4125,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1032,Z2029,(R u63 Z3267 63)⟩,⟨Z332,Z1200,(R u107 Z2250 107),Z3579⟩,⟨(R u107 Z551 107),(R u60 Z1412 60),(R (R Z2482 u111 111) u128 128),Z3830⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u107 (R u103 Z1790 103) 107),Z2794,Z3972⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4147 u121 121),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1069,Z2055,Z3327⟩,⟨Z382,Z1228,(R Z2302 u61 61),Z3620⟩,⟨(R Z616 u80 80),(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3874⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1838 98),(R (R Z2909 u119 119) u128 128),Z4000⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1121 82),(R u34 Z2125 34),Z3432⟩,⟨(R u1 Z423 1),(R (R Z1283 u91 91) u121 121),Z2341,Z3703⟩,⟨(R u78 Z651 78),(R Z1526 u14 14),(R (R Z2695 u115 115) u124 124),Z3903⟩,⟨(R u82 Z912 82),(R u103 Z1894 103),(R u60 Z2978 60),Z4025⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z1179 u95 95) u119 119),(R u123 (R u107 Z2199 107) 123),Z3517⟩,⟨(R u78 Z498 78),(R u27 Z1349 27),(R u78 Z2371 78),Z3786⟩,⟨(R (R u78 Z719 78) u80 80),(R u34 (R u1 Z1668 1) 34),Z2757,Z3926⟩,⟨(R u18 Z972 18),(R u98 Z1944 98),Z3196,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4130 u121 121),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1043,(R u103 Z2040 103),(R u63 (R u60 Z3271 60) 63)⟩,⟨(R u103 Z336 103),Z1211,(R u107 Z2258 107),Z3594⟩,⟨Z571,(R (R Z1442 u91 91) u124 124),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3848⟩,⟨Z783,(R u34 Z1802 34),Z2859,Z3977⟩⟩,⟨⟨⟨Z174,Z4158,Z174,Z174⟩,Z1075,Z2064,Z3335⟩,⟨Z395,Z1234,Z2320,Z3637⟩,⟨Z631,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R u51 Z2615 51) u55 55) u59 59),Z3881⟩,⟨(R u82 (R u65 Z862 65) 82),Z1850,Z2922,Z4007⟩⟩,⟨⟨(R u65 Z227 65),Z1135,(R u34 Z2135 34),Z3460⟩,⟨(R u65 Z443 65),(R u18 Z1293 18),Z2357,Z3732⟩,⟨Z656,Z1623,(R (R Z2721 u55 55) u61 61),Z3910⟩,⟨(R u27 Z922 27),(R u34 Z1906 34),(R (R Z3015 u121 121) u124 124),Z4030⟩⟩,⟨⟨Z302,Z1184,(R u123 (R u107 Z2210 107) 123),Z3538⟩,⟨(R u27 Z515 27),(R (R (R u27 Z1366 27) u31 31) u59 59),(R u63 Z2385 63),Z3803⟩,⟨Z724,(R u98 Z1735 98),Z2767,Z3933⟩,⟨(R u18 Z986 18),(R u103 Z1988 103),(R Z3200 u61 61),Z4071⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
