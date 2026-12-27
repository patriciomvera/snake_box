import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2202700 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 58827026571307) (lf 118761350283414) (lf 3326245)) (node (lf 1171471) (lf 4094074931) (lf 106994141352965631956762658) (lf 3457383)) (node (lf 3691175943) (lf 581699) (lf 139104127639757) (lf 10201022488)) (node (lf 1318945) (lf 14832738507) (lf 13872528070710125068344) (lf 15435874358))) (node (node (lf 4765048839) (lf 7315267629) (lf 136903762026649) (lf 3506487)) (node (lf 113259295359110) (lf 31339772796951) (lf 15503769766) (lf 3375473)) (node (lf 119309428007061) (lf 13893181639) (lf 16175169768) (lf 10469531676)) (node (lf 811043) (lf 647245) (lf 14020102025498287898684) (lf 13825065027))) (node (node (lf 110511187435657) (lf 1360113478899384334) (lf 120960977551514) (lf 3195205)) (node (lf 5570224147) (lf 12416524441) (lf 136905372803273) (lf 3375485)) (node (lf 6107389979) (lf 14564270279) (lf 134156727763122) (lf 1335363)) (node (lf 30239724216359) (lf 16309199059) (lf 3162371) (lf 126458467762266))) (node (node (lf 11476787339) (lf 32439284441139) (lf 121510733389981) (lf 3391835)) (node (lf 86321931657363) (lf 68723570860061) (lf 15839617194) (lf 9664151568)) (node (lf 121506572181645) (lf 113813212455051) (lf 139104664576181) (lf 475182)) (node (lf 7046832169) (lf 14564368595) (lf 3211543) (lf 138553901154406)))) (node (node (node (lf 1204363) (lf 58827026554891) (lf 1777753) (lf 3309867)) (node (lf 3154239499) (lf 7852236853) (lf 893029) (lf 3211625)) (node (lf 83573018345606) (lf 696393) (lf 132507057627309) (lf 10201374744)) (node (lf 270361) (lf 14832738445) (lf 136904835801273) (lf 16643981366))) (node (node (lf 10134610055) (lf 11611234445) (lf 51133398278219) (lf 3309881)) (node (lf 97316511015049) (lf 1396146674501828630) (lf 66527500755017) (lf 3424627)) (node (lf 7969822190145161576596) (lf 13490512007) (lf 132506990739632) (lf 126454307012636)) (node (lf 368681) (lf 925773) (lf 139104127525053) (lf 16107044931))) (node (node (lf 1138699) (lf 62125695688745) (lf 6241869901) (lf 3342661)) (node (lf 10134659219) (lf 33539064487963) (lf 1117024664621465800) (lf 3383707)) (node (lf 119857237680274) (lf 14564270217) (lf 66528306159701) (lf 14631067738)) (node (lf 56628540203047) (lf 14698569875) (lf 3260675) (lf 136354072559706))) (node (node (lf 13624500363) (lf 32439284424723) (lf 1135028616763703500) (lf 3318163)) (node (lf 99516339658901) (lf 12684992669) (lf 1941613) (lf 9664503824)) (node (lf 8117288054694580748428) (lf 129207314800843) (lf 136905641074869) (lf 827438)) (node (lf 12416524455) (lf 14832836821) (lf 3522841) (lf 138554169589866)))) (node (node (node (lf 1105927) (lf 129204227498123) (lf 5973286937) (lf 3522863)) (node (lf 5301723143) (lf 12148170901) (lf 1612345848116297798) (lf 3441003)) (node (lf 84628054252200188107210760) (lf 1745097) (lf 1135039063399170220) (lf 133051108442136)) (node (lf 88521223381137) (lf 5302214727) (lf 136904768684216) (lf 14630469690))) (node (node (lf 13355901063) (lf 15906250925) (lf 1558296054712647706) (lf 3473723)) (node (lf 792713258540826760) (lf 66524279136309) (lf 108807456308923179341512744) (lf 3252619)) (node (lf 1269787) (lf 1035941177416278150) (lf 63228563054643) (lf 136349911810076)) (node (lf 1384611) (lf 925713) (lf 139104060407996) (lf 13825253454))) (node (node (lf 2885902347) (lf 16174686381) (lf 6241820701) (lf 3342667)) (node (lf 10403111059) (lf 1414163272303001626) (lf 1117024664621220008) (lf 3506559)) (node (lf 51129237069845) (lf 58829174317131) (lf 68727597867061) (lf 15704809578)) (node (lf 88859811084653856798556166) (lf 1744981) (lf 3449251) (lf 16107044965))) (node (node (lf 95118293049483) (lf 92487031319405306755432466) (lf 1135028616360984732) (lf 3490145)) (node (lf 954862087519248530) (lf 139100905906333) (lf 59930564993069) (lf 133050571571216)) (node (lf 2214813719) (lf 981897982156300426) (lf 1117027414004367540) (lf 16241279022)) (node (lf 11879653513) (lf 14832803989) (lf 3408159) (lf 136355683172466)))) (node (node (node (lf 2617368583) (lf 3288703019) (lf 14564368537) (lf 3424565)) (node (lf 113809185431687) (lf 12685058197) (lf 15571148998) (lf 3178861)) (node (lf 101715094462601) (lf 56630151028807) (lf 62129722695729) (lf 10940022812)) (node (lf 1335331) (lf 113813011087502) (lf 68727329235005) (lf 16107044922))) (node (node (lf 110510650499207) (lf 26941189349415) (lf 121510733439131) (lf 3309885)) (node (lf 1204243) (lf 11511308765289616048152) (lf 132506789404873) (lf 3449251)) (node (lf 3959644179) (lf 729161) (lf 1666395090623021106) (lf 442403)) (node (lf 1482921) (lf 63228026183699) (lf 1056893) (lf 133054732320846))) (node (node (lf 10403029131) (lf 132503030800529) (lf 105181121517887267174711324) (lf 3277139)) (node (lf 14161240211) (lf 33539064504349) (lf 1630362445917470762) (lf 9663963152)) (node (lf 103914386186389) (lf 99740291179273090748661770) (lf 139104933028083) (lf 16644333688)) (node (lf 3288670247) (lf 7852466261) (lf 3383707) (lf 128658296356966))) (node (node (lf 112711552868493) (lf 1089970077883973778) (lf 729121) (lf 3309923)) (node (lf 1677910023) (lf 1515697) (lf 110016824881924623227781164) (lf 10200834072)) (node (lf 157232310468630) (lf 630859) (lf 66528306077785) (lf 548918)) (node (lf 15637749897) (lf 14564352151) (lf 3522847) (lf 15637749897))))) (node (node (node (node (lf 1138823) (lf 58827831877675) (lf 14497235094) (lf 3162407)) (node (lf 3154255887) (lf 7852171315) (lf 106994141370980030466244642) (lf 3506535)) (node (lf 10256632912558071889926) (lf 614467) (lf 139104127639725) (lf 10201096216)) (node (lf 2214830105) (lf 15906480331) (lf 13872528070709319761976) (lf 15704342582))) (node (node (lf 9597689991) (lf 7315365933) (lf 136903761928345) (lf 3522871)) (node (lf 1187857) (lf 31339772698647) (lf 1908841) (lf 3441009)) (node (lf 119309428007049) (lf 127007486189767) (lf 132506990739632) (lf 113260167282716)) (node (lf 1368227) (lf 647241) (lf 139104664527069) (lf 14630469699))) (node (node (lf 110512261243017) (lf 1360112928808026126) (lf 120410617757850) (lf 3227973)) (node (lf 3422773267) (lf 16711622825) (lf 136905372803241) (lf 3391869)) (node (lf 120407060603027) (lf 15638012103) (lf 16309174450) (lf 13825064995)) (node (lf 56628003282983) (lf 14295916691) (lf 3187075) (lf 128657491050586))) (node (node (lf 13624270987) (lf 63225610018867) (lf 139103053766813) (lf 3490139)) (node (lf 117108257235091) (lf 11658900734476825231388) (lf 129758144315562) (lf 9664225296)) (node (lf 121508719730837) (lf 129207314784459) (lf 134706483601589) (lf 548910)) (node (lf 7046897705) (lf 14832804051) (lf 3375385) (lf 131957099724906)))) (node (node (node (lf 1335435) (lf 58827831861259) (lf 8120901717) (lf 3408175)) (node (lf 5301723147) (lf 93091568025198314593337364) (lf 958565) (lf 3309929)) (node (lf 1253401) (lf 696397) (lf 139104127393965) (lf 126454038577176)) (node (lf 270353) (lf 15906480269) (lf 136905574121688) (lf 16912449590))) (node (node (lf 11208351879) (lf 15906218155) (lf 51133398212635) (lf 3359035)) (node (lf 97316510998665) (lf 1396146674501730326) (lf 66527500754985) (lf 3539315)) (node (lf 7969822186296669536392) (lf 15503843527) (lf 1990771) (lf 128653330300956)) (node (lf 434217) (lf 630801) (lf 139104597410012) (lf 16241279043))) (node (node (lf 1812062219) (lf 62125695688721) (lf 8389369947) (lf 3211591)) (node (lf 10403094675) (lf 33539064422427) (lf 1117024664621465768) (lf 3408255)) (node (lf 119857237680266) (lf 15638012041) (lf 66528306159669) (lf 1335397)) (node (lf 56628003266567) (lf 16309182611) (lf 3293443) (lf 138553095848026))) (node (node (lf 7453250302387237781643) (lf 63225878470707) (lf 995415378645057692) (lf 3375457)) (node (lf 117108525703317) (lf 16980091053) (lf 68727060930667) (lf 126453501706256)) (node (lf 8117414157133615939732) (lf 120410416439435) (lf 139104664330421) (lf 15435874350)) (node (lf 11342766217) (lf 16443449557) (lf 3375389) (lf 133057014022256)))) (node (node (node (lf 1006706695) (lf 94569476931722) (lf 8120901657) (lf 3178801)) (node (lf 5301985295) (lf 16443154611) (lf 1612345848116297766) (lf 3457387)) (node (lf 84122774184073) (lf 1745101) (lf 1974385) (lf 136349643374616)) (node (lf 10805813401) (lf 5302214671) (lf 1121530463204868280) (lf 827450))) (node (node (lf 13356032135) (lf 15906349229) (lf 1558296054712582170) (lf 3506491)) (node (lf 792721505079378060) (lf 66524279136297) (lf 108807751456828358694338600) (lf 3375481)) (node (lf 3959660571) (lf 1646665) (lf 1666395641519816786) (lf 138548935098396)) (node (lf 1417379) (lf 1728595) (lf 3129472) (lf 126457662455886))) (node (node (lf 5033385995) (lf 132503030833297) (lf 8389369933) (lf 3457359)) (node (lf 12013723795) (lf 1414163272302936090) (lf 1925227) (lf 3539327)) (node (lf 51131384569877) (lf 58829979639883) (lf 112434528969722038816768052) (lf 16107462768)) (node (lf 92370185240710) (lf 5973385299) (lf 3482023) (lf 16241279077))) (node (node (lf 112710479093899) (lf 133602810945683) (lf 761945) (lf 3514795)) (node (lf 1237015) (lf 1135011022027194524) (lf 68727060930637) (lf 136349106503696)) (node (lf 2214813711) (lf 1053955576194228362) (lf 1135041812513849524) (lf 16643981358)) (node (lf 15637815465) (lf 16443416725) (lf 3440927) (lf 138554706460786)))) (node (node (node (lf 4764852231) (lf 4094009387) (lf 16711885001) (lf 3408183)) (node (lf 79174434898054) (lf 16443220149) (lf 15571148966) (lf 3244397)) (node (lf 119307280507017) (lf 56630151012359) (lf 7584161841) (lf 10469359644)) (node (lf 319523) (lf 13893189774) (lf 14020102025498824900700) (lf 16241279034))) (node (node (lf 92919001325703) (lf 25841409253391) (lf 120410684874907) (lf 3350935)) (node (lf 1812111379) (lf 12416622745) (lf 132506789404841) (lf 3506553)) (node (lf 6107127827) (lf 860233) (lf 134706483585203) (lf 1335350)) (node (lf 1482925) (lf 12470404363979179180050) (lf 8658034801) (lf 136353267253326))) (node (node (lf 11476770955) (lf 16174686353) (lf 139103053766869) (lf 3342675)) (node (lf 14161436819) (lf 68723570860085) (lf 1630362445917274154) (lf 10939924496)) (node (lf 103914386186381) (lf 99740291233316286277107722) (lf 136905641320661) (lf 16912449571)) (node (lf 3825541159) (lf 7852499029) (lf 3326223) (lf 131956831289446))) (node (node (lf 112711552966797) (lf 133052920774802) (lf 1585337443753328672) (lf 3342691)) (node (lf 3691192343) (lf 1515681) (lf 139104396091627) (lf 10939990040)) (node (lf 157232310468622) (lf 7315497035) (lf 66528305946681) (lf 13825065014)) (node (lf 8560118009301034123400) (lf 14564253847) (lf 3178789) (lf 8560118009301034123400))))) (node (node (node (node (lf 1204359) (lf 32438747488267) (lf 14497136790) (lf 3211559)) (node (lf 5301739535) (lf 4094107701) (lf 827491) (lf 3539303)) (node (lf 10268893331) (lf 680003) (lf 139104396091597) (lf 113259898847256)) (node (lf 2214830097) (lf 13758980237) (lf 136905641238745) (lf 16107044918))) (node (node (lf 10134560903) (lf 11879686315) (lf 1117012018828214424) (lf 3178809)) (node (lf 79724190736521) (lf 30239992635415) (lf 66528037642343) (lf 3482023)) (node (lf 6789122479188201341064) (lf 113812943986823) (lf 16175169712) (lf 119857237147676)) (node (lf 1400995) (lf 925775) (lf 139104664527037) (lf 15435874371))) (node (node (lf 900812294115631238) (lf 1450033) (lf 1810525) (lf 3260741)) (node (lf 5570256915) (lf 16711622809) (lf 132506789159081) (lf 3416479)) (node (lf 120407060603019) (lf 13490512009) (lf 2007157) (lf 13825761358)) (node (lf 56628540153895) (lf 133605361361107) (lf 3195139) (lf 131956025983066))) (node (node (lf 11476885643) (lf 63225878454323) (lf 139103053717661) (lf 3539291)) (node (lf 99516339626131) (lf 12685058205) (lf 129758144315562) (lf 113259361976336)) (node (lf 121508719730829) (lf 120410282221707) (lf 139104933028053) (lf 13825065006)) (node (lf 7046766601) (lf 16443416787) (lf 3424537) (lf 133056611369066)))) (node (node (node (lf 1335443) (lf 90068884478223274941366282) (lf 5973385241) (lf 3440943)) (node (lf 43433863536651) (lf 12416622771) (lf 1892455) (lf 3342697)) (node (lf 48932092846103) (lf 11953940565911115726914) (lf 1080994218401956012) (lf 128653061865496)) (node (lf 2214830105) (lf 1062970472097464460) (lf 136905574121656) (lf 548922))) (node (node (lf 13355835527) (lf 12685025453) (lf 50033349713947) (lf 3391803)) (node (lf 6493974569610265067656) (lf 1396146124410372118) (lf 66528037642313) (lf 3277173)) (node (lf 7969822190145161576584) (lf 13893165191) (lf 64329148555347) (lf 131951865233436)) (node (lf 827433) (lf 925769) (lf 139104597409980) (lf 16912449603))) (node (node (lf 2885804043) (lf 11216124826914660876304) (lf 6241869853) (lf 3162443)) (node (lf 12013707411) (lf 32439015923739) (lf 1080992019110232232) (lf 3441023)) (node (lf 119857170497674) (lf 1044953874296258696) (lf 68727329415253) (lf 15436374118)) (node (lf 56628540137479) (lf 133605361344659) (lf 3326211) (lf 15435874405))) (node (node (lf 86321394720907) (lf 63225610002451) (lf 1135028616763703452) (lf 3408225)) (node (lf 117110136348821) (lf 16980091037) (lf 62129722712109) (lf 128652524994576)) (node (lf 8117414157133615939724) (lf 129206509461643) (lf 1135043461982863572) (lf 15704342574)) (node (lf 15637749927) (lf 14564368533) (lf 3391773) (lf 136355548954736)))) (node (node (node (lf 2617319431) (lf 128654404575394) (lf 12691900403601361141784) (lf 3162419)) (node (lf 81605370723237347941498886) (lf 12685090997) (lf 1612345848116068390) (lf 3506539)) (node (lf 101715094462613) (lf 14228750536) (lf 70926084186217) (lf 138548666662936)) (node (lf 10805813393) (lf 1504245711217672206) (lf 2072701) (lf 15435874362))) (node (node (lf 7305658333200028598407) (lf 15906218125) (lf 1558295504352788506) (lf 3522875)) (node (lf 792721505079378056) (lf 66524279136281) (lf 108807751488355205353373736) (lf 3408249)) (node (lf 6107144219) (lf 598087) (lf 1666395641519816754) (lf 376867)) (node (lf 1482915) (lf 63228026200147) (lf 8658067577) (lf 128656685744206))) (node (node (lf 5033517067) (lf 11879653521) (lf 6241755165) (lf 3490127)) (node (lf 14161207443) (lf 1414162721943142426) (lf 59930565173323) (lf 83572547584016)) (node (lf 85837127663781805736280084) (lf 50033081278475) (lf 112434676543674628493180980) (lf 16241279011)) (node (lf 126455045701766) (lf 6241820755) (lf 3514795) (lf 16643981413))) (node (node (lf 95118293082253) (lf 98968060313746) (lf 6241853473) (lf 3539297)) (node (lf 1677910035) (lf 1548473) (lf 68727060930605) (lf 138548129792016)) (node (lf 2214780943) (lf 1053962173263995018) (lf 1135043461982617780) (lf 16912449582)) (node (lf 12416524425) (lf 9003002018649834406036) (lf 3473695) (lf 138555109113976)))) (node (node (node (lf 2617434119) (lf 7315234859) (lf 14564270233) (lf 3424567)) (node (lf 113259362508938) (lf 16443154581) (lf 127558852591782) (lf 3342701)) (node (lf 101715094446217) (lf 12027628456416746422278) (lf 13577380161132188991536) (lf 10469425180)) (node (lf 352291) (lf 13893157006) (lf 14020102025498824900668) (lf 16643981370))) (node (node (lf 110511187370119) (lf 1360113478899417126) (lf 120960977617098) (lf 3547567)) (node (lf 3422724115) (lf 16711622837) (lf 136904835915977) (lf 3187075)) (node (lf 3959644171) (lf 598025) (lf 16376553682) (lf 475171)) (node (lf 98967590600866) (lf 12470512450370236071954) (lf 1056889) (lf 138552290541646))) (node (node (lf 13624254603) (lf 1080961228892078224) (lf 121510733455517) (lf 3211609)) (node (lf 1220629) (lf 33539064438813) (lf 1630361895557480490) (lf 9664053264)) (node (lf 121506572230797) (lf 120410416455883) (lf 136905641320629) (lf 16912769148)) (node (lf 7046766631) (lf 6241820693) (lf 3178773) (lf 133056342933606))) (node (node (lf 918828891648401546) (lf 1482805) (lf 63229100089443) (lf 3408231)) (node (lf 30238247673863) (lf 1450145) (lf 132507057873101) (lf 10200924184)) (node (lf 157232310435854) (lf 761933) (lf 13872528070710125199448) (lf 14630469686)) (node (lf 1400875) (lf 14161600663) (lf 3195173) (lf 1400875))))) (node (node (node (node (lf 1335431) (lf 58827831894059) (lf 14094483606) (lf 3309863)) (node (lf 43433863553039) (lf 7852204085) (lf 860261) (lf 3178857)) (node (lf 10268893319) (lf 811075) (lf 139104396091565) (lf 119856968712216)) (node (lf 270365) (lf 15906611405) (lf 136905641238713) (lf 16241279030))) (node (node (lf 13355786375) (lf 12684992683) (lf 1794139) (lf 3211577)) (node (lf 97316511015053) (lf 1396146674501828646) (lf 62129454243881) (lf 3391859)) (node (lf 7969714099905612644488) (lf 15503794375) (lf 16175136944) (lf 10469810204)) (node (lf 1466531) (lf 647185) (lf 139104664395965) (lf 15704342595))) (node (node (lf 900812294652502150) (lf 62125695688749) (lf 6241869909) (lf 3293509)) (node (lf 5570453523) (lf 1116994424494424216) (lf 136904835670185) (lf 3359103)) (node (lf 85772310036618) (lf 15638143177) (lf 68727597867123) (lf 14630469667)) (node (lf 30239724199943) (lf 16309248211) (lf 3227907) (lf 133055537627226))) (node (node (lf 13624369291) (lf 63225475784723) (lf 139103053652125) (lf 3244381)) (node (lf 117108525670547) (lf 16980091061) (lf 15772237994) (lf 119856431841296)) (node (lf 6936696433977169445004) (lf 129206375243915) (lf 139104933028021) (lf 14630469678)) (node (lf 11879653543) (lf 14295916693) (lf 3490073) (lf 136355146301546)))) (node (node (node (lf 89070240874630) (lf 90068884532266470469812234) (lf 8120901705) (lf 3457327)) (node (lf 3154239495) (lf 12685058227) (lf 57731273482311) (lf 3391851)) (node (lf 84628054252200188107210772) (lf 1679561) (lf 1135037413930401964) (lf 131951596797976)) (node (lf 2214797329) (lf 1695823) (lf 136905573990584) (lf 13825065018))) (node (node (lf 11208417415) (lf 11879686285) (lf 1558296054712647754) (lf 3440955)) (node (lf 720655664502898824) (lf 1515577) (lf 66528037642281) (lf 3309941)) (node (lf 7969822190145161560200) (lf 15503777927) (lf 64329148424243) (lf 133051376877596)) (node (lf 10773348927599370633250) (lf 598033) (lf 139104597278908) (lf 119860592590926))) (node (node (lf 5033287691) (lf 11879686289) (lf 8389369941) (lf 3244363)) (node (lf 14161191059) (lf 1414163272303001642) (lf 1117020816129196200) (lf 3473791)) (node (lf 1286173) (lf 1663051) (lf 68727597867093) (lf 15704342563)) (node (lf 88858040197222780681601030) (lf 1089990970819895442) (lf 3350935) (lf 15704342629))) (node (node (lf 95117487743115) (lf 92487031301390908245950482) (lf 1135028616763637916) (lf 3440993)) (node (lf 954862087250813074) (lf 139100905971869) (lf 68726792478765) (lf 131951059927056)) (node (lf 8117414157133615890572) (lf 129207314768011) (lf 1135043461982863540) (lf 16107044910)) (node (lf 12416589993) (lf 16443482325) (lf 3359007) (lf 138554572243056)))) (node (node (node (lf 1543626759) (lf 1417261) (lf 16711885013) (lf 3309875)) (node (lf 113809185431691) (lf 16443187381) (lf 1612345298024710182) (lf 3539307)) (node (lf 119307280507029) (lf 1630279) (lf 7584194665) (lf 10469269532)) (node (lf 10805780625) (lf 13893189830) (lf 68727329366109) (lf 15704342586))) (node (node (lf 84122371432583) (lf 8707709976289488486540) (lf 121510733439179) (lf 3178813)) (node (lf 792721505079361672) (lf 11511025036863824265240) (lf 136905372803303) (lf 3424633)) (node (lf 50031738724379) (lf 7047028807) (lf 1666395641519685682) (lf 1335342)) (node (lf 1417385) (lf 63227623530515) (lf 8658067569) (lf 131955220676686))) (node (node (lf 9597722763) (lf 16174686377) (lf 8389369885) (lf 3162451)) (node (lf 12013756563) (lf 1548349) (lf 1630362445917470794) (lf 85771570872336)) (node (lf 86322065875085) (lf 99739700883462732043010058) (lf 112434676557187076642734132) (lf 16241680498)) (node (lf 1384489) (lf 7852433491) (lf 3547567) (lf 16912449637))) (node (node (lf 112710479126669) (lf 133052988022946) (lf 761889) (lf 3162467)) (node (lf 30238247673875) (lf 1548465) (lf 110016382146554406048989228) (lf 85772107743256)) (node (lf 1812127759) (lf 1679437) (lf 2039929) (lf 475190)) (node (lf 15637881001) (lf 14564352199) (lf 3490079) (lf 15637881001)))) (node (node (node (lf 4764917767) (lf 4094042157) (lf 16711884953) (lf 3473719)) (node (lf 113259362508934) (lf 9002857885867424759956) (lf 127558852591782) (lf 3285391)) (node (lf 119307280490633) (lf 12027736542807803314182) (lf 132507057856689) (lf 10469457948)) (node (lf 417827) (lf 113813011087502) (lf 14020102025498824769596) (lf 16912449594))) (node (node (lf 92919001391241) (lf 1360113478899417102) (lf 120960977617050) (lf 3178821)) (node (lf 3422740499) (lf 136901614280857) (lf 136904835915945) (lf 3219847)) (node (lf 6107127819) (lf 7047028745) (lf 16376553650) (lf 1335354)) (node (lf 1368103) (lf 14698586323) (lf 1056881) (lf 14630559834))) (node (node (lf 10403045515) (lf 1466419) (lf 139103053766861) (lf 3359067)) (node (lf 10182981059645553156114) (lf 68723570860077) (lf 15839617226) (lf 9664118800)) (node (lf 103914386137229) (lf 129206509478091) (lf 139104664576213) (lf 442414)) (node (lf 3825606697) (lf 7852433429) (lf 3277077) (lf 136354877866086))) (node (node (lf 918828892453707914) (lf 3825639475) (lf 106993846205060452603936802) (lf 3424615)) (node (lf 3691175955) (lf 103366442483872) (lf 132507057873069) (lf 10200989720)) (node (lf 157231907782670) (lf 893005) (lf 13872528070710125199416) (lf 827446)) (node (lf 32438747504683) (lf 14497235142) (lf 3309861) (lf 32438747504683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eea3fbc3c707fd 0x8fa3fcc7ed074a 0x1b242f747fb8106 0x1ff635c860c8bdf) (w 0x1841cd47ff8cfe 0x1fb4209870e9003 0x20160a081789007 0x1ada403c0610135)) (q (w 0x1ae435148098d72 0xa41ce46a38d6e 0x202e20e83148d6f 0x15f2406c5ef0d65) (w 0x5043ca480f894a 0x17bc33548118f82 0x176436385b29027 0x1b1e36486c68bb3))) (q (q (w 0x18aa40ac5b30cd6 0x19a42ff462b8d92 0x205e18681af0c8e 0x125c40cc5d30d01) (w 0x1b1e36386b29037 0x207e407881d8b66 0xe5a410c3690879 0xc5c1cb482387fa)) (q (w 0x209e1958396904b 0xe72414c1ed09a1 0xd8418a482b80c6 0x20be02f839a905b) (w 0xc54418c35f0735 0x20d62eb85f89067 0x8f241bc0990739 0x1b442d948398392)))) (q (q (q (w 0x16cc2eb86d29077 0x1a942fa45f98bf2 0xc5c1ce483d8c1e 0x21060838404907f) (w 0x8fa421c14102f5 0xcac3754845840e 0x212619587c0908f 0x167230ac6bd0c29)) (q (w 0x212e2da855105b6 0x5f2426c83d02f5 0x9d2427c18901f6 0x13ec2904851851a) (w 0x2156176816c90a7 0x19c242bc41f0b21 0x1a9432946718ce6 0x195633986548ca7))) (q (q (w 0x3a2e8c5d10c39 0x197a42cc143028a 0x1b26335865f8d92 0x18b242dc5d50c65) (w 0x217e2f8885d8d8a 0x3a42dc85b0cc5 0x1d7400747498e92 0x1cfe39f800e90c3)) (q (w 0x1102366c6cd0b65 0x202a431c45f06ba 0x174c307480b8832 0x52c004814890cb) (w 0x52e12f82d08293 0x17dc15585d50c41 0x21a62e885f290cf 0x1b3a39dc73b001d))))) (q (q (q (q (w 0x16cc307886b8d4a 0x1842436c2410c1f 0x117c18a46118bae 0x21c636286c290df) (w 0x163a2eac5d50bed 0x18fc1864873883e 0x1d763ae81bc90eb 0x173e0d785cf0c01)) (q (w 0x1482300c5590b1d 0x35c00748778a0a 0x21ee2ac853e90f3 0xe7243ec6c50cc1) (w 0xc841ce487f8656 0x220e28285249103 0x1872442c5bd0f11 0x58c078461d8ffa))) (q (q (w 0x26a0b1c29907e2 0x1ff61ce839700c6 0x1252443c36b0879 0x1cdc0074889894a) (w 0x1d163a2800e9117 0x1f7a446c29101e1 0x20f40be47df8b7a 0xf0c201488f8482)) (q (w 0x7b429348918832 0x4cc394489383ce 0x19cc36848958f2a 0x17e40be45f78bee) (w 0x16fc2de87ec8da3 0x22661a38526912f 0x226e113823309c5 0xb4a44ec4a30a4d)))) (q (q (q (w 0xb1a44fc2e1040e 0x1aa2450c1b70376 0x13a429148a38d72 0x229e196839c914b) (w 0x1f02454c3bf0801 0x160a455c77d0392 0xc41ce48ad8d66 0x166c43886b4915f)) (q (w 0x187412146b58afe 0x22c635e85c08c3b 0x22ce0d780010bf6 0x1602104c2010412) (w 0x104c2c048b58a92 0x22e636286a6916f 0x148245dc2070485 0x2a409248bd89d2))) (q (q (w 0x23061a48044917f 0x17062e185c10001 0x14da2e1c36b0735 0x1b1430548c38a8e) (w 0x1dca316c62d118b 0x18d2463c79d040e 0xad445b45d78bae 0x22de0e484968c6b)) (q (w 0x187a464c62b0d81 0xda41cd45d38ba6 0x18403184e69197 0x233e1d887b6919b) (w 0x1382456c4a51159 0x15142d548d189f6 0x235627d85aa91a7 0x21ba46bc26b0a71)))))) (q (q (q (q (q (w 0x236621e886f88b6 0x15c246dc321072d 0x41420048dd87d6 0x231435348df9016) (w 0x14cc27488d28d4f 0x23862a285ae91a7 0x1a4a471c32110dd 0xa6c2d546938d4a)) (q (w 0x174c34046a58b62 0x239613582d08ba7 0x1a3a473c20709b5 0x23ae30d88e98d8a) (w 0x1a42476c2550159 0xb3a354c6a90d72 0x231434748ef8bae 0x23161f785b08d1f))) (q (q (w 0x18fc32bc6bd0cad 0x193635e864c91e3 0x23ce18683570c7e 0x110a47ac5470f79) (w 0x15942d748f786d2 0x23ee27585a091f3 0x19fa47ec3c70885 0xcac1cf467f8d72)) (q (w 0x24061f4831491ff 0xc52481c3410805 0x7cc267490586ba 0x101a483c5210a4a) (w 0x10ec2014909865a 0xc541f4843e9217 0x243e1a08314921b 0xc52488c381087d)))) (q (q (q (w 0xa5c2b9491387c6 0x135a48ac58b0b22 0x174c15548d391a6 0x15142c545d3892a) (w 0x7dc26649178946 0xe6248cc58b0b1e 0x1bec007491b8052 0x4458863e8df7)) (q (w 0x9a4459463f861a 0xba40b348b184c2 0x6c4007491d80e2 0x247e251858c8363) (w 0x11ba490c3eb0b55 0x100a236c46d0626 0xd8c220446f878e 0x202c420492388be))) (q (q (w 0x24961f7853c9083 0xe5a493c3c5087e 0x24ae3b2892986d2 0x7de2c581f70b1d) (w 0x1b7a481c903080d 0x11ea496c75f0106 0x2444221492f9026 0x24c636285f09223)) (q (w 0x1b1e2d986c70b01 0x205423d49338a8e 0x24de43e86ca926b 0x112c49cc5b3085e) (w 0x217c169493b8b72 0x10f40338372927b 0x21a40be493f887e 0xe1c28749418552))))) (q (q (q (q (w 0x137416685389287 0x128c2a2857c928b 0x252612b8522928f 0x11a4a5c4eb09ad) (w 0x7d44a6c027068a 0x254625b8526929f 0x2014330c9310cc1 0x10ca498c1410866)) (q (w 0x250a4a9c353026a 0x255629385210462 0x255e33186731075 0xdc24acc13302f1) (w 0x11a4adc315077e 0x257605b80b30046 0x20ba4afc44b0865 0x1b2423d482f80ce))) (q (q (w 0x5ea4b0c4310d93 0x19422fbc5b30bee 0x41ac85cd0c76 0x259628084de92c7) (w 0x1dba4b3c3b10db9 0xe943b749698a4e 0x19241d1830c92d7 0x25be0c3871a92db)) (q (w 0x20124b8c1890df9 0x1b2c2d949738bf2 0x25de22b893492eb 0x1b2a4bcc44b1269) (w 0x16cc361c6c30d8a 0x112c4bdc59b0d97 0x25f62a2855f0eea 0x492324c6490619)))) (q (q (q (w 0x1b042ce497f806e 0x16cc43586809303 0x1a063b784a50922 0x1d9c29e84e912f9) (w 0x25f62ad853c90d7 0x1b0e2d986c30b41 0x1daa367c6cf0b65 0x175c36946818d02)) (q (w 0x26162d982d51307 0xb8416888c90b41 0x1c6c098825f0ec2 0x1dd42a0873710b2) (w 0x10f4222845b07de 0x2166274886b0886 0x10fa4c3c81f0edd 0xfbc435836f10f2))) (q (q (w 0x216439b853d0a86 0x21ae1d2876490b3 0x1b4c311c63d0c45 0x24d243cc5b30552) (w 0xc420149898312 0xb41cb498b87fe 0xcb448d498d8736 0x1cdc13a491b9212)) (q (w 0x1429e85430ac6 0x188c156456390b2 0x263e2df876e90b3 0x263c27d85b90ee9) (w 0xcc41ff45638ac6 0x15144bd43319316 0x263e3ba85b70a7a 0x259a409c81302f5))))))) (q (q (q (q (q (q (w 0x263a4b3c00f012e 0x112c27e876f09d2 0x158c18a85010eea 0x263c21e8766931f) (w 0x158c18a83870706 0x26341e589668ac7 0x21ac2b187370736 0xf0418a49678ede)) (q (w 0x158c4b384fd131f 0x259c1c1898e92cf 0x19a435745638ac6 0x259e18685550c8e) (w 0x12fc24d81e90b21 0x190e321830c83d3 0x20a624c88290941 0x16aa4c7c4b70b15))) (q (q (w 0x4144b849918ab2 0x1dba4c9c737001e 0x50416a486b90d6 0x10ca4cbc761132b) (w 0x191c18649998282 0x266e1b1843c8c8f 0x15d24cec5450a79 0x267e29e85430526)) (q (w 0x1bf240ec81d0b05 0x268e20f89a19312 0x77425a49a58812 0x1bf20eec491092e) (w 0x10242098403020a 0x26a60a08760934f 0xc324d5c2250a49 0x96c36e48f191e2)))) (q (q (q (w 0x198a4d7c18b135b 0x260c2d949b18ce6 0x261e4c3876a9307 0x265e12f81fd132d) (w 0xb424d9c1370ec1 0x1a41b849839306 0x1dd24dac4e109be 0x26de222844b0b56)) (q (w 0x10c24dcc9af0a49 0x148a49bc5b3126e 0x89c10949bb8946 0x35c4c5800e937b) (w 0xfac2a18737124e 0xc4c03483710a7a 0x198c0a0895e924f 0x265c3b086330ce6))) (q (q (w 0x265e19583fe8cc7 0x249c1b486630ecd 0x150c270855f0eea 0x158c26f834f0a7a) (w 0x16c43318774924f 0xc541b183810ece 0x1a44de834f124e 0x158c270854309be)) (q (w 0x12dc29046638e6e 0x336066888c8e6f 0x74a13cc1a704f1 0x68c0ea41d38346) (w 0x84e0d2821283ab 0x9ea10ac1a50429 0x69c13b427b834e 0x9d60d3827484ef))))) (q (q (q (q (w 0x832428c1a710a1 0x16ec407420d833a 0x12c624384b0901f 0xc7a2aac48b0aa9) (w 0xc0c1ad431f8602 0xd66181835886b7 0x83a1abc30306ad 0x121c259420f833a)) (q (w 0x12d624384b48967 0x154a2abc48b0aad 0x67c13845538916 0x9be0cf826e84e3) (w 0x13e20e7c19b039d 0x122427b44f98912 0xeee18283ba89ef 0x7421dec3050779))) (q (q (w 0xc0418e41d18336 0x12060d08480863b 0x120a23fc1a108fd 0x41444844838342) (w 0x18d62de8634911b 0x822448c30312c5 0x172c0004209833a 0x17362e680008b97)) (q (w 0x22e2c5c50001 0x172400045c78b8e 0x17262fd81ae8003 0x6ba2fdc5fd035d) (w 0x186414541af8bfe 0x17f6320830c8517 0x16ca186c6450619 0x1b142f645b38da6)))) (q (q (q (w 0x179635c85e48bdb 0x179a145c6b90515 0x18f42f445e78ce6 0x17fe35e86768bd3) (w 0x1712301c6bd0c05 0x1afc2fd45c58d7e 0x17f635f85fc8bf7 0x190a2e3c6b10b8d)) (q (w 0x1a7c00046198d62 0xc3634f830c8003 0x191a2e5c6690b95 0x18ec2ed463d8cd2) (w 0x173631d85cc8bb7 0x3a0d1c1a3001d 0x66400741b5836a 0x6960d2800e8333))) (q (q (w 0x3a0d3c1a7001d 0x1d0400741b38366 0x19063a5800e8c77 0x3a321c74d001d) (w 0x1d4c00746458eae 0x19a638c800e8c8f 0x3a339c759001d 0x1b6c00746778ea2)) (q (w 0x1e00381bc801f 0x6f2005c00b0379 0xc1c240400d801a 0x11fe183847e837b) (w 0x6f2240c3070905 0x121423f41bd890a 0x1206242848088ff 0x222a241c5b912f1)))))) (q (q (q (q (q (w 0x149a34fc39b00c2 0x143c11881b7099e 0x2c00381a68d63 0x1af61c0839a8d73) (w 0x241a35fc3870a49 0x12ac40b46c58a0a 0x172c30b46d38952 0x1c661b0888a8db7)) (q (w 0xb423a0c3650881 0xf8c492474b8266 0x14fc1f285428e9b 0xe5c03183748ea3) (w 0x8c42874753873a 0x1b3a287c5210a4e 0x1db43b7894b0d26 0x16bc119850c8eaf))) (q (q (w 0x24961a7839a8eb3 0x5e2493c3b30a79 0x173432d494b8bf2 0x34003888a92c7) (w 0xecc2a049798016 0x150a4dfc25f137b 0x14824e0c25f0766 0x13ac3614947928e)) (q (w 0x2552361c76d0ede 0x13ac3b74955896e 0x2716290876e9387 0x25e24e3c4e90b35) (w 0x14924e4c2bd0586 0x14bc2cf49cb89fe 0x273e1f285ae939b 0x222a4e8c63d0d15)))) (q (q (q (w 0x34444549d380c6 0x1d7a4eac4031316 0x27663b089d784d6 0x10fc06880671115) (w 0x276e201898b087a 0x263444549dd877e 0x222a4efc43b105e 0x205a4f0c8df020e)) (q (w 0x25e240bc4f509e6 0x16bc28189e3852a 0x15940fb858f0b56 0x279e3ac85aa93cb) (w 0x100a4f4c34f0879 0xa6c2b849eb8766 0x5b406580ee93db 0xb420349ef82de))) (q (q (w 0x16ac4f685b093e3 0xc7e325831e93db 0x1c6a4f9c38109bd 0x249c21749f585da) (w 0x135c10e84f893ef 0x27cc4da49f989ba 0x27f61e0853c93f7 0x280618a89ff8abe)) (q (w 0x20242be84a310ee 0x12ec2904a038d9a 0x281e17685ae940b 0x8b4504c2e712f1) (w 0x16b429085250976 0x23c41de4a0b8a0a 0x1dcc5018770941b 0x27f64fe83149407))))) (q (q (q (q (w 0x27f42828a0b120d 0x1dd44358a030a8a 0x27d42d8486b8ee2 0x24e24fac445089a) (w 0xbb42d8493986a6 0x134048863e93fb 0x126418b83950746 0xee4296857d0946)) (q (w 0x11f43b589a9086a 0x1da427484d709b6 0x1db41a987350ec6 0x23a432a89f509f6) (w 0x25d441d880910fa 0x111c22487730d9a 0x27d63b283a50ede 0x1b1c2be81e30961))) (q (q (w 0x202423e852d0963 0x1a2434d89f90d9a 0x24e41da85fd0c32 0x14b64ba88e906a6) (w 0x14b43b684fb1371 0x1da449a83a30742 0xe943b787750ec6 0x1dd43b289f50ee6)) (q (w 0xd4c23e84d68d13 0x26e627484fb0eda 0x1a263b3868910d5 0x21ae23284670629) (w 0x61c38d82ed0b62 0xd4c4d4843293eb 0x14924fcc4fb0eda 0x27e4501c3a7135a)))) (q (q (q (w 0x21f43b283a50ede 0x1dd43b3847312ea 0x282e0fc812c93f3 0x1a72344c9f90d11) (w 0x96c29249f98b9e 0x24861f48920941f 0x25e2508c3e10a79 0x24844f64a1384a6)) (q (w 0x25164a28434942b 0x14b61d183a10a59 0x1dc450bc54712f5 0xffa50cc4e90ac6) (w 0x3541e74a1b8766 0xc9c50ec40507fe 0x288627d8a02943f 0x166c2cf822309ed))) (q (q (w 0x1a6c51087750a8e 0x1d8c3b483a10c32 0x103c4ba88710ede 0x13de3b687730816) (w 0x288e19384b90931 0x4fc1ca80910b99 0x1cd43b183ff062e 0x26c41a984330caa)) (q (w 0x24e41dc83b31076 0x102c27b83a10c92 0x1d8c3b48409081e 0x1dd227bc773074a) (w 0x128c45e4a219442 0x28842a3857d0b36 0x25d443886cd1012 0x78c27781ae917b)))))))) (q (q (q (q (q (q (q (w 0x15f42cd859f050a 0xed42a389330c7a 0x22f43b689390a5a 0x21c427b83a30742) (w 0x1da436689751012 0x1dbc3b987350ec6 0x3cc20143b5874a 0x1dac511868889df)) (q (w 0x1dd4213838f1372 0x112c4ba88e91406 0xed61d2876f076a 0xef227bc3270931) (w 0x10cc186813b0cb2 0x24e44ba887d0742 0x14b63b1876906a6 0x257c344c0c50779))) (q (q (w 0x120424883911276 0xc3431e86590cf2 0x21c42cd85790742 0x1b344ba867f10fa) (w 0x1dd427487630ed2 0x158c511876b09f6 0x103c205852d0eda 0xd0c290452d8ee2)) (q (w 0x25ac2968a02917b 0x158a296c773076a 0xc9c20249b99446 0x257c344842e9443) (w 0x289612d85268d13 0xe442488a278946 0x196433c86890902 0xe9c186863d0dba)))) (q (q (q (w 0x21c42cd854f0742 0x1b344ba867f10fa 0x158c3ba876b0666 0x1da426984fb1372) (w 0x1a2627487710ec6 0xc542cd85050ee9 0x26e627483d107ae 0x1dac24781730729)) (q (w 0xf5c4dc857d1446 0x3141d183a1141a 0x21c432a843309ae 0x24d4404887d11d2) (w 0x24e436689751076 0x13a4344876d06a6 0x1dbc50187630ed2 0x1dcc1da852d074a))) (q (q (w 0x15521dac473018b 0x123e2be8583050e 0x1dd43638545140d 0x96c17682fe8a5b) (w 0x1b7429682af032a 0x113438d8445074e 0x1dcc4b5844b0eea 0x14fa062c3b5018a)) (q (w 0x141449f43b58ac2 0x1dcc4a385aa8a5b 0x5141b784408d13 0x26e60a1888a928f) (w 0x116630c866708b1 0x14d429980c70775 0x13f41b184de8ccf 0xf240a2888a9453))))) (q (q (q (q (w 0x2a515c43d0882 0x289436e4a2d85ca 0x15f42518a2f874e 0x28c636688090a8e) (w 0x202c519c385015d 0x3d401386fd0322 0x22c07985cd080e 0x19240bd81790102)) (q (w 0x1d8c3b483a308ee 0x1c6c22784530e6a 0xe9c36e801108ae 0x19c0a1888b13aa) (w 0xf1c21e843f0262 0x4622b871b088a 0x1dc41d28a310edd 0x3143b387730022))) (q (q (w 0x5ea518c5b3106a 0x116409881870726 0x15241a783510882 0x1dac23e853309ae) (w 0xefc18a83331446 0x14143b6893f0766 0x1da434484e909f6 0x11143b9838f0ec6)) (q (w 0x202445185b3106a 0x1dd44ba88e90d9a 0x25ac06287671462 0x28de12d8528946b) (w 0x128c429893f0a0a 0x1da431e86af091e 0x1dd43b384450ec6 0x9c0c880ae9473)))) (q (q (q (w 0xc3c1c28407084a 0x5e449f808101e6 0x128c445885302f6 0xf6c38d857d0286) (w 0x1b7451c83d108a2 0xe841d384770ede 0x1dcc1c783a3074a 0x10f403389d50262)) (q (w 0xf1c3ba8445087e 0x25c251cc7670ee2 0x28e24b8c993020e 0x20d44048a31146a) (w 0x264e06285b30d9a 0xc52518c3c91115 0x27b42828a359446 0x28ee07981789473))) (q (q (w 0x264a51ec3170809 0xf1c4ed499388e6 0x28fe12d82fe93b7 0x29062cf82af05ae) (w 0x1b1a4b7c46312dd 0x6044ba88711482 0x2024513857c9483 0x27a41ca4a438d9a)) (q (w 0x23f40a2847093d3 0x1dc41e3853c948b 0x24d452085450a8e 0x28e420c89dc9483) (w 0x62437e8a2310de 0x14b62968688948f 0x14e2344c4fb141d 0x25bc29683b313b2)))))) (q (q (q (q (q (w 0x1dac344876d08fa 0x2024451852b148e 0x2674521452d8d9a 0x1dd42968771078e) (w 0x24d41d386dd1482 0x1dcc1c783a50ede 0x14b606287671326 0x21c42cd84e91405)) (q (w 0x25be3b8854712ea 0x2912501c8f10ccd 0x198c1b7830f0622 0x1d344cf4a41878e) (w 0x16544b783c713b6 0x3143b384091326 0x84a4b7c7730a5a 0x290e2d88993844e))) (q (q (w 0x21bc45e89e10801 0x10dc4f644019486 0xd8c1b78401077e 0x100627d84df09c2) (w 0x288c43789dd1471 0x199c0638962917b 0x15e40e685330a6a 0x1d7c24884970092)) (q (w 0xffc4c583171116 0x102439a8763134e 0x13c426b49638816 0x170432485c906a2) (w 0x9b40e280490b9a 0x1014083875f1116 0x124424983170636 0x14cc29c85790a96)))) (q (q (q (w 0x1da44b183b30792 0x103c20487350ec6 0x104c37e87670816 0x23a445e876b08fa) (w 0x1b344ba867f1146 0x10243b884010eda 0x1dcc29684130dfa 0x25bc3ba80c50ece)) (q (w 0xd464d68528838b 0x14f436885a3010a 0x3cc1a1871b030e 0x100c1ff886f08c6) (w 0x1dd40e283c713b6 0x3143b3840912de 0x126a042c96b0a5a 0x15d2062c4a10686))) (q (q (w 0xcbc20241c58536 0x13c61a388528803 0x14b608381051115 0x22f637e82b50ebd) (w 0x287a4b7c9c70a41 0x128c45249ad8622 0x271e07989ea914b 0x11024f0c3b30a6d)) (q (w 0x14144f64a1f869e 0x4bc06480f093db 0x271c2184a39825a 0x118422e83149487) (w 0x25e42608948948b 0x159c1b18227062a 0x16c426f84e10aca 0x1d9c4b584fb11aa))))) (q (q (q (q (w 0x13044294a47810a 0x214e43783a50ede 0x74a2cbc59709ad 0x14142d540338066) (w 0xecc1a788d29493 0x1262469c43f0882 0x1dba019c49b0066 0x2144aac3a512aa)) (q (w 0xc9c20d84049497 0x162c2d18a36949b 0x10243b786dd0982 0x111449a83a5074e) (w 0x7a40194a37810a 0x294627e84de949f 0x2454529c4c10629 0x295e51489dd14ab))) (q (q (w 0x296620d84170629 0x2144b58a2914ae 0x1941094a578ece 0x13de25e84f694b7) (w 0x108621184210629 0x108e04284b7145d 0x28be18884c11229 0xe3c51789130661)) (q (w 0x108e21180851452 0x11ec18a89af1131 0x19c4211840907d2 0x25ac2228a291076) (w 0x16c2211c76714ae 0x139a44dc5031136 0x164244dc89b14b6 0x291c2114a57858a)))) (q (q (q (w 0x1d9c042842310a6 0x214e25b8a4e8847 0x10fa518ca3107fd 0x222c1e48a478286) (w 0x25aa515ca2b06ca 0x1c6a52dc08510a6 0x24d422b8a2b9456 0x12dc24c832f0eea)) (q (w 0x107c37e8189010a 0x296c204808514b2 0xf9449f4a5b92d6 0x24fe48a858b0626) (w 0x252c061808b0b81 0xc5154a5d8da2 0x21d452e8971030e 0x14cc29c83770a9a))) (q (q (w 0x10141d9831501e6 0xc6c18c83ff13ba 0x24fc2518491062e 0x1cd43b18769145e) (w 0x11f43ba8085071e 0x1dac36688a30cfe 0x24fe3b6877114b6 0x7741c885970ccd)) (q (w 0x21d4345865703bb 0xe8c1d0844f0c7a 0x228c33f847d126a 0x165e4ba88e90d9a) (w 0x62432bc41f0df9 0x144c49f84090b2e 0x1dd452d876b12d6 0x2142bb87630ed2))))))) (q (q (q (q (q (q (w 0x108c3b687670ee2 0x14cc48b84908b2f 0x100c20283b3062e 0x234c098894b01e6) (w 0x1b34451867f010a 0x245e23e897511d2 0x1bf417682c505fd 0x61c0c489af0e36)) (q (w 0x214c3b589170302 0x1db43b8896b010a 0x214e3b385970846 0x10f421f836513a9) (w 0x12dc43b8a58922f 0x192243bc08512d6 0x14cc1d185cd07aa 0x24d407c80f50116))) (q (q (w 0x27d44a5817b0a8a 0x1cd43b187690b56 0x1b34451883b0baa 0x2756282896a927f) (w 0xddc37e8131127e 0x296420d841f11a6 0x1b344ba88a311d2 0x102443b876b08fa)) (q (w 0x1dc4042859710a6 0x165e211876d0ece 0xc6c20280f314b9 0xe8c2488875062e) (w 0xc542a684a306ee 0x61c2998539122a 0xcc438d83b307c6 0x19fc4518a2f148a)))) (q (q (q (w 0x1dac23e896b0d9a 0x1cd43b187691496 0x1db43b88085071e 0x111404289a50eea) (w 0x1c6c0c38a368a9b 0x165c2a6886f08c6 0x2592211c7670846 0x226c220454d86c6)) (q (w 0x214e04080b08b2f 0x21de36688a30a65 0x149a44dc3b31221 0x148427f897903de) (w 0x263c2a2896e927f 0x1b044b58775096e 0x108c3ba844b0bb2 0x26a42184965810a))) (q (q (w 0xe3c51783310766 0x26c404287750896 0x25944b584231076 0x25be521817892cb) (w 0x15ca4c7c4a30929 0x7a44bc49dd8536 0x28ae17885b093eb 0x7bc2c84a378a06)) (q (w 0x290e27d84c30a46 0x894525c56712f1 0x13841c0852511aa 0x13ec52184df136a) (w 0x2141c7896512d6 0x25aa46ac423084e 0x14844b54a43896e 0x290e521808494b7))))) (q (q (q (q (w 0x251410583b90b99 0x112422386490ec2 0x137439a87630ed2 0x297450d893894bb) (w 0x124418b831b0632 0x23a4521876b08fa 0x25d44d8867f1146 0xd4c3b8883b0d9a)) (q (w 0x128c21188d50eda 0x25ac28389f494bf 0x25ae2c5856714b6 0x162c2a289d70a69) (w 0x25ac3b5847d0ec2 0x1db43b886cd1146 0x297c042896511aa 0x142e28585b091ab))) (q (q (w 0x11142268a370e35 0x79c1d2896892cb 0x25a6521849b0066 0x1b744b5c4fd141d) (w 0xe943b783a714b2 0x27d646a89d7810a 0x23521a8c18f06a1 0x297246ac085134a)) (q (w 0x11f41a9831b0632 0xe8c00c8a5c8633 0x235418c8395092e 0x27d43b6835308fa) (w 0x26c433f88a311d2 0x20ec36689750caa 0x1dc421189690ed6 0x198c1a183fe8633)))) (q (q (q (w 0x149412986dc8637 0xf1c18d4253874e 0x108e4ea89b68637 0x25e246ac2330b5d) (w 0x14f24b4c29505d6 0x3ec0bc49b78b0a 0xe1c1c1843c93ab 0x290e22f899093eb)) (q (w 0x296e1e389f514b1 0xe3c1a189550661 0x624241495587fe 0x1024042841f0dfa) (w 0x26dc1a8876e94bf 0x175400883a5126a 0x107c52d86fd1076 0x1d9c2048085078e))) (q (q (w 0x463ba831914be 0x14f41d984231271 0x44042855914b2 0xd464eb876d0632) (w 0x290a211c9271271 0x16324dbca5914b6 0x26dc3b349d79392 0x21418c801106a2)) (q (w 0x158c12989c88023 0x1db21a8c0850632 0x163c1a884238846 0xe943b780110632) (w 0x94a1a8c0850896 0x15742cd897909d2 0x130c26083510a8a 0xc6404283a50ede)))))) (q (q (q (q (q (w 0xd462ec86c10896 0x1242521c8790ebd 0xd443ba43918722 0x1b740f78a1286a3) (w 0xe943b783a70a52 0x15142ae859b09d2 0x1b041a8858b0b22 0x4404283190bb2)) (q (w 0x25520f7c7750896 0xc6e1e389db0636 0xabc2a1825f1485 0x100c079831b0b22) (w 0x1d9c0088085078e 0x2b20f7c31903de 0x157449f431b80ea 0x16b21a8c58b0b22))) (q (q (w 0x27244b4893f8a0e 0xc642ac842292ab 0x278a211c08503de 0x94e27d85ad04a6) (w 0x21bc18a85051321 0x108c3b34a13878a 0x1304129853d1426 0x162c0fb83a50ede)) (q (w 0x440f785590b1e 0x278a129c0850632 0x11144c885af0466 0x15640fb858f04a6) (w 0x21418c801103de 0x2161af83968023 0x16320f7c34f1049 0xcac24c42538a8a)))) (q (q (q (w 0x15602a88f28633 0x5ea211c3e11041 0x8ac10948f38102 0x139c26f806113c7) (w 0x25c44f54a138736 0x284c1a7836d1276 0x296e23e84909487 0x209c52fc3170ed6)) (q (w 0x297c1ff4a61872e 0x24ec52fc3b3132e 0x25ba531ca61069e 0x298c3b68a431352) (w 0x175425180110eca 0x1b3433f883b1362 0x15a42c74a438ee2 0xcb435b840494c7))) (q (q (w 0x290e521877494cb 0x24ec43c85310921 0x137c1a7875f0a2e 0x14843b784eb0eda) (w 0x265c3b58591055e 0xffc18b80110eca 0x24541f2840301e6 0x166c27486cd0cfe)) (q (w 0x15143b885d90d82 0x14c63ba8a430b16 0xc54521c5651231 0xc8426f850109f6) (w 0x2792533c397104e 0xc8418a89e588ca 0xecc4d983ff0e36 0xd3c1af842f0866))))) (q (q (q (q (w 0x297c21749b394ce 0x14d252fca61069e 0x15143b5847d13b2 0x297c251858b0632) (w 0x443b289b30eda 0x19fc41d89b10a62 0x14c63b886cd1146 0xe7a4d9c3111485)) (q (w 0xf9418a49d9812e 0x26404b888a9487 0x14c64d2853094cf 0x29a643a864d06b1) (w 0x14cc29c82830aad 0x29ae2b283148aaf 0x25a4536c5030b59 0xdac1cb4a6f9392))) (q (q (w 0x24ae008892a94e3 0x128c33f835d14c1 0x13dc18c86cd062a 0xcac1df892b0eda) (w 0x443b28771132e 0xfbc1f2882089ef 0x1d9c4d284f69257 0xda450944f78a62)) (q (w 0x166c28789c294e7 0x162c48a85450626 0x28c248ac7750eda 0x2984248836b062e) (w 0xc524e1ca6508fa 0xffc190886f122e 0x15142b285330766 0x270c251858b122a)))) (q (q (q (w 0x24563b8876d08fa 0x245248bc9711269 0x1b34360867f1146 0x443b28a730bb2) (w 0x14c427b876b0ece 0x274c1ce44f7934a 0x14c6195882714ca 0x5f248aca450881)) (q (w 0x35420249a581e6 0x14c64cb832b0a62 0x284a4d2c0811349 0x62437e880b06be) (w 0x443b28409126a 0x4450987649463 0x100c4d389169427 0xdb4217888b0766))) (q (q (w 0x1d945328a13069e 0x245e41d89b10022 0x245a4d3c9710809 0x1d9c27b87731462) (w 0xc441908a1c922f 0xdb440084e69427 0xc8450c84de9003 0x443b28369072e)) (q (w 0x21bc2cb4a198ee6 0x1dd41b483970642 0x286600887651432 0x2862211c3e90845) (w 0x1bf248bc91709ee 0x102420984050a5a 0x28c61af8a509433 0x11044efc0d913bd))))))))) (q (q (q (q (q (q (q (q (w 0x74a528c3691042 0x7b4530c39d0056 0x29d618c832b0942 0x74a53bc0110eca) (w 0x298253cca190006 0x151c2cf4a618656 0x84325831c94f7 0xea42a484930bfa)) (q (w 0x1a044c384a5075a 0x443b187690ede 0x1a06366867f0ed6 0x10bc4b883b3080d) (w 0xe5c1ce834f00c6 0x128c4d7852694fb 0x29f44d7c3170922 0x24d43408a7f8ed6))) (q (q (w 0x26c423e80110eca 0x1dac366867f1076 0x129452f4a818ee6 0x26c400887650ede) (w 0x1dac366867f1076 0x2a0e20487670ee2 0xecc2168a3b0805 0x15e4274853309ae)) (q (w 0x2a0c53f8a5f120e 0x1d9c54084091426 0x175423e80110eca 0x228c33f883b1362) (w 0x1dac4ba88e90d9a 0x269a216c7710ee6 0xe5c1ae836b1016 0x26bc4d3c1890dfa)))) (q (q (q (w 0x443b289350d02 0x1dac366867f08fa 0x15e44e146818ee6 0x10244b183b30a66) (w 0x1d9421684270d02 0x228c33f847d0022 0x1dc43b9876b0d9a 0x147410c84d8885b)) (q (w 0x18f40ed81af09da 0x15242a585830926 0x261c25283ad0752 0x1cd43b187690ede) (w 0x176435986a108fa 0x25d447486cd0cfe 0x10b43b644ed8ed6 0x15e62fe864a885b))) (q (q (w 0x13dc48b8a770859 0x13de1758a08885b 0x16ba340c31108d5 0x299c492491789ee) (w 0xecc1e5893b12c7 0x26be53e83210cc6 0xf1c4e1c3210cc5 0x26c44d78767134e)) (q (w 0x1d943ba842d1076 0xec436e847b0022 0x14c24d7c76f102a 0x154a32bc1890cae) (w 0x27da2a9c63d0d5e 0xf2c3b38a67124a 0x166c2a2853d078e 0x176441d86c11362))))) (q (q (q (q (w 0x1db427580110eca 0x26bc1d886dd0ede 0x26be3b7842d0eea 0x29ba4fbc9a50739) (w 0x2ba504c58f03ee 0xf2c2d68a67046a 0x14f44e489690696 0x163c2c581f71232)) (q (w 0x1bf432b86dd083e 0x11ec0c081890762 0x1dbc0088765102a 0x10b43b989af0ab2) (w 0x25a6040839c8caf 0x2642509c3811201 0x15641ae84370eb2 0x1d664d88a7c886f))) (q (q (w 0x28ee3b389a71269 0xc4452089b908e1 0x208448d8443061e 0x11c61e383690cc6) (w 0x26e629e8545130d 0xcac41d87591269 0xcac51d80110eca 0x291a3acc0110eca)) (q (w 0xf340c3871b08c6 0x249c21843cd94ce 0x15144d889278282 0x28ee3b089871076) (w 0x19bc404899d101d 0x202a337c76b0ede 0x21bc1cd89db06ba 0x269c36e8321079a)))) (q (q (q (w 0x11ec0c483b10dfa 0x1d9c1e3876f0cde 0x1d6400887651476 0x195e2168657135e) (w 0x443b284090a61 0xa241ec85528cdf 0x16842cd83a90aa7 0xdb41cd4759875a)) (q (w 0x269e533888b133b 0x26be1d88a650dba 0x166a4bec3c112f9 0xffa2a9c5a10aa6) (w 0xf2c4d749c39386 0x10b400887651386 0x26be32b84090ede 0x269a51dc93b0ecd))) (q (q (w 0x2906533839d064a 0x13ac2ec86c10eb1 0x1da43ba89af0eda 0x1dbc216852b0ec6) (w 0x156450447598cae 0x195c204842d0eb2 0x19bc32b4a098ee6 0x10dc2178766948f)) (q (w 0x1b745338399069e 0x1d9441d89b10762 0x36c1d9876f0022 0x24641a1853d0a7e) (w 0x15642c58a09148e 0x102421687730eb2 0x6c0be44378cae 0x76424a831d003e)))))) (q (q (q (q (q (w 0x18f42fe81af0c96 0x11e41d4821f0aa2 0x175433f851d0b36 0x1b3436186a10d82) (w 0x1db427585d91076 0x1d8c3b48775135e 0x44205840f0e6a 0x195c337876b094a)) (q (w 0x20ca0ecc4370ede 0x2522c5ca4114ce 0x12424a817d039a 0x3cc29683170ebe) (w 0x10ba04ac40307fe 0x2541d983cb12c6 0xea436e86490bb6 0x1d8c3b484790762))) (q (q (w 0x103c205876b094a 0x20ec4d885d50ede 0x104c37e86cd0cfe 0x19bc00887650812) (w 0x1fdc47189da812b 0x73404a8766839b 0x195c204843703b2 0x25621680110eca)) (q (w 0x143a0e6c4b70631 0x210a0ecc3150982 0x299434f4437925e 0x270c1e5856309c6) (w 0x10bc1a788db0a5b 0x62c23d866b0cbe 0xf041e5858b0dba 0x11c44e187670766)))) (q (q (q (w 0x158e1e5840288e3 0x162e04b8a6712e2 0xd844b885631115 0x7642b1c58b0736) (w 0x29940c5897d0dba 0x2542168471126a 0x11c64d180110eca 0x222c260836d0a59)) (q (w 0x270c1e58a6506a2 0xecc1e38a3a86a3 0x2694248840309aa 0x13561cb839b062e) (w 0x10bc05c83d31419 0xd741b087671116 0x148425184d5069e 0x1da419c855309d2))) (q (q (w 0x1b04532852b0ec6 0x20ec4d885d50bb2 0x7343b586cd0cfe 0x1dcc20483510eda) (w 0x13561bb80110eca 0x13540c585630db9 0x443b2840914ca 0x13544be81d889ab)) (q (w 0x1dcc20483510eea 0x10b423880110eca 0x16b21a8c0950ee6 0x2964282852505ee) (w 0x13c4490831488e3 0x156423844d589f6 0x163c0fb895488e3 0x1dcc1a884710ab2))))) (q (q (q (q (w 0x1d9a1a8c095085a 0xfdc1e3887d14fa 0xc4c4cf8975126a 0x15dc0088765085a) (w 0x198a238c40906a2 0x2682278c3150782 0x11c620484711016 0x1d4a2a9c3eb1421)) (q (w 0x13c22b1c30f0642 0xe5a278c52d06be 0xc84532839d13a6 0x13c64e183cb09e2) (w 0x3fc02483770c7d 0xaa44458315003a 0x97c06d83c1054e 0x15ec29f853d0ebe))) (q (q (w 0x241c274859b0a8a 0x15dc39a87630ed2 0x25d443886cd0ba2 0x11ec207840b14ca) (w 0x1d9429885d90cd6 0xe0c358452d8022 0x162c483839b0af7 0x15dc296818b0dba)) (q (w 0x443b284f10a62 0x1fdc3a9452d8eea 0x13c4296830f0642 0x9d2278c0110eca) (w 0x15ec483452d851e 0x15ee1a7839e8a63 0x504219866102fd 0x10b423884f08b17)))) (q (q (q (w 0x23ca238c351012a 0xf1c3b384f19352 0x19d441a89a5080e 0xe5c0318a1908f6) (w 0x166e0088765073a 0x176e48385051401 0x1d942cd86578656 0x101a2cdc5770022)) (q (w 0xe7453383cb020a 0x62c37e86dd0cae 0x1d942bb859b0312 0xf1c3a9459b8022) (w 0x2694202890309aa 0x286423d8675106a 0xc841ce839700c6 0x443b2859b061e))) (q (q (w 0x198627d85248caf 0xe741e686890ea5 0xd0c51243cd861e 0x195c0c586dd079a) (w 0x2541a884710b36 0x25621680110eca 0x1aba1a8c3811225 0xeb402a43cd8c7a)) (q (w 0x25d43ab88e909b2 0x443b1876908fa 0x1563b6876f09d6 0x1244216c4a30a1d) (w 0xe741cd831706ba 0x128425d8a7888e3 0x2942287c32b0632 0x2542258767088a))))))) (q (q (q (q (q (q (w 0x1daa2cdc0110eca 0x1d942cd805514ea 0x112c229844f0022 0x1563ba8771012a) (w 0x10fc1ae83bf03b1 0x2040bd81310882 0xcec47841d988e2 0x1dcc2a3857d0cce)) (q (w 0x175445c867f03b2 0x20ec4ba86cd0d66 0x29d43b5847d0bb2 0x113c22287630ed2) (w 0x254225876708a6 0x443b2876d0eea 0x734287877288e3 0x151c2078a02839b))) (q (q (w 0x22e433f81d90ee6 0x20ec4ba86cd0baa 0x11c40e6876b08fa 0x113c22287630ed2) (w 0x254225876708a6 0x1db43ba80110eca 0x1dd43b880550b36 0xcb435b890880ab)) (q (w 0x221c21f81431116 0x115c38d8445078e 0x1d9c02a80110eca 0x15604a87750896) (w 0x1d820e6c3e1079d 0xe7404085f91086 0x1d9c00887650656 0x269c53388a683b3)))) (q (q (q (w 0x11c620b89e487c3 0x160c1fa880b1179 0x1dcc4c384a50a8a 0xc541e180e708e2) (w 0xe6c1ce835f0642 0x15422283e109e2 0x1d9404a844d0e36 0x1754359876b0022)) (q (w 0x17641d886dd1076 0x8424840e78ede 0x135c52e85170926 0x11f427685570852) (w 0x20ec4d8876b0b2a 0x19fc4ba88b911d2 0xeb431e86af0d9a 0x111c3b187690ede))) (q (q (w 0x1db21e1c0950892 0x39e02a83c301ce 0x137c270836d0425 0x11c627d89650787) (w 0x1a741dc80210b99 0x251410584930922 0x8743b084a309f2 0x141426b84dd0a42)) (q (w 0x1d8c1cb8753069e 0x1d9c22485950e6a 0xee63b6847d0a26 0xd3c21588f30735) (w 0x128c29084e909ae 0x19fc1dc83170922 0x17544d888e91172 0x11f441d89750d9a))))) (q (q (q (q (w 0x1dac07384710eda 0x1543b3877103b2 0x39e0088765012a 0x39c1dcc4730129) (w 0x10ae359857c81cf 0x27b2276c1e703a5 0x224c24d450f8626 0x4c4479459b8976)) (q (w 0x128c28b89c48caf 0xe7427483170922 0x23a433f865709ae 0x20ec4ba86cd0baa) (w 0x20841a7876d08fa 0x254222843d087e 0x1dac07380110eca 0x165a32bc77114ee))) (q (q (w 0x277c469459786d2 0x11f44ba88e91172 0x25422285970eda 0x443b280e700aa) (w 0x195c3b88a770ed6 0x165e1e6855681cf 0x198c19089f71205 0xec4238876e8caf)) (q (w 0x195c1e583e10dba 0x15644dc877287c3 0x11c602a80e70a7a 0x1d9441d85d507c1) (w 0x15407380950022 0x1c6418a43e18ece 0x27fc1e58321065a 0x11c4278839d0736)))) (q (q (q (w 0x443b2805501ce 0x14144c8890688e3 0x11c44ff8563062a 0x1d940ec883b0baa) (w 0x15407384450022 0xee43b383e1012a 0x5e4406863483b3 0xc8420380f30ebe)) (q (w 0x27fc29e84250a8a 0xd74098880b0dfa 0x26dc21e843f0ee6 0x25422289db078e) (w 0x1d940ec805501ce 0xc941ce40118022 0x25423b801080ab 0x2562ec88ac8023))) (q (q (w 0xb4a073c2e502cd 0xc841ff41d990b6 0x159c2c74325878e 0x130c2c289168773) (w 0x13dc2b385ae87c3 0x149c283825712f2 0x16b21f0c3e10a42 0x161418a84f7070e)) (q (w 0x11c61f483470986 0x14842d1850713ad 0x16f43b983e108e2 0x16e43ba85bf0ede) (w 0x16bc2828a6a87c3 0x130426184f70b62 0x25e42b3859288e3 0x149c28382571392)))))) (q (q (q (q (q (w 0x94452544f18a42 0x13de27b85250b5a 0x168c28389c90b1d 0x13c4261847109ee) (w 0x1dbc2de877307c2 0x442dc87750b7e 0xf8617d85908023 0x16ba238c0fb1281)) (q (w 0x15842d644f18ac2 0x164e2eb82d289ef 0x195e18a83870a41 0x141429085850b55) (w 0x19be16185908cc7 0x15ca344c2310b59 0x134234ec58d07d6 0x1f234fc34703e6))) (q (q (w 0x4dc21846b1870a 0xbc06a81a28d6f 0x1b761d3877a8d87 0x1c663be83690f05) (w 0x1dea38dc3b10dbd 0x1b7436f4735874a 0x1d6639a87848eaf 0x1d8625684af102d)) (q (w 0x17323b2c71b0f09 0x172a3b3c139027a 0x23e23b4c13b027e 0x7e42c8476b88ca) (w 0x1cea3b6c94d129e 0x13b23b7c00d0016 0x1c3b744ed8056 0x110406c843c8edf)))) (q (q (q (w 0xf361e6848e8ee7 0x2532247c82f0e75 0x203605780b303e2 0x205e17482e50edd) (w 0x32e0b680cb02dd 0x2dc0fc834b12b9 0x8b411885b09067 0x26404b873a90b7)) (q (w 0x222e1a38314910f 0x1dba247c0d1091d 0x5ea449c2bb0582 0x26c1cd48ad826a) (w 0x20da469c82f117b 0x21bc21f4837865a 0xffc361840491c7 0x23ce06981a691e3))) (q (q (w 0x14f447cc29304e9 0xf1c2a149098a86 0x14f414985429227 0x9d42a14917878e) (w 0x243248bc3c7122e 0x7b40e9490d9222 0x11020f6c4990942 0x240c486492188c2)) (q (w 0x18b4167490d8806 0x139c4f184de8c5b 0x250619584a0925f 0xc524a2c317092d) (w 0xcac0f64955864e 0x72c0e188b292bb 0x16b41c3846a8387 0x92c37049638b5e))))) (q (q (q (q (w 0x25c61fd839c92cb 0x15e618085790639 0x8f24bec8b90a6d 0x9ac15349878c22) (w 0x268e1fb839c9343 0x22ce18384851165 0x26961a383430809 0x19f24d3c1c908fd)) (q (w 0x169c4ee467d91d2 0xcd619a84949353 0xd8c220838709c9 0x18b6316824289cb) (w 0x12824d7c4091479 0x1322015c02b005a 0xf1447144c9934a 0x273c47143c5862a))) (q (q (w 0x126a22dc31108b6 0xb6c16749b7896e 0x21442c749b984c2 0x2144445858c9387) (w 0x14f406d89c31117 0x16b24e2c5590a7e 0x27124e4c5010a5a 0x36c4e489c30aa6)) (q (w 0x27162ac853f0a7a 0x14fc29e80db1115 0xe0c273488b8aa6 0xfdc0f649c989c2) (w 0x13f426682130006 0x9d40dd81b9061e 0x84a4e7c0db1392 0x16344e784df06ce)))) (q (q (q (w 0x272413a88510376 0x14fc29e80db1116 0x24c04186e49117 0x274e04986d0939f) (w 0x1f6a4ebc077016d 0x4cc39149db874a 0x13fc27049df8f1e 0x36c44589c293c7)) (q (w 0x16ca445c53f0a7a 0x1c32248ef91de 0x1c39f49c38016 0x14943c249e58016) (w 0x1e3c1d386e093db 0x279600689e493ef 0x10e621c83e3079d 0x15c2250c3170941))) (q (q (w 0xf409348c5918a 0x16ae46a85aa9403 0x233a2b7c8c50add 0x113439948c5874e) (w 0x1e405b48cf8896 0x1cb41d2872280f3 0x280e1d287c491ab 0xe943774a098f5e)) (q (w 0x110c48883729423 0xaf4161800686e7 0x28ee2c385289433 0x1c1251ec3a70dcd) (w 0x115c3e54a41874a 0x1ee2467c8cf0e4a 0x11f43c048f591ea 0x292e1c3850c948f)))))))) (q (q (q (q (q (q (q (w 0x26f2528c03f0169 0x284437249bd8a8a 0x292c2d748c5918a 0x262c0844a118b5a) (w 0x129428e4a4b8806 0x297e020812694bb 0x12dc2914a6b832e 0x29de033814694df)) (q (w 0x19ba53cc2bd0b1d 0x95c293466f8986 0x29fe1a9843294fb 0x1362540c34709a1) (w 0xd0424c4a83840e 0x12fc24d4a85868e 0x6dc2688032950f 0x2a2e03482129513))) (q (q (w 0xca546c00904e9 0x12e418a4a8f83ce 0x19c0a64a9189fa 0x16e42de87f49527) (w 0x11f440d86ce952b 0x14ec06d82789037 0xd0c19842798526 0x34c47c453b87fe)) (q (w 0x154c1e084030a7a 0x130c29348f98ea2 0x27560c189d4952f 0x2864005800d0ced) (w 0x11254cc2c3057a 0x202c0974a9b868a 0xe6a54ec0770156 0x20dc1c0848f117e)))) (q (q (q (w 0x2a740b3816f1016 0x9424748bf85fe 0x59c45f8129025e 0x1cd4247c2ff153a) (w 0x95c128876e917f 0x1dec1c2839a953f 0x204049892d015e 0x14042d84aa18ebe)) (q (w 0x115c3c1878b1547 0x8fc23d8207088a 0x17d42f788650cd6 0x61c099840902f6) (w 0x1df44af878a954b 0xd3c1c083630cc6 0x81c3c184fd09c6 0x21f4432823f03fa))) (q (q (w 0x24b40bd85f10bea 0x4cc3af824504b6 0x107c37f81830eee 0x9544a6839c8307) (w 0x24c4968aa10ef6 0x2a863af82fd0102 0x60c3c285bf1549 0x1ddc3af82f7048a)) (q (w 0x10da0c1c41f1542 0x29143c5877d0b72 0x1e0a21bc44510d6 0x8fc0fe82071392) (w 0x5b2552c5f510ca 0x4c43be8441070a 0x10dc552817b1086 0x2a840c1871d0312))))) (q (q (q (q (w 0xbdc17e8245061e 0x1bfc20487770ebe 0x1e0a0c1ca59083e 0xe94275877b0786) (w 0x14442ec86a10a3a 0x16fc3b785670f16 0x93c3b243c38f0a 0x163c12283c3086f)) (q (w 0xbe42c881f30946 0x15a418a43c38306 0x163c1e18a9f0982 0xf0e17c81830b22) (w 0x8140ff81390385 0x175411f824102f6 0x16e4367883b10ca 0x159c3c0818b0f16))) (q (q (w 0x12dc49686df04fa 0x1ce43bc825b153e 0x70e3af82450efe 0x1df438e8a4502d5) (w 0x5ec42181310266 0x3cc4ac871c8ad3 0x2a843bd8129091e 0x1d7c17b85690126)) (q (w 0x97414e83c3061e 0xbf40e181f30376 0xbe40c1858f0b22 0x16fc2fc4aa58eee) (w 0x4c4049817e954f 0x123c0b380f30ef6 0x1c7437f80770252 0x2a9c55281870312)))) (q (q (q (w 0xbdc0dd829d04ba 0x70c3c281f30786 0x60c2c7859105fa 0xf0e3af877705f2) (w 0xf0c21bc4370edd 0x163c2c881f30386 0x60e3bb82f90306 0x1c6a0e1ca9f086d)) (q (w 0x2a7c3c281c304aa 0x93c12a876e8387 0x10de01280448787 0x1dea247c0e9025d) (w 0xe6c3bd471b8126 0x1dec1a8839a953f 0x3cc04080930806 0x2a7a1a8c17902f6))) (q (q (w 0x2a7e3af80810126 0xe9c3c2825b0dbd 0x17e41a84aa5874a 0xd460c188850ebe) (w 0x37412f8545053d 0x21c40aa82d10b3e 0x17b617085ed10ba 0x284c23d8a9f1025)) (q (w 0x221422283510812 0x35444343518306 0xe741ff84050ffa 0x10243bd832114ca) (w 0x2214222847b154a 0x22043bd48138306 0x2a9e0bd80810126 0xd444098675106a)))))) (q (q (q (q (q (w 0x205440943518ebe 0x4cc3be871d148a 0x22143bb83510282 0x22fc3c243518306) (w 0x1bfc38e825b01d2 0x62c0c481870dbe 0x70c17b82f906a2 0x2a7421b435185fa)) (q (w 0x3a4247816f0252 0x263445e44378372 0x3b44828a929027 0x204c358816f0196) (w 0x1b7c1d3877b105e 0x2a842fb48158376 0x4c40c480ed062a 0x70c0c188850dfe))) (q (q (w 0x192404485cc917b 0xeb407a80f902f6 0x24d44a5883506fa 0x22fe1e881890b66) (w 0x22f40b78077062a 0x4c440a825b0f0a 0x1d7c3bf87390ef2 0x10dc37f8413110a)) (q (w 0xd4417c82f70386 0x10de0c1878905fa 0x1dc03988130ead 0x5b40768315070a) (w 0x70c17b843702d6 0x1092076c2fd06a2 0x1e121f6c3ed01d2 0x96c37f8425117e)))) (q (q (q (w 0x5bc0988815153a 0x3b420483ed02d6 0xbe43bf87390ef2 0x22140e1875f05ee) (w 0x3b60c182fd06a2 0x102444f896f0e31 0x18ac32f8a9f0ef6 0x17ac0bd8aa508f6)) (q (w 0x17b40aa85f10cda 0x16bc3c5845705c2 0xbdc17c80dd053a 0x60c44281c30ebe) (w 0xd440c387770266 0x104c09486fe82ab 0x5e423d80f30812 0x115c2f685f10cda))) (q (q (w 0x15a21f6c1870266 0xe0c54f883b0baa 0x16c42d7856b062a 0x61c0aa83ed0f16) (w 0xbdc17c80ed0e3a 0x22140e187890eee 0x3b60c182fd06a2 0x4cc0768aa70ebd)) (q (w 0x22142fc8777030e 0x220439a43ed8306 0x1f412d80a70f0a 0x1c740b5816f00b2) (w 0x70c0dd82f707da 0x3b418782fd06a2 0x220404085f687db 0x3b44428aa50ef6))))) (q (q (q (q (w 0x3a437f81890306 0xfb40e181550e3a 0x1e1402a87348307 0x6d403e825b014e) (w 0x5b43be844100ba 0x3940c181310282 0xc3c1f681550e3a 0x6ec3bb82f701da)) (q (w 0x3961a882fd0386 0x3b621082bf091d 0x133c1a3834b025d 0x60e1f789a882ab) (w 0x1ac20e1c0d90871 0x3435c42bf80ba 0xfb62da8a7a86a3 0x22ca21bc5b711f5))) (q (q (w 0xc1450644398342 0x17ae1818a688ad3 0x24ca2f6c5bb103d 0x121c3b0466d8b6a) (w 0x1ae624386d28d63 0x27604e8003013d 0x14fa04fc1870e65 0x27c2369c7510aea)) (q (w 0x12943c247198052 0x1d8623e84928eaf 0x20563de83a70de9 0x207e24d80c509a1) (w 0x17ee2fd8627056d 0xf161e2886f0e81 0x189e2708a8b09bd 0x1d0627089c90a21)))) (q (q (q (w 0x227e3ec84a50fcd 0x1c005800d0ce5 0x22f61b4898c9167 0x11a45fc3e50805) (w 0xe2c03f48fb8696 0x141c2b7893e920b 0x21842a389c28adf 0x1c005800d0ce6)) (q (w 0x68e00681a28ce7 0x1e222b9c3e50ae5 0x12942bf49338a8e 0x101c1a08900927f) (w 0xfa42c7496f8806 0x142429249a98aca 0x1d0411884e093e3 0x16d436583ec941b))) (q (q (w 0x10c44de859e8d97 0x17644d886c1137b 0x95c2924a699076 0x2a2e25d852694f7) (w 0x1c32549c26b0551 0x3437d4a9d89ce 0x19da54fc0070016 0x2a86006800b000e)) (q (w 0x2a9600680070349 0x3400580070e89 0x1ecc0e4877a954f 0x2aae1eb85789553) (w 0xc52556c257152d 0xc52557c5651106 0x16b42d785051352 0x26a629384c1155e))))))) (q (q (q (q (q (q (w 0x2abe2d6851f0b19 0x210c558c1330e49 0x2abc4d44ab382f6 0x2a0c3548534955f) (w 0xca354c26b08fa 0x1a9c11e4ab5896e 0x11f40e486a78a6a 0x3941358ab50c86)) (q (w 0x9444bc8207048a 0x6944688aa10e7e 0x3400580071386 0x2abc2a285590ace) (w 0x26a64d48251155a 0x94e29a84a304a5 0x72440c88a30926 0x190c318862f08fa))) (q (q (w 0x9ac1038ab5059e 0xb5c4688aa112f2 0x21ec4e181a513ca 0x34005800706a2) (w 0x1dbc4d482e705d6 0x2ab64d482e705d6 0x130c2c685a50a51 0x26a655682571352)) (q (w 0x2ac2556c5590b19 0x161c2d64aaf8282 0x2a0c47582a69563 0xbd44d448eb8392) (w 0x26a42c385ae956f 0x204c29d4587956e 0xbec2c482c51066 0x21ac1f1837500fe)))) (q (q (q (w 0x12dc18a858710de 0x13ec282851f0982 0xaf416185070016 0x141c4bc42fb9352) (w 0xdd64d482c3057a 0x147e135847d11d5 0xdd4019864313ca 0x2a8443d864505f6)) (q (w 0x2c1a8800d000e 0x13a427d85070ede 0x26a416182bd055e 0xdec1eb89d085f7) (w 0x14d419b81e1096a 0x124c24b84dd0a72 0x11f4103851f047a 0x187c349881910ca))) (q (q (w 0x9ac153861b1172 0x234454c423d8392 0x21ec4e189e5047a 0x694320863b0c86) (w 0xabc2bb8513034e 0x26a415e82c30ede 0x26a416182bd000e 0x26a415e82c30016)) (q (w 0x26a416182bd001a 0x25e44d482c3156a 0x69e4d482c3057a 0x16b21bac2510a49) (w 0xbac12889a91476 0x174a0d3c2fb034e 0x81c3c142fb8392 0x16403e451f8eee))))) (q (q (q (q (w 0x1c7a29dc16f02d6 0x20f44214587826a 0x2c0074589847e 0x3400386428ba7) (w 0x344e1463b8016 0x13a41a784da9027 0x23ae04185889067 0x23aa4bcc9870b65)) (q (w 0x2432475c2070316 0xd1c3fb4987878e 0x1d3418a49a98686 0x10fc48889a91387) (w 0x16dc36749a9878e 0x275609989d493a3 0x6ba479c8f30805 0x28ee24581db050e))) (q (q (w 0x2a6608281070349 0x11a255bc3eb0ad9 0x2ae60b5816700ee 0x21143c181c90fb1) (w 0x13ac5414abb8482 0x7660ec8432957b 0x50455fc08302f5 0x2b0e227863c9583)) (q (w 0x2b16229844f0c91 0x6f2561c4531585 0x740e84ac78cf2 0xacc15885ce803b) (w 0x249604089249593 0xef2565c69309b1 0x4f42e04acd87a6 0x2b4625b858c959f)))) (q (q (q (w 0x2b4e2758acb13a1 0x138a2c9c5930b65 0xd8c2714ad586be 0x21f44de4ad789fa) (w 0x157453c49bd90e2 0x2b6625c852694f3 0x149a56dc1010b81 0x2b7e18a8add898a)) (q (w 0x16ba570c44d0d6d 0x2782571c28f0526 0x15642d749e18a8a 0x125c19b84b495cb) (w 0x227424a44b58926 0x22641c3831495cf 0x70415348998a4a 0x2bae2e48ae98566))) (q (q (w 0x2bb612181770559 0x1724567c139159d 0x2bb416f81c70382 0x18444c282cf1372) (w 0x26e62d985d70c46 0x22c256dc0ff15b5 0x7fc10281c70382 0x2bc612889ca95df)) (q (w 0x11fa477c20711dd 0x14d2579c5c90bfe 0x19e40d7847f0a96 0x2bde13a853e95eb) (w 0x2be604780890b95 0x16ba57dc1bd0cf2 0xcec2594afd8abe 0x12ce10f82230a3a)))))) (q (q (q (q (w 0x8fa28ec3e91131 0x5044de4899907a 0x52e0a0814b0896 0x105257fc3531331) (w 0x138a20ac5fd0cba 0x294a118c2250462 0x142629285270a12 0x21aa2fec207059d)) (q (w 0x18045568ae5068e 0x160c1ec85548cbb 0x27e427c43d98afe 0x294e2b38a1093f3) (w 0x2ab64ba88e909b9 0x239a580c0931085 0x249426d48e786a6 0x2c0e03a816e924b))) (q (q (w 0x9c2582c5470e65 0x20f412146db8db6 0x30c36d483d82fa 0x112c2cf46db833e) (w 0x2c261d287e2960f 0x29ba585c259152d 0x112537c233045a 0xe9c3784b0d8696)) (q (w 0xe943de4b0f8f72 0x24c0be4b118fde 0x2a960058aa49627 0x21b256ac50115a9) (w 0x130c290486d8392 0x1bd422586e68a43 0x3361f980cc962b 0x260a456c8351159)))) (q (w 0x4dc3914b1784be 0x121c2be4b198f5e 0x12dc2c84b1b8916 0x21f41bc8432963b) (w 0x58fc44912ea 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,46),(14,10847144907794660253719),(21,15503319175),(25,15571148968),(42,113812943519879),(60,7563957798873827778696),(66,129206509478086),(74,4722911480553876947000),(78,13825605775),(79,138548935098401),(98,15503794342),(101,8117414157133615882380),(102,134702188167317),(114,1450038),(115,6678442016945235722380),(118,75263159357832243644145800),(164,14631010459),(165,1032536902406541046956813680699),(170,614088687900872197106937569428),(177,121508719665298),(193,134706416558269),(204,80273610948643),(209,6641602578041531351174),(210,94018043199622),(211,16980582641),(215,14905419600110310195234),(216,92918531571846),(217,95117554827398),(218,99515601338502),(222,194621209362531),(225,133055739748507),(226,1135043461982617789),(230,1089990971155439762),(231,10846928735012546469894),(232,10847144907794660253702),(233,11275657350),(234,15436406918),(236,27808651491857247890653210),(238,1247046469598402444111371694857565554346160134192789567782743683227720),(244,136904701575337),(246,15503769734),(247,13892149319),(251,136905573990569),(260,2170465435547780508135207559380998),(262,10994736874783114616842),(263,10994736881380184383498),(265,11544125578),(266,15704883371),(280,129206173704365),(286,163354646046384696539016463816118745096239),(297,111834825621627466419028018),(311,11289920813158069854226),(312,11289920815357093109778),(314,12081062034),(315,16241819827),(316,16443400371),(317,16241811602),(325,127243722429311588778786836),(351,111611974123661),(381,31435871654542306642878486),(390,14794739153262386675778),(396,15571149007),(397,53199119357155448965939336),(398,1468216364308684806),(399,1765467133854670854),(402,1094495120471482569),(408,1035946675645563080),(410,1612345848116092966),(424,98968060395688),(427,12175256455500821782538),(428,12175328513094859710474),(429,12175328519691929477130),(441,8634062630277010899082),(442,16175169709),(456,13208337187768711635019),(474,139104529850546),(476,1139547609419415733),(477,1522266157712302098),(478,1522279351851835410),(481,98967925956662),(482,9335146996416430424203),(486,4192714342501109059612010883309064809450373186),(492,7627107077052457967525339045756980),(496,136904768684193),(502,14020088512500852293692),(512,127008089751687),(522,297135835857880420980431011864),(528,136903761952921),(529,1058466323519676623),(533,15200693644017212915800),(534,1135039612953657449),(539,14020088508102268911676),(540,29922832695026112912244742),(556,2515266406971510306941989988876316),(557,1139531116543705242),(566,138553297944732),(567,133605361385622),(568,2066283061724913541134),(575,194620672491619),(576,194621209395299),(577,68725584363552),(583,65288783476248604570755208),(592,15503507527),(600,7627077366491404415415201427030088),(601,7464818089662154145019176805572648),(602,891425031574052344718489354278),(612,1117024664621465750),(618,1139543212648243404),(626,1058466322714017946),(630,11879637135),(631,14497234967),(632,1139544311153000629),(635,1139544312226742453),(636,13429788193594314162220),(644,1121528812594921645),(645,1139531665762648237),(647,9335169527061703000269),(654,132505983983792),(655,128646484713515),(656,136905372827817),(662,12685041810),(664,76171477306278366437531848),(669,544755279439118145865691332752),(678,139103993290957),(681,16309231829),(682,13724936101522781667380),(683,921139219441970303187357958226),(689,128657491878089),(692,34458075586179676921987090),(695,76473708765689468830515373),(697,1135041812513841332),(700,30226244894692669781499910),(701,113812742193227),(707,85768014348315),(708,27505239328232134907527182),(709,3394610777814538043406),(713,576493741612023834),(715,503638508511097500995821946896978467684418),(717,16175128745),(725,139104597278893),(729,3539072),(736,14351864145614343323654),(737,120410415939723),(738,14499438098204019736582),(739,14647012050793696149510),(740,14315123789751604543522),(741,14942159955973048975366),(742,15089733908562725388294),(743,15089887040847405711394),(744,3449143),(745,54408008319304680359378960),(746,3514655),(747,3547451),(748,3383424),(749,9335169527611458896072),(754,3449113),(755,3514649),(756,3547417),(757,262473514573395310948597170186),(758,544999334170386520),(759,3383583),(763,70370891874318),(764,2351232),(765,247605237042488134778759692312),(766,11585037196439035723823),(767,3187043),(768,1139547611231617208),(769,3186983),(775,2482304),(776,3547439),(778,3186995),(780,14647165200672710262850),(782,1400645325454360590),(785,3547447),(787,15839617196),(789,3383611),(790,18136064235225958058344462),(794,1693419988129865753),(797,1035926881885814886),(798,14942313105852063088706),(799,2028448957264014187361744988487686),(800,80273610948709),(801,1035908187906162790),(802,1089951383434608754),(803,1080944184179867760),(804,15052993570294320398402),(806,3187019),(809,3481935),(810,3514703),(811,1085495068377907400),(814,9335174031207529119901),(815,3383643),(816,139104396075184),(817,9335174030110165246157),(819,111838108835827811588194388),(820,702641815480746012),(822,563016481593032760),(823,136905372663977),(824,3514721),(825,76171477310752275358351477),(827,1053922586415644778),(830,2974055),(831,3449191),(832,995415378108162204),(836,1139544858761240749),(839,2973999),(841,3481963),(846,76171514204269013099806900),(847,1117024664621359281),(849,3088753),(850,139104060407989),(851,287236849347309189185243791398),(852,287236849716500806075570118703),(856,2535600816102142132265419658395682),(858,316950433453554850310979813432),(859,12765561280206010277917),(860,2454431560583041301546289728946210),(862,121509928083598),(863,132505983885488),(865,116009685147786),(866,9335169526511208865992),(867,576527280542253112),(868,1562819445616476192),(869,563016481593065532),(870,3440768),(871,3473536),(872,70370891841550),(873,1135043461848137906),(877,282270278373146871828672757766),(878,13824868369),(893,684627416971264024),(908,14094033031),(909,113253321924623),(922,13825351734),(923,136905372827879),(925,80273610948662),(927,80273610948666),(928,1135039063264690346),(930,927821796849270862),(932,981864992377716826),(933,1414163272303001629),(934,16309264597),(936,16309199026),(937,1053962173465329862),(939,1080930438069674038),(940,16107814966),(942,1135006073687965820),(944,13208386729564038815782),(946,16107307062),(947,15089733922307694616582),(948,14942272563556993163270),(949,1139547609218121885),(950,1121515067826962569),(951,98967590600758),(953,120960977551507),(1007,136354877939814),(1019,133605361385670),(1020,136355549659256),(1021,1360113478899417105),(1022,113812742209670),(1023,2941231),(1024,15772278923),(1025,1117024659184681049),(1026,1288079525166710806),(1027,94017909022854),(1028,3449209),(1029,14564294809),(1030,7342524800849396482188),(1031,13872496542763753201752),(1032,126458467762203),(1033,1089970077414260850),(1034,138552290705532),(1035,103915124400182),(1036,3481959),(1037,4722884455657577693222),(1038,576527279736946744),(1039,1117024664486740134),(1040,1058466873409683663),(1041,116012369920151),(1042,13893189703),(1043,15503843530),(1044,1117024664487002310),(1045,113813078196363),(1046,954876934080757899),(1047,13892804747),(1048,129206509478030),(1049,1630433370859986986),(1050,3547423),(1051,13892722823),(1052,11142297321521979711530),(1053,3506304),(1054,1734183115005916004366),(1055,13892698183),(1056,112163474841735),(1057,1288079525166710798),(1058,11142315338119512449038),(1059,932354533937168400),(1060,981898531575742554),(1061,14020088512500382261301),(1062,166578159304718),(1063,157233853964302),(1064,12416606354),(1065,792713258406576143),(1066,9335043381186522202252),(1067,136904768422041),(1068,1950088878576943126),(1069,139102986313901),(1070,3416379),(1071,2580767),(1072,1134987379708313724),(1073,1139531116141191322),(1074,3481903),(1075,1292563883072208918),(1076,2547999),(1077,139103053611165),(1078,4722830383871055749134),(1079,139103053766856),(1080,3416445),(1081,136905573728409),(1082,14315123807345938333762),(1083,576524531696156754),(1084,576491542320398358),(1085,139104933011634),(1086,3416411),(1087,15503843470),(1088,13893181582),(1089,139104395829424),(1090,16644055094),(1091,932325396946477110),(1092,13208413754460270542886),(1093,136905574211819),(1094,14295441555),(1095,1771099121151471960078),(1096,262466865186225991416331452422),(1097,101716369547318),(1098,126454307012635),(1099,16644964481),(1100,1292559484488859662),(1101,120410281820243),(1102,16174678121),(1103,9150639029324163661929),(1104,136351858401432),(1105,3449203),(1106,132502963200105),(1107,13892698247),(1108,986407079945748630),(1109,1035947767102824487),(1110,1950108668578209806),(1111,113809588076679),(1112,16616688732438838669006218255830958086),(1113,1116991675178483832),(1114,113643749955256794804297784),(1115,13208332681418425950255),(1116,3416435),(1117,11142315338119445266446),(1118,129207314800775),(1119,134704671662230),(1120,977373487780929670),(1121,13651153631026661179442),(1122,16107815056),(1123,136347495784491),(1124,3121467),(1125,129207314800782),(1126,15771754635),(1127,138553096110173),(1128,139104396075178),(1129,932356183943151750),(1130,131955221037084),(1131,13651108582383788974135),(1132,1139531116342493384),(1133,13893189833),(1134,1117027414004408500),(1135,945868085222645907),(1136,139102986403957),(1137,1139531116342476954),(1138,11585073225236054728730),(1139,109411771653779054783848495),(1140,3416427),(1141,3948013091778749390865),(1142,6235720152578331345032),(1143,4722848401019082522671),(1144,118760544723082),(1145,972892980246560902),(1146,9298248997517256466510),(1147,1058466323049865370),(1148,1990869),(1149,1049431082355728518),(1150,133605361270938),(1151,127007486197902),(1152,121510599164104),(1153,14094508182),(1154,1067447680156934282),(1155,1117025214578606280),(1156,16309174418),(1157,986407079274307734),(1158,120410617364630),(1159,119311240364231),(1160,120410617782426),(1161,16309248178),(1162,986399382491603098),(1163,16309248146),(1164,9187577558973267247304),(1165,115462614106247),(1166,6383294111765882896523),(1167,136905573728361),(1168,986401031893262490),(1169,1139539913039519898),(1170,13356375013869389955087),(1171,12766245910912925655099),(1172,129207314800838),(1173,1103511116020621519),(1174,9664118799),(1175,15772237962),(1176,3394610777814538125334),(1177,1116961434917298230),(1178,70374918914080),(1179,576511335945879578),(1180,4722848418613416312911),(1181,68725584314442),(1182,1292566082363932698),(1183,113643749955257346237980728),(1184,15503843494),(1185,1135037413930541228),(1186,1612398074918617126),(1187,1058466873409249419),(1188,132506990739625),(1189,70370891874326),(1190,109412682498185),(1191,109413823348873),(1192,136905372786864),(1193,12765628834750780792861),(1194,127007821758663),(1195,2842752),(1196,1288061931168702486),(1197,7785453852792479875210),(1198,15503843462),(1199,1558314196654440474),(1200,38689020838453646253621274),(1201,9335151499467107565724),(1202,648580472641036335),(1203,2515308503280075497729613917339700),(1204,13893156879),(1205,132506923409553),(1206,15052993570294521757762),(1207,121510129402006),(1208,119310904385678),(1209,576510784042172438),(1210,3408000),(1211,576529477686001693),(1212,576487143736950822),(1213,576529479565672540),(1214,1878064824006098994),(1215,55616491349509745386070151),(1216,15200693646216236204092),(1217,576493741612089370),(1218,576493191252230170),(1219,133605360877718),(1220,70374918914073),(1221,14497235079),(1222,13893189767),(1223,1612416766616059942),(1224,1139547611231781084),(1225,12684976266),(1226,1414180314733232170),(1227,127008090243279),(1228,1558296054712582203),(1229,1058466873409683661),(1230,129206508961931),(1231,1135043461848400082),(1232,11437499272096421175334),(1233,119311173279886),(1234,15638012054),(1235,13060772240176380764199),(1236,133606300934298),(1237,132506990256299),(1238,1089998118048170185),(1239,10067058759),(1240,3514715),(1241,9335174029561080512725),(1242,1062978719307120844),(1243,136905372786854),(1244,21270183481367067735327128900281384994),(1245,132506990280809),(1246,8458366497383761163934009743867930),(1247,134156726722611),(1248,16308133939),(1249,133605495505096),(1250,139104933011691),(1251,14496194583),(1252,15772262570),(1253,132506923172013),(1254,940873120095320660024565923891),(1255,113259361722383),(1256,28455182449),(1257,576504186167099414),(1258,1288061932712206361),(1259,7563957791726800871560),(1260,932356186828841099),(1261,131956831207503),(1262,1135041812513849533),(1263,113260167282715),(1264,1666466566462398514),(1265,132506923147434),(1266,98967590600762),(1267,9335151511563212128460),(1268,100953423491617740707905550),(1269,14496743507),(1270,129754184155190),(1271,544757697290793403921059741836),(1272,132504909906093),(1273,129758144471245),(1274,130306826453197),(1275,13825605690),(1276,2515296122368525333366585419956258),(1277,1062978719508545742),(1278,139104060407965),(1279,16980533461),(1280,65289410570967669760229511),(1281,131956025802831),(1282,132506990731433),(1283,139104597278877),(1284,131956026753114),(1285,70427898814747242860322966),(1286,1135039063264731306),(1287,16175169681),(1288,9335151511563211866284),(1289,121510599155912),(1290,9335169527061367455961),(1291,4722929499351238410332),(1292,136901614207111),(1293,14497136723),(1294,1089990971088339142),(1295,120960977158219),(1296,127008090169494),(1297,16175128777),(1298,16175136913),(1299,16174424169),(1300,132506923524301),(1301,1139540462862180509),(1302,851274898848587915),(1303,9298280542513911234761),(1304,132506923425997),(1305,7564079388915934544008),(1306,132506655031500),(1307,1139539913106366621),(1308,534854176828936409132123234440),(1309,14905496164052754554914),(1310,119856431841359),(1311,1085470876638642321),(1312,113259899133976),(1313,134704336044232),(1314,121510733349021),(1315,1035891143395270710),(1316,1139544862318362829),(1317,118761349906578),(1318,136904701452438),(1319,136904768807128),(1320,6494015110253986848910),(1321,76473745650166568704188588),(1322,76171514204273960835252428),(1323,136904768684185),(1324,16711885004),(1325,13208386729564038815814),(1326,111225898316026438285582384),(1327,65289410570967669760229521),(1328,127007485919399),(1329,1121515068766748853),(1330,14497210503),(1331,932325396946477102),(1332,601692661014597148005957599258),(1333,7969898747490334834833),(1334,1139544861915447469),(1335,1121528813870096557),(1336,120410416398475),(1337,15772377295),(1338,1892559),(1339,111610900471954),(1340,136905506881717),(1341,16175169705),(1342,16175136937),(1343,12765628834750780792858),(1344,1117024664621359272),(1345,13355929156955920621615),(1346,15503925449),(1347,136904701190310),(1348,1117024664487002285),(1349,132506654736553),(1350,12081062027),(1351,127558852419751),(1352,8892398125847945208020),(1353,11437499272096421175318),(1354,16913465473),(1355,136905372336297),(1356,94018513068170),(1357,896308694488260742),(1358,909820593418616856),(1359,810742502202212376),(1360,1053941280395296874),(1361,1139539913106628796),(1362,98967590625448),(1363,927840490828922958),(1364,1035941169227751463),(1365,289708195400780188848757465094),(1366,576519582752784426),(1367,119857236893723),(1368,9335174027362258354361),(1369,10552519480646496944142),(1370,136905372786856),(1371,1135043461982863577),(1372,5111707026057354508643886771110033),(1373,91282533492991351870316558),(1374,109412398870107956040917039),(1375,1288055334098911249),(1376,10551947470166701637649),(1377,14942425704639981224002),(1378,15053106169082238533698),(1379,222109000056931),(1380,123617129618052973334986786),(1381,1914089222441812010),(1382,1522279352187379730),(1383,14351864159359312551942),(1384,1121530463808970936),(1385,563012083009732650),(1386,1139539912234213546),(1387,1085496717511073962),(1388,132506654941360),(1389,14351864157160289263626),(1390,132504641470633),(1391,1085484072120484009),(1392,1558295504352665629),(1393,139102986346675),(1394,1139547611231649980),(1395,13208954221050171277350),(1396,11437526291494759424041),(1397,64473845642157266535594521106070208546),(1398,767614100285683728870908674075),(1399,2028404386284037923464322595741730),(1400,16175161517),(1401,262474119626695491017844785186),(1402,549957784193497929607120731413282958934050),(1403,134156727517330),(1404,14942159963120948363279),(1405,282281160218219465731658104847),(1406,1139544311153205436),(1407,12765628834750780792891),(1408,10551947481162623344672),(1409,66497856833787026402869393),(1410,9297861641219789971484),(1411,14020102025498824761404),(1412,131957099675727),(1413,136905372278929),(1414,1049431081818857606),(1415,133054732566642),(1416,138554572914812),(1417,1288072927291637782),(1418,1135026962529230864),(1419,806214706070511642),(1420,8043708243427744768027),(1421,1693423836756484184),(1422,1121528813870317752),(1423,70374851715098)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2202700,get4 s2202700 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2202700 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ba590c07502d9 0x2b2591c06d012e 0x47405b4b25807e 0x1c00685d2964f) (w 0x2ca614983508ba7 0x2cae00180050299 0x5a2596c1410eed 0xbc45904b2f80ee)) (q (w 0x2cc607481249643 0x2cce07482ef02d5 0x2cd60a281430e89 0x40a463c8c70fcd) (w 0xe8c56241038bc2 0x187630e82ac8bc3 0x49259bc26b1305 0xe943cc4b39807e))) (q (q (w 0xfa41f881269677 0x7560ea81fa87e3 0x2cf63da84eb0f6d 0x19a259fc3a50e59) (w 0x2d060058007001a 0x191a5a1cb3b0f1d 0x2d160058007001a 0x2d1e3f4844b0f85)) (q (w 0xb8a5a4c3a50f71 0x81c4ca4b4b92be 0x254e2268952932b 0x2a925a6c3450259) (w 0x61c38f4b4f844a 0x2d4e0e4876096a3 0x19922b7c2eb0add 0x22b64a98187115a)))) (q (q (q (w 0x1fa43f181a70fcd 0x1e5c56086ec92a7 0x24c0c38ab296ab 0x2d5e3c887af0e4a) (w 0x1b5e0c3818b0dad 0x2d660dd82e71421 0x1b8240fc1d3103d 0x16e43f74b5b8316)) (q (w 0x81c3f14b5d8b7e 0x24c3c74b5f8f32 0x18b6103862c96c3 0x25624b2c9650f31) (w 0x61c46a4b63830e 0x2d565aa87c291ab 0x3400580070e91 0x6240c386f696cb))) (q (q (w 0x2d9e4ef894a8def 0xe9438284130f75 0x5043ce48039006 0x20c3704b698f92) (w 0x1c8c22b87bc96d7 0x93c12d8b4496db 0x200e401847a96df 0x2dc60c581890da9)) (q (w 0x1c8a5b9c3a5154d 0x1cb25bac705031a 0x2dde1d2870f031a 0x2de60ca824f05fd) (w 0x2d925bdc2e51025 0x21ea5bec2e905ca 0x276c3d94b7f86a2 0x2d9e4e98b6693b7))))) (q (q (q (q (w 0x15ba1e6c3db0799 0x13ec313456f8376 0x2de61748b789703 0x31c20684110ad1) (w 0x19ac4ca843108f6 0x17bc1bc885d10fa 0x62440289310be2 0x1f2a063c1410896)) (q (w 0xe72498c79f0282 0xd242024b83812e 0x1b82023c047129e 0x5e404186e70282) (w 0xc4c212494f82fa 0x28b61748a2c970b 0x2e1e3f7866d0fd5 0x2e263cf82070fd1))) (q (q (w 0x1fb24ecc36d13b1 0x9442944b87970e 0x1c0d14b8b8a0e 0x5043d741a38016) (w 0x5f40bc809316c2 0x1a263448a10971b 0x1092508c2eb14d9 0x29b620184070682)) (q (w 0x22fe46e88bf0ae1 0xf3246ec19502d5 0x17b435983a9075a 0xf3625285d9126a) (w 0x2e3e0c98a2d05fd 0x4d638f81350f21 0x2e464ac88050e49 0x2ca5c9c4eb12f5)))) (q (q (q (w 0x213411f4b95849e 0x23ee0fc88fa909b 0x28ea482c2351209 0x9545b74a3b8336) (w 0x15be0d3856e96df 0x2bba52ec5bb14b9 0x12244fc4aef833e 0x6a60d484b28913)) (q (w 0x2c1a259c19f1161 0x16e40a548b18b72 0x8ae1158aa48297 0x1bb24fcc1c312dd) (w 0x2c1e1038b5f0496 0x1d025cbc2e505fd 0x1a8c4074b998466 0xe6c46246a394ba))) (q (q (w 0x124c01085789737 0xb444df86b68043 0x10f24dfc62b0cbe 0xb843a54b9d878e) (w 0x27ae20489ea8e97 0xbfa5cfc25f1329 0x6943a04ba184aa 0x267604b899c9747)) (q (w 0xc525d2c1451229 0x4925d3c32110c6 0x15025d4c0e10322 0x6440b34bab8782) (w 0x2ebe231843e975b 0x230609488c10249 0x26c449a89eb0861 0x27ae4a580f31076)))))) (q (q (q (q (q (w 0xc52277c40909dd 0xe0c4834bb18d8a 0x2ece3a98397061e 0x2ed606b80d90a85) (w 0x2eaa5dbc74d08d1 0x20ac1cb4bab8abe 0x23c44a0482b8642 0x1d2c3c74bb98656)) (q (w 0xdb45dc474b8e46 0x29940844bbb904e 0x2e8e0d98ba2977b 0x1fa58ccb1905a5) (w 0x2efe05780b5045e 0x2a5a5e0c9550fed 0x2ad425b849b03ce 0x3be06780ee896f))) (q (q (w 0x29fa4dac4fb1369 0xa42024ab592ae 0x16dc3f6402d805a 0x5042184bc38b6a) (w 0x1ebc47586e4978b 0x81c2c448eb8f6a 0x95c1228aa116ca 0x2f261d287ee978f)) (q (w 0x136c53f82cb086d 0x176434989b10d82 0x13ac2db89d11076 0xfc12a80b6886f) (w 0x2bfe57f87c49797 0x11a2534cb1714d1 0x10ba58bc30f0622 0x18ac1a985fd1382)))) (q (q (q (w 0xd4c0ec442f8cbe 0x18ae4ab8bc483b3 0x27060e4860f0485 0x2eda55ac1411569) (w 0x27aa5e6c9fb070e 0x2f3e22289eb8282 0x97c4c282070021 0x11a41f183ef0a82)) (q (w 0x1ed4372825b0d7e 0xfbc428854097a3 0x1afc17f8469111a 0xecc376870d04b6) (w 0x21f416b8bc514fe 0x504222897514d2 0x6040c4818b17a2 0x42534c141179e))) (q (q (w 0x23ae122825b11d6 0x29a65e685b914d1 0x2f3e1c082310d7d 0x1df404982071381) (w 0x2f4e12d86be97a3 0x1ebc3a68469147a 0x2f4c40a4a3d94d2 0x28f43a68469102b)) (q (w 0x10de1a984368e9b 0x2cf44bd8545124d 0x249e5e1897510fa 0x249c584843715fd) (w 0x11145e1897510fa 0x10de3a68a090e9a 0x10da493c3cb04e9 0x6244014a3d979a))))) (q (q (q (q (w 0x2d7c0ec48038e0a 0x34c42841d98fc6 0x52e42e814a94d3 0x1dec063c0fb018d) (w 0x2bfe3d887b50e0a 0x19942eb8b9f0a7d 0x2c2459ec14114fe 0x14ac2c782c515fe)) (q (w 0xb145bc86e4973f 0x1edc5538aff0762 0x2bfc55a8b0895ff 0x11140088b9f0aba) (w 0x2f3423681e90a56 0x249a236ca3d0e9a 0x163c29e853f057a 0xcc41d9862a924f))) (q (q (w 0x16e4222846d162e 0x2f22236c74d1412 0x11b623687bd0e9a 0x20d40bc80fb0ef5) (w 0x6240a0847b0cea 0x16e420484450e0a 0x19d441a88428e9b 0x2dc4008847b139e)) (q (w 0x1e1251ec44517a6 0x1c3c3f187d1018e 0x14ac00883a50b72 0x11a4204874d147a) (w 0x31e20f85b907d2 0x107c06389890e0d 0x102422285b9086e 0x2dc449a40c788da)))) (q (q (q (w 0x10de204844517a6 0x24d41d281890e1d 0x31a21bc4370e9b 0x2ad43f440c7979a) (w 0x2a545e687bd0f96 0x1b223e8c0c7088a 0xd4c22289990312 0x1b263de87cb0fd2)) (q (w 0x1024364881516b9 0x10da364c41f0e2a 0x10de3de8409088a 0x63c04381fd0b11) (w 0x1bd427182450eea 0x10dc5ae8bd30a3a 0x1ef438a83871426 0x11a43e8841f0d92))) (q (q (w 0xfa406387cb162e 0x1adc395408788da 0x31e4ba887d1272 0x2cfa0c7c3291081) (w 0x25d443e8a7f026e 0x1ebc5708722886f 0x2424069854288d3 0x3044ac446d8806)) (q (w 0x15a63d887230ad2 0xf4c2b483931565 0x10cc23d8b1f0672 0x21f42ea8671178a) (w 0x15a60a089751076 0x49a2c4c86702f1 0x11aa364c0e1020a 0x1dd64fd838713fe))))))) (q (q (q (q (q (q (w 0x17e2340c30f0d01 0x1f463e48b570b7a 0x15a63e8852b0ad1 0x16f43dd8b3d12a5) (w 0x9d417382fe902b 0x11ac5d5888d10a2 0x1b5c37b825b0d7e 0x1f4440a85690302)) (q (w 0x442898595088a 0x1f22433c0871083 0xb5240ac5bd102a 0x41413a485f90be) (w 0x2bda4c4c4030a82 0x15a437b89890796 0x2d6444b8011088a 0x1f022b4c08710ce))) (q (q (w 0x2f143d787c317a2 0x288c433c83b1362 0x11142898011102a 0x21ac29e83b30b2a) (w 0x2bda2b4c569010e 0x14f41e5856916b2 0x16f43dd4569810e 0x27ee2de88b29313)) (q (w 0x2d045b288ad1541 0x96c4758251139e 0xc544838a050d7e 0x23ae2b085a30abe) (w 0x1a0404380110ad2 0x11a64ab84688ad3 0x255e391818716cd 0x10dc2ea8b630e55)))) (q (q (q (w 0x1f4444b89571076 0x10de20180f30022 0x11a45018897018d 0x111444b84370766) (w 0x16f446340c78ad2 0x11a62de87c8886f 0x90c305887d178a 0x221404981c9086e)) (q (w 0x4443387df1312 0x18ac3d745699446 0x280c44b862a8fa3 0x15a4315c8970fa2) (w 0x21ac222846d0766 0x1dd4063c087018e 0xecc3154569810e 0x15a423389b508da))) (q (q (w 0x31e04380c7088a 0x249a2b4c68111d5 0x31e04380c70ab2 0x21c00885691081) (w 0x225c46a89348ad3 0x31c20484450ad2 0x24d45128b708ad3 0x10941a38409088a)) (q (w 0x2f1c294462b87d2 0x62404985a30ac2 0x16f44c48713102a 0x10941a38b8b0c56) (w 0x31c1f48595088a 0x202c04380110a26 0x31c2b4808708ce 0x19c43a68802884b))))) (q (q (q (q (w 0x1094315c8971076 0x11142b484671016 0x109604380c70812 0x15a62128775010d) (w 0x119c26a880b0c55 0x21c22284250ad2 0x2c62212c0c70812 0x19d433585d7085e)) (q (w 0x2dd423d842f840e 0x4dc4df45698f6a 0x10be335842f0e56 0x15a62b48b7708f5) (w 0x1edc396813703b1 0x4421785690b7e 0x107c2048445034e 0x15641f4896305ae))) (q (q (w 0x4de0638425010e 0x4dc3d781a71405 0x21c4358087084a 0x4de06384250836) (w 0xfa4235838713e5 0x106c43580c7026e 0x21e04380c7084a 0x31e37581c90dbd)) (q (w 0x27dc12d86bf176d 0x16e43de4137810e 0x4dc0438b4283b3 0xf8c1f48330826f) (w 0x1f6c0e48784884b 0x1e3c5b088ac885f 0x1c7c3cb87910022 0x624380446b810e)))) (q (q (q (w 0x102440589350ad3 0x1e5c49c83b308da 0x11ac233879d0b7a 0x21c3c78791088a) (w 0x69c59d446b826e 0x11ac043878f026e 0x11ac3ba813688d7 0x1a0608a81668c57)) (q (w 0x11ac3c789b51675 0x4dc315808708ce 0x4de47a87ba810f 0x11ae16888c907d9) (w 0x16e43f581a70fe5 0xaf4531462b8b7e 0xb0c34e866e8e9b 0x1a760d381b90986))) (q (q (w 0x1dd6040839d139d 0x14223e8c1c90c39 0x20142c3450984a2 0x20c0be458782f2) (w 0x20564e384349007 0x103620684110c91 0x24541df83830629 0x4c407987c7121a)) (q (w 0x10460bd817d1086 0x16442c784c11485 0x13364d284cc9083 0x1732433c13302f5) (w 0x22640be48ad81ea 0x2ec31f48998106 0x23b440940bb87ba 0xf7617482e502b6)))))) (q (q (q (q (q (w 0x125415c81e112f1 0x224418e880f040e 0xc2c18483d307ae 0x18a43258659077a) (w 0x98457c85c50002 0x72415682ab04d2 0x23c3dc88ff0fba 0x20640bf84330126)) (q (w 0x17544d886230d66 0x20ec2d985d90d9e 0x1d543d58787126e 0xc262df813101e6) (w 0x2b45bc82551025 0xc2e089811501d2 0xc24172844502dd 0x96c12a87eb1026))) (q (q (w 0xc26388830b049e 0x2b401f8119171d 0x1e6c3e387710612 0x1b402f814500ce) (w 0x12637887110092 0x2d22184c2bb1025 0x1a8c3ee43bd873a 0x15b450a84e9093e)) (q (w 0x9ec14f854507d6 0x4bc3f884090d3e 0x1fac40982bb01da 0xf74122825b04aa) (w 0x55c0ae807700ea 0xb0418440ed8e5e 0x1d407682ff02bb 0x9401883dd015e)))) (q (q (q (w 0x1243228029005e 0x1cbc378871101a2 0xb945288812805f 0xc603a815d05fe) (w 0xfa418a83410779 0x3a4172848f11ba 0x95405587eb1026 0x1dc0ae803104b6)) (q (w 0x2c92018c72f00ea 0xba4172881304aa 0x1cbc018830b02ce 0x1262fc817e8063) (w 0x35421f87c70282 0x2dc02b81650c8a 0x204c3f9803f0b72 0xbfc3cd82e505da))) (q (q (w 0x574014808101e6 0x204c07480e681db 0x39e07680a704aa 0x1d4174868116f1) (w 0x1cbc017803101ce 0x62c0c387110de2 0x59a017c1810312 0xba45bc8031964e)) (q (w 0x204a073c24f00ea 0x3b607380e91796 0x4940b3803f16f5 0x3b6073815d01da) (w 0x3a40af8ba11025 0x2e5c409430982ba 0xc24092803f0156 0x39e073815d01da))))) (q (q (q (q (w 0x62c0c386f10e5e 0x492076c02f0302 0x56c0ab82ff0156 0x284c1cd8b4882b7) (w 0x48c20143098152 0x5bc0e180b70617 0x1d41748b79164e 0x2ce440943bd849e)) (q (w 0xf760ae82e502b2 0x4a40b780410611 0x1fac40980e9024a 0xf7417f825b04aa) (w 0x1cbc1de815d02b6 0x6040c581870de2 0x1c42017c0ed005e 0x5fa017c02f0312))) (q (q (w 0x47c05b40ed8262 0xc2603b815b82d2 0x26121dec1b909a1 0xd0449443dd840e) (w 0x1a7e12587fa8d03 0x18ae2de862b0fe1 0x296a351c2950b5d 0x17448247719032)) (q (w 0x2a4a3fdc39b0162 0x9ac353481390d2 0x87416946a78392 0x156429e421d8446) (w 0xb4e23e86a68447 0x1dda463c5071455 0x232655d879510da 0x263235ec6bd0629)))) (q (q (q (w 0x161c3c848d58702 0x89c2d845879722 0x23ae28388d1179e 0x11ea476c97d12e9) (w 0xa405a48f58896 0x5860b080b691ff 0x13ac2db85d91301 0x249e0dd8a52920b)) (q (w 0x127624e84ed0739 0x2592276c3530869 0x24e61208243160e 0x3041e9804f0c7d) (w 0x26c458f86b71332 0x20ec2ea817b002e 0x24d419c81331296 0xde61bc8356802f))) (q (q (w 0x21d231fc8db1229 0x284a1d5c3ab075e 0x1ade1cd839d0682 0x236e21e8a77087d) (w 0x255e3e281410f31 0x250e11985a91285 0x261242cc8590b65 0x50440a496584d6)) (q (w 0x65c47d4815900a 0x25f629380b10166 0xcb41cd805d04b6 0x23ec05a4981873a) (w 0x1fc18a8195111a 0x14944be8383046a 0xe6c322825b0a4e 0x26041ce8321065a)))))))) (q (q (q (q (q (q (q (w 0x16fc22689ea91f7 0x25f601781950e5e 0x2cc12285bf12f1 0x81c3c381c912fa) (w 0xdac02e87e50f8e 0x443cd839b1002 0x1fac1ce832b0fba 0xbe405a498191f6)) (q (w 0x22342c883e10eda 0x20321f0c31514b2 0x1f1c4be8815083e 0x128c1f0835d070a) (w 0x20d444484950fe2 0x1b342d9887d0cfe 0x1e6c18b834f12ea 0x72419689810c8a))) (q (q (w 0xc8447d87eb0f0e 0x1f74008802f0736 0x1fac2df839d0656 0x894330438591f6) (w 0x13821f0c8d11702 0x16c2113c5b1044e 0x17e44214235846a 0x291420885b08bf3)) (q (w 0x26e439782d70fe6 0x1f1c09980c50bfa 0x2c040bd81bf054a 0x20d42eb87dd0486) (w 0x274c2d989c10c22 0xbc3aa87d30f56 0x1e1c31582070126 0x5745a644118022)))) (q (q (q (w 0x28dc0c98405062a 0x1cbc40583bf08c6 0x4c40998923121a 0x1c44580817b0f8e) (w 0x16cc07980fb106a 0x1e1c017862b13a6 0x10443f280110126 0x64c0738b0e82bb)) (q (w 0x5ec09881330e5e 0x3cc07d88350e22 0xbc2dc89d30b66 0x44049838f0f0e) (w 0x1bc2073c15d0fe6 0x440408083070a 0x5763cd80e70f72 0xdac4058a650c89))) (q (q (w 0x24341e4863f06ba 0x1b4407980fb0e22 0x50409987c70e5e 0x5742fb802f0262) (w 0x1e1c07387b90c56 0x25ca017c79b005e 0x64452f40e781f6 0x63e187818e82bb)) (q (w 0x24021c2c0831099 0x104609281290692 0x16342b2890f0b21 0x18ae04983948bfb) (w 0x2ba31fc41f0809 0x65c05b40398072 0xf961f283ce8c8b 0x163a378c1f91471))))) (q (q (q (q (w 0x10e20e6c1cd07ca 0x69c0ec471183c6 0x94057472f9312 0x1db62ac86888eab) (w 0xe123c3c5bd0de5 0x117c28743858266 0xc441df88e28f37 0x1ee622f89f88f57)) (q (w 0xbfa02ac09900a9 0x1f1e0cb82550582 0x11a3e9c5b911e9 0xc44212404783ea) (w 0x16de2db8b92884b 0x16c23eec5b912ed 0x64418447e58a0a 0x2562dd80948613))) (q (q (w 0x1a2dac5b5142d 0x90a3f5c2c10576 0x13c23f8c4db0d1e 0x29a42a044f185ce) (w 0x203657183508fe7 0x205638380fb0ef9 0x5340a4805902dd 0x4a40cb80448293)) (q (w 0xad4363412b8256 0x21f61d3824c909b 0x238e3d781410f1d 0x84a276c14109d9) (w 0x4d40bd48f5951a 0x17c0a648fb9566 0x5e2268016921f 0x15d2491c0b11189)))) (q (q (q (w 0x8cc4c8497787d6 0x4145d4497d95ca 0x1b2640586c89303 0x5aa4c2c44b0f79) (w 0x26143d741498292 0x137c11584e6930b 0x26261b58ba48457 0x2cc05881911299)) (q (w 0x25362808a588163 0xdbc220806509c6 0x16c44c984e280cb 0x117c03283630a02) (w 0xfa61f4865680cb 0x222a290c4fd0a41 0x178423d46578aba 0x21ac3f283148bc3))) (q (q (w 0x264e01b831a8fcb 0x1ad24d2c0d304f5 0x149c29284a309d2 0x4d655781348d6b) (w 0x164a4dac55903ed 0x2cb43be49bf840e 0xe740318bb893d7 0x8424849f7904e)) (q (w 0x124614b86a28043 0x28ba351c8fd010d 0x2344e048fd8a56 0x76c249408d840a) (w 0x140c11349f983c6 0x26d414a8b7e844f 0x2ca14acae50c02 0x106420149b58302)))))) (q (q (q (q (q (w 0x23c40624a038782 0x23ca478c327150a 0x23ce1e087510aa6 0x25ea50bc46515f9) (w 0x11f43ca497b8b72 0x291c3c14a2b8f2e 0x28f61038838945f 0x290e21186810629)) (q (w 0x83a523c33d0175 0x25f414a420f8c12 0x25f62528b52852b 0xc52528c1f91619) (w 0x10d22a9c553150a 0x20c3774a538282 0x22be01488ae94b7 0x1ec11b838702d9))) (q (q (w 0x16f42dc8952846f 0x298e1c3852894bf 0x230a534c63d15e9 0x145c2da4a778766) (w 0x173c16f871e94ff 0x1c9c28b859d050a 0x12b456281e30e2e 0x151c39087270afa)) (q (w 0x16ec2ec86c10d66 0x173e564871c8a2f 0x173a28bc4730a2d 0x1c5c393871f05be) (w 0x11cc33687308b9f 0x2bd228bc7310a2e 0x24fc25786b10502 0x13d42a385bb0afe)))) (q (q (q (w 0x13cc324863d0b9e 0x1b3436585b51146 0x16ec39087170e4e 0x176435985470b6e) (w 0x1cc42dd840b081e 0x29fc21544af8a2e 0x16ec28b84af0bb2 0x1382215c7310a8e)) (q (w 0x20e457d44af9732 0x6f2279c207108a 0x6bc2ff8af91382 0x13cc12382490b92) (w 0x26da0dec207157a 0x2a3c24d44f38346 0x16de53089408a2f 0x156c20187f30b1d))) (q (q (w 0xf2c296455b8782 0x88e2ac82230a7e 0x2b922ddc0fb1009 0xba400642238446) (w 0x161423645cf85ca 0x1a4c49247f38a7a 0x2c4a402c6cf0da2 0x111c4b6492581f6)) (q (w 0x24fe1d0840d126a 0x4ec4a580c10869 0x56a21ac83b1362 0xd3c4af415b8322) (w 0x1036456840c92db 0x14e2456c14102fd 0x170430c8267076e 0x13e424486990d36))))) (q (q (q (q (w 0x6c11081e10a32 0x90c4bc8337009e 0x20642d986110ec2 0xdec4ba88b90d9e) (w 0x1b2a027c47d155a 0x151c482422185c2 0xb8619589f684cf 0xede223844910e9)) (q (w 0x26e2244c46310a9 0x7f44dc44f9840e 0x13e4386836f00d6 0x233437c87030e12) (w 0x1c542dc84f90e1a 0x261c017826b0912 0x2403681450212 0x1c2438186f90006))) (q (q (w 0x146638086fd0dfe 0x230c38984e514b1 0x186638c802d0766 0x1bec05083c911ed) (w 0xbdc05946198c32 0xf2448680c902ce 0x1a663aa890c8193 0x24bc272803912b5)) (q (w 0x232c06486fb0d32 0x1bfc380826b0c32 0x1d0201cc715005e 0x1c4c20d8a191082) (w 0xecc1df88c3062a 0x1c0437f826b0e2a 0xe94512870e8193 0x292c52283470837)))) (q (q (q (w 0x32600280c9087e 0xe941578a3f0e1d 0x10fc079816510f2 0x32437d83c9121a) (w 0x1c1401c807500ee 0x228c28c86191196 0x9ac4dc81fd0d9a 0x1c0437e8709005e)) (q (w 0x1c542dc86f90e06 0xc5c4f440398dfe 0x3cc4818407148a 0x22f438280930092) (w 0x10ec49740c98dfa 0x4c40a186fb0192 0x146441d86550072 0x245a01cc7150b72))) (q (q (w 0x106c38240c9800a 0x1bec0a189a911ee 0x146401c83c70192 0x326489802e8073) (w 0x106e27c825f04d6 0x9ac13082690379 0x1b3c27c86110d26 0x106c38641bd8b66)) (q (w 0x1be438a80390b72 0x1bf437f87090e06 0x259401740398e02 0xd3c2208b9d0262) (w 0x9a6367869309b6 0x16fc38981a70e1d 0x81c134441b8b7a 0x1c3c5398a4084d3))))))) (q (q (q (q (q (q (w 0x106c134870d09f6 0x118c17685b109d2 0x1c0437b8b710072 0xe60c086ff0dfa) (w 0x9a62dc841b0e29 0x18720a5c14b005d 0x16fc52d8785085e 0x16fc3c2441b8022)) (q (w 0x13960c586f28877 0x1f1228cc2bd053d 0x16fc5af46198b7e 0x10de0088437034e) (w 0x2e2230ec5bf14bd 0x1d7221bc4370b72 0x16e43f046998b72 0x1bee2dc86f48d37))) (q (q (w 0x1bf641c87ff16a5 0x1bf2381c5b90f15 0x3ec1344755923e 0x18342e882ad10e6) (w 0x1a6c38188390392 0x1a6415e829315a2 0x95c122825f152a 0x104413447ff84a2)) (q (w 0x20342d6850501f6 0x2214128825705fa 0xa4414980f3034e 0x27ec14684370ffe) (w 0x94421b87ff034e 0x139444c429184ae 0x16f40d384370de6 0x96c21b87ff0522)))) (q (q (q (w 0xbf65ae8291848a 0x225a0c2c1850709 0x1a2414982770eda 0x14f2148c29105fa) (w 0xe162ac82fd81b6 0x225c493827704ea 0xbf617e82748de7 0x14942838add1651)) (q (w 0xa4417e855f062a 0x2ecc04342fd8de6 0x149c25c83430fee 0xbf4571851d1386) (w 0x1bcc0d382911106 0x36c35f896e85fb 0x9dc13d89a515c6 0x36e14886f305fa))) (q (q (w 0xbec26d83170af5 0x254425184e90d36 0x187c51285250d26 0x20c15481d90df6) (w 0x11c407d80810126 0xbee3818a9516ba 0xbf6251883f0929 0xb14134818905f5)) (q (w 0x187412f8437055e 0xbee14880db152a 0x107c43982790805 0x1f4407980fb04d2) (w 0x10dc17d84b70d36 0x1c0c54a8b5d04be 0x19f426d427981b6 0xc5c1a781c9092a))))) (q (q (q (q (w 0xe6c27484a30d36 0x14945128951073a 0x24c04181d90df6 0x2a5438182790102) (w 0xa4421b8b5d0c3a 0x95c00640db81b6 0x149c26285da83b3 0x9dc4fd81d91516)) (q (w 0xa3c17581a70a5a 0x8cc34c41d981b6 0x1bec12d8b0b0a4a 0x76413cca950106) (w 0x1e72148c0db051e 0x29bc34d42fb8b7a 0xb5c31682f30392 0x1e7a2afc703152a))) (q (q (w 0x166c34c457b8b72 0x157c0e482e90d36 0x764381857b0c5a 0xa3c16b825f0522) (w 0x9da0ecc61d01b6 0x225c5ae852d070a 0x36e06d81d9051e 0x188c2eb8aed05a9)) (q (w 0x229426c41d98c22 0x76434286970ec2 0xbc23e857b04d6 0x1c0c0e4861d086e) (w 0xa46284869884ef 0x14fc3a88a970aba 0x9dc1c2ca9501b6 0x14262dc873284ef)))) (q (q (q (w 0x9a45b880fb111d 0x1574169802e8abf 0x157c07485190a8a 0x20c2bd81850a12) (w 0x96c12886fb0d32 0x72413b824504ae 0x2a5430e80db086e 0x2a5c34c41858e06)) (q (w 0x9e441e86f705d2 0x12dc34d81850392 0x9a407d8437152a 0x24f44ea42778e06) (w 0xb942bd85090266 0x2dc2169c2d70e06 0x9e413b883d04b6 0x72413480fb05a6))) (q (q (w 0x1c0c25b869b030a 0x21ca13bc437152a 0x61413b82c50536 0x9de54a84b70d36) (w 0xbc169c4a30ec1 0x19fc17b83850a4e 0x9dc13c82430c1a 0x12dc34d81c9030a)) (q (w 0x10dc381861d152a 0x9de2a1802e830b 0xc54173856b0b5d 0x69c283850513f6) (w 0x1a9411689fa84f3 0x8b60d385b10a4a 0x12e4191849d0a4d 0xc8e2cd822d04f2)))))) (q (q (q (q (q (w 0x13c426c847d005d 0x94411689fb09d2 0x1fc2116c1a704ae 0x128c274849503de) (w 0x19fc11685270a4a 0x90c305860d11d2 0x10dc19187df0392 0x6140d388850c3a)) (q (w 0x1a944fd41ef8e5e 0x7ba116c1a7140a 0x6140d387870106 0x8b613c822c870b) (w 0x151435483230fbd 0x187427885af005e 0x149417d84e9110a 0xb9c0d3872f04b6))) (q (q (w 0x1fea13cc385030a 0x7bc04080b5032a 0x141c13c89fb03f2 0xe1412d8a250a4a) (w 0x7be3978185034e 0x9e626783431765 0x1a143c38a2716a5 0x7243e881d90106)) (q (w 0x2aaa191c88504d6 0x14e4243833706f6 0x125c26c84dd0a6a 0x1a1434b86ab16a6) (w 0x11f419181d90202 0x9ac2db87df0392 0xbec39781a7110a 0x6140d3861d086e)))) (q (q (q (w 0x168c1ba89fa83b3 0xbc0d3853f076a 0x7bc0c280db03b2 0x14fc2d1852483b3) (w 0x20c3c342fb84ae 0x90c5a984a3144a 0x1a5c34886110cfe 0x1f7c0e4847d09b2)) (q (w 0x221430e84e90b36 0x76417d802f034e 0x10dc06d818503de 0x2b7a0ecc1d914f6) (w 0x141412b80db0ea2 0x1f7a0f7c18514f6 0x1a3c26c42fb9516 0xc8e0e4847d0486))) (q (q (w 0x7bc017809305f6 0x10dc12b8a7b09d2 0x69c442861d03b2 0x244c23441ef830a) (w 0xc8c3f8802f06a6 0x36c21b87df0392 0x69c442861d03b2 0x12e401942fb830a)) (q (w 0xe52191c2fb03de 0x1a540df86550942 0xe161a984db0fe2 0x11a4437856f0459) (w 0x76421b852b070a 0x7bc0c281a70c3a 0x220a116c2fb0646 0xed418a89fb04a2))))) (q (q (q (q (w 0x8b401781a70ea2 0x6140f780db0646 0x96c1d3878683df 0x14940c281d9034e) (w 0x76404981ef09d2 0x7662df8798830b 0x2d120f7c5bf0e59 0xb9c493422d8b7e)) (q (w 0xc8e2df8a5a85f7 0xe1612782550459 0x1a9c15785450ea9 0x13641818515047a) (w 0x182c24388e909ba 0x15dc41c847d0dfa 0xed62df87da847b 0x21ac18a850b0459))) (q (q (w 0x6fc24d80c5097e 0x654191841b107a 0x61417d84370ed6 0x4cc42f40c58302) (w 0x3ec06281ef13aa 0x764017826b086e 0x217c43340c5830a 0x65c0f783230266)) (q (w 0x60406282690326 0x764017826b086e 0x118c0f740c5830a 0x265442d81330c32) (w 0x12fc42e822d05aa 0xed411f85170c16 0x9141c2823d0646 0xbc13582fb086e)))) (q (q (q (w 0x122211ec18503b2 0x4c430c8463046a 0x275416a899503de 0x188430d85d510ba) (w 0x8b413480fb1526 0xbfc15782c3058a 0xbc13580c5047a 0x6140ec82fb086e)) (q (w 0x31630e80db10f6 0x31411ac1850875 0x8f620f81e8818b 0xed423e825316a5) (w 0x228c4ea8269047a 0x18cc31788190baa 0xbc13582cf0c62 0x8b40f782c310f6))) (q (q (w 0x36c21b861d03b2 0xb9c17582d7030a 0x31611a80c505da 0x2d6206dc87b005d) (w 0x31444b42358ac2 0x3160c28b5d030a 0x61616c826505a1 0xbfc0f98b4f09c1)) (q (w 0x2d742b385a30b4e 0x27ca11ec58f018a 0x8f4260831509fa 0x8f62c780c507de) (w 0x1a62129c1bb0c4d 0x3140d3825306ea 0x1d3418a42d18cde 0x13fc27e82d98d32))))))))) (q (q (q (q (q (q (q (q (w 0x69c33784c105a2 0x7cc17f42d1818a 0x31428185a5045a 0x1bc411641f396ba) (w 0x7cc2d882eb05da 0xb445ae85670aca 0xb1452b858f047a 0x8f6280862683e7)) (q (w 0x8b20f9c41f03e5 0x27242818315098e 0x217416a81fd09c2 0x219c01785f104d6) (w 0xee430085650266 0x2d740ec832303de 0x65c0c080c50876 0x163c52b81f30326))) (q (q (w 0xb62168c2c5083e 0x90c0fe89c913c6 0x219c0e485f510ca 0x1bec284869b0106) (w 0x2c7426087030af6 0x295c16881a70cde 0x6040cb8193083e 0x7ce06282c503e6)) (q (w 0x69c53c874d14a9 0xb44578869885a3 0xb460d3866f018a 0x69c33782530521) (w 0x31416884fd0626 0xa4617a8ab084a7 0x8b417589f31545 0x7a428082910772)))) (q (q (q (w 0x94c5ae80c5149e 0x1d34508822c8523 0xa4425e83150aca 0x2d7406281e9149e) (w 0xaf4116429184a6 0x314508858f03ee 0x286c29b41f796ba 0x125418b89c5005e)) (q (w 0x187c30d88191172 0x9a407d80c5055a 0xa441da81c903e6 0x2d740fb85450876) (w 0x1862168c4a304a6 0x89c22284631332 0x8ac11681ef069e 0x17544d882c313aa))) (q (q (w 0xab416886210b22 0x159c2ac802f04d6 0xa441da81c903ee 0x10ec5ae81d901f6) (w 0x7cc13480c504a6 0x1f44429841a83df 0x7f45a782290692 0x123411584e11426)) (q (w 0x16c4134843b01f6 0x8b417580c50a06 0xcc1da41f796ba 0x1564017826b03ee) (w 0x3141168a110b0a 0x10ec0ec8b5d03de 0x140448041d983e6 0x16342d685af068e))))) (q (q (q (q (w 0x7ce15e82e70ace 0x6dc4a686270189 0x7bc5ae81f303b2 0x13f452c41d9818a) (w 0x7be06281d903de 0x7ce0c08a3f16e1 0x7bc27089ab0c4d 0x22b20ecc1d9018a)) (q (w 0x21c4c841ef8126 0x2a541f0889683ef 0x2312062c0c503b2 0x31400841d9904e) (w 0x24dc36089cc818b 0x89e06285d91306 0x17da114c3930865 0x274a115c0c50126))) (q (q (w 0x227c3f1422d818a 0x9ac11d885884a7 0x4a2134c0c512ca 0x3ec38280e9083e) (w 0x6a4167429181e6 0x72411d868d0b92 0xab43b38acf03b6 0x1edc14882691526)) (q (w 0x23c3d087b10e86 0xaf42bb827d0126 0x1764350871b04d6 0x175c36685d116c2) (w 0x21ca0d4c0c50b66 0x27543de87050ace 0x2d8413587230e96 0x16cc2eb80930e36)))) (q (q (q (w 0x6a415e883b0baa 0x3ec5b341a9818a 0x6540cb80930e0a 0x96c38d81a90302) (w 0x16420d4c0c5005e 0x6a44e74291931e 0xb461e3802e8353 0xba139c273005d)) (q (w 0x158401742d58aba 0xbee29f802e85b3 0xba191c53d005d 0x14ac2b643498a82) (w 0xe4e2958570870b 0x11ea1dac52b079d 0x156401743b9818a 0xf3e0628580878f))) (q (q (w 0x15f220dc0c50b05 0x3142bf4433818a 0xf061e0802e886f 0x16821e5c3cb005d) (w 0x3142ce443b818a 0x11ee062859e88d3 0x1b4213dc52b04f5 0x31445a4489818a)) (q (w 0x12860628934893b 0x21e225cc99f005d 0x3144b044bd818a 0x13062958a1c897f) (w 0x1762263c9ff005d 0x31436344d9818a 0x12c606284b089b7 0x1b32270c0c50b65)))))) (q (q (q (q (q (w 0x3144ba44ff818a 0x1426062883a8a07 0x252a285c0c50d9d 0x14ac4d64515818a) (w 0x14663fb802e8a2f 0x143a29ec52b1429 0xc94017450f8a56 0x14fe48b802e864b)) (q (w 0x27722a0c88b005d 0x14ac0c145438a56 0x70e29581c28307 0x21da2acc0c51035) (w 0x1b4c017455d818a 0xf161e2802e8abf 0xba2b0c52b0ce5 0x2424017456591f2))) (q (q (w 0x15ae4c3802e8acf 0xba2b6c0c511dd 0x1974017456f8c02 0x3144de802e8ae3) (w 0xf6606283d88af7 0x25e22bec0c51371 0x31458d457f818a 0x160e062886c8b03)) (q (w 0x164a2c6c0c5163d 0x31459b4591818a 0xf3606283cc8b27 0x22fa2cec52b170d) (w 0x31440e459f8a56 0x16965d5802e8b43 0x1e6a2d3c0c512e5 0x2ed401745ad8a56)))) (q (q (q (w 0x21e043802e8b67 0xba2dbc0c51381 0x2e74017446d88da 0x16f65e0802e8b73) (w 0x4da2dfc0c5126d 0x14ac34e41378a56 0x176e06288c88bb3 0x15ca2faca79005d)) (q (w 0x31430745738a56 0x180606289648bef 0x2ab2073c0c501cd 0x31400b460b818a) (w 0x1260628048802f 0x732306c52b156d 0x31447641cd8a56 0xf9629583e48c1f))) (q (q (w 0xba30cc52b0f71 0x1a8c017461d96fe 0x13c6278802e8c3f 0x1ad2316c657005d) (w 0x3141ee462f818a 0x18c6062884c87bb 0x17822fcc0c50bf1 0x31404645e1818a)) (q (w 0x88e111802e811b 0x26fa319ca17005d 0x154c0174657818a 0x1976062893e8aa7) (w 0xba14ac295005d 0x23cc017455b8ab6 0x11be237802e8cdf 0xba339ca03005d))))) (q (q (q (q (w 0x314402467d8fe6 0x10d606284348d0b 0x13e2027c0c5009d 0x3140de44f9818a) (w 0x6f627b802e818b 0xba11ac235005d 0x14ac0d4402f83ee 0x7de16883728353)) (q (w 0x2b2a1b9c89d086d 0x142a27bc50b08fa 0xc5c3e188490ee2 0x1e5c2ac87948a57) (w 0x32c0a6816c8d1f 0x1a5657087308d23 0x1dda34bc4a50ec1 0x1a663cb879516a6))) (q (q (w 0x1caa34dc26b0979 0x9ac1ee469d830e 0xbb458188928d47 0x11140c384a08d4f) (w 0x1f72354c71d0812 0x102425046ab831a 0xcac443839c8d6b 0xe941d8877b0dbe)) (q (w 0x1b1e1878b848657 0x152c1bc86b90721 0x199c26b820b0406 0x1ce43c08a2f09ee) (w 0x1a4c27f88a30cfe 0x193418686590a16 0x134c3bc877f10ea 0xc6451187588407)))) (q (q (q (w 0x82e1a383330406 0x1e0c26a89290eb1 0x82e3be83410416 0xc6621184d50eb1) (w 0x279c26b859b145d 0xd3c3b783190f06 0x16bc2d588d905ce 0x82c18a83eb077e)) (q (w 0x1df429e84e90d8e 0x1114226845508a2 0x1aac25086930f16 0x1ddc20487890a16) (w 0x82e38e818d0216 0x19451783b30aad 0xd743568827087a 0xe941d6877b061a))) (q (q (w 0x11440d3877d0f0a 0x228c3c58445089a 0x1dfc27f86ab0942 0x1c740c684090ef2) (w 0x82c52c83770aee 0x63622b822080cb 0x80a105c1870771 0x1e0c3b9832b075a)) (q (w 0x14f427485010706 0x11443be85ad0f0a 0x1e2c354820b089a 0x1e2426c866b031a) (w 0x1bfc405841f06ee 0x1c74204877700ca 0x63607282fe80cb 0x632101c0f314d9))))))) (q (q (q (q (q (q (w 0x82e0c486ff058a 0x1912110c4450d69 0xb9440b83c3007e 0x82c37f86df02ca) (w 0x19411081890316 0xbb41f6878a8417 0xb6c2fd422185ae 0x1b2c21981e305be)) (q (w 0x1ce43bf89330cda 0x21aa18cc7890812 0x1bfc18c878b083a 0x136425086b30312) (w 0x19420484450416 0x484353420b8eee 0xc6436f878b031a 0x8840c4818b0dfe))) (q (q (w 0x1e2403284090942 0x88626c86c10d66 0x63415788e109b5 0x29a218cc40905da) (w 0x99c25684f504ca 0x25243c286b10bda 0xb5c40b846909d2 0x1de439c877f031a)) (q (w 0x10cc15781e30946 0x24cc3368453089e 0x102411083190f16 0x1b04359878900ca) (w 0x1ddc27f88a309b2 0xe944f642218416 0x108403b86448657 0xb1417f8817007e)))) (q (q (q (w 0x4bc0af86448667 0x1c7440b803f0666 0x60416282ff030e 0xd060c486fe8667) (w 0xf0c1a3c0750c89 0xbb40c682bb1126 0x21ac0c586df0082 0x6041a081870e3a)) (q (w 0xf0c08e834686f3 0x63415d86a71126 0xd1e1bc818105da 0xd1c1bcc1870e39) (w 0x62c36f43478682 0x2da1a3c3470723 0x3a41e143ed8786 0x60407280b48843))) (q (q (w 0x6040af82fe81cb 0xb941e1442386f2 0xde40c080b7175a 0x114e0a58502887b) (w 0xd1c3c581810442 0x1ddc21f877d0666 0x29c17f82d702ca 0x1cec06a80d1087a)) (q (w 0x494014812f06f2 0x187a053c0e50302 0x18c02f81690416 0x4bc053806d012e) (w 0x18e07283790302 0x18c0c08423016d 0x29c2108378814f 0xaec1f6406380c6))))) (q (q (q (q (w 0x35c1a440a78302 0x224c03a80a681cb 0x8da031c06306f2 0x38418a873b00c2) (w 0xde40c0816701d6 0x2eb2030c379102e 0x1843b780e905ca 0xc2c17f406186f2)) (q (w 0x1cec06880d9102e 0xde40c0806100be 0x2a401f80370082 0xde2030c063014a) (w 0x29e031803f102e 0x29c0c081190319 0x2e54449416580c6 0x594030820b0252))) (q (q (w 0x19cc35e418d8302 0x2914030818d010e 0x594031804106f2 0x1d4449841080c3) (w 0xde40c0806100ee 0xf0c17f406182ca 0xde40c080e9023a 0x2ac44982fe82cb)) (q (w 0x594030816f00ea 0xde40c08063014e 0x97c1a440618722 0x186030834080c7) (w 0xdd2053c0810911 0x9ac30741658a0e 0x82e0418582831b 0x1f2211bc8190a15)))) (q (q (q (w 0x7415343338d2a 0x17e43be401d8552 0x28405a43418eee 0x13141a5827906eb) (w 0x19843f28ad9144a 0x69c004800504b6 0xb04006400585da 0x34413cc4110576)) (q (w 0x2dc403e80e102ce 0x119c1768165000a 0x240c0846508c6 0xc540208644800b) (w 0x38c13c40d184b6 0x2403f80d1020a 0xd2e12d888284f3 0x1b5c1a582790ded))) (q (q (w 0x1600281650302 0x9e615d82c10015 0x2c1bcc1f9025d 0x58c173851d0a46) (w 0xe4613c82ff0b52 0xfc21e1c1870cd1 0xf0c01b80d111fe 0x59437b839100fe)) (q (w 0x60436b825b0696 0x168c17d407f800a 0x19dc0a085250d46 0x1fac428873f0e92) (w 0x96c33082ff0022 0x3e0c5800e81a3 0x1fac003825705fd 0x1f40b380e9001e)))))) (q (q (q (q (q (w 0x140c0814d01a2 0x1fc176846708c6 0x130203ec34702ca 0x20ac0978087068a) (w 0x95c00580e91016 0x1f413c8391062a 0x118c23280050302 0x1f60b2807f08ce)) (q (w 0x168c1a184c105f5 0xc54292851d144a 0x14428846708ca 0x2dc4231825b03e6) (w 0x1603e807f05da 0x1f6001895503d9 0x138203fc2690091 0x61c39240d18c46))) (q (q (w 0x7041248240829b 0xd0e0ba8adb0b92 0xa14171821f047d 0x28ec29a42cb8596) (w 0xb3c2b681ff08fe 0x172c33c86390596 0x5cc09c81c9038e 0x1fc25e82ad027a)) (q (w 0x175c311861104d6 0xb2e27f88a309c2 0xa244d089a70a69 0x172c1a18679050a) (w 0x164c30081ff040a 0x40407f817107ba 0x184431188a30596 0x5c613584e109fe)))) (q (q (q (w 0x1c8438f872d0022 0x16540c387170e4e 0x160028289868e 0x33407880cf04ed) (w 0x15aa066c3f3053a 0x14fc06485b301a6 0x18e2a2806281a7 0x26344c487730e75)) (q (w 0xd740328461061e 0x24cc216843281e3 0x16542048a590f12 0x290c165c4ff1012) (w 0x1a2c258434781e2 0x10cc19d863d0697 0x13fc1be844f1012 0x12dc3c489330942))) (q (q (w 0x1843bc877f091a 0x1e121c8c7850812 0xa1415b4347868e 0x18a434584b104ce) (w 0x10cc19d81e30c7a 0x1dfc22789330cda 0x1e241be84090ef2 0x99e53a877a83c7)) (q (w 0x1e1428287370a1d 0x112c3c58267074a 0x18420484a1088a 0xfb633185ac856f) (w 0x11141f683910f15 0x1841d287850942 0x24cc1a543f18812 0x1e243bc877f1586))))) (q (q (q (q (w 0x11641e88a348697 0x12341f88a590696 0x53c3be87790efe 0xdf427f880900ca) (w 0x1841d287850942 0x640e7434b8812 0xd0425585591582 0x2ecc01083170eee)) (q (w 0x13543c08a2f0f06 0x1e143bd82670c06 0xec41d383af0756 0x1dfc18c81950dbe) (w 0x111c22280650ef2 0x13fc33f84a10892 0x29643c485090baa 0x10243be84830f16))) (q (q (w 0xf542ae41cf80c2 0x28bc165845907b6 0x1e143bd82671486 0x1b7c1d883a7075e) (w 0x1de43bf8221032a 0x73c2138065029e 0x1024250837d14b2 0xd2c13341cf80c2)) (q (w 0x14cc2a68427145e 0x1dfc22c83db07aa 0x1941bb814f0ef2 0x12843c58427039e) (w 0x13fc45180610812 0xeb41f6878484cf 0x1943c5846704ce 0x6441104267839e)))) (q (q (q (w 0x8860e786c700ca 0x1b7c1d8850f0f09 0x73c03284670442 0x228c21485968443) (w 0x13fc30583af088e 0x1de43bf8a2f0942 0x1b72165c78300c2 0x1d7c28f82cb14ea)) (q (w 0xec429087848597 0x140451b86a50ede 0x1e2c1bb82cb08ce 0x96419542cb8aee) (w 0x14142d882ef0ede 0x119c1d28785118e 0x182a12cc1cf00ca 0x1e0c28f82b7145e))) (q (q (w 0x1d7c0e7834f06be 0x1e0c28f84f6856f 0xe343c084e90a02 0x9643bd82b7104e) (w 0x102416586df00ee 0x119c133877d0442 0x73c3af878b00ca 0x42c23e81e28443)) (q (w 0xc3432c86670d8e 0x1e2440484330676 0x228c3bc83770efe 0x24cc250844f09fe) (w 0x73c03084090906 0x11fc514875683c7 0x196433381e30f06 0xcec561830d0cf2)))))))) (q (q (q (q (q (q (q (w 0x113c40488a30866 0x120c25084ff0efa 0x1dfc20487891266 0x73c1bb80610ef2) (w 0x3c439a41e38442 0x884241877d039e 0x28ba078c40900c2 0x1df40e78a290722)) (q (w 0x18420482210906 0x1e0212cc0f10f0a 0x15dc3c1839103ba 0x13fc451867f03c6) (w 0x1a2c12c850311d2 0xe8c18686591586 0x1df407883470ef6 0x1284227877f0906))) (q (q (w 0xddc11080610812 0xe320eec779039e 0x1dc0ee836309fa 0xd1c3bd83a70dbe) (w 0x1df422280f10f0a 0x18420484830942 0x19611081cf00ca 0x492078c8a309fd)) (q (w 0x21c4281403b8076 0x77627584f6839f 0x82a0f1c6530a15 0x3cc076420b8496) (w 0x20b41cb40ed8102 0x25a424442219056 0x1bb212cc0f30497 0x187426542679006)))) (q (q (q (w 0x1041a6886111a2 0x6d41a783151276 0x1d240d281b10366 0x2e0c1cb80850212) (w 0x3541d9883705c2 0x1ff41e083fd07f2 0x3545de83fd020e 0x3545de408587f2)) (q (w 0x64c0b442b787f2 0x233c09a84308597 0x17c02b82ca85df 0x1b5c007836d073e) (w 0x3cc15b81070496 0x13041f183e701aa 0x15e1fc83fd010a 0x422125c3fd04b1))) (q (q (w 0xbdc05a4259906e 0x42401280290b5e 0x281c1e140258302 0x162a012c025020e) (w 0xd3c1ce873f0102 0x1d24430844b09ce 0x9407981071532 0x13041f180570496)) (q (w 0x2141f283f907fa 0x15c06a825901aa 0x24a41fe805713b2 0x20c244402587fa) (w 0x29a02bc6eb0316 0x3cc457839d001e 0x208c1b583fd01aa 0xd3433f82d2810b))))) (q (q (q (q (w 0x299c02084ff0392 0x42433b873b0c86 0x3540428055073a 0xd7418a83fd07f2) (w 0xdac3618941077e 0x15616880251046 0x27da042c3fd0739 0x1d4a053c3fd07f2)) (q (w 0xff42608313004a 0x88202ac05507f2 0x15602a83fd0782 0x1b6437680c50de9) (w 0x96637086e30dd2 0xade3708bc50dcd 0x190c2db82070e7d 0x21404080290cee))) (q (q (w 0x29c01280d50022 0x96125806100aa 0x10ba014c3330f39 0x51422140558762) (w 0x941ff408586d6 0x1a640a08048814f 0x91429384a30a56 0x138433f86110bb6)) (q (w 0x11b404088cd09fe 0x2d6a06ac997010a 0x1840e482ad04d6 0x14242ea8057129e) (w 0xe6a02bc4ff0ba2 0x1fa06ac01101aa 0x1e043e087950282 0xb4e444879c8497)))) (q (q (q (w 0x128c1358a570f32 0xbde0e48495055a 0x1843be85a70eed 0x19fc2e8824b05ee) (w 0xc5c00880f309fe 0x4240128085132e 0x35423680858006 0x29e053802501e6)) (q (w 0x94236808507fd 0x2c1bc8948810b 0xb94174894304f2 0xc5407581670596) (w 0xd8402e80851056 0x64c053836d00ce 0x88202ec0030212 0x42402e83fb0832))) (q (q (w 0x1cc057405d8006 0x202c0c988c500be 0x21612a864480cf 0xb94174800b118a) (w 0x202c039806702ce 0x4240c981170236 0x2312033c05d0006 0x42402e80a7807e)) (q (w 0xe1414f40d58006 0x45e28c827b08c6 0x97208dc3b5010d 0x28b40b3807100da) (w 0x64c08c80d5171e 0x9e206ac0030212 0x64c06a812f123a 0x35603380030212)))))) (q (q (q (q (q (w 0x886043851700ad 0x4403e85f70bb5 0xe0418a822106de 0x2740b689cf00d6) (w 0x1c41128b790022 0x1f60c982ff048a 0x2c110c7c71189 0x19c02e80f300fa)) (q (w 0x35407580e9022a 0x1a7a03ec0030212 0x1aa112c42f0472 0x1ae4a38365042a) (w 0x21410ac05d1189 0x44c03e8a2d02be 0x1f6001810901aa 0x56413c80a7025d))) (q (q (w 0x2160c982e9145a 0x2b2053c0f30091 0x12206ac11905f2 0xfbc1c280110352) (w 0x21ac043827b053e 0x2bc07480410292 0x35417f8b790016 0x17c0988193042a)) (q (w 0x514042822100b2 0x42402e806700fa 0x215a033c0f30006 0xf9c097407d8986) (w 0x21640583150662 0x157c02b814500d5 0x1cc4eb809d0d7e 0x12ec26281f9010a)))) (q (q (q (w 0xbfc176807d14fa 0x6dc160825704ea 0x1ae00881930372 0x107c20e81ed099d) (w 0xc528848f07f6 0xfa4039816e810b 0xc022848f1016 0x45c08d40af81d2)) (q (w 0x14ec097834507fe 0x2bc1878311083a 0x2c074808510ae 0x64c5c7825b04a2) (w 0x273c0534085945a 0x59c098805f015a 0x46413c825100e2 0x1ac5168085022a))) (q (q (w 0x64c02e80670022 0x17607980030212 0x1a6c06480870291 0x1cec15788510e7e) (w 0x3cc083819305ea 0xaaa033c11500ba 0x250431d81c901a2 0xabc07988930346)) (q (w 0x41c0d9406b8576 0x19c008806b00e3 0x96c4eb406780ba 0x9444f8406b832a) (w 0x2be1518436810b 0xdf40878a470221 0x44103860a8193 0x3463c683070606))))) (q (q (q (q (w 0x356522814302d5 0x426182830711ad 0x1e9c1708a310aa5 0x78c315411381a2) (w 0xc0c18081130f42 0xc0c52941138ec6 0x3c40844117860a 0x4263c6811301e3)) (q (w 0x1d8c0e48237092d 0x4243d283070602 0xc1c18088b68213 0x4241d287a88227) (w 0x3c6078878c8237 0xda446c86810649 0x45c3d687a305a2 0x1a0c40c89b113a2))) (q (q (w 0x1e9c53a87a50226 0x46c3d080d101e2 0x4243d487630f1a 0x292452c40d18ef2) (w 0xca078c3c7052a 0x5ea019c2750372 0x3c2084c08b027e 0x109421f40f1810e)) (q (w 0x1dcc0a34113877e 0x104c25041178882 0x51e49e81788237 0x344224844712cd) (w 0x11bc2a685528347 0xc542a98a2083c7 0x13f4042862683db 0x16142a040859052)))) (q (q (q (w 0x23c42a98499010a 0x2160018401065e 0x189c18788eb1511 0x140426f835f005e) (w 0xbe26381e303da 0x241e5866f0971 0x9d41de803283c7 0x157c0dc881e8067)) (q (w 0xf040f6830f0066 0xce04281e30ace 0x7b40fcc3c10805 0x13f401941ed8aa6) (w 0x69403484df03da 0x7b44e4808503c6 0x79c0f589228067 0x18b4466800b150e))) (q (q (w 0x84443f84df09fa 0x2724466805b06ce 0x16e017803303da 0x9cc0e981b711e9) (w 0xf2c33e82770936 0x214019805b034a 0xbe01781ed1392 0x344115805115b5)) (q (w 0xefc1f583308067 0x2d1a02dc5430622 0xbea034c445052a 0x2b6c1db40858a8a) (w 0x12842ea83a30212 0xc7a0d2c0d10a12 0x4041ca85c50746 0x34428484890caa))))))) (q (q (q (q (w 0xaa4434817883a7 0x79e0c3872c83c7 0x420f5c41f08dd 0xcec0d141ed8456) (w 0x106c1dc87d30506 0x17bc404866b079e 0x8460bc81e30be6 0x171a104c0d10411)) (q (w 0x344000421581a2 0x88606885ca8003 0x116211bc0d10b99 0x344186423981a2) (w 0x976068863c8497 0x1922139c0d110e9 0x3442e042a381a2 0xbee06885c485ef))) (q (q (w 0x1d9a180c0d10ed1 0x344561430381a2 0xc1e068857c860b 0x2b6a186c0d115f1) (w 0x344259430f81a2 0xc660688ace8627 0x1b6a18fc0d115dd 0x3441e6432581a2)) (q (w 0x2ee06880ba8657 0x5a198c0d10829 0x3442f0401781a2 0xd1e068865c8667) (w 0x13a062c0d10189 0x3441db404f81a2 0xd36068840c8697 0xd0a1b0c0d109f1)))) (q (q (q (w 0x3440b8434381a2 0x32606880c882e3 0x18e26d80630979 0x5a02ec00900b9) (w 0x17c2e14017830e 0x20404b893881a3 0xf8c5d3839886c7 0x1bba1b4c4410886)) (q (w 0x118c36b425984b2 0xd8c02a825886db 0x18442e180970eca 0x156008880109c2) (w 0x18442ed82450d7d 0xc8418a805509c2 0x209c4008a71174e 0x170c04080110882))) (w 0x2ac3bf06d6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(2,1139532212229529633),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413281),(8,46),(11,450409994475814941),(14,767611684168065468537604784168),(16,7261360160768999016160686343028808),(18,14161666199),(20,12766263911571834994770),(21,15503319175),(22,14496686215),(23,129208119640178),(24,3813551096499689358700880822673548),(25,963141228878316783730038145047),(28,120406724059160),(29,55616823422429918951276679),(35,833249504014704774),(36,1745010702),(39,168799163856272483143475468774585410043938),(42,986404330763665547),(43,8486484137797715615766),(45,76171366576266080331210867),(46,10537328779),(48,442401),(49,63473070155292609173970966),(50,14563565622),(51,6826051998331864014994),(52,75264266329140635869462621),(53,1085480220675416200),(56,779206858309255306),(60,7563957798873827778696),(62,1121528810715816089),(63,4243016879570935824406),(66,11946336370),(67,121510666289266),(70,3800385095994014294027),(74,544997684231733304),(78,13825605775),(79,138548935098401),(83,10133651470),(87,113643491678315715204800535),(88,60150553536432805996773516),(93,2028471240184721180087657007497222),(98,309519165923802806174831992866),(99,1035907082286850064),(100,3122240456195116056904715727660354541403062278),(101,8117414157133615882380),(102,134700644606066),(104,120410416046219),(105,1794162),(106,66196068168295132548989075),(109,139104932479090),(114,1098993768202395762),(115,409860005374984217),(118,157240565883023),(119,954879131560116373),(120,9335174030110030938226),(129,14462490561363849658374),(132,1288079526508888075),(137,1035948325114331290),(139,990912328102019210),(141,66526627758105),(149,534850550051423518200377278598),(154,14631010331),(155,9298276019114752237646),(163,2213875024315052933142),(164,66498963705985443386523794),(165,15385147570105457541179),(166,119857237147681),(170,614088687900872197106937569428),(173,544759208005242478348265988236),(174,65289410557456870878118033),(176,66799645508284469707153544),(177,121508719665298),(178,16980517037),(184,20605366691575290173057595742850654236),(193,134705007009907),(194,11585073224685896048666),(198,522480784196984887),(199,13490135175),(204,80273610948643),(209,307044495029306095980255969332),(210,247615514166455059375844491287),(211,16980582641),(212,75263233144817881511747599),(215,14905419600110310195234),(216,92918531571846),(217,95117554827398),(218,99515601338502),(222,1139540460714762354),(225,121510196109427),(226,1135043461982617789),(230,9187460449436949430387),(231,381),(232,10847144907794660253702),(233,2069001396465834431184782200258570),(234,70126183868681498328629382),(236,131956899135632),(238,4612203994514123972650),(241,2066283061724913549334),(243,131951865233441),(244,136904701575337),(245,1121516714007380082),(246,5301862426),(247,10551947481162623344662),(249,1085470876638576673),(251,8634062628074497851506),(252,118761551216754),(257,1117009269914533911),(260,264949393471234821048244518918),(261,508963386433069073),(262,10994736874783114616842),(263,14905446625006609326090),(264,20106885878557183034449888357667520534),(265,11544125578),(266,1787947744971800582),(270,1414190210337841178),(272,1823976541990764550),(273,139104932823154),(274,91282754853914738759622673),(275,37783175028475312430604314),(276,12765561280205808680975),(277,43433863675930),(278,43433863675926),(280,129206173704365),(282,1139542662825025650),(283,1841990940500246534),(284,307039356319764441765379637276),(286,139103993176236),(293,1805998431794724936),(297,9150666053128802877545),(300,76171182126798499924533264),(302,1824012830304206920),(307,86446829827249105673650198),(308,34758794277445106273533967),(311,11289920813158069854226),(312,11289920815357093109778),(313,1747451636638908488),(314,12081062034),(315,14094319730),(316,101716369547403),(317,12013682803),(324,1139542657589993505),(325,127243722429311588778786836),(328,108208048306936699987476518),(330,1139547609688113266),(337,1837523629186318408),(347,12766128762896788373520),(351,111611974123661),(357,8117274542246364086412),(360,14698569842),(361,108208010949533258513596454),(362,136905640812658),(364,139104664068210),(368,15503917263),(375,12766281925970344239186),(379,1751918947952836614),(381,1769933346462318598),(382,13208918209298200059942),(384,1824007879146037254),(385,1842004685469474822),(386,1824026575273435208),(387,309515235143798960622326333474),(388,544759209075239204665674637457),(389,945857636842258569),(390,1823983689890152463),(391,1751930493898776586),(393,247605841542286926641138581510),(396,1751932692922064902),(397,53199119357155448965939336),(398,1468216364308684806),(399,30225322453892447301099559),(401,16376283250),(402,34456525915544701768908806),(405,307045703955184262902748741664),(408,36271464338120168576712728),(409,123323420671525002253295648),(410,1612345848116092966),(416,119850391568398),(417,411079876614311275287719573387451977359370),(419,15052993574142812094489),(420,134154512908402),(421,1747451637243011144),(422,247614909260620715815583432710),(424,98968060395688),(427,12175256455500821782538),(428,12175328513094859710474),(429,12175328519691929477130),(432,309517352276634317415055220770),(433,747788327911555114032899153958),(436,9335038903428437983374),(438,1139532216457625633),(441,13873037007704923471928),(442,62266173684723012493967494),(457,1117027411990839411),(474,981901281160478835),(476,193520221224992),(477,1522266157712302098),(480,14295916658),(482,9335038899576925937778),(485,14161174642),(492,931043344219167655751412285492),(494,481917599077490714),(496,16980517099),(512,127008089751687),(520,66800678634040638034854036),(525,1693419987324829752),(533,9150287690829002579996),(535,1080990361922691111),(537,1693419988130267224),(538,50032745381907),(540,29922832695026112912244742),(541,1711436585126035516),(553,563012631691493435),(557,1139531116543705242),(564,1711436585663037500),(565,309521584070553912365539541018),(566,14497235058),(567,120411019985010),(568,2066283061724913541134),(573,1711436585662906428),(575,194620672491619),(576,194621209395299),(577,68725584363552),(580,2147663886),(584,139102986379445),(590,13872496542212319518776),(592,6174736416),(599,1135039063264829610),(600,931039717331005828323848421448),(602,891425031574052344718489354278),(603,16712081639),(604,1135043459768008818),(606,30790016974870),(607,3394610785512663023642),(611,16980287602),(612,1117024664621465750),(614,1080992019109970070),(618,1139543212648243404),(620,413),(621,66528238829624),(624,432),(626,136349106503713),(630,12765628834200420999227),(631,14093590551),(632,139102986346610),(633,9187564043223227007144),(635,517973337956999210),(639,420),(641,416),(644,428),(645,424),(647,9335169526510537777267),(650,2147696662),(651,1040451375187173491),(655,128646484713515),(662,12685041810),(664,76171477306278366437531848),(673,1135041810500395123),(682,13724936101522781667380),(685,136903694917746),(687,1135043457620263026),(688,76171477031524700146016371),(689,128657491878089),(690,1745010),(691,14094057586),(692,10201022497),(693,120406859235442),(694,481918149437308975),(695,1139547609419415666),(696,9335174000970690699378),(697,1135041810433212531),(700,30226244894692669781499910),(701,1032495794575179479632694444058),(703,26391433527334),(704,206716307021912),(705,463901001410535438),(707,1288149350664634390),(708,2066283055127843782678),(710,6107537434),(712,32989308600346),(713,517946946456313882),(718,76171477301709337948520504),(719,1117027409843110003),(720,66527433523256),(722,139102516559986),(723,50031738748950),(730,563016481593196636),(731,463901001343385614),(732,120960977551474),(733,10551947470167238508569),(734,8523382169133691535474),(735,50583642456090),(740,14315123789751604543522),(743,103915124400275),(744,3449143),(745,810742502202146832),(746,3514655),(747,3547451),(748,136905372278899),(749,11142887389280432676878),(754,3449113),(755,3514649),(756,3547417),(757,262473514573395310948597170186),(758,544999334170386520),(759,3383583),(762,136903694655602),(764,50031738748942),(766,9335174025161289031864),(767,3187043),(768,517946396431958042),(773,58830449360938),(774,1135043461982658675),(775,63779392602162),(776,3547439),(778,3186995),(780,9335047917221608341619),(782,9335173996571838972018),(785,3547447),(787,15839617196),(789,1504245711217672239),(790,136904969724018),(791,72844274448711835198390328),(792,544999332492271641),(793,1139527816330846322),(794,1693419988129865753),(797,1035926881885814886),(799,136902486466710),(800,80273610948709),(803,1080944184179867760),(810,3514703),(811,481918149437284378),(815,3383643),(816,139104396075184),(822,563016481593032760),(824,3514721),(825,117108257243250),(827,1053922586415644778),(831,3449191),(834,7637438494102201303062),(836,9335151511563211866289),(839,8634112117636982063142),(840,66498963705985443386458250),(841,3481963),(843,108203325485551235583762470),(844,108207494967626950399967279),(845,517946396499173398),(846,128653330300961),(847,1360149213027319825),(849,4243233054552609906714),(859,121510599188622),(866,9335169526511208865992),(868,7526992244335807979656),(869,563016481593065532),(875,10470162465),(891,10470228001),(904,259997331267128355574866067462),(908,14094033031),(909,113253321924623),(922,13825351734),(925,80273610948662),(927,80273610948666),(928,1135039063264690346),(930,927821796849270862),(934,136903694917813),(942,1135006073687965820),(944,13208386729564038815782),(954,108861315211279),(981,139102919499930),(995,103365435662481),(1001,1585335794418778144),(1013,101716369547399),(1020,136355549659256),(1022,113812742209670),(1027,94017909022854),(1028,3449209),(1029,14564294809),(1031,13872496542763753201752),(1032,126458467762203),(1033,10588949044705781800982),(1034,119856968712215),(1040,1058466873409683663),(1042,13893189703),(1043,15503843530),(1047,13892804747),(1048,129206509478030),(1049,1630433370859986986),(1050,3547423),(1051,13892722823),(1052,11142297321521979711530),(1057,1288079525166710798),(1058,11142315338119512449038),(1059,932354533937168400),(1061,14020088512500382261301),(1063,157233853964302),(1064,12416606354),(1067,136904768422041),(1070,3416379),(1072,1134987379708313724),(1073,1139531116141191322),(1075,1288061931168702478),(1077,139103053611165),(1079,139103053766856),(1081,136905573728409),(1086,11216124843407670870056),(1087,15503843470),(1088,13893181582),(1089,139104395829424),(1092,13208413754460270542886),(1094,14295441555),(1096,262466865186225991416331452422),(1098,126454307012635),(1101,120410281820243),(1104,136351858401432),(1105,3449203),(1107,13892698247),(1108,986407079945748630),(1109,1035947767102824487),(1112,1711436585662898236),(1113,1116991675178483832),(1116,3416435),(1117,11142315338119445266446),(1120,455612715245090992391564951686),(1121,13651153631026661179442),(1122,16107815056),(1125,129207314800782),(1127,138553096110173),(1129,932356183943151750),(1130,121509928083591),(1133,990912328638890130),(1134,8117414155484147122321),(1135,945868085222645907),(1137,119860592492571),(1138,11585073225236054728730),(1139,109411771653779054783848495),(1140,3416427),(1149,1288149350664634382),(1150,9298280541962477576307),(1153,14094508182),(1155,1117025214578606280),(1157,986407079274307734),(1159,119857170497679),(1160,120410617782426),(1162,986399382491603098),(1164,9187577558973267247304),(1165,115462614106247),(1168,986401031893262490),(1170,10551893424772149936153),(1173,1103511116020621519),(1174,9664118799),(1175,15772237962),(1176,138553095847963),(1181,68725584314442),(1186,1612398074918617126),(1191,10552519474048621871126),(1192,136905372786864),(1193,1053910490579599466),(1194,127007821758663),(1195,131956025983003),(1196,1288061931168702486),(1198,15503843462),(1199,1558314196654440474),(1201,9335151499467107565724),(1205,132506923409553),(1206,1558357079889764378),(1208,119310904385678),(1211,1135043461982658740),(1213,68727262249052),(1214,886401642377635721902182293551),(1215,55616491349509745386070151),(1216,6789108968389117878408),(1218,1135026966689980494),(1221,14497235079),(1225,435807185773817442327222927495),(1226,11585037213481465954351),(1228,1558296054712582203),(1229,1058466873409683661),(1230,129206508986507),(1232,11437499272096421175334),(1233,119311173279886),(1239,10067058759),(1240,3514715),(1241,9335174029561080512725),(1242,792713258540826657),(1245,132506990280809),(1251,14496194583),(1253,132506923172013),(1255,113259361722383),(1259,7563957791726800871560),(1261,131956832059494),(1263,113260167282715),(1264,1666466566462398514),(1266,98967590600762),(1269,14630174747),(1271,544757697290793403921059741836),(1274,130306826453197),(1276,1612345298024603689),(1278,139104060407965),(1280,65289410570967669760229511),(1284,131956026753114),(1285,70427898814747242860322966),(1286,1135039063264731306),(1287,16175169681),(1289,121510599155912),(1295,120960977158219),(1298,16175136913),(1299,16174424169),(1300,132506923524301),(1301,1053968764360220730),(1302,103915124400267),(1303,1053968764360220726),(1304,132506923425997),(1305,7564079388915934544008),(1308,534854176828936409132123234440),(1310,91277847448039477437923375),(1312,113259899133976),(1314,121510733349021),(1318,136904701452438),(1320,128102769434758),(1323,136904768684185),(1324,16711885004),(1326,13577348635934797389872),(1329,1085495068377850032),(1330,14497210503),(1333,7969898747490334834833),(1337,15772377295),(1338,1892559),(1339,13651540942794041221170),(1344,1117024664621359272),(1345,13355929156955920621615),(1352,8892398125847945208020),(1353,11437499272096421175318),(1357,896308694488260742),(1358,909820593418616856),(1359,810742502202212376),(1360,1053941280395296874),(1362,98967590625448),(1363,927840490828922958),(1364,1035941169227751463),(1372,5111707026057354508643886771110033),(1375,1288055334098911249),(1379,222109000056931),(1382,1522279352187379730),(1385,563012083009732650),(1386,1139539912234213546),(1387,1085496717511073962),(1395,13208954221050171277350),(1396,11437526291494759424041),(1397,64473845642157266535594521106070208546),(1398,767614100285683728870908674075),(1401,262474119626695491017844785186),(1402,549957784193497929607120731413282958934050),(1408,10551947481162623344672),(1410,9297861641219789971484),(1412,131957099675727),(1416,138554572914812),(1417,1288072927291637782),(1418,1135026962529230864),(1422,1121528813870317752),(1424,76472675437228434505547921),(1425,7637672708777528352904),(1427,55919313131750608111542412),(1429,14631002247),(1431,66498483964537087903039633),(1432,55617266144289887205113992),(1433,76472675473257231524511897),(1434,8080601732130087682126),(1440,810742502202245148),(1441,16107814970),(1443,1135035763588415581),(1445,7018496128474099116123375454617626),(1447,98967926169768),(1448,10469457953),(1450,86446830160536372779540512),(1453,9664151585),(1456,113253590360079),(1457,157234122432534),(1458,981883686357368922),(1460,136354072559643),(1461,79168729899023),(1462,1135020366264770638),(1463,98967925956720),(1464,10201727009),(1465,927840490828922993),(1468,101166680875153),(1470,981888633891168346),(1472,139104396075180),(1478,10552519508133482332182),(1485,131954952503438),(1489,9298240006262598221958),(1494,56825306493165181198278796),(1495,1139531116342124698),(1496,9335169526511208923336),(1497,74962293200719308108980422),(1501,129208120180943),(1503,61661120461090940959932552),(1506,1558296054712647739),(1508,138554572243023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2202700 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c1b18225018d 0xdac02a8442812f 0x1a8c370405581a2 0x5ec55f892d0dda) (w 0x31e00885090baa 0x9ca068c2d1087d 0xaa424e826d05ee 0xcd62548334844b)) (q (w 0x1c644308143013d 0xd8e168856b00be 0x16e443080371465 0x62c52281430dea) (w 0x11bc481880b013e 0x60416883630ad6 0x2cc21b1c1890e2a 0x954127875d0fd6))) (q (q (w 0x1bd401b8077015a 0xc540c0809f0316 0x1c543398861031e 0x71407240ad8312) (w 0x396070816f0596 0x3940e2c6b7010d 0x27c0c586f500ee 0x240c2018315083e)) (q (w 0x19cc0c080ad0796 0x2b61b181890e2a 0xf2c201841f0971 0x3960c487150ce6) (w 0x1bd404c806b1621 0x8c405809f0316 0x2b40728861005a 0x2f22056c1890e2a)))) (q (q (q (w 0x3960c586f512d6 0x62c37a80771369 0x25f43f74363813e 0x8c015806b0fc2) (w 0x27c1b180110142 0x19fc3f4818b0dea 0x1ef43c580e509fe 0x2f22011c0ad0fea)) (q (w 0x1bd43de802304b6 0x5c43cf40238316 0x1f5c12d87ef0022 0x100a015c78b0eb6) (w 0xbfc0b381230386 0x218407085cf0196 0xd8c05b8099007e 0x61c05681810056))) (q (q (w 0x62438a809f00ee 0x15ca015c18b0dea 0x100c2c78129053a 0xac011841f058a) (w 0x2b40c081890e2a 0xc5419488608047 0x2182015c0eb019e 0x49c18a8027111a)) (q (w 0x1014201802b02ba 0x8c4058181013e 0x1bd2011c1890e2a 0x8e011802b8316) (w 0x1ae04a89af1111 0x26616f821d0875 0xcf400984490175 0x19c4088810f0772))))) (q (q (q (q (w 0x78c02586210bce 0x3ec0c484710552 0x4c09f80c8815b 0x4440bc884f0772) (w 0x6242f385d50ce2 0x14bc25f401381f6 0x92c138813f0892 0x17742ef861505ee)) (q (w 0x5405e83df01be 0x624088810f067e 0x89419240bb8506 0x4fc00c84490676) (w 0x19d40bc884f0772 0x2ec2f185e90bde 0x18d420d82ab0506 0x2b400986bb0c42))) (q (q (w 0x4e209818901f6 0x2ee3dd82b50e09 0xacc05ec2f70b91 0x2641aa80c10202) (w 0x7bc5e285a11096 0x128c27481411332 0x4429385250ad2 0x1b041d386d504b6)) (q (w 0x13642ea89b10bae 0xe94387850909c2 0x18438986f90e12 0x26638a87070896) (w 0x5ba060c18b0ddd 0x13da072c07505e2 0xc3c1a5404f809e 0x1f5c2ea81090746)))) (q (q (q (w 0xd1a0e1c44b0eb6 0x3d439c877f046e 0x424116892501f2 0x40a07ac5090baa) (w 0x102c25040f985f6 0x102c139410384e6 0x1754084830f034a 0x81405e41ef8a12)) (q (w 0x89620b855a817b 0x8944f780d3010d 0xb6c1028342844b 0x13842c986010c22) (w 0x1fe030817100fe 0x1c3403f89cb0e1d 0x4438081410d46 0x1c240308217049e))) (q (q (w 0x9c60a787070df2 0x2a7c15e82e503e5 0xb7c2c942a98bb2 0x1fe030817100fe) (w 0xb0e12a82c305fd 0x44380814100fd 0x9c415482df8e1e 0x2dc438386f90e12)) (q (w 0x3143864271829e 0x7cc38a870f0c5a 0xaf417287010ae2 0x9c437c870900c2) (w 0x440c480390dee 0x1c0422987148553 0xb0c15ec2d705da 0x1c1c0c082a9153e)))))) (q (q (q (q (q (w 0xe437b827116e2 0x29c02342a98312 0x20dc05980b70102 0x2de43808141044a) (w 0x6ec1748075049e 0x1c1c0c082710552 0x62437b8b710072 0x29e4508b78808f)) (q (w 0x1c1c12a82bd05fd 0x203c1eb85be8167 0xea400d857902e6 0xcd423c8477074a) (w 0x72425284950b06 0x13fc33f84d90d66 0x1c2c53a8a408037 0x91438387090036))) (q (q (w 0x7cc38782ff0022 0x1c4c0598a9f05ca 0x29c0c0803900c2 0x62437b8b71008e) (w 0x84c1b88a9c8167 0x13a403b806d11ce 0x21c24885b113de 0x18cc05387070e0a)) (q (w 0x6ee38082ed0022 0x2041e582030091 0x7d459180b50362 0x80e1d985be83eb) (w 0x124414684450692 0x20dc0fa82c7052e 0xbe428586930376 0xbb431987010282)))) (q (q (q (w 0x2dc401c87070302 0x2cc0c480470dee 0xa5c14683488377 0x2a7c2b281f48427) (w 0xd3c1d9891b0426 0x5044cc8bc505f2 0x2dc437b80a70e02 0x6ec38a844b0166)) (q (w 0x14244d880390e0e 0x29e0c480470302 0x29c38284790131 0x62401c81bb008e) (w 0x9ac225846a8133 0xbb438087150282 0x1fc00840a785ae 0x1c240f982de8167))) (q (q (w 0x1bdc053814f0df2 0x1c2405940a780c2 0x26437b814f0df2 0x62401c87070282) (w 0x112c2a3862e8167 0x1a8c38686610e2a 0x2cc387825b0022 0xabc0308b710282)) (q (w 0x11c3898099014e 0x15a40c480390e0e 0xbdc24585c88073 0x9ac0ff82050a6a) (w 0x192a023c439033a 0x10ac396409985f6 0x1740d840a78e66 0xc3c02440b3820e))))) (q (q (q (q (w 0x58c0af815a8313 0x2cc0928159025a 0x1f1c01f82c11302 0x56e0c0803904aa) (w 0xbfc0a4811d0169 0x384072800c816b 0xc5419080a081cb 0x10140b6807700da)) (q (w 0x48408a802d121e 0x3940a480b501d6 0x28617682ff0576 0x5b415d80750eb9) (w 0xba43ae40e585fe 0x414011415f85ca 0x2d20b1c90f00be 0x1d740b180750196))) (q (q (w 0x57c17f80e50576 0x60401c815b0142 0x32c02f80b481cb 0x2d9403a816d0d22) (w 0x112c5be82ff0576 0x56c0c0803901ca 0x484016405f888a 0xb603a81b302de)) (q (w 0x3b2072cb2702dd 0x202c09380f31026 0x39403b80a502ae 0xabc01689e501a6) (w 0x5140a182ff0576 0x24bc405890a814b 0x191c33b806715ae 0x664008807f0d46)))) (q (q (q (w 0x279455280d30c82 0xaec0a780610fd6 0x5140a181310072 0x3944c981b281cb) (w 0x1840a18145014a 0xbfc02f844502b6 0xdd2052c0390302 0x1fac18a84050642)) (q (w 0x3ac090811d022a 0x237403b807500da 0xe417f80a502da 0x183a052c4450302) (w 0x15cc439826b0ac2 0x4c42c940e58766 0x34c17a80e5087e 0xbb417282e913ca))) (q (q (w 0x111402f80a505ae 0x17e0ad803900c2 0x24ac5d184f300b5 0x21cc1b085430cee) (w 0x190413582c50022 0x22ca02dc0070332 0x2794069805b0d96 0xba451685cf02be)) (q (w 0xe416b82ed05ca 0x16e02f815b00c2 0x12f43078409138d 0x2794135854709b6) (w 0x16bc033859e814b 0x34c052875d08c6 0xabc0ad80611166 0x16c17f82bb058a))))))) (q (q (q (q (q (q (w 0xb2052c0390302 0xdc0c7831b148a 0x514018402d8366 0xe40528075005a) (w 0xb60c0805b05fe 0x38406a841d14d5 0xe402d802d020a 0x364185402d8302)) (q (w 0x3403a8bad016e 0x2c2018c10501c2 0x21ac03b8ab9121e 0x10140ae83e3062a) (w 0x275a01bc1490806 0xde01b880b0246 0xed40b080a10abd 0x3ac090811d0806))) (q (q (w 0xc442882c5006e 0xc403382ff0576 0x60401c82ff0576 0x89a018c02d02b6) (w 0x943a240378282 0x440bf80930ace 0x3cc01b857b0be2 0xde4f28141000e)) (q (w 0x1b0447280851161 0x2f14332865f0bae 0xd2202dc9e50282 0x107c4bb88b30d96) (w 0xdc02d83b30806 0x173c5be852d02be 0xbb417282e9145a 0x17c016803105ae)))) (q (q (q (w 0xb60ad803900c2 0x712018c10712fd 0x119c06b829f0c1a 0x202c06a80cb02ce) (w 0x10405480ab083e 0x3a408289810252 0x17e4178086806f 0x17c13d860d053d)) (q (w 0x107c20e814510d6 0x1b4094816702de 0xc401b81b500ba 0x19da018c2bb01d2) (w 0x5c40628595141a 0x27940a7806101a6 0x2c0cc8641169e 0x9da01bc007001a))) (q (q (w 0x1d7422581410406 0x25745b9405f86a2 0x1874459801b0c76 0x2d940a0807f00be) (w 0x343208199006e 0x27945b7800b000e 0x18401c814f0062 0x96c122815b0302)) (q (w 0x6e0168011049e 0x1fc02d83b304ed 0x6645b281410896 0x2dbc00380370c82) (w 0x173c296815f13ca 0xb5c17682e5145a 0x96c12780110036 0x53c030815b005a))))) (q (q (q (q (w 0xb60c38b408037 0xde405812300f1 0x6cc08c806f016d 0x136a02dc98b0806) (w 0xabc1a4854508f2 0x19b42778a9280bf 0x17e428805e80cf 0x2ba42a881010179)) (q (w 0x97c26d8063060e 0x15d420183490812 0x17c05c888d020a 0xabc10b806100ce) (w 0x60412782ff058a 0x138431185950072 0x18e582818c80bf 0x19e16882ef0299))) (q (q (w 0x26c402f83b300c6 0x1c5c03085950a12 0xbfc16287310e4e 0x60438f8011049e) (w 0x6c01c87c7005a 0x11d426d405f830e 0x258c09a85bf0a8a 0xecc16883c1029a)) (q (w 0x100c082805a80c7 0x59401b828900c6 0x1cc4157805f0e66 0x60412782ff058a) (w 0x6c01c87c7005a 0x3cc1554037830e 0x12e202dc1c900d6 0x157c296888d0796)))) (q (q (q (w 0x1694071852c80bf 0x752031ca39025e 0xa24179406b8992 0x2d42036c01b006e) (w 0x236c09a869d0d46 0x28e409780e307ce 0x144418b811016 0xb04036801105e6)) (q (w 0x6040168255007e 0xdc00d803900c2 0x9ac1b08010800b 0x61c5a887170e4e) (w 0x1492036c69d00c2 0xdc0028233049e 0x223446d813480df 0x150c2b9818300fe))) (q (q (w 0x1cb416288730022 0x2d4438b8727014e 0xbac00d8039030e 0x160378037000a) (w 0x140c0a580d30299 0x2d4416b82eb013e 0xf1443181f680df 0x1a7432b8131026a)) (q (w 0x4420e880b047a 0xbcc01f82c100c6 0x6045a8806f005a 0xdc16b801b0072) (w 0x73c21d4005800a 0x233c292802d89d2 0x1b201bc34905a2 0x149429381551522)))))) (q (q (q (q (q (w 0xa3c04f8873006e 0x6e416b829b0532 0x96c17f82e70036 0x140c080390576) (w 0x233c1df83f4806f 0xb404f403f888a 0xdc20c803f0a4a 0xb5c173829b0532)) (q (w 0x6c0c0825b05fe 0xb601c80050576 0x140c168814b0299 0x61c5a880a70692) (w 0xa3c43982d7013e 0xbfc01bc2e70536 0x1415d801b0302 0xda01fc02d0072))) (q (q (w 0xb401c80050576 0xecc03340378036 0x14244d8832300c7 0x61c0168873014e) (w 0x6c01c80050576 0x26c4031827680cf 0x18e0c380a70a12 0x4c409a889b0629)) (q (w 0x9ac03f80410c1e 0x107c3a682d5025e 0x1514149829d00c6 0xb40f3806100ce) (w 0x1c9c38b8b510022 0x1415d801b030e 0x1c8a020c1810072 0x29741d287291776)))) (q (q (q (w 0x202c39884d90d42 0x8d41c3887309d2 0xa2427882d9037a 0xaec0c380370082) (w 0x79c1228039000a 0x1601f801b005a 0x71c2e483190311 0x90410281ff0382)) (q (w 0x6e2708611047e 0x62c37486d90dc2 0x6d2016c27d00c2 0x4a4532810500ba) (w 0x230201bc0e90576 0x273c01b8971114e 0x6e400880e90102 0x914008802d0576))) (q (q (w 0x1436b82e505fe 0xb60c080390576 0x41c3f5803b000d 0x41402e800e806f) (w 0xee00286d70072 0xb0409281f105fd 0x1b2454d88de807f 0x36401f800d00f6)) (q (w 0x164595803b001e 0xe40c0816b02de 0x3601680050dae 0xafc1c585291735) (w 0xd242c98b5a807f 0x5a409880d901ae 0x107c4058977007e 0x26c16081f10252))))) (q (q (q (q (w 0xb5c03080090b9e 0xdc528803b05da 0x1436b800d05d2 0x260c08039005a) (w 0x1bd437385930295 0x4c4281818b0dc2 0x4a4405807302d2 0x184004800f04f2)) (q (w 0xdc01d82ed05ae 0x1436b800d05d2 0x260c08039005a 0xec00482f50249) (w 0x60400682e9006e 0xb400286d70072 0x5140a1800e8013 0xafc48a400d8dae))) (q (q (w 0x494021800d0596 0xdc01d82f51182 0x1b5c01c818105d2 0xfe004802d000a) (w 0xf401388a90629 0xdc03d880b024e 0x5ac0b7800d020e 0xe40c08009007e)) (q (w 0x2601680050dae 0x3620e81071401 0x49c01ec3450809 0x291420e800d0076) (w 0x1436b80390302 0x107401e403f8012 0x138c04b85da807b 0x209c04088070136)))) (q (q (q (w 0x138430888c50736 0x284c008838714c6 0xb040f881290822 0x604528803d008a) (w 0xec00480050072 0x107450988d2807b 0x49c405838902ce 0x49417a86d70012)) (q (w 0xe4002803b007a 0xe9409b40418302 0x10404384db0b3a 0x1024157803f0a52) (w 0x13941c3841d10d6 0x24093880b058a 0xec01e81250dae 0x10601c80050302))) (q (q (w 0xb0402085251501 0x202c1c38125058a 0xec0c0803d024e 0x49417c80090072) (w 0xe40c0803b007a 0x8bc5958166807b 0xb401b82e9007e 0xf400286d70302)) (q (w 0x202c20240418072 0x10e083832d11aa 0xe401e8009118a 0x21c2a3862f000a) (w 0xabc16284e50086 0x21ac011804105fe 0x41c01b800d05d2 0x111401f803d0006)))))))) (q (q (q (q (q (q (q (w 0x1b5c01c81810012 0x174a001c02d000a 0x2612b82510316 0x1e003800b001d) (w 0x2426c86b306e5 0x157a005c02d000a 0xe400180e104ea 0x15dc01680050dae)) (q (w 0x2c006c5470b2a 0x13a44dd84328017 0x3423d846908ea 0xb5c26c86b30d82) (w 0x2400582af05fe 0x2e0c08005005a 0x59417f82c1000d 0x2436b818105da))) (q (q (w 0xbfc1748006801b 0x2c27282c500fa 0x604004800d0056 0xe400180e1005a) (w 0x282a004c0050dae 0x107c52b82c50166 0x10140138a508017 0x174038400d825a)) (q (w 0x295c0058007001a 0xb40c0841f058a 0x1b5c01c800301c2 0x41c01d400b800a) (w 0x2c5415b40238072 0xee1b28914806f 0x56401d83b500bd 0xc5402281f105fe)))) (q (q (q (w 0xb42018405068a 0x4b42ca800b01d6 0x38400781810046 0x1436b80390006) (w 0xec01384048077 0x8c01c8181025a 0x154416d828a804f 0x176c1af82308077)) (q (w 0x6fc01a849f013a 0x1dd427086110482 0x231201ac011048a 0x202c0118035065a) (w 0x9c20e84d1023e 0x60417f800b0012 0xc070800705d2 0xe400286d7005a))) (q (q (w 0xf61b38230806b 0x18401e818b04b1 0xd400780110b2a 0x60400382e905fe) (w 0x1b5c00180e1005a 0xe4013880b0012 0x9a43704007800a 0x62c0ba81730692)) (q (w 0x3e04089cf1346 0x6c18f82b10075 0x67412084ff0dc2 0xec42708611047e) (w 0x1acc2c080c1001e 0x1024272824509b2 0x10cc2a3855e801f 0x6ba00dc5950946))))) (q (q (q (q (w 0x7f43a04035860a 0x6c0fd81bf0486 0x138412c86b30c22 0x3c0db818b09b2) (w 0x3ac2ba80e104ea 0x47c030802d0b2a 0x2c27280270812 0x1436b800301ba)) (q (w 0x2401c80070022 0x229c43f806a8037 0x3c00d8081139e 0x37403082750022) (w 0x15d4011800901c2 0x165436b80eb0016 0x9c08f8005005a 0x1e00380030072))) (q (q (w 0x16c462818b108d 0x138427f86230cfe 0x18420280c109ca 0x48415780230016) (w 0xc00380110012 0x202a001c0050072 0x1e23782d113ea 0x17b41c181d90dd5)) (q (w 0xada007c4091016 0x3c20183b308ee 0x151428489b1000e 0x2c27285b10b5e) (w 0x1ba437081710046 0x62c36c80090182 0xbb40088061029e 0x14001802b0dae)))) (q (q (q (w 0xc843fe400b8072 0xdb44358087031e 0x1b6437081710016 0x304008818b0dd2) (w 0x53c00480030056 0xe403080050dae 0x1620f82948007 0x100c18a80d9165d)) (q (w 0x2608280e1111a 0x2e20289a3080d 0x1e5a007c5510069 0x26c419883d3178a) (w 0x14244bd833906fe 0x42c00187cf0906 0x1fa406987c300d2 0x151420f85770ade))) (q (q (w 0x16fa00dc2c510e6 0x1caa011c515138e 0x4144ac867700ba 0x100c013c98b01e6) (w 0x1e5c135860f0766 0x151400d85090baa 0xc20f82c510e6 0x17433b401b8f06)) (q (w 0xae201898b020a 0x4412d846316a9 0xbb417f86890b5e 0x183c3f48545005b) (w 0x64c01583b31186 0x140c45c84e1106a 0xd63c1879704d6 0x17243048ae90419)))))) (q (q (q (q (q (w 0x13416e830f0442 0x3fc3008593030a 0x2d8c43381330202 0x16c579403984d6) (w 0x5943f1801115d2 0x2a843f4854b042e 0xaec461860f0a72 0xd41d982af0582)) (q (w 0x9ac01c872b0056 0xc3e7874f0f2e 0x175c31188350f06 0x22e400d87e709c2) (w 0xae27f867f0a06 0x40410a864f06b5 0x69409c813d03a6 0x1ed41158093045a))) (q (q (w 0x1f3c3a7801114ea 0xddc20487830006 0x1e5c246802b1016 0xfdc4fa8b46806b) (w 0x13a42a3839712f6 0x1b1448387e90a62 0x1074405801b0fce 0xc2201dc0350056)) (q (w 0x8ac395825b0262 0x111400880390dda 0x20d431185d7074e 0xec3da84e10942) (w 0xc3e7874f0f2e 0x102400d87e70f06 0x1caa01dc02b1016 0x65c3cb802d0072)))) (q (q (q (w 0x175c1d887e90dda 0x151c15788350c46 0x17b404a84e10a8a 0xd43ec803b0fc6) (w 0x1e0c00187cf0e9e 0xac204801b0fce 0x12840698b468057 0xd6015802d8006)) (q (w 0x1f1c22682ed0e55 0x2a840698b550f86 0x12842ea844509e2 0xd40b280110a12) (w 0x2d201ac02b0006 0x1cac040844505da 0xf2c00b85f9178a 0x1f0c0cb825b0766))) (q (q (w 0x1e5c0698b5508da 0x4400187cf0e9e 0x14242ea89b10056 0x8a01cc0350812) (w 0x34c3e18b470282 0xd420480390f2e 0x8201cc02b0006 0x9cc2ff8481074a)) (q (w 0xb41d4840f0816 0x94c3f187e70f9e 0x863ec84ff0cfe 0xcac20484730045) (w 0x1f0c0a080210b2a 0xe43f1879701a6 0x1f9c00187cf0fb2 0x7ba010c02b0036))))) (q (q (q (q (w 0x1f0a016c5a70742 0x202c040835d1086 0x1ed4170887f104e 0x1e5c0108003074a) (w 0x11ba01cc5090baa 0xb43e182d1004e 0x102420782e10f6a 0x175401c87e3006a)) (q (w 0xc3e7874f0a12 0xac00d87e70f06 0x4200dc7970042 0x2441814021845a) (w 0xc0738796804f 0x1f0c3c1801b0e1a 0xabc18b82908057 0x3cc01282ab07fe))) (q (q (w 0x9ac07d82ac804b 0x1384311879701a6 0x29d43ec81c90056 0x4400d870d0f06) (w 0xe9419989528057 0x3f407b810d046e 0x23413589a1055a 0x1d3c3ec80d30392)) (q (w 0x1c343c180030f9e 0x1e5c3da85770036 0x138431184d90cd6 0x2c22016c0110056) (w 0xac3da802d096e 0xb407a87c2805b 0x1c34001802b0f6a 0x842015c0110036)))) (q (q (q (w 0x4c056814104d6 0xc3e7874f01f6 0x1f9c2098783056a 0x4e00d870d0056) (w 0xcec1be85990471 0x18d420d83b907b6 0x17bc0a388090cd6 0x16240bc831f0be6)) (q (w 0x3ec20982b503c6 0x1f9c2098630805b 0x6c38687830056 0x43c26c85e2806b) (w 0x23c18c85dd01be 0xad400880030e9e 0x3ec01587e70826 0x4e400d870d0f06))) (q (q (w 0xee400a80c88073 0x174433581110556 0xad42f985ef0bca 0x153c01c40158826) (w 0x5f43f480350aa2 0x4c016813d002a 0x1f3c01587e70022 0x1c343c180fb0e9e)) (q (w 0x237201ac0030036 0x2ebc231845b01de 0x54133803505da 0x1d3c0168131027a) (w 0x1f9c00880030f9e 0x4c3e1872b0056 0x6c386878301f6 0x30c2c840138f2e))))))) (q (q (q (q (q (q (w 0x177c0ff80df097a 0x8e4125800f0b32 0xcf41be83db03ca 0x4441dc86350836) (w 0x178c33586b3021e 0x109c26c8413056a 0x4400187cf0e9e 0x6c386802b0fce)) (q (w 0x3e009827d0f06 0x1c3400185ef0b75 0x3c3e187830036 0xcfc34d81a2802b) (w 0x1f4c1dc86350836 0x178c33586b30222 0x1f3c00787c3002a 0x104c3c182b50006))) (q (q (w 0x6c386802b0fce 0x3ec3cb801304fa 0x3e00d870d0f06 0x6c38680fb0f05) (w 0x155414184bc8027 0x168419d825d0d5e 0x1f9c0098413056a 0x1e0c00d870d0056)) (q (w 0x115c22a84510f9e 0x1f9c2098631001e 0x1e0c00d870d0056 0xac3f384130942) (w 0x56001801b0e1a 0x1c34015811b0fcd 0x2392016c0030036 0x2174087815102a6)))) (q (q (q (w 0x2a4c310861b0bce 0x4c00a802d0f2e 0x1f9c15a8413001e 0x1e0c00d870d0056) (w 0x4ec28a400f8006 0x144029860a8027 0x6e2418714802b 0xb60e882210c0d)) (q (w 0xbec045813d0091 0xab415981d10c0a 0x1384311826b1526 0x6740cd8242806b) (w 0xee11b867a8073 0x5c3be403d8902 0x1dfc39c87770e3a 0x1ddc1d181ee807f))) (q (q (w 0x1061d087930f3a 0x8a422581c30f15 0x14242ea817b0a2a 0xbe079802e8087) (w 0x116137830d0c2d 0xe6a024c281017e 0xf9c0a4405392da 0x100c28b8009076a)) (q (w 0x102c19940098322 0x1661d083a30546 0x1454222813101a1 0x195c008405b8942) (w 0x17e080817c80bb 0x9e24480270a29 0x9c08080ff046d 0xc643df85c8804f))))) (q (q (q (q (w 0x22c0bd40618282 0x26c40a0804280c7 0x29dc21f40438a12 0x16d423484450592) (w 0x15aa033c1310a8e 0x220418a406981e6 0x2ecc1908bb080d7 0x7e418a406d898e)) (q (w 0x2c518832109aa 0x19cc035406d80da 0x1e0407d88310e16 0x1024011406f81e6) (w 0x12011c44b0906 0x24402f4005810e 0x1401187bc80bf 0x120c566893a800b))) (q (q (w 0x432c80f10f3e 0x175421a810900be 0x1ddc3cb850906a6 0xc52000c73d0f1e) (w 0x28a40898a5911fa 0x1ce1a7862a80e3 0x175403acb8d0021 0x66c01640778a12)) (q (w 0x25445a1402d83b6 0x17d40f489e5049e 0x19d441a807480f3 0x1b8403c84090fa6) (w 0x1e7c3c8878f074e 0x1b8203ac0870446 0x1c041d3841f00f2 0x1d63c7807501f6)))) (q (q (q (w 0x4ac4398b790199 0x2d941d38037058a 0x10041d984ed102a 0x26c42fa81e90806) (w 0xde0798a4d0a12 0x102420f801b1029 0x1ef42258bc48037 0x100c01b83b30f5e)) (q (w 0xbc07d802b0036 0x14244d8807701e6 0xae043822300ea 0x164013830300c5) (w 0x1f243a387bf0f96 0x175426c866b0086 0x1f1c05040278a12 0x1b9c12282ed032a))) (q (q (w 0x2c0442288fb102a 0xe9c01380110126 0x1754080802f001e 0x9e27086110a12) (w 0x44541830d158d 0x1ef417685b109d2 0x5c2fc80230e46 0x1ec43a188e30f6a)) (q (w 0xac24680270f5e 0x23a407f802f010e 0x1e3a013c0770a06 0x9c39e87910082) (w 0x7b2013c02b00ee 0x9c015c77b13d6 0x1c540a08022804f 0x15142c782c5102a)))))) (q (q (q (q (q (w 0x6c20183b30a6e 0x6e07984ff1146 0x14242ea8b010021 0x6c0d38a09006f) (w 0x32021c26b01f6 0xb5c43581930012 0xb1420f88570e46 0x238c38280170b26)) (q (w 0x10c3d787b10e86 0x3cc07d8a4d0036 0x26013826b00ee 0x100409580cf0399) (w 0x293416281e90806 0x3ec0d287010812 0x1e443c7802101e6 0x9c00487930e7a))) (q (q (w 0x1d1c00c80348013 0xab45b488e30272 0x122428a85a7171a 0x13fc2e885090baa) (w 0x1a8c00e400d84d6 0xb8c0d582b115ea 0x1eec3d880170046 0x88431b8605006e)) (q (w 0x86c026830f05f6 0x17e43008593033a 0x228c2e8848d0282 0x40407f826b09fe) (w 0x15241d284b0803b 0xc0c34682a30816 0xe8c008822b0742 0x1f243a387bf0f5e)))) (q (q (q (w 0x12340068101003a 0x2401384d90d66 0xbdc1a58102801b 0x17c08480410026) (w 0x1e443c783a30742 0x343c9873d0f3a 0xac28485d50012 0x87c1d2824c8013)) (q (w 0x15b445d88450382 0x194430981d306b6 0xe841818319027a 0x4404980390456) (w 0x13841d38611001b 0x3fc213848d04d6 0x128c05740138202 0x2d0c0288a250486))) (q (q (w 0x1e4c02c8547046e 0x21bc50f401d8e7a 0x9e18b83270c56 0x202c5a1886f0a1d) (w 0x1e7c0138405083a 0x2d841158131003a 0x195430886e10022 0x13841d3866b0d66)) (q (w 0x40407f84d90a12 0x4c380879d01e6 0x2552009c0fb0012 0x762018405077e) (w 0xea009c0130041 0xc1c29a847f040a 0x1ec43de813706c2 0x13fc451826b0e86))))) (q (q (q (q (w 0x7fc1868af4804f 0x1754300817b0d46 0x174457488a30a12 0xe4a015c26b09fe) (w 0x64c23185af1666 0x4c44ef87ab05da 0x1c1400880270056 0x123407f810101f6)) (q (w 0x1e3c3d887bb0012 0x2a9a015c0130e86 0xbb423187c71666 0x85c0e88027139e) (w 0xbec0c985c90c0a 0xac405d801905ee 0x4c409c89df0566 0x145425e82ad0096))) (q (q (w 0x13fc2e8802b0912 0x1ec43c7874304d6 0x2424680130f76 0x15ac09881ec8027) (w 0x9e07980130012 0x2db42d882d700b9 0x2cd42508007088a 0x9c3c787b50e0a)) (q (w 0x101c0988409065e 0x3ec168856b08de 0x2400980f3005e 0x16f2013c021000f) (w 0x344488840908ba 0x4c44ef82d100b6 0x4c00380270a2a 0x278420140078012)))) (q (q (q (w 0x4e162841f10e6 0x109c246826b0019 0x175402f84e10c22 0x2d0a006c3a70a12) (w 0x1c04162841f163a 0x2407f80fb001a 0xb4156400d800e 0x9e1358a930272)) (q (w 0x1c12006c00d0041 0x9ac07980fb0026 0x6a455340138f1e 0xb3c16b82ff0586) (w 0x273c11d8b79032a 0x277c1578019004e 0x145454982ad0096 0x1e3c13580130912))) (q (q (w 0x174445185d7001a 0x1c24684ff09c2 0x3ec0f58704800f 0x1c069400d81e6) (w 0x248438e40078012 0x1c6c11588670262 0xf2439d83650022 0x1dec200801d0806)) (q (w 0x3cc28485d500ca 0x8400387770012 0x2406980070ef6 0x107c52b400794ea) (w 0x1e00180068013 0x1e1428f8ad30f15 0x1f8200cca2f0f06 0x66c0e487cd06c2))))))))) (q (q (q (q (q (q (q (w 0x6413586a315da 0x184427f85d1040e 0x118c4fe401989c2 0x2efc1a28398803b) (w 0x219c437845f0102 0x1b7c00e871d022e 0x137434f84e9069e 0x1e04517878509ee)) (q (w 0x184428485d5040e 0x6428188e909c2 0x1432010c055000e 0x118c00e86eb1642) (w 0x72443187290d3e 0x2bb40988133085e 0x81c010826b0d46 0x138430884ff0ba2))) (q (q (w 0xda2010c0070032 0x219c07980810c32 0x7438e811716c6 0x13dc26e84e9069e) (w 0x17541038781145e 0x6428188e90a12 0x9e0078055000e 0x1ca434f81950dd5)) (q (w 0x2bb4099842f0392 0x84013826b0d46 0x13fc2e8800f040e 0x8600384e10c22) (w 0x219c274801d0e39 0x81c3c0871b09ee 0x2bb40e489da804f 0x84013826b0d46)))) (q (q (q (w 0x174428485d5040e 0x64270861109fe 0x18e2010c007001e 0x2fc13282e30442) (w 0x195c10e808f0112 0x13dc0a785a7132a 0xfc3be89eb0682 0x175c10387810e72)) (q (w 0x9e003800309c2 0x1a8c4ca88ab15d9 0xc010802704d6 0x18442eb80190b2a) (w 0x1c27f84e10ba2 0x1f8200cc00f040e 0x1102010c7cd018a 0x76231801d1066))) (q (q (w 0x9e12482470625 0xae008801901a5 0x169c1ee80490cad 0x27ac3be87390682) (w 0xac0088019001e 0x1d1c3df80c4805b 0xbe0a089571262 0x9c24384850925)) (q (w 0x67c27f867f0042 0x1f12010c2070afe 0x22401087ef0046 0xf740bd8101054a) (w 0x14242ea802f0a2a 0x2bb404780268043 0x28f40e485b70f7e 0x20440a0813d12ae))))) (q (q (q (q (w 0x184427f85d1040e 0x784189402f89c2 0x53c01483d9090e 0x1abc1d9821f05c6) (w 0x36c13b857f0c72 0xa941508089061a 0x4040cf825f04c2 0xf7432b817b01fe)) (q (w 0x842ca802f0a2a 0x142435985d51362 0x81c003802d09b2 0xac0088019001e) (w 0xf5c1dd40198006 0x1f82010c5390a6a 0x6a014c7c10046 0x1c3a00dc26b01f6))) (q (q (w 0x18ac1d283170c7e 0xe84181865106b6 0x40407d80130072 0x142432a80f302ee) (w 0x138430884ff1146 0x2aa4156402b827a 0xac43fc402d845a 0x26840ff81df0872)) (q (w 0x11fc0e485b70b06 0xac33d865b0042 0x4e40bb80390606 0x184445184d3027a) (w 0xb4080842709c2 0x1744135801914e6 0xae003801109fe 0x2ba455381a90f75)))) (q (q (q (w 0xa1417f85c9049e 0x26840cb87c7055e 0x22416b81ff061e 0x1ec455487050dca) (w 0x5ec2c986010e86 0x3ec015822b157e 0x4400c8a73005a 0x13fc2e885090baa)) (q (w 0x12ba015c26b000e 0x160c12282ff05da 0x20540fe82af032e 0x2bb44d086e702ee) (w 0x4d4455820b055a 0x440a0881112ae 0x138430884ff0ba2 0x2a017c26b000e))) (q (q (w 0x75c56a84cd0bfa 0x15dc15c801b0026 0x3ec07980070032 0x2bac3dd4035855e) (w 0xd645a540378f62 0x1f543e483a9002e 0x2ba4023403b8fda 0x193c14280350076)) (q (w 0x8544d086250c6e 0x7f40ff823b05ee 0x4040408089033a 0x5ec2c9860101fe) (w 0xac017822b0a2a 0x4400c84d304d6 0x174428489b10baa 0x20e2015c4ff1146)))))) (q (q (q (q (q (w 0x1edc013c2cd004e 0x232c01687b30f62 0x12241168081011e 0x1744098813d00d2) (w 0xbe270861109fe 0x20844cd880b0e09 0xb4420484a1088a 0x145407980fb08de)) (q (w 0x22017c02f0456 0xac42498b690946 0x19ec15380610902 0xc0c16681ff0492) (w 0x40440a85b70b06 0x13fc33f85d102ee 0x1d1c00388ab1022 0x23c01340358282))) (q (q (w 0x1efc01a8489055a 0x4f440889571156 0x184427f85d10282 0x1c12013c00709c2) (w 0xf2002c7af000a 0x12943dd40358342 0x1edc55480050926 0x8ac27f867f0f66)) (q (w 0x2c0e489448077 0xd401d806f007b 0x40407d80810112 0x14540bd80f301fe) (w 0x134c015802f004e 0x14242ea80110032 0x9e00384ff0cfe 0xae4f58a730e69)))) (q (q (q (w 0x100c4d985731231 0x8da017c3110e9a 0xeb415185eb086a 0x1df42c6806b07a2) (w 0x23c044883114e6 0x8ac0bd877b0102 0x134c28485d50056 0x1e1439c877f0022)) (q (w 0xee06989ea8057 0x20c4176863300d5 0x8c3bd80810f16 0x44115803f0bf2) (w 0x6201fc0d30efa 0x6600180270056 0x22541b0801d0fc1 0x66c45581c90f9a))) (q (q (w 0x9ac098814115da 0x13fc2e882070d46 0x140c47484e10c22 0x16dc3e04027800e) (w 0xae098817700d2 0x50401580d3129d 0x1c28485d5040e 0x2b9a021c011004e)) (q (w 0x15fc0058245062e 0x1bac37280f30102 0x2afc28a817b054a 0x81c02183dd0456) (w 0x13fc33f85090baa 0x238a021c011000e 0x14242ea8b1301a6 0x81c01381410056))))) (q (q (q (q (w 0x13a43424047800e 0x50401580470a4a 0x96c0138007040e 0x5c01182e2808f) (w 0x125418b800a802f 0x78400b87c10f5e 0x18dc10f824d035a 0xc3c2bf80d30c26)) (q (w 0xa9407980810112 0x14540bd819f04c2 0x11c1ee822b0cae 0x19fc01380430146) (w 0x144c28484ff0baa 0x5e0088207000e 0x22ec3b08a271259 0xd3407c40278022))) (q (q (w 0xd5c3c5822d0666 0xc0c38e8651003a 0x50409e813913d6 0x1ce43bf81310266) (w 0x13dc1bd84d90cd6 0x140c47482070f02 0x283c063401d800e 0x184401381cb003a)) (q (w 0x138430584e90cfe 0x81c51784f709fe 0x1c00b87810022 0x7400b803a803b) (w 0xa04022817a804f 0x195c28a85d5017e 0x74013850907ba 0x3c00880170e72)))) (q (q (q (w 0xf54250400f8032 0xa1c30783bb07a6 0x26840ff81df035e 0x11fc0e485b70b06) (w 0x19ec32d8021090a 0x5dc01c83030442 0x4f40a0826b0202 0x13fc45185d10272)) (q (w 0x22aa00bc4e10c22 0x4401682ad14e6 0x50427f85d1002e 0x5e135801109a6) (w 0x6c4518a730025 0xf8400b822b09fe 0x1c00c800f0022 0x125438884968027))) (q (q (w 0x29cc0058029062e 0x8ec4d08285006e 0x7fc0bd830f0102 0x174433f819d040a) (w 0x13fc30085930baa 0x44115826b0a12 0x4c08080ff01e6 0x3c00b801907c2)) (q (w 0x3c00b8515000e 0xac425a4013800e 0x19fc15389f9035e 0x7fc34384ff0ba2) (w 0xc3c1108035059a 0x1d1c3e087bf0056 0x50409e80691156 0x5e08080ff0262))))))) (q (q (q (q (q (q (w 0x8ac014803d0009 0x5ec04084ff0cfe 0x2962002c5090baa 0x14237800d1462) (w 0x8ac07d80f3034e 0x17540bd8089006a 0x40400880070a12 0x1282002c4d301fe)) (q (w 0x10140058409130a 0xa40e48497062e 0x20427f867f0456 0x3628485d502f6) (w 0x13ec0368a0f139d 0xd400280d3001a 0x17540bd80810112 0x3fc07984d30a12))) (q (q (w 0x1600880070202 0x134c2898007002e 0x289c249400d8022 0x34c40888ab0dce) (w 0x19fc0478083006a 0x134c00384ff0912 0x440a0813d0272 0x640078013001a)) (q (w 0x64009800d0a2a 0x1cc26f400d801e 0x19c18184e9003e 0x1c43c4401380b2) (w 0x29cc3bd822d0026 0x1ce43bf813113d6 0x1e2c26c86c10cd6 0x228c284865507c2)))) (q (q (q (w 0x1df2009c01109fe 0x1dec0408a7300a6 0x26c4009822b02f6 0xf84284878b0baa) (w 0x3401d80138022 0x5e00780070032 0x640068013007d 0xc00b800f000e)) (q (w 0x3fc04c831c801b 0x774027400f8202 0x9b413182088027 0x174424482ad011e) (w 0x24380401789fe 0x1e74009801701f6 0x1a3c34b84a3094e 0x1e5c39e87930d32))) (q (q (w 0x1ddc0e484ff0cfe 0x1252004c0070f2a 0x160c1d6851b001e 0x19fc39e8177027e) (w 0x1e443ca81c909fe 0x24003877701a6 0x88c3ce4013801a 0x1ac18b83811112)) (q (w 0x2043cf800b0736 0xe3c009817b0046 0x34c33987911686 0x175407980fb0e02) (w 0x72427f867f0a12 0x243bb80070f2a 0x2e00687990022 0x224009c27f0649))))) (q (q (q (q (w 0x122415682ab011e 0x2400580178a2a 0x1ddc3ca80110392 0x1e6400384ff0ba2) (w 0x1252004c003001a 0xc542518383104a 0x2e2b185270a4a 0x1cf43c780010081)) (q (w 0x176a000c0d30f22 0x1844122825b16d6 0x2a00cc00709c2 0x438080d30ce6) (w 0x13fc33f80f301f6 0x1c3ca87770392 0x5c00680090032 0x17443bb87950392))) (q (q (w 0x6003800d09fe 0x42005c0130555 0x5406340018002 0x1cf41c78a25001e) (w 0xcdc2518a2b0f2e 0x1e543bb81c90d1e 0x1c27f867f0d32 0x784309887c801f)) (q (w 0x16dc2c182010066 0x1a64007878f16c2 0x19fc3cb87950e7a 0x4004851309fe) (w 0x440068777000e 0x128c51286e0801f 0x4400386990106 0x19fc000800f0912)))) (q (q (q (w 0xc004800d09fe 0xc5c20f82d28003 0x1cfa004c4070806 0xf2c5a1899d106e) (w 0x72410586e10012 0x13fc33f87990f2a 0x3cc3bb80fb0e02 0x1c00680010022)) (q (w 0x23c00582ac8013 0x2e008804b0392 0x174400485150912 0x1ddc003879509fe) (w 0xc041074009801a 0x160c3c880510432 0x4c40bb80690b6e 0x1cf40808011000a))) (q (q (w 0x343bb80070f2a 0x16004800109a6 0x145424485d10015 0x1ddc003879509fe) (w 0x160018005001a 0x14410c8221041d 0x4040bb85b70b06 0xeb4139400981fe)) (q (w 0x1ac3c883d10b1a 0x2d84418830f14e6 0x240bd80810112 0x134c3ca873d0f26) (w 0x14242ea87990002 0x440068777000e 0x3e012802e8017 0x1f1c17f803113c9)))))) (q (q (q (w 0x654313851105da 0x2964007401396f2 0x1c0415a879d00d6 0xaac41882af0026) (w 0x161c00881c900ae 0x43bb87951196 0x174428485d5000a 0x122404084ff0cfe)) (q (w 0x2d0c003800d0016 0x2242002c003001a 0x5ec2c6895f0112 0xf8400487910f3e) (w 0x1cf41c7801114e6 0x1400084d30f2a 0x1c28489b10baa 0x343bb80ff0202))) (q (q (w 0x44004822a8017 0x1e5439e800b0f1e 0x134c0068777000e 0xbf451240018002) (w 0x7245b080830dc2 0x424480810022 0x1c3ca84ff0cfe 0xc002800d0eee)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h32 h40 h48 h55 h59 h61 h95 h96 h97 h107 h112 h113 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2202700 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1027,(R (R u107 Z2218 107) u111 111),Z3496⟩,⟨Z300,(R u18 Z1293 18),Z2512,Z3789⟩,⟨(R u15 Z529 15),(R u34 (R u1 Z1663 1) 34),Z2787,(R Z3924 u93 93)⟩,⟨Z777,(R u98 Z1936 98),(R Z3094 u59 59),(R Z4044 u91 91)⟩⟩,⟨⟨(R u1 Z104 1),(R u18 Z1089 18),Z2265,Z3578⟩,⟨(R (R Z352 u79 79) u87 87),Z1344,(R (R (R Z2646 u113 113) u119 119) u123 123),Z3826⟩,⟨Z607,(R u107 Z1777 107),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3947⟩,⟨(R u18 (R u1 Z840 1) 18),(R u48 (R u40 Z2013 40) 48),(R Z3201 u61 61),Z4079⟩⟩,⟨⟨Z185,(R (R Z1154 u31 31) u55 55),(R (R Z2326 u111 111) u125 125),Z3633⟩,⟨(R u1 Z421 1),(R u96 Z1437 96),Z2690,Z3873⟩,⟨(R u15 Z634 15),(R u98 Z1827 98),(R (R Z2961 u123 123) u125 125),Z3991⟩,⟨Z922,(R u107 Z2093 107),Z3317,Z4127⟩⟩,⟨⟨(R u65 Z232 65),Z1236,Z2364,Z3735⟩,⟨Z486,Z1510,(R (R (R Z2748 u113 113) u119 119) u125 125),(R Z3902 u93 93)⟩,⟨Z715,Z1882,Z2998,(R (R Z4018 u87 87) u93 93)⟩,⟨(R u18 Z983 18),(R u98 Z2145 98),Z3424,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1039,Z2223,Z3524⟩,⟨(R u15 Z314 15),(R u18 Z1306 18),(R u34 (R u18 Z2560 18) 34),Z3794⟩,⟨(R (R Z559 u79 79) u91 91),(R u34 Z1720 34),Z2795,Z3932⟩,⟨(R u48 (R u15 Z784 15) 48),(R u98 Z1949 98),Z3117,(R Z4048 u91 91)⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1108 82),Z2281,Z3586⟩,⟨Z385,(R (R Z1364 u31 31) u59 59),Z2655,Z3837⟩,⟨Z614,(R u107 Z1781 107),(R (R Z2911 u104 104) u128 128),Z3955⟩,⟨(R u18 Z890 18),(R u48 (R u40 Z2025 40) 48),Z3223,Z4095⟩⟩,⟨⟨Z194,Z1189,(R u48 Z2331 48),Z3641⟩,⟨(R u65 Z434 65),Z1453,(R Z2694 u114 114),Z3881⟩,⟨(R (R Z667 u79 79) u93 93),(R u98 Z1840 98),Z2968,Z3998⟩,⟨Z935,(R u107 Z2103 107),Z3323,Z4131⟩⟩,⟨⟨(R u65 Z239 65),Z1247,(R Z2376 u112 112),Z3756⟩,⟨Z497,(R u96 Z1540 96),Z2753,Z3910⟩,⟨Z719,Z1892,Z3007,(R Z4026 u87 87)⟩,⟨(R u82 Z998 82),(R u98 Z2154 98),Z3439,Z4161⟩⟩⟩,⟨⟨⟨Z88,Z1059,(R u48 Z2241 48),Z3543⟩,⟨(R u15 Z318 15),(R u82 Z1322 82),(R (R Z2615 u55 55) u59 59),Z3805⟩,⟨Z590,(R u98 Z1736 98),(R Z2805 u114 114),Z3937⟩,⟨Z814,(R u40 Z1959 40),(R (R Z3122 u123 123) u128 128),(R Z4055 u93 93)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1115 82),(R (R Z2299 u47 47) u61 61),Z3594⟩,⟨(R Z402 u104 104),Z1398,Z2670,Z3854⟩,⟨Z618,(R Z1795 u97 97),Z2932,Z3959⟩,⟨(R u82 Z901 82),(R u48 (R u40 Z2031 40) 48),(R (R Z3227 u125 125) u128 128),Z4106⟩⟩,⟨⟨(R u1 Z211 1),(R u96 Z1223 96),(R u48 Z2342 48),Z3670⟩,⟨(R u65 Z443 65),(R (R Z1470 u31 31) u61 61),(R Z2699 u114 114),Z3885⟩,⟨Z678,Z1855,Z2978,Z4008⟩,⟨Z940,Z2117,Z3333,Z4145⟩⟩,⟨⟨Z281,Z1260,(R Z2381 u112 112),Z3762⟩,⟨(R Z510 u66 66),Z1546,Z2763,Z3915⟩,⟨(R u15 Z725 15),(R Z1900 u97 97),(R Z3015 u114 114),(R Z4031 u87 87)⟩,⟨(R u82 Z1008 82),(R u98 Z2161 98),Z3462,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1077 18),(R u107 Z2253 107),Z3566⟩,⟨Z333,(R u82 Z1331 82),(R (R (R Z2641 u113 113) u119 119) u123 123),Z3810⟩,⟨Z599,Z1752,Z2872,Z3942⟩,⟨Z830,(R (R Z2006 u104 104) u111 111),Z3196,(R Z4061 u93 93)⟩⟩,⟨⟨Z174,Z1130,Z2309,Z3603⟩,⟨Z406,(R Z1420 u32 32),Z2679,Z3861⟩,⟨(R u15 Z630 15),(R u40 (R u34 Z1810 34) 40),(R (R Z2938 u59 59) u61 61),(R Z3983 u91 91)⟩,⟨(R u82 Z907 82),Z2083,(R u63 (R u48 Z3267 48) 63),Z4111⟩⟩,⟨⟨(R u65 Z225 65),Z1227,Z2354,Z3703⟩,⟨(R u65 Z450 65),Z1506,(R (R Z2722 u55 55) u61 61),Z3898⟩,⟨Z703,Z1875,Z2992,Z4014⟩,⟨(R u18 Z971 18),(R u34 Z2131 34),Z3341,Z4153⟩⟩,⟨⟨Z289,(R Z1286 u93 93),(R u48 (R u40 Z2453 40) 48),Z3773⟩,⟨(R u15 Z517 15),(R u96 (R u95 Z1637 95) 96),Z2779,Z3920⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u40 (R u34 Z1906 34) 40),Z3085,(R Z4036 u91 91)⟩,⟨(R u82 Z1012 82),(R u107 Z2200 107),Z3467,(R u82 Z1012 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1032,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3498⟩,⟨(R u15 Z308 15),(R u18 Z1297 18),Z2513,Z3791⟩,⟨(R Z536 u43 43),(R u34 (R u1 Z1666 1) 34),Z2788,Z3926⟩,⟨(R u15 Z778 15),(R u98 Z1937 98),(R Z3096 u59 59),(R Z4045 u91 91)⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z1094 18),Z2269,Z3579⟩,⟨Z353,Z1349,Z2647,Z3828⟩,⟨Z611,Z1778,(R (R Z2907 u119 119) u128 128),Z3949⟩,⟨(R u82 (R u65 Z859 65) 82),(R u48 (R u40 Z2016 40) 48),Z3220,Z4083⟩⟩,⟨⟨Z187,(R (R Z1155 u31 31) u55 55),(R (R Z2328 u111 111) u125 125),Z3635⟩,⟨(R u1 Z423 1),(R u96 Z1438 96),Z2691,Z3874⟩,⟨Z651,(R u98 Z1828 98),(R (R (R Z2964 u113 113) u123 123) u125 125),Z3993⟩,⟨Z924,(R u107 Z2094 107),Z3318,Z4128⟩⟩,⟨⟨(R u65 Z233 65),Z1239,Z2365,Z3739⟩,⟨Z489,(R Z1526 u32 32),(R (R Z2750 u119 119) u125 125),Z3904⟩,⟨Z716,Z1886,Z3001,(R Z4020 u87 87)⟩,⟨(R u18 Z985 18),(R u98 Z2148 98),Z3432,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1043,(R u48 Z2235 48),Z3538⟩,⟨(R u15 Z315 15),Z1311,(R u34 (R u18 Z2561 18) 34),Z3799⟩,⟨Z565,(R u34 Z1723 34),Z2799,Z3934⟩,⟨(R u48 (R u15 Z786 15) 48),(R u98 Z1950 98),(R (R Z3118 u123 123) u128 128),(R Z4049 u91 91)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1109 82),Z2285,Z3589⟩,⟨Z391,(R (R Z1366 u31 31) u59 59),Z2656,Z3841⟩,⟨Z615,(R u107 Z1789 107),Z2912,Z3956⟩,⟨(R u18 Z891 18),(R u48 (R u40 Z2026 40) 48),(R (R Z3224 u125 125) u128 128),Z4097⟩⟩,⟨⟨(R u1 Z205 1),Z1192,(R u48 Z2332 48),Z3644⟩,⟨(R u65 Z437 65),Z1455,(R Z2695 u114 114),Z3882⟩,⟨(R (R Z668 u79 79) u93 93),(R u98 Z1841 98),Z2969,Z4003⟩,⟨Z936,(R u107 Z2106 107),Z3325,Z4132⟩⟩,⟨⟨Z244,Z1248,(R Z2377 u112 112),Z3758⟩,⟨Z498,(R u96 Z1541 96),Z2755,Z3912⟩,⟨Z720,Z1893,Z3010,(R Z4028 u87 87)⟩,⟨(R u82 Z999 82),(R u98 Z2157 98),Z3451,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1070 u87 87) u93 93),(R u48 Z2242 48),Z3545⟩,⟨(R u15 Z320 15),(R u82 Z1323 82),(R (R Z2616 u55 55) u59 59),Z3806⟩,⟨Z593,(R u98 Z1739 98),Z2859,Z3938⟩,⟨(R u96 Z815 96),(R u40 Z1962 40),(R Z3123 u128 128),(R Z4057 u93 93)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1120 82),(R (R Z2300 u47 47) u61 61),Z3595⟩,⟨(R Z403 u104 104),Z1403,Z2671,Z3858⟩,⟨(R u15 Z621 15),Z1799,(R (R Z2933 u59 59) u61 61),Z3960⟩,⟨(R u82 Z902 82),Z2064,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4108⟩⟩,⟨⟨(R u1 Z212 1),Z1224,(R u48 Z2343 48),Z3684⟩,⟨(R u65 Z446 65),(R (R Z1471 u31 31) u61 61),Z2700,Z3886⟩,⟨Z690,Z1866,Z2989,Z4010⟩,⟨(R (R Z964 u87 87) u91 91),(R u34 Z2119 34),Z3335,Z4147⟩⟩,⟨⟨Z282,Z1271,(R u48 (R u40 Z2446 40) 48),Z3763⟩,⟨Z512,(R Z1551 u93 93),Z2767,Z3916⟩,⟨(R u15 Z726 15),(R Z1901 u97 97),(R Z3016 u114 114),(R Z4032 u87 87)⟩,⟨(R u82 Z1009 82),(R u98 Z2163 98),Z3463,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1081 18),(R u107 Z2257 107),Z3574⟩,⟨(R (R Z347 u79 79) u87 87),(R u82 Z1332 82),(R (R (R Z2642 u113 113) u119 119) u123 123),Z3813⟩,⟨Z600,Z1765,(R u40 Z2878 40),(R Z3943 u87 87)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z2008 u104 104) u111 111) u119 119),(R Z3198 u61 61),(R Z4062 u93 93)⟩⟩,⟨⟨Z175,Z1141,Z2320,Z3613⟩,⟨(R u1 Z411 1),(R u96 Z1432 96),Z2680,Z3863⟩,⟨(R u15 Z631 15),(R u40 (R u34 Z1811 34) 40),Z2948,(R Z3984 u91 91)⟩,⟨(R u82 Z910 82),(R Z2086 u43 43),(R u63 Z3269 63),Z4112⟩⟩,⟨⟨(R u65 Z226 65),(R u96 Z1228 96),Z2361,Z3706⟩,⟨(R u65 Z452 65),Z1507,(R (R Z2724 u55 55) u61 61),Z3899⟩,⟨Z705,Z1877,Z2994,Z4015⟩,⟨(R u18 Z972 18),(R u34 Z2134 34),Z3390,Z4154⟩⟩,⟨⟨Z293,(R (R Z1287 u91 91) u93 93),(R u48 (R Z2458 u47 47) 48),Z3774⟩,⟨(R u15 Z518 15),(R u96 (R u95 Z1638 95) 96),Z2781,Z3921⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u34 Z1911 34),Z3087,(R Z4038 u91 91)⟩,⟨Z1021,(R u107 Z2205 107),Z3488,Z1021⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1037,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3500⟩,⟨(R u15 Z309 15),(R u18 Z1299 18),(R u34 (R u18 Z2551 18) 34),Z3792⟩,⟨(R u107 Z542 107),(R u34 (R u1 Z1668 1) 34),Z2793,Z3928⟩,⟨(R u15 Z779 15),(R u98 Z1938 98),Z3111,(R Z4046 u91 91)⟩⟩,⟨⟨(R u65 Z116 65),(R u82 Z1103 82),(R Z2275 u112 112),Z3581⟩,⟨Z380,Z1355,Z2652,Z3830⟩,⟨Z612,Z1779,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3951⟩,⟨(R u82 (R u65 Z862 65) 82),(R u48 (R u40 Z2019 40) 48),Z3221,Z4091⟩⟩,⟨⟨(R Z190 u66 66),Z1182,Z2329,Z3637⟩,⟨(R u1 Z424 1),(R u96 Z1439 96),Z2692,Z3875⟩,⟨Z653,(R u98 Z1829 98),Z2965,Z3994⟩,⟨Z926,Z2096,Z3319,Z4129⟩⟩,⟨⟨(R u65 Z237 65),Z1242,Z2374,Z3741⟩,⟨Z491,(R u96 Z1538 96),(R (R Z2751 u113 113) u125 125),Z3906⟩,⟨Z717,Z1887,Z3003,(R Z4022 u87 87)⟩,⟨(R u18 Z986 18),(R u98 Z2151 98),Z3434,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1046,(R u48 Z2236 48),Z3539⟩,⟨Z316,(R u82 Z1316 82),Z2594,Z3800⟩,⟨Z575,(R u34 (R Z1729 u2 2) 34),(R Z2802 u114 114),Z3935⟩,⟨(R u48 Z790 48),(R Z1955 u104 104),(R (R Z3119 u123 123) u128 128),(R Z4051 u93 93)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1113 82),Z2294,Z3591⟩,⟨Z400,(R (R Z1367 u31 31) u59 59),Z2664,Z3847⟩,⟨Z616,(R u107 Z1790 107),Z2920,Z3957⟩,⟨(R u18 Z893 18),(R u48 (R u40 Z2028 40) 48),(R (R Z3225 u125 125) u128 128),Z4101⟩⟩,⟨⟨(R u1 Z206 1),(R Z1208 u32 32),(R u48 Z2333 48),Z3661⟩,⟨(R u65 Z440 65),Z1464,(R Z2696 u114 114),Z3883⟩,⟨(R (R Z670 u79 79) u93 93),(R Z1850 u104 104),Z2971,Z4006⟩,⟨Z937,Z2109,Z3327,Z4141⟩⟩,⟨⟨Z275,Z1251,(R Z2378 u112 112),Z3759⟩,⟨Z504,(R u96 Z1542 96),Z2757,Z3913⟩,⟨Z721,Z1894,(R Z3012 u114 114),(R Z4029 u87 87)⟩,⟨(R u82 Z1000 82),(R u98 Z2158 98),Z3452,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1071 u87 87) u93 93),(R Z2247 u43 43),Z3553⟩,⟨Z323,(R u82 Z1325 82),(R (R Z2619 u55 55) u59 59),Z3808⟩,⟨Z594,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2870,Z3939⟩,⟨(R u96 Z817 96),(R (R Z1984 u47 47) u55 55),Z3177,(R Z4059 u93 93)⟩⟩,⟨⟨Z139,(R u82 Z1121 82),(R (R Z2302 u47 47) u61 61),Z3596⟩,⟨(R Z404 u104 104),Z1404,Z2673,Z3859⟩,⟨(R u15 Z622 15),(R u40 (R u34 Z1800 34) 40),(R (R Z2934 u59 59) u61 61),(R Z3981 u87 87)⟩,⟨(R u82 Z903 82),Z2070,(R u63 Z3265 63),Z4109⟩⟩,⟨⟨(R u1 Z213 1),(R u96 Z1225 96),(R u48 Z2344 48),Z3686⟩,⟨(R u65 Z447 65),(R (R Z1473 u31 31) u61 61),Z2706,Z3895⟩,⟨Z694,Z1867,Z2990,Z4011⟩,⟨(R (R Z969 u87 87) u91 91),(R u34 Z2122 34),Z3337,Z4149⟩⟩,⟨⟨Z287,(R (R Z1282 u91 91) u93 93),(R u48 Z2448 48),Z3764⟩,⟨(R u15 Z513 15),(R u96 (R u95 Z1633 95) 96),Z2768,Z3917⟩,⟨(R u15 Z729 15),(R Z1903 u97 97),(R Z3017 u114 114),(R Z4033 u87 87)⟩,⟨(R u82 Z1010 82),Z2166,Z3464,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1083 18),(R u107 Z2258 107),Z3575⟩,⟨(R (R Z350 u79 79) u87 87),(R u82 Z1334 82),(R (R Z2643 u113 113) u119 119),Z3817⟩,⟨Z605,(R Z1768 u43 43),(R Z2881 u55 55),(R Z3944 u91 91)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z2009 u104 104) u111 111) u119 119),(R Z3199 u61 61),(R Z4063 u93 93)⟩⟩,⟨⟨Z176,(R (R Z1151 u31 31) u55 55),(R (R Z2323 u111 111) u125 125),Z3620⟩,⟨(R u1 Z414 1),(R u96 Z1433 96),Z2681,Z3866⟩,⟨(R u15 Z632 15),(R u40 (R u34 Z1812 34) 40),(R (R (R Z2959 u113 113) u123 123) u125 125),(R Z3985 u93 93)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z2088 u43 43),(R u63 (R u48 Z3270 48) 63),Z4113⟩⟩,⟨⟨(R u65 Z227 65),(R Z1231 u87 87),Z2362,Z3726⟩,⟨Z459,Z1508,(R (R Z2726 u55 55) u61 61),(R Z3900 u87 87)⟩,⟨Z706,Z1880,Z2995,Z4016⟩,⟨(R u18 Z974 18),(R u34 Z2135 34),Z3412,Z4155⟩⟩,⟨⟨(R Z296 u66 66),Z1288,Z2499,Z3786⟩,⟨Z520,(R u96 (R u95 Z1640 95) 96),Z2782,(R Z3922 u87 87)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u40 (R u34 Z1916 34) 40),(R Z3092 u59 59),(R Z4040 u91 91)⟩,⟨Z1023,(R u107 Z2211 107),Z3489,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1038,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3505⟩,⟨Z310,(R u18 Z1303 18),(R u34 (R u18 Z2557 18) 34),Z3793⟩,⟨(R u107 Z547 107),(R u34 (R u1 Z1669 1) 34),Z2794,Z3930⟩,⟨(R u48 (R u15 Z781 15) 48),(R u98 Z1948 98),Z3112,(R Z4047 u91 91)⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1107 82),Z2276,Z3582⟩,⟨Z382,(R (R Z1363 u31 31) u59 59),Z2654,Z3835⟩,⟨Z613,(R u107 Z1780 107),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3953⟩,⟨(R u82 (R u65 Z864 65) 82),(R u48 (R u40 Z2020 40) 48),Z3222,Z4093⟩⟩,⟨⟨(R Z191 u66 66),Z1186,(R u48 Z2330 48),Z3639⟩,⟨(R u1 Z426 1),(R Z1444 u91 91),Z2693,Z3880⟩,⟨(R (R Z665 u79 79) u93 93),(R u98 Z1839 98),Z2966,Z3997⟩,⟨Z934,(R u107 Z2102 107),Z3321,Z4130⟩⟩,⟨⟨(R u65 Z238 65),Z1245,Z2375,Z3745⟩,⟨Z492,(R u96 Z1539 96),(R (R (R Z2752 u113 113) u119 119) u125 125),Z3908⟩,⟨Z718,Z1888,Z3004,(R Z4024 u87 87)⟩,⟨(R u82 Z997 82),(R u98 Z2152 98),Z3437,Z4160⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1048,(R u48 Z2240 48),Z3540⟩,⟨(R u15 Z317 15),(R u82 Z1319 82),Z2597,Z3803⟩,⟨Z588,(R u98 Z1735 98),(R Z2804 u114 114),Z3936⟩,⟨(R u48 Z795 48),Z1958,(R (R Z3120 u123 123) u128 128),(R Z4053 u93 93)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1114 82),(R (R Z2297 u47 47) u61 61),Z3593⟩,⟨(R Z401 u104 104),Z1394,Z2665,Z3848⟩,⟨Z617,(R u107 Z1792 107),Z2922,Z3958⟩,⟨(R u18 (R Z900 u2 2) 18),(R u48 (R u40 Z2029 40) 48),(R (R Z3226 u125 125) u128 128),Z4104⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1222 96),(R u48 Z2341 48),Z3665⟩,⟨(R u65 Z441 65),(R (R Z1469 u31 31) u61 61),(R Z2697 u114 114),Z3884⟩,⟨Z671,Z1852,Z2977,Z4007⟩,⟨Z938,(R Z2115 u97 97),Z3328,Z4143⟩⟩,⟨⟨Z276,Z1259,(R Z2379 u112 112),Z3760⟩,⟨(R Z509 u66 66),Z1545,Z2762,Z3914⟩,⟨Z723,Z1898,(R Z3013 u114 114),(R Z4030 u87 87)⟩,⟨(R u82 Z1007 82),(R u98 Z2160 98),Z3460,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1076,(R u107 Z2252 107),Z3560⟩,⟨Z330,(R u82 Z1329 82),(R (R Z2620 u55 55) u59 59),Z3809⟩,⟨Z595,Z1746,(R u40 Z2871 40),Z3941⟩,⟨(R u96 Z820 96),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3194,(R Z4060 u93 93)⟩⟩,⟨⟨Z172,Z1126,Z2307,Z3598⟩,⟨(R Z405 u104 104),(R Z1415 u32 32),Z2678,Z3860⟩,⟨Z628,(R u34 Z1802 34),(R (R Z2935 u59 59) u61 61),(R Z3982 u87 87)⟩,⟨(R u82 Z906 82),Z2074,(R u63 Z3266 63),Z4110⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1226 96),(R u48 Z2345 48),Z3697⟩,⟨(R u65 Z449 65),Z1500,(R (R Z2721 u55 55) u61 61),Z3896⟩,⟨Z702,Z1874,Z2991,Z4012⟩,⟨Z970,(R u34 Z2125 34),Z3339,Z4151⟩⟩,⟨⟨Z288,(R (R Z1283 u91 91) u93 93),(R u48 (R u40 Z2450 40) 48),Z3765⟩,⟨Z515,(R u96 (R u95 Z1634 95) 96),Z2776,Z3918⟩,⟨(R u15 Z735 15),Z1905,Z3071,(R (R Z4034 u91 91) u93 93)⟩,⟨(R u82 Z1011 82),(R u107 Z2198 107),Z3465,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1087 18),(R u107 Z2259 107),Z3577⟩,⟨(R (R Z351 u79 79) u87 87),Z1337,(R (R Z2645 u119 119) u123 123),Z3823⟩,⟨Z606,(R Z1770 u43 43),Z2898,(R Z3945 u93 93)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2010 u111 111) u119 119),(R Z3200 u61 61),(R Z4064 u93 93)⟩⟩,⟨⟨Z184,(R (R Z1153 u31 31) u55 55),(R (R Z2325 u111 111) u125 125),Z3632⟩,⟨(R u1 Z420 1),Z1436,Z2682,Z3868⟩,⟨(R u15 Z633 15),(R u34 Z1815 34),(R (R (R Z2960 u113 113) u123 123) u125 125),(R Z3986 u93 93)⟩,⟨Z917,(R u107 Z2091 107),(R u63 (R u48 Z3272 48) 63),Z4125⟩⟩,⟨⟨(R u65 Z231 65),Z1235,Z2363,Z3733⟩,⟨(R Z484 u2 2),Z1509,(R (R (R Z2747 u113 113) u119 119) u125 125),(R Z3901 u91 91)⟩,⟨Z714,Z1881,Z2997,(R (R Z4017 u87 87) u91 91)⟩,⟨(R u18 Z981 18),(R u34 Z2137 34),Z3417,Z4156⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1290 18),Z2511,Z3787⟩,⟨(R u15 Z524 15),(R (R u96 Z1658 96) u128 128),Z2783,(R Z3923 u91 91)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u40 (R u34 Z1917 34) 40),(R Z3093 u59 59),(R Z4042 u91 91)⟩,⟨Z1025,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3495,Z1025⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
