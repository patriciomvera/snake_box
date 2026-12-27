import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2537134 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16643981347) (lf 155655) (lf 155655)) (lf 58827831861259) (lf 102157552558725185994768402) (lf 3187075)) (node (node (lf 113809185431687) (lf 16241279077) (lf 113809185431687) (lf 113809185431687)) (lf 8929061901273753084066) (lf 12765570287955624935450) (lf 3522871)) (node (lf 17044376608787) (lf 12550758555) (lf 1908841) (lf 3178857)) (node (lf 2214846481) (lf 58829174317131) (lf 16175145137) (lf 1335320))) (node (node (node (lf 4765048839) (lf 119859250413626) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 14564368595) (lf 3211535)) (node (lf 12013707411) (lf 16443154581) (lf 6510338139) (lf 3547567)) (node (lf 87421711769739) (lf 1499295) (lf 136904835915945) (lf 3457393)) (node (lf 88521290514576) (lf 1053955576194228362) (lf 66528306159701) (lf 100066027552796))) (node (node (node (lf 5033385995) (lf 119860592590926) (lf 5033385995) (lf 5033385995)) (lf 7583703085) (lf 12617996333166656897046) (lf 3473695)) (node (lf 30238247673875) (lf 66524279136309) (lf 15101272225) (lf 3440975)) (node (lf 51129505521691) (lf 11953940565911115726914) (lf 130307900334283) (lf 3449251)) (node (lf 3691323431) (lf 13893198023) (lf 66528306077785) (lf 10603749406))) (node (node (node (lf 918828891648401546) (lf 123159932829786) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225610018867) (lf 66526963769417) (lf 3244331)) (node (lf 84023517546404981246148614) (lf 136351858475176) (lf 57731273482279) (lf 3178845)) (node (lf 10551960966121102983182) (lf 113263121064070) (lf 132507057873069) (lf 10939924496)) (node (lf 7046832169) (lf 16175079625) (lf 16443613373) (lf 13825761358)))) (node (node (node (node (lf 1335431) (lf 113261912113206) (lf 1335431) (lf 1335431)) (lf 837764100167843978) (lf 133604958691475) (lf 3285391)) (node (node (lf 927820697673220230) (lf 133056342933606) (lf 927820697673220230) (lf 927820697673220230)) (lf 3825639475) (lf 14698561690) (lf 3391803)) (node (lf 50031738724379) (lf 4094124077) (lf 66527500754985) (lf 3391851)) (node (lf 53328528777241) (lf 58829979607051) (lf 1666395641519816786) (lf 13825064984))) (node (node (node (lf 11208417415) (lf 128655343566906) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 14564368533) (lf 3522833)) (node (lf 14161207443) (lf 31339772698647) (lf 6376087639) (lf 3293509)) (node (lf 120407060603027) (lf 4094042145) (lf 136904835670185) (lf 3359091)) (node (lf 417827) (lf 7315628109) (lf 13724918087123332661300) (lf 119857237147676))) (node (node (node (lf 10403045515) (lf 128656685744206) (lf 10403045515) (lf 10403045515)) (lf 925745) (lf 53332287348821) (lf 3244321)) (node (lf 47830836387863) (lf 66524279136297) (lf 106993846205060452603936802) (lf 3293523)) (node (lf 720662262378037388) (lf 14228750536) (lf 129758144315562) (lf 3416479)) (node (lf 6912663591) (lf 15101190349) (lf 13872528070710125199448) (lf 123155906297886))) (node (node (node (lf 43432789811215) (lf 131956025983066) (lf 43432789811215) (lf 43432789811215)) (lf 63225878470707) (lf 136904298930377) (lf 3440943)) (node (lf 100066162565266) (lf 33539064422427) (lf 1612345848116297766) (lf 3375457)) (node (lf 10805829783) (lf 7047028807) (lf 16175177933) (lf 9664380944)) (node (lf 12416524455) (lf 1008919579920498832) (lf 1933500) (lf 14631067738)))) (node (node (node (node (lf 89070240874630) (lf 12214640694) (lf 89070240874630) (lf 89070240874630)) (lf 4094009387) (lf 133055135768722) (lf 3416479)) (node (node (lf 9731956877) (lf 136355146301546) (lf 9731956877) (lf 9731956877)) (lf 7852204085) (lf 53332555817045) (lf 3277117)) (node (lf 50029859659787) (lf 12685107381) (lf 62129453998121) (lf 3539307)) (node (lf 53328528744465) (lf 120410416455883) (lf 134706483716307) (lf 827416))) (node (node (node (lf 40133852274697) (lf 13825065027) (lf 40133852274697) (lf 40133852274697)) (lf 3288653839) (lf 48934106587159) (lf 3424537)) (node (lf 15944596496403) (lf 1396146124410372118) (lf 6376054815) (lf 3293511)) (node (lf 102815008776339) (lf 1441222253529727008) (lf 1117024664621220008) (lf 3506547)) (node (lf 1466531) (lf 1679501) (lf 16443662549) (lf 128653330300956))) (node (node (node (lf 13624369291) (lf 14630469718) (lf 13624369291) (lf 13624369291)) (lf 3288670225) (lf 66526963769431) (lf 3227941)) (node (lf 30238650327059) (lf 3825541145) (lf 128658297348258) (lf 3424599)) (node (lf 846764701413179532) (lf 47834057990151) (lf 62129722712141) (lf 3441023)) (node (lf 127004935774343) (lf 16174932169) (lf 136905641238745) (lf 131951999451166))) (node (node (node (lf 5301723147) (lf 126458870415456) (lf 5301723147) (lf 5301723147)) (lf 92487031301390908245950482) (lf 51133398278219) (lf 3162419)) (node (lf 48930482233367) (lf 1414163272302936090) (lf 128108608643239) (lf 3539297)) (node (lf 1318945) (lf 1646791) (lf 1974385) (lf 126453501706256)) (node (lf 8560118009301034123400) (lf 50033618231379) (lf 25636634718) (lf 15435874339)))) (node (node (node (node (lf 2617368583) (lf 133053121708086) (lf 2617368583) (lf 2617368583)) (lf 7315365933) (lf 7852433491) (lf 3547567)) (node (lf 5570224147) (lf 16443154611) (lf 53332555767837) (lf 3440961)) (node (lf 85231410240267290920763402) (lf 12684992669) (lf 136905372803303) (lf 3342701)) (node (lf 88521357631633) (lf 120410416439435) (lf 134156727763122) (lf 16241279000))) (node (node (node (lf 1812062219) (lf 16107044931) (lf 1812062219) (lf 1812062219)) (lf 166029477330958) (lf 52232641470487) (lf 3391773)) (node (lf 98966516703378) (lf 12282388631) (lf 12987084341976450695256) (lf 3293515)) (node (lf 120409073868947) (lf 614467) (lf 1630362445917470794) (lf 3342709)) (node (lf 1482921) (lf 1504253957890457670) (lf 16443416757) (lf 10603487262))) (node (node (node (lf 24740957921293) (lf 15704342614) (lf 24740957921293) (lf 24740957921293)) (lf 132503030800529) (lf 66526426882073) (lf 3162407)) (node (lf 47830836371463) (lf 136901614297269) (lf 860261) (lf 3359067)) (node (lf 17044242358287) (lf 98531217785703672605851654) (lf 13429720636300764741676) (lf 9663873040)) (node (lf 3288670247) (lf 16174932113) (lf 136905574121656) (lf 12215148598))) (node (node (node (lf 5301854223) (lf 136354475212896) (lf 5301854223) (lf 5301854223)) (lf 133603213631667) (lf 52232909840411) (lf 3408183)) (node (lf 84628054252200188107210772) (lf 12685107355) (lf 1044962122311188646) (lf 3359079)) (node (lf 53328528793629) (lf 1908937) (lf 1657395039200706608) (lf 136349106503696)) (node (lf 58827831877675) (lf 63228026216531) (lf 8657969249) (lf 16107044899))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16644333688) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 90068884532266470469812234) (lf 102158438020455122562727954) (lf 3195139)) (node (node (lf 113810124972175) (lf 16643981413) (lf 113810124972175) (lf 113810124972175)) (lf 8929043885775664726162) (lf 12765570287405265141786) (lf 3211577)) (node (lf 32437673631771) (lf 846779546229620890) (lf 66528037642343) (lf 3211625)) (node (lf 6509830175) (lf 58829979623499) (lf 132506990739632) (lf 12214255640))) (node (node (node (lf 10134610055) (lf 123157785346106) (lf 10134610055) (lf 10134610055)) (lf 15906250925) (lf 16443416787) (lf 3375377)) (node (lf 14161191059) (lf 1499191) (lf 6510338135) (lf 3178821)) (node (lf 102815008792731) (lf 12483739806) (lf 128108608430249) (lf 3482023)) (node (lf 1335331) (lf 1053962173263995018) (lf 66528306159669) (lf 102265050841116))) (node (node (node (lf 5033517067) (lf 123159127523406) (lf 5033517067) (lf 5033517067)) (lf 401449) (lf 12617996333166656798742) (lf 3490079)) (node (lf 47830433718291) (lf 3825655849) (lf 15101264032) (lf 3457359)) (node (lf 85835946946058649289785356) (lf 1679561) (lf 130307900137643) (lf 3473785)) (node (lf 6912548903) (lf 13893165199) (lf 66528306077753) (lf 113260301500446))) (node (node (node (lf 1171471) (lf 14630559834) (lf 1171471) (lf 1171471)) (lf 63225878454323) (lf 53332287234073) (lf 3309867)) (node (lf 100615985488019) (lf 1531963) (lf 57731273252903) (lf 3244381)) (node (lf 10551960966121102950414) (lf 126457260597382) (lf 15906726093) (lf 100065222246416)) (node (lf 7046897705) (lf 15101141137) (lf 1999084) (lf 704547)))) (node (node (node (node (lf 1204363) (lf 12214517814) (lf 1204363) (lf 1204363)) (lf 1053936882281627786) (lf 133605361344659) (lf 3293443)) (node (node (lf 10035244966473436872716) (lf 136354877866086) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 4094074931) (lf 14698496154) (lf 3440955)) (node (lf 32437673615379) (lf 4094124061) (lf 57731273269289) (lf 3441003)) (node (lf 2214830097) (lf 99739700883462732043010058) (lf 1666395641519816754) (lf 704536))) (node (node (node (lf 13355901063) (lf 131953878499386) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488486540) (lf 1098997070630109332) (lf 3162391)) (node (lf 12013756563) (lf 1396146674501828646) (lf 6376087631) (lf 3342661)) (node (lf 102814874558603) (lf 3825606689) (lf 1117024664621465768) (lf 3391859)) (node (lf 811043) (lf 1679563) (lf 16712114419) (lf 123155772080156))) (node (node (node (lf 11476787339) (lf 131955220676686) (lf 11476787339) (lf 11476787339)) (lf 7583703057) (lf 66526426882133) (lf 3293473)) (node (lf 30238247673863) (lf 66524279136281) (lf 106994141352965631956762658) (lf 3342675)) (node (lf 846764701413228692) (lf 1630279) (lf 1062978719843958954) (lf 3359103)) (node (lf 6912532487) (lf 16174932173) (lf 13872528070710125199416) (lf 10604027934))) (node (node (node (lf 5301739535) (lf 133055537627226) (lf 5301739535) (lf 5301739535)) (lf 63225610002451) (lf 123159866671304) (lf 3457327)) (node (lf 100065692762246) (lf 32439015923739) (lf 1612345848116068390) (lf 3440993)) (node (lf 87421577519247) (lf 7047159881) (lf 16175177901) (lf 119856431841296)) (node (lf 15637749927) (lf 1080977173958426768) (lf 16376496316) (lf 15033172003)))) (node (node (node (node (lf 1105927) (lf 126456051843126) (lf 1105927) (lf 1105927)) (lf 7315234859) (lf 133055538421906) (lf 3449251)) (node (node (lf 1204243) (lf 133057014022256) (lf 1204243) (lf 1204243)) (lf 7852236853) (lf 53332555817037) (lf 3350935)) (node (lf 50031738740763) (lf 12685107373) (lf 108807456308923179341512744) (lf 3178861)) (node (lf 6509830169) (lf 129206509478091) (lf 133605898215603) (lf 15435874328))) (node (node (node (lf 9740205152083657170950) (lf 704579) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 2886000655) (lf 52232775721031) (lf 3490073)) (node (lf 29139004497941) (lf 12416639155) (lf 6375989279) (lf 3342663)) (node (lf 120407194820755) (lf 1441222253529661472) (lf 1925227) (lf 3539315)) (node (lf 1859747) (lf 1695823) (lf 16443662517) (lf 131951865233436))) (node (node (node (lf 13624500363) (lf 15033172054) (lf 13624500363) (lf 13624500363)) (lf 7583703081) (lf 53332287348761) (lf 3260709)) (node (lf 47830836371475) (lf 8120639529) (lf 133056343859362) (lf 3473751)) (node (lf 1302559) (lf 56630151012359) (lf 62129722712109) (lf 3473791)) (node (lf 127005875298439) (lf 13893181585) (lf 136905641107641) (lf 133051511095326))) (node (node (node (lf 2080497671) (lf 128657893703776) (lf 2080497671) (lf 2080497671)) (lf 92487031319405306755432466) (lf 51133398278171) (lf 3277107)) (node (lf 48932092846103) (lf 1414162721943142426) (lf 127008828350631) (lf 3162467)) (node (lf 18144022470681) (lf 14564270279) (lf 62129722695729) (lf 128652524994576)) (node (lf 1400875) (lf 63227757764691) (lf 8658034801) (lf 15436374118)))) (node (node (node (node (lf 4764852231) (lf 136351656640566) (lf 4764852231) (lf 4764852231)) (lf 11879686315) (lf 6241853525) (lf 3383707)) (node (lf 3422773267) (lf 12685090997) (lf 53332555702301) (lf 3473729)) (node (lf 85232590831888008332066826) (lf 851282596235411612) (lf 132506789404873) (lf 3285391)) (node (lf 123705863954589) (lf 129206509461643) (lf 1099011914909499570) (lf 16643981336))) (node (node (node (lf 2885804043) (lf 16241279043) (lf 2885804043) (lf 2885804043)) (lf 166029074677774) (lf 47834326425623) (lf 3359007)) (node (lf 116560313360530) (lf 828762948696850582) (lf 106390194929471084095537184) (lf 3342667)) (node (lf 120409073868939) (lf 680003) (lf 1630362445917470762) (lf 3252619)) (node (lf 1482925) (lf 1504253957890457614) (lf 1117027414004367540) (lf 10940039198))) (node (node (node (lf 42333143965709) (lf 16107044950) (lf 42333143965709) (lf 42333143965709)) (lf 97318323159184) (lf 66526963769429) (lf 3211559)) (node (lf 47832447049751) (lf 136901614297257) (lf 893029) (lf 3391835)) (node (lf 52228882915343) (lf 127007486189767) (lf 13429734148748914294828) (lf 85771570872336)) (node (lf 3825541159) (lf 16175079629) (lf 136905573990584) (lf 12482723875))) (node (node (node (lf 81605370651179753903570950) (lf 15435874405) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 133602945163411) (lf 50033349713947) (lf 3424567)) (node (lf 84628054252200188107210760) (lf 103916399648939) (lf 1044962122311188646) (lf 3408231)) (node (lf 18144022437905) (lf 15638143177) (lf 1657395039200673840) (lf 10469212184)) (node (lf 3959775243) (lf 50033618214931) (lf 1056881) (lf 16107462768))))) (node (node (node (node (node (lf 1138823) (lf 102266795671606) (lf 1138823) (lf 1138823)) (lf 129204227498123) (lf 133605361361107) (lf 3227907)) (node (node (lf 113810124955787) (lf 128658296356966) (lf 113810124955787) (lf 113810124955787)) (lf 8929061900174174208146) (lf 120410684874907) (lf 3309881)) (node (lf 50029859676187) (lf 1548349) (lf 62129454243913) (lf 3342697)) (node (lf 18143888220177) (lf 58829979639883) (lf 1990771) (lf 12482723864))) (node (node (node (lf 11208351879) (lf 12483076154) (lf 11208351879) (lf 11208351879)) (lf 12684992653) (lf 14295916693) (lf 3457297)) (node (lf 10403111059) (lf 31339772796967) (lf 6510338127) (lf 3195205)) (node (lf 120407194837147) (lf 4094107697) (lf 136905372803273) (lf 3506545)) (node (lf 319523) (lf 6241755211) (lf 64329148440629) (lf 113260167282716))) (node (node (node (lf 9597722763) (lf 13825253454) (lf 9597722763) (lf 9597722763)) (lf 7583703081) (lf 12617996332616565440534) (lf 3522847)) (node (lf 17044108140551) (lf 3825655833) (lf 1859683) (lf 3490127)) (node (lf 85837127663781805736230924) (lf 1745097) (lf 129758144512202) (lf 3187075)) (node (lf 56628540153895) (lf 113813078204559) (lf 70926621024345) (lf 10603905054))) (node (node (node (lf 1140973575) (lf 126458467762266) (lf 1140973575) (lf 1140973575)) (lf 63225475784723) (lf 66526963769369) (lf 3359023)) (node (lf 100615985488007) (lf 33539064487979) (lf 56631493189671) (lf 3293533)) (node (lf 10551960965571011592206) (lf 1646665) (lf 15906726061) (lf 102264245534736)) (node (lf 7046766601) (lf 16174882961) (lf 16376496316) (lf 1335382)))) (node (node (node (node (lf 1335435) (lf 119858981978166) (lf 1335435) (lf 1335435)) (lf 1417261) (lf 133055538430163) (lf 3326211)) (node (node (lf 10035244966473436872712) (lf 131957099724906) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 7852171315) (lf 120410617757850) (lf 3473723)) (node (lf 50029859659795) (lf 4094074909) (lf 66528037642313) (lf 3457387)) (node (lf 6509830173) (lf 99740291179273090748661770) (lf 1666395641519685682) (lf 14630469656))) (node (node (node (lf 13356032135) (lf 133053390143546) (lf 13356032135) (lf 13356032135)) (lf 3288686631) (lf 52232775721043) (lf 3211543)) (node (lf 14161240211) (lf 1396146674501828630) (lf 6376087583) (lf 3162439)) (node (lf 120407060603019) (lf 1441184869865881632) (lf 1080992019110232232) (lf 3424627)) (node (lf 1368227) (lf 15906480331) (lf 136905641320661) (lf 10469810204))) (node (node (node (lf 13624270987) (lf 133054732320846) (lf 13624270987) (lf 13624270987)) (lf 3288702993) (lf 48934106603545) (lf 3178789)) (node (lf 47830433718279) (lf 3825639449) (lf 106994141370980030466244642) (lf 3359063)) (node (lf 846764701413228684) (lf 47834058006599) (lf 129207784521898) (lf 3383707)) (node (lf 88859811120682653817520134) (lf 13893214353) (lf 13872528070710125068344) (lf 126454441230366))) (node (node (node (lf 2080497675) (lf 136354072559706) (lf 2080497675) (lf 2080497675)) (lf 63225878437907) (lf 136354006204616) (lf 3506479)) (node (lf 100066162565254) (lf 1414163272303001642) (lf 1612345298024710182) (lf 3490145)) (node (lf 10671546511) (lf 5973286921) (lf 15906480301) (lf 123154966773776)) (node (lf 12416589993) (lf 1080987069563076752) (lf 16376496316) (lf 15033720928)))) (node (node (node (node (lf 4764803079) (lf 128655075131446) (lf 4764803079) (lf 4764803079)) (lf 4094042157) (lf 1744981) (lf 3482023)) (node (node (lf 1812127763) (lf 136355548954736) (lf 1812127763) (lf 1812127763)) (lf 12416622771) (lf 53332555816989) (lf 3375425)) (node (lf 50031738707987) (lf 12685107357) (lf 108807751456828358694338600) (lf 3244397)) (node (lf 6509830161) (lf 129207314784459) (lf 134156727894226) (lf 15704342552))) (node (node (node (lf 92918464454791) (lf 14630469699) (lf 92918464454791) (lf 92918464454791)) (lf 166029477363750) (lf 52232775720983) (lf 3244315)) (node (lf 46731190542357) (lf 12416639143) (lf 1843297) (lf 3162443)) (node (lf 120407194820747) (lf 1441222253261226016) (lf 59930564976683) (lf 3277173)) (node (lf 10773348927599370633250) (lf 52232104534031) (lf 16712114389) (lf 133051376877596))) (node (node (node (lf 1155085) (lf 827478) (lf 1155085) (lf 1155085)) (lf 7583703057) (lf 66526426882121) (lf 3309861)) (node (lf 47832446984211) (lf 8120639513) (lf 133056612294818) (lf 3490135)) (node (lf 18144022454287) (lf 56630687883271) (lf 59930564993069) (lf 3506559)) (node (lf 819747502366670982) (lf 16175079631) (lf 136904835801273) (lf 136350046027806))) (node (node (node (lf 43432789794823) (lf 131956428636256) (lf 43432789794823) (lf 43432789794823)) (lf 133602945179827) (lf 51133398212635) (lf 3309875)) (node (lf 48929945329673) (lf 12685107379) (lf 127558852821190) (lf 3309923)) (node (lf 18144022470673) (lf 15638012103) (lf 1657395039200706664) (lf 131951059927056)) (node (lf 3959791659) (lf 63228026200147) (lf 8658034785) (lf 15704342563)))) (node (node (node (node (lf 2617434119) (lf 113262180548666) (lf 2617434119) (lf 2617434119)) (lf 12684992683) (lf 7852466261) (lf 3326217)) (node (lf 5570256915) (lf 16443187381) (lf 12839352759550854397980) (lf 3506497)) (node (lf 85232590957988797898440714) (lf 1532087) (lf 132506789404841) (lf 3375473)) (node (lf 123705863954577) (lf 129207314768011) (lf 133605831098546) (lf 86871887822876))) (node (node (node (lf 5033287691) (lf 16643981379) (lf 5033287691) (lf 5033287691)) (lf 1450033) (lf 52232641372183) (lf 3408159)) (node (lf 1237015) (lf 1515577) (lf 12987084341976450695200) (lf 3359055)) (node (lf 6862900449933387776138) (lf 811075) (lf 1630362445917274154) (lf 3375481)) (node (lf 98967590600866) (lf 1504253957890424846) (lf 2039929) (lf 100066161770526))) (node (node (node (lf 86321394720907) (lf 16241279062) (lf 86321394720907) (lf 86321394720907)) (lf 1466419) (lf 53332287332377) (lf 3309863)) (node (lf 47832446984199) (lf 101717040857256) (lf 958565) (lf 3440987)) (node (lf 52228882882575) (lf 127007083520135) (lf 16175177963) (lf 86871082516496)) (node (lf 7046766631) (lf 15101173905) (lf 136904768684216) (lf 12483584058))) (node (node (node (lf 87420906365067) (lf 15704342629) (lf 87420906365067) (lf 87420906365067)) (lf 133603213598867) (lf 12765570287955625001034) (lf 3473719)) (node (lf 84628054252200188107194376) (lf 12550824107) (lf 127558852591782) (lf 3424615)) (node (lf 2214846489) (lf 1663051) (lf 16175177961) (lf 10603446296)) (node (lf 7181131819) (lf 63227757748243) (lf 1056865) (lf 16241279011))))) (node (node (node (node (node (lf 1204359) (lf 12214362166) (lf 1204359) (lf 1204359)) (lf 129205167022219) (lf 120410819158163) (lf 3260675)) (node (node (lf 113810124955783) (lf 131956831289446) (lf 113810124955783) (lf 113810124955783)) (lf 1482805) (lf 14698561738) (lf 3359035)) (node (lf 50029725442059) (lf 4094124085) (lf 62129454243881) (lf 3359083)) (node (lf 2214830105) (lf 50033081278475) (lf 64329148424243) (lf 548888))) (node (node (node (lf 13355835527) (lf 126456320278586) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 16443449557) (lf 3490065)) (node (lf 12013723795) (lf 31339772796951) (lf 6510338079) (lf 3227973)) (node (lf 102814874558611) (lf 4094107681) (lf 136905372803241) (lf 3539313)) (node (lf 352291) (lf 7315497035) (lf 13724904574675183108148) (lf 10469687324))) (node (node (node (lf 11476770955) (lf 126457662455886) (lf 11476770955) (lf 11476770955)) (lf 401425) (lf 1777753) (lf 3178785)) (node (lf 30238650343447) (lf 8120639543) (lf 63229100089443) (lf 3539279)) (node (lf 103914654638235) (lf 1745101) (lf 129758144512170) (lf 3219847)) (node (lf 3691307015) (lf 113813011087502) (lf 66527500640313) (lf 119857371365406))) (node (node (node (lf 2080514063) (lf 128657491050586) (lf 2080514063) (lf 2080514063)) (lf 32439284424723) (lf 136904298930389) (lf 3408175)) (node (lf 86871553228934) (lf 33539064487963) (lf 1612345848116297798) (lf 3318163)) (node (lf 10805829787) (lf 5973286983) (lf 130307900154029) (lf 113259361976336)) (node (lf 11879653543) (lf 16175079569) (lf 1999036) (lf 14630469667)))) (node (node (node (node (lf 1335443) (lf 123157516910646) (lf 1335443) (lf 1335443)) (lf 3288703019) (lf 119860996235410) (lf 3350935)) (node (node (lf 10035244966473436856328) (lf 133056611369066) (lf 10035244966473436856328) (lf 10035244966473436856328)) (lf 4094107701) (lf 120410617757850) (lf 3522875)) (node (lf 32437673615371) (lf 11658617006051033448476) (lf 66528037642281) (lf 3506539)) (node (lf 2214797329) (lf 99740291233316286277107722) (lf 1666395090623021106) (lf 15033171992))) (node (node (node (lf 13745036271623) (lf 136351925076026) (lf 13745036271623) (lf 13745036271623)) (lf 3288686607) (lf 48934106587207) (lf 3293463)) (node (lf 14161436819) (lf 1396146674501730326) (lf 6376054863) (lf 3211591)) (node (lf 120409073885339) (lf 1441222253529727024) (lf 1117020816129196200) (lf 3473779)) (node (lf 1400995) (lf 1941709) (lf 136905641320629) (lf 126454307012636))) (node (node (node (lf 11476885643) (lf 136353267253326) (lf 11476885643) (lf 11476885643)) (lf 7583703085) (lf 53332287348809) (lf 3195173)) (node (lf 47832447000599) (lf 8120639541) (lf 133606435250403) (lf 3408215)) (node (lf 846763051944411276) (lf 56630687948871) (lf 1941613) (lf 3408255)) (node (lf 127005875314855) (lf 15101190345) (lf 13872528070709319761976) (lf 128653464518686))) (node (node (node (lf 43432789794827) (lf 15033213024) (lf 43432789794827) (lf 43432789794827)) (lf 92484965266054652776169490) (lf 1794139) (lf 3522863)) (node (lf 31337759301653) (lf 1414163272303001626) (lf 128108608643271) (lf 3514795)) (node (lf 720663361889681550) (lf 7047028745) (lf 1080994218401956012) (lf 9664503824)) (node (lf 15637881001) (lf 1728595) (lf 1056863) (lf 1335397)))) (node (node (node (node (lf 1543626759) (lf 131953610063926) (lf 1543626759) (lf 1543626759)) (lf 7315267629) (lf 5973385299) (lf 3514795)) (node (node (lf 3422740499) (lf 136355683172466) (lf 3422740499) (lf 3422740499)) (lf 12685058227) (lf 51133398229021) (lf 3408193)) (node (lf 50031738707979) (lf 12685058205) (lf 108807751488355205353373736) (lf 3309933)) (node (lf 87046200935750735069642768) (lf 129207314800843) (lf 134156727894194) (lf 16107044888))) (node (node (node (lf 1138699) (lf 15033172035) (lf 1138699) (lf 1138699)) (lf 166029477363726) (lf 48934106488855) (lf 3375389)) (node (lf 117108525670547) (lf 12282388647) (lf 53332555800609) (lf 3244363)) (node (lf 120409073901723) (lf 581699) (lf 58830516477995) (lf 3309941)) (node (lf 1417385) (lf 52232104501263) (lf 16712114357) (lf 136349911810076))) (node (node (node (lf 15944059559947) (lf 15435874390) (lf 15944059559947) (lf 15944059559947)) (lf 132503030833297) (lf 48934106505241) (lf 3326245)) (node (lf 30238650327047) (lf 94300641405253634983526424) (lf 827491) (lf 3539287)) (node (lf 18144022421519) (lf 98530627489893313900199942) (lf 62129722466349) (lf 3539327)) (node (lf 1384489) (lf 15101190289) (lf 136905574121688) (lf 12214255651))) (node (node (node (lf 5301723143) (lf 133055940280416) (lf 5301723143) (lf 5301723143)) (lf 133603213615283) (lf 52232909905947) (lf 3359031)) (node (lf 84626873552489231146975240) (lf 12685107371) (lf 127558852821158) (lf 3342691)) (node (lf 2214846493) (lf 1777865) (lf 13577380161132188991536) (lf 133050571571216)) (node (lf 7181017131) (lf 63227623530515) (lf 1056889) (lf 15704809578)))) (node (node (node (node (lf 4764917767) (lf 12482953274) (lf 4764917767) (lf 4764917767)) (lf 15906218155) (lf 7852499029) (lf 3162383)) (node (lf 10403094675) (lf 16443220149) (lf 12839366271999003951132) (lf 3522881)) (node (lf 87421711769747) (lf 1532063) (lf 136904835915977) (lf 3441009)) (node (lf 123705863938193) (lf 981897982156300426) (lf 2007157) (lf 10469269532))) (node (node (node (lf 2885902347) (lf 13825130574) (lf 2885902347) (lf 2885902347)) (lf 401453) (lf 12617996333166656897094) (lf 3440927)) (node (lf 17044108140563) (lf 3825655861) (lf 12987084341976450662432) (lf 3408207)) (node (lf 1286173) (lf 630857) (lf 1630361895557480490) (lf 3424633)) (node (lf 1368103) (lf 12322848423038629232654) (lf 70926621122649) (lf 102265185058846))) (node (node (node (lf 95118293082253) (lf 16643981398) (lf 95118293082253) (lf 95118293082253)) (lf 32439284441139) (lf 66526426865689) (lf 3162411)) (node (lf 84023517438318590189256710) (lf 136351858475188) (lf 1892455) (lf 3490139)) (node (lf 10551960966121102983190) (lf 127007486173319) (lf 132507057873101) (lf 9663963152)) (node (lf 3825606697) (lf 16174915729) (lf 1121530463204868280) (lf 13825064995))) (node (node (node (lf 87420906365063) (lf 16107044965) (lf 87420906365063) (lf 87420906365063)) (lf 6863008549520194945170) (lf 12765570287955625000986) (lf 3506487)) (node (lf 1269787) (lf 12550824091) (lf 127008761233574) (lf 3457383)) (node (lf 53328528793625) (lf 50033081294923) (lf 16175177905) (lf 286744)) (node (lf 7181000715) (lf 63228026183699) (lf 3162371) (lf 16241680498))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xee244cc4db0ab1 0xcf4273489b894a 0x6ac274489d866e 0xddc1a4489f834a) (w 0x228e1b883c69143 0x1be2452c2490af5 0x1d3431d48a78e9a 0x57c454c6950c77)) (q (w 0x22b63a086689157 0x22be438850310f1 0x1e5a458c74d0d29 0x22ce44a887508ca) (w 0x60c45ac11302bd 0x21b43ea882f0942 0x1a7e30c869e916f 0x190c19a86170d39))) (q (q (w 0x22ee3a0873e9173 0x1d0438f48bd8d32 0x95419a48bf8e7e 0x230e08988229183) (w 0x1992462c4cf09e9 0x1d0437548c78e9a 0x129c25f46eb8e7e 0x18ec374473f8306)) (q (w 0x186c3a585f09193 0x23363a6873c9197 0x1ba4467c74d0e95 0x234e25f88d18be2) (w 0x1bfa343c74d0d0d 0x235627686ff8c2a 0x17c4467c8cf0e79 0x1996458866491af)))) (q (q (q (w 0x1e2a466c8cd0ced 0xe5c24348d988ca 0x23760f5853091b7 0x1c7246fc3ab1141) (w 0xf4c1a448e18e9a 0x186432248e3879a 0x239e39d871491cb 0x23a60da85590ca2)) (q (w 0xd042ac88e70d4d 0x189e37786268ab3 0x1c72473c1c90469 0x11643c748eb918e) (w 0x23be124833491db 0x23c643484950f65 0x1d5a3aac7550be1 0x191632285f10c32))) (q (q (w 0x23ce33587230c81 0x1e3247ac30b0f65 0x128c42848f78192 0x12a443048f98942) (w 0x58247cc8f910a6 0x237c1e348fb8226 0x23fe28188a491fb 0x1efc480c1fd046d)) (q (w 0x60c0c0876c9207 0x20bc22888d2920b 0x15ea483c81f1046 0xcd425f85c78b8e) (w 0x242634a86e90e3a 0x9f60d8827d0021 0x9c432687450ce1 0xb1c1554671836a))))) (q (q (q (q (w 0x91428785769217 0x1be647086f8848b 0x22fe2e788bf0aed 0x1792486c29504fd) (w 0x1a52487c21d043e 0xcc417689118d0e 0x245621088de9227 0x245e24584890986)) (q (w 0xd04371873b0d4d 0x246e2d585989233 0x4248ec5250bad 0x1bbc376491f8fca) (w 0x1b0a491c69d1243 0x17f43e446c38e46 0x249e2fe878e924b 0x19b4362c6ef0d89))) (q (q (w 0x24ae309867a9253 0x1f1a496c8c90979 0x1d3436c492f8952 0x1d2434446d98dd2) (w 0x24ce18a88229263 0x218249ac5fd1045 0x1fa400849378bfa 0x1fb63f680108fd3)) (q (w 0x17c23eec7dd0021 0xe4424547518ea2 0x12ac25788509273 0x24f630a866a9277) (w 0x210a49fc69b0472 0x424a0c7ed010a 0x128c3f2883f010a 0x12bc42949419282)))) (q (q (q (w 0x25064a08943894a 0x20fa4a2c3c90691 0x1f124a3c7c30962 0x251e4a384b3095e) (w 0x252640584a91019 0x173233bc74d0ced 0x19dc34a494b917a 0x121a4a7c2af129b)) (q (w 0x1d04368495191be 0x110c4a9c63f0da3 0x1b363a686cc92ab 0x424abc92b0c7d) (w 0x1c8c3a947d98fb2 0x8e4335c5f10cd6 0x19be30c866e92b3 0xb1c42f495b8472))) (q (q (w 0x206a4afc80b12bb 0x203c4b0c80b08a2 0x185e30b864292c7 0x190e40782c710f1) (w 0x6d434187470c9d 0x9cc30486728d07 0x1f940de46098ca6 0x259635183408fcb)) (q (w 0x183e0da860f0cad 0x122232bc3990915 0x16ac2ed49678152 0x12c425187c892d3) (w 0x208c251881e92d7 0x25be2d5859692db 0x1af24b8c4cf0a8d 0x1d2436d49738e9a)))))) (q (q (q (q (q (w 0x25de2fb87d492eb 0x16d429283db0691 0x25ee2ed85dd12f3 0x217a4bec6fd09d5) (w 0x16ac2eb497f8bee 0x260e36186409303 0x215a309c61312f9 0x21e24bec85b0a32)) (q (w 0x21e24c2c5f30bf2 0x19ea4c3c5fd0bee 0x1d04360467b915a 0x24be49787c4915b) (w 0x24bc25884ad10a1 0x26261cc8486925f 0x17c419988b10e95 0x22c628184ea8e97))) (q (q (w 0x262e3ea84b110bd 0x15ea45cc8b902c5 0x1a0c16b46f98df2 0x1f8400846839106) (w 0x214c25387c48fc3 0x131c3e7496b92d6 0x21ca4c7c7d3131b 0x4144304991898e)) (q (w 0xde429749938f56 0x19140b1452f8b06 0x21d42fa8894932b 0xeac1f64985930a) (w 0x1c824cbc3c706ee 0x89c2a449998c2a 0x1d34383499b843a 0x267e0fe82f0933b)))) (q (q (q (w 0xb7e17081b905bd 0xcd2170c2470669 0x26862f78247127e 0x1a2c4d1c7410e59) (w 0x26961d583a28d17 0x1ca2383c8e10e0d 0x7b412d474d8e9a 0x269e0e489a084b7)) (q (w 0x26a639587490cf1 0xbba4d5c73d0b9d 0x1e2a4d6c3311222 0x6544d049af8326) (w 0x26c633d823a9343 0x19344d9c7450bfd 0x7fc4dac1b50006 0x14042e549b783ee))) (q (q (w 0x26ee23285cc9373 0xab24dec7490e55 0xab24d4c58b1352 0x1cf433c85cd086a) (w 0x1ca4395861b0c22 0x23342e646118bde 0x163421c842d055a 0x8ea308c5ef0c22)) (q (w 0x1d2437d461b83fa 0x1a5419946798e56 0x1ca616388908df7 0xcca395c2c50f15) (w 0xa466c2370cca 0xd8a2ffc6010bfe 0x4cc3f6460186e2 0x180630083c6937f))))) (q (q (q (q (w 0x1a2634487490ccd 0x1e6a4e0c2d50f15 0x20ba4e1c2c5058e 0x4dc24449c583fa) (w 0x2726165877c938f 0x1a3a4e5c3d10691 0xb2c4dd46198c32 0x26ee0e484ec8d1f)) (q (w 0x1532269c1b309a5 0xf1a4e6c04f00a2 0x1342a649cf872e 0x128c41f404b8096) (w 0xe5c4e8c843009b 0xcd24e9c94311f2 0x140c4d549d5858e 0x275e28185ce9357))) (q (q (w 0x1af24ecc55d0a8d 0x185434d46bd91c2 0x23862cf85e28c2b 0x26b62f7830b1359) (w 0x179a30ac6150e41 0x27762cf89db860a 0x26b24efc55d0bc5 0xb143c749e184d2)) (q (w 0x17062e0858893c7 0x16ea4a1c94313a1 0x253415649d1884e 0x153c47049e58662) (w 0x167c2f349e78b12 0x1c36391870c93d3 0xa7c2f149eb8d1a 0x9a417749ed8bd2)))) (q (q (q (w 0x27c60fe853c93df 0x27ce29e89eb05e1 0x1c224fac54f0bc5 0x108c20847098e92) (w 0x27e62a785e893ef 0x1d0438549fb860a 0x1cb62c485390e5a 0x8da4fec61905d9)) (q (w 0x6fc27c48eb91d6 0x1ad63a286b489f3 0x179a460c5ef1181 0x91c3ba49ff8b6a) (w 0x280e22c85ce9403 0x275a500c2491401 0x21c1e34a058bde 0x28263a086fc940f))) (q (q (w 0xd22505c4270691 0x19ec11a4a0d86e2 0xd22507c2af0cf7 0xdcc1a44a1188d2) (w 0x285622c85cc9427 0x14e250bc1670985 0x5a42614a1993ce 0x286e33b871c82d3)) (q (w 0x177250ec59f0bad 0x288615e8a1f8a02 0x14b2511c29505b9 0x28962eb85db03de) (w 0x5a2513c70d0a79 0xf3c4a241698842 0x23ae47585789453 0x28ae3f484a9123d))))))) (q (q (q (q (q (q (w 0x1a8a3c0c7810021 0x1a8e1a080031366 0x2d40588031005e 0xc60c280f901f6) (w 0x26ce12f82671369 0x140c0e486f909d1 0xf841a446f98bde 0x28be2628596945b)) (q (w 0x20fa518c46d0985 0x24ee49d88410952 0x130a519c5010bb1 0xc142f44a3586ee) (w 0x28e621385e2946f 0x28ee3b484af0ecd 0x28f642d84af1095 0x28fe40f84a91041))) (q (q (w 0x290642b84a910c9 0x290e3c584a90f19 0x291642d84a910d1 0xd82523c0a901d5) (w 0x1bbc3924a4986e6 0x292e1ca848a8e4b 0x176a526c4050911 0xcd2527c5d703de)) (q (w 0x1d8a4a6c2ad129a 0x18240da4a5180ce 0x12c4064815e8c13 0x29563a4863c94a7) (w 0x233e2f888cf0b99 0x1d3a52bc8d10975 0xe1c3514a5992ea 0xdc427e4a5b86fe)))) (q (q (q (w 0x133c2ca4a5d86f2 0x179c11385e294bf 0x121c02883a094c3 0x255c0b14a638912) (w 0x252c1984a65855a 0x67c1f5494b8bee 0x299e1a383450986 0x29a629f82eb0b1d)) (q (w 0x1a8a36dca550db5 0x17c21f8c3fb07e2 0x295639187538ea6 0x28b2508c4671421) (w 0x4142404a2d87b6 0x232425f4a6b870a 0x29b6081815e9193 0x294c064845312a9))) (q (q (w 0x1d640ba877a94df 0x29c6064878e82eb 0x1b6623f86d90975 0xe3430686930d75) (w 0x158c2a24a738006 0x1bb253bc39314eb 0x9e42cb46ed8e4a 0x11044a9816284f3)) (q (w 0x2326464815e8e4b 0x13da4aac95502bd 0x22d253cc1cf0a3a 0x1d3c2f84a7b8c8a) (w 0x1aae35583408e9f 0x1652114c22902a1 0x19140af4a7d8b62 0x2a062be85d694ff))))) (q (q (q (q (w 0x1b52390ca550e41 0x81c13e46d58dde 0x2a0e30c875694ab 0x1a02542c5f105e6) (w 0xab43ab86818d42 0x33c1658a878be2 0x2a2e0c98a569513 0xac2546c8d10971)) (q (w 0xb6c2ee4a8f8d02 0x2a4e2b183489523 0x1cda54ac0db02bd 0xd042d386a90dce) (w 0x2a6628184e6952f 0x148427b81e90bb9 0x14840e784f69537 0x16bc13a8596953b))) (q (q (w 0x1a9e3538340953f 0x2a8627b802d06c1 0xd7c27f4aa389ea 0x13d446e84fe954b) (w 0x2a9e28c85d691bb 0x121a554c5ab0bc5 0x44c1794aab872a 0x2abe0f5852c955b)) (q (w 0x2ac62d782750b31 0x173a354c6a90681 0x85c2ac48d791ae 0x1bae37585c89567) (w 0x139c27681dd0a2d 0x1b7e37786de956b 0xe7a541ca830be1 0x36c1564ab7800a)))) (q (q (q (w 0x2aee030814e9573 0xe7a541ca8305dd 0x2af62a3854500a6 0x178a37ec8ad0df9) (w 0x296423f48ad8b62 0xd3c1dc4a598be2 0x2b061a7889a957f 0xbee17d821d0411)) (q (w 0x1342561c2c50669 0x6c414244d18366 0x7560d681d4850b 0xa0a26ac1b309a9) (w 0x6bc10442838362 0x82e0d7820a8413 0x9fa140c1b10501 0x6c4486427f8362))) (q (q (w 0xbee0d882fa921b 0x169a289c4d90a25 0x17f439f45a789ba 0xe3e19c838e8e7f) (w 0xe2a1c6c3390719 0x69c101438b8672 0x145626c85148407 0x16a228bc4d90a2d)) (q (w 0x6a413945a989ba 0x9c60d4827084e7 0x156a137c1a904dd 0xcec201455b89b6) (w 0x100619d84008807 0xd620e6c1a50399 0xcdc1ab4359866e 0x132e0d584ca86af)))))) (q (q (q (q (q (w 0x1332264c1ab0991 0x25044b544cd8356 0x1a3e2fa868e9283 0x91245ac4ad1169) (w 0x6a433842458be6 0x1a0e40086828ce3 0x26da539c33914e5 0xce452d49b7834e)) (q (w 0x29be2538a6e94b7 0x23221f8c33b07e1 0x128436c48c9894e 0x24262fb89088db3) (w 0xa305c60b0005 0x180c001460d8c1a 0x181630280028c07 0x6d2001c6070005))) (q (q (w 0x193c0da46078c9a 0x193e32881b48c9b 0x6d2328c6530369 0x1a941a041b58caa) (w 0x17c63ab85f08683 0x18c231cc7490c71 0x1c8c31246318e82 0x18ce37786328c4b)) (q (w 0x1bca314c6a10c51 0x1d1435646538e8a 0x187e3a2861e8cab 0x1962315c7450c55) (w 0x1d1432f46598e8a 0x180e3a386028cbf 0xd02326c7470c99 0x1cec30243418e8e)))) (q (q (q (w 0x193e39d864e8c0b 0xa350c73b0d4d 0x1c6c32840038e36 0x18be373862e8ca3) (w 0x1ac2325c6e70c95 0x1b9c35c46a58dce 0x1ab637386c88d4f 0x182a358c6e70dc9)) (q (w 0x1b9c354460b8dce 0x1876349861c8d53 0x42306c6930c19 0x6cc00841ad835a) (w 0x68e0d180108367 0x420d7c1af0021 0x1fbc00841b18362 0x1ae63dd80108d27))) (q (q (w 0x42364c7f30021 0x1fec00846e58ffe 0x1bbe40180108dcf 0x42379c7f70021) (w 0x240de40118ec2 0x3600681bc8013 0x132a007c00f0379 0xcf426441bd867a)) (q (w 0x132e19e84cc8993 0x13220dec4d70379 0x135c26544c989ae 0x13362588a948997) (w 0x29ba38dc5f311fd 0x25b4483472382fe 0x115422586a88e77 0x1d061c28abe88ab))))) (q (q (q (q (w 0x178a3a2c3250b95 0x101453e47479502 0x3400481b08e93 0x1d8618583308eaf) (w 0x1eee20780af0b2d 0x1a523f7c5690bc5 0x18542bc47f39196 0x19d23fdc3330fef)) (q (w 0x108c2ce47ff8c16 0x260c0b048038b2e 0x9542bc48ff877e 0x29be113856e920f) (w 0x122254ac5e30bce 0x9242bc4abf82ce 0x2b1e069860c958b 0xcd2564c5ad154d))) (q (q (w 0x183437b4acb8fe6 0x2b3e30686ca959b 0xd2c28081bf09f9 0x2b4e05e816e95a3) (w 0x28ba56ac10514a5 0x1c2429c4a2f84ba 0x2b661f7848895af 0xeac2434adb81fe)) (q (w 0x2b7e2338ac895bb 0x2b862c489a30d81 0xcc2571c7f30661 0x108c2f34ae59152) (w 0x2ba6182874a95cf 0x1102575c3150bcd 0xd3452d4aed819e 0x1622578c35115df)))) (q (q (q (w 0x1622579c4c50b3e 0x157455e4af5937a 0xcc44ee85cc95ef 0x1b5c366869f0e7a) (w 0x1934381851295f3 0x2bf656684c895f7 0x10fc29c870d0da5 0xfe41c2834f098e)) (q (w 0x2c060a381a095ff 0xd62581c17b14a5 0x2a52582c60d0d66 0x3fc2454b078b6a) (w 0x178a585c37d1613 0xdf42434b0d8b6a 0x18542bd4b0f87de 0xa7c2f44615866a))) (q (q (w 0xa7e14f85ba9623 0x2ea36ec9a30db9 0x2c4e0a8814d013e 0xa7e2f1829f0bd1) (w 0x2c5629c82130ab5 0xa7a58bc60f0e31 0xcc258cc5e3084e 0x146c27a4b1b8326)) (q (w 0x2c7e1bc8582963b 0xd442218017077d 0x2c8e26785449643 0x9d4592c5b30b2d) (w 0x15742b48a62964f 0x2cae1d283b89653 0xee401e80170c19 0xeb41d04b2d877a)))))))) (q (q (q (q (q (q (q (w 0x2cc61ce848a965f 0x1272599c2a704dd 0x13d259ac6a10dc6 0x1bd42644b37898a) (w 0x157c1ca85449673 0xee401e838e9677 0xea45594b3d877a 0x2ace28185750af6)) (q (w 0x2cfe1d483a50a71 0x8225a0c60f0e09 0x13c2a64b43843a 0xdd427b4b458916) (w 0xbe42f4437589fe 0x16cc13b8596968f 0x2d2e34a83349693 0x2d3624580ad0821))) (q (q (w 0x2d3e1a383951556 0xa7a5a8c37d0915 0xe842454b538ad2 0x298c208800b015a) (w 0x2d5e4ee833096ab 0xaf41984b59919e 0x234646884bc96b7 0x2862016c02d03a9)) (q (w 0x122424583ef06fa 0x13dc01684f49433 0xaf422385da805b 0x177415a802c96bb) (w 0x111215ac4f71536 0x15125afc3fd01a6 0x147c27a4b618abe 0x13d41b98aa296c7)))) (q (q (q (w 0x2d9e06488c896cb 0x17a25a6cb4d090d 0x12224cdc5651336 0x146415a4b698252) (w 0x16dc16c85d896d7 0x29d61ca8a7496db 0x15945b7c3130bd1 0x2dce18885e696e3)) (q (w 0x183435d4b758b6e 0xef459e806f00ea 0x162259ec34f16be 0x17a25bbc7511346) (w 0x17725bcc5650632 0x2dee293858303da 0xdf42a54b7d8aba 0x2dfe4de874e8a97))) (q (q (w 0xb25c0c5630bc5 0x102c2ce4b839536 0xad626782b4970b 0x121a5c3c54f0bc9) (w 0x15a45544b89875a 0x2e362028b8b8692 0x182a3ddc7bb0b29 0x5c419a4b8f812a)) (q (w 0x236c2108b4c9723 0x2e5621088da9727 0xd225cbc3911699 0x87c1044b998726) (w 0xd142da8a249737 0x2e7e2118348973b 0x16242c7828d0b51 0x2e8e2da83489743))))) (q (q (q (q (w 0x236a5d2c2510c1d 0x114c5764ba78846 0x2c1e583834895db 0xd225cbc347172d) (w 0x7c1ac4b0d961a 0x2d825d4c441087e 0x7142744b618726 0x161c15641c58a12)) (q (w 0x2eb606d81629757 0xd225d7c2890ce1 0x140427e4bb18812 0x2ed62d685949767) (w 0xd225dbc3cb1395 0x2ee62ae83771472 0x9fa5ddc0db1169 0xdf41e34bbd852e))) (q (q (w 0x2f06339826e977f 0xf1a376c6ed097d 0x74c5524bc386be 0x2da62058b68954b) (w 0x2f160e9835f09f9 0x2d4a375c6eb097d 0xd6c5b14b53868e 0x2f1e1d7834896c7)) (q (w 0x179c2f183af14dd 0x148416d85d89793 0x2f361a3856e9797 0x5ba5e7c3f90881) (w 0xfe421f4bd1823e 0x3241fc872497a7 0x26ae46589aa8e4b 0x179a5eac5b70bb5)))) (q (q (q (w 0x109c2ec4bd78b6e 0x29960638a6497b3 0x28b42da857d0bc5 0x1b3a5edc5b50bae) (w 0x18641784af595ea 0x2f7e34082ae97bb 0x1cda5f0c3c91421 0x133c46e4be38c16)) (q (w 0xa405481ac97cb 0x181c32f820297cf 0x2fae08f87d897d3 0x1e0a5f6c18f0f05) (w 0x206a5f7c81b08b2 0x6243c14bf185aa 0x2fd6267854c97e7 0x23f25fbc1870f05))) (q (q (w 0x4845f548fd8842 0x42c087860c97d7 0x8fc121860697f3 0x434088860a97f7) (w 0xc1c166833097fb 0x8fc12181b497ff 0x3c00687d89803 0x9361268ba48fb3)) (q (w 0x1f6236cc4950db1 0x10842ca47d98012 0x3243c14ba5884e 0x30162678ba49807) (w 0x103a5dfc063177d 0xebc2a44c078842 0x302e14b85e69813 0x2e4a606c03d14e5)))))) (q (q (q (q (q (w 0x2b42434b93872e 0xc5c2f34c0f8916 0x304e2338a2c9823 0x1d5260ac42708d9) (w 0x27c0a84c178bfa 0x88c2f4409f829a 0xdec1a442238442 0x306e00580ea9833)) (q (w 0x5240a5822500c1 0x4142568160983b 0x30860e482ae983f 0x162a611c1bf09fd) (w 0x19e42c44c2584d2 0x30a632786b6984f 0x15ea615c54f0af1 0x8da383c53f0e0e))) (q (q (w 0xeac1f44c2d8cde 0x17bc16289e4985f 0x2532618c30b13cb 0x253c19a494d858a) (w 0x30d605381b09867 0x16742ca829904fd 0xb144a78330986f 0x26d24a7c5ef0616)) (q (w 0xb143c44c398422 0x25362f7894c9877 0x752619c2c51865 0x75627a84ff03d6) (w 0x21a461ec3d90ed5 0x1e3261fc249048e 0x2b342654c41858a 0x7ec00b809704d2)))) (q (q (q (w 0xabc15584ed03fa 0x19dc45382350472 0x17bc19a8695118e 0x7f411a4acd8392) (w 0x1a2634482f09887 0x62c1994c45846a 0x278c4074c478616 0x31260c3878e93c7)) (q (w 0x21d4625c3d90ed9 0x2302626c249048e 0xdf43834c4f831e 0x20c1ec83c710ea) (w 0x14fa383c96b0bde 0x231c4ce8237177e 0x1db40c783350d2a 0x13f426285010e0e))) (q (q (w 0x1c1e62685ef09fe 0xf0407580a50915 0x5ac1e340a586be 0x1c1c43983970916) (w 0x29647c896b014a 0x4cc3f680871785 0x25ac1cb848b026a 0x26fe09a89be82d7)) (q (w 0x1c1c1af83c302de 0x5ac439896b014a 0x21c43c782c511f2 0x2960df82a30392) (w 0x208a1e1c32112d5 0x5ac43981fd063e 0x21c447c896b014a 0x2961e1880f0392))))) (q (q (q (q (w 0x14fa383c3970915 0x9a44f24bbf898a 0xd2c566887093cb 0x6d41e384cf0586) (w 0x182c43b83970a9a 0x99c12f826910e6 0x7cc0fe81f503f6 0x231c343823505de)) (q (w 0x20dc2f783330d2a 0x21e2566c7eb10de 0x13144388a250df2 0x15340b58b95174e) (w 0x7cc0fe8873072e 0xf4c1a48c4510ea 0x62c3b683d9079a 0x21c1858c4d159a))) (q (q (w 0x26fc41187ab0026 0x25ac07f8137024a 0x2941e1880f11f2 0x1be61e189e282d7) (w 0x8e4157806315a5 0x2ea4f1c8c70cee 0x2b4e05184250542 0x1eac244814b0bce)) (q (w 0x1a5419783050616 0x17bc62686f913c6 0xf0c40788f912d6 0xc7c411816b014a) (w 0x1512052c94312d6 0x16320b5c54d1736 0x129402643c393d2 0x91c4a6404d814a)))) (q (q (q (w 0x25ac04389408df3 0x294251878a9283 0x7f40fd8afc929b 0x1d3413482370b1e) (w 0x71c34a885d118e 0x269c19a83ef0816 0x91c39584891342 0x1da4405896d0322)) (q (w 0xc8418f87e31066 0x23e42f780930266 0x20c03180a50946 0x25044a6896b009a) (w 0x1cac405404d809a 0xc8405284a30323 0xd2c276494192d6 0xf1c26288570382))) (q (q (w 0xe5c2a684cf036a 0x7d40fd88590c16 0x229c17881f303fa 0x97c13386950d0e) (w 0x27844d6833110ba 0x4c0c6830b1282 0x247c405896d0f4e 0x250c3f1883310aa)) (q (w 0xc7c07f8125026a 0x25ac2f7816f0642 0x13405284a311f2 0x13fc4ce8bbe9283) (w 0x72419888570d2a 0x25b40fe894f0616 0x6244b585ef063e 0xf1c1cb885906fa))))))) (q (q (q (q (q (q (w 0x294251894311f2 0x128c395494d809a 0x724507494f814a 0x29741e888571402) (w 0xc144f243d387a6 0x1094202814b10ba 0x7f41e983490912 0x25b41cb819310b2)) (q (w 0x49418f83c71272 0x1e2c4a7894d0f4e 0x23e44b580290056 0x128c4a180bd009a) (w 0x4d424543d3814a 0xf4c405494d8732 0x250c4a6891f01ca 0x29425188f912d6))) (q (q (w 0x24ac15840a59282 0xf4e02e814c81cb 0x294099896702dd 0x13647c896b009a) (w 0x2960e581c31369 0x16324a0c4c70b11 0x9a42c6494d8d16 0x259e2a78548929f)) (q (w 0x163232fc65f0c0d 0x19bc11a49a1937a 0x26b613482aa934f 0x8d24f1c2491585) (w 0x135c4da49e58cca 0x19dc15549e9867a 0x8b41764a0f8d2a 0x293c14d82dc9587)))) (q (q (q (w 0x9c27f4b9b8bb6 0xf140b54025804a 0xf164b38578804f 0x12242f58ad3029d) (w 0x22c092854f00aa 0x1c2431387a70a7a 0x199c33683050616 0x21640fe8237119a)) (q (w 0x5c42f7837d072e 0x17ae092848a80ab 0x7f44cc83c510b1 0x311c466869b03e6) (w 0x1542f587a70616 0x5c44b585ef12da 0x128c47c8943009a 0x1460d40558496))) (q (q (w 0x25ac18f80548c4f 0x21644e983c480ab 0x7cc0fe8999078b 0xc2c19988cd0d36) (w 0x92402681710bde 0x199c18f881e8ccf 0x1543b481990f4e 0x156251804d12d6)) (q (w 0xf12333c31f12d5 0x266417881f303fa 0xccc34a869b0d0e 0x3fc09287a70616) (w 0x25b447c81710bde 0x13425182490cce 0x274c24543c592d6 0x13ec42b466d91f2))))) (q (q (q (q (w 0x6fc26284e10a02 0x266411a853f0af6 0x1a5434d88c7133a 0xde42ee885e89f7) (w 0x1e2c1f6899705aa 0xc2c15e87a70332 0xf0427d8333066a 0x7f42b881710bde)) (q (w 0x18c1e2866d10b2 0x924333896d00aa 0xdf44b5804d0946 0x15647c89430722) (w 0x26c12f855313d1 0x15424543ed8072 0x203a02ac3c511f2 0x17bc4f183c58642))) (q (q (w 0x154026817112d6 0x199e4fc853c89f7 0x7f427d8695133a 0x1e3c1be839710e6) (w 0x25ac18587ab0bd6 0xc1402a88f91286 0x26fc0098acc89f7 0x18c439866d01fe)) (q (w 0x25ac11a823903fa 0x1a5446388f91286 0x5c402a82490666 0x259e2f784fb009a) (w 0xbc429f83ed0a79 0x1a1c4ce823705da 0x71c0e081fd118e 0x259c1be88730d2a)))) (q (q (q (w 0x59c245866d0666 0x5c44b585ef101e 0x9243f588f9009a 0x3f202ac4fb00aa) (w 0xc8402a43ed8166 0xc7c4b6405592d6 0x21d202ac96b00aa 0x13ee02a885b0946)) (q (w 0x160a4b3c1c910e1 0x153c11e895d12fa 0x14f41998331098e 0x1a1c38686950a7e) (w 0x9a40b882ed0d1a 0x15ac0518aba8d1b 0x179c24485e913ee 0xc1418587a70332))) (q (q (w 0x272a051c85d0d1a 0x7f4051868d949a 0xe441cc866d10b2 0xc84405848b06fa) (w 0x250c0b3831f12da 0x13447c805509f6 0xd2202ac5ef12d6 0xe4434640a3949a)) (q (w 0x1340b384fb0916 0x13ee4a188f912d6 0x1a1c34a8c4d0665 0x250c0b885ef05da) (w 0x59c336887303fa 0x13ec43b8269009a 0x128c407831f12da 0x19b64b5832100aa)))))) (q (q (q (q (q (w 0x1be2346cae70911 0x6643c7876d019e 0x9a4336830b0f56 0x128c40784fb10ee) (w 0xc8418f896d00aa 0x136026817112d6 0x30ca02ac51909ed 0x13ee0c785ef019e)) (q (w 0x132336c4a90f1a 0x24ec336876b07ae 0x12a449d8c3f0952 0x290c0c789e28cdb) (w 0x16c42cc46f98bde 0x974134886b0812 0x12a4067878c91f3 0x250c62082ac9287))) (q (q (w 0x13f41af8a2b11f2 0x19dc4cc857b0a02 0x28fc37c86950d36 0x29143b5824b063e) (w 0x17bc1ea83d71452 0x6fc254892f009a 0x24ec33681c91482 0x14642bd8a448cdb)) (q (w 0x23e6190880c8df3 0x19b6254892f0cda 0x1344a1cbe10985 0x25ae1348c3092bb) (w 0xb7a47cc0cf11f1 0x155c30342df8642 0x2cc05885790bfe 0xc407d80f9005e)))) (q (q (q (w 0xb7c497402f8bde 0xdbc1f681b48167 0x1c140068515041a 0x183430582d905b6) (w 0x33c06180cd101a 0x20d43f38863005e 0x16f415e80370952 0x1aac02d808e81f3)) (q (w 0x2c406682df8c1a 0x144407e80fb016a 0x1f9c43180f903ca 0xaf401b84a9106a) (w 0x2c403282de816b 0x7940ee80f70472 0x1934186814480cb 0x23c1d4855701ea))) (q (q (w 0x1c0c1a0805b0af2 0x115c21a80650a2a 0x2cc2de80b5089a 0x20d43f3886309be) (w 0x66c3d4866d006e 0x18e434a88c71486 0x266434c86310d2e 0xaf419a869b0c4a)) (q (w 0x1dac12381710bde 0x24bc02684a9033a 0xf1c1e7836280cb 0x23e002839b009a) (w 0xcd434d89991589 0x1dac12381710bde 0x12a4026892f033a 0x10e421680308163))))) (q (q (q (q (w 0x167c26085d68167 0x2cc554886b1282 0x219c058854f0aa2 0x2904281886d011e) (w 0x20d43f3886300ca 0x1ea43368085006e 0x1a543a68a430336 0xaf419a86990c62)) (q (w 0x1dac12381710bde 0x6741ea8a450952 0x196026893b125e 0xc621e84330061) (w 0x23c058c4c710cd 0x24bc04284df09ce 0x1942bd40b39276 0x266449d83d5148a))) (q (q (w 0x17bc15e83350d36 0x6743b5824702e2 0x196497804d0952 0xc40598aa910d5) (w 0x14ac018c54f0aa2 0x1f9c43185710aee 0x66c3d48037106a 0x18c434a88a71486)) (q (w 0xcd434d89990d32 0x91c0b885ef057a 0x1404026819d0ed6 0x12a4433806503de) (w 0x19b44978085011e 0x2912059c4df1276 0x13405980b587aa 0x17bc50140b39276)))) (q (q (q (w 0x3d437c886c81eb 0x19428080b31482 0x1a6434d88bb1332 0x5c42f782bd066a) (w 0x6743b582471486 0x196497804d0952 0x2ce28085ef0df1 0x218c2f780310aed)) (q (w 0xdc25488350fce 0x29040478867016a 0x266407a886d0166 0x1a6c45388bb0c62) (w 0x17bc19a86950d32 0x5c449d866d010a 0x91c521819b0f52 0x134254819d0ed6))) (q (q (w 0x176a018c501125e 0x28a4260808f8b6a 0xc416a886d009a 0x1942548a431276) (w 0x13426085dc8063 0xba018c03100ca 0xf54522850f11f2 0x22ec318899901ea)) (q (w 0xb5419a86990d36 0x91c018886d08b2 0x6743d4876b1486 0x1342f781710336) (w 0x12a441a87e710c6 0x24ec497866d006e 0x11644ae886c8063 0x196018893b0952))))))))) (q (q (q (q (q (q (q (q (w 0xbc319869d1181 0x20d43f3886300ca 0x12a433688f9006e 0xbe1258185125e) (w 0xbc393869f1181 0x257449d402f830a 0x19416a886c80cb 0xbe01884a9005e)) (q (w 0x189a032c3d50099 0x13ea059c16f0642 0x92c19089490382 0x24ec4978065148a) (w 0x24ec0328a45005e 0xbc1eb876a805f 0x1e3449d84a9009a 0x484059402f8952))) (q (q (w 0x214018802f0f52 0x12a449d892f0cda 0xcd445e8a04805f 0xc62f782d508b2) (w 0x16602b80591369 0x1d5a059c5ab04f1 0xa5417e85470aca 0x2d62ed8a4f121a)) (q (w 0x16ac2cb82f50bcd 0x243460c85d881eb 0x165405780b501ea 0x179205ac5ab0b2e) (w 0xa543ab85650626 0x3d62ed8a4f121a 0x2e0407a8ba50169 0x16ac2cb8595015e)))) (q (q (q (w 0x151c1d6854c816b 0x1ac03c875c81eb 0x1f0c033876681ef 0x1e44ca40f781ee) (w 0x3ee4b3880e81f3 0x1e9207ec0db0881 0x51640e87c30206 0x20ac3e881030f65)) (q (w 0x221c1a783be83bb 0x17e42ba41e59096 0xb7e4fe85f084f3 0xd8e00680090dc9) (w 0x3c00680090fb9 0x2400686b886df 0xdd41b043ed801e 0x10ce26784fe885b))) (q (q (w 0x13fa21cc4cf09ed 0x11943c6443d8696 0x15742c144fb90da 0x14ae1c283b88a23) (w 0x5422abc3850775 0x16ac2f246258762 0x18ce26388128c63 0xe1e1c3837f07e1)) (q (w 0x1df231cca0f065d 0xf8c1a4466d831e 0xdec55743e387ba 0x1df234bc5d90bb6) (w 0xd1c1f446e588ca 0x20d628185768df3 0x25c59948f98492 0x195430349418512))))) (q (q (q (q (w 0xdb400a80329293 0x5604684bf077a 0xce2ae8b1113bd 0x17a2046c5190b05) (w 0x88458f436d8ad6 0x1f3a4b3c56b06da 0x17f446681fd1336 0x1efc18287c9185e)) (q (w 0xc643ce818b0626 0x17a43ae824701ee 0x232a4b6c56b12ce 0x25dc6238695128e) (w 0x25b451685e30b6a 0x1d7418987bf048e 0x15ac2f483190f3a 0x1f1422886ea92db))) (q (q (w 0x178c3ea859f0dd7 0x1f2402683cb161a 0x17f42c1850107aa 0x62c4b683d50f92) (w 0xc643ce82210eba 0x25b62b589670bd2 0x1f542c185010dd5 0x17f458685e30b3e)) (q (w 0xf7c02687c9031a 0x8843ce896d07ce 0x15ac4b385e90632 0x259e2fe8a8a8dd7) (w 0x6824b6c1930ef9 0x234a4bec5e7062a 0x134223877d0326 0x162a4cbc5fd096a)))) (q (q (q (w 0x304c3e449bf96fe 0x114c3e24997932e 0x1f242fe819311a6 0x16d43be8a2d009a) (w 0x265e1f68997149e 0x263c4df49cb96ea 0x13dc3de87cd04d2 0x177426a81e905b6)) (q (w 0x1f4c2cf852716fa 0x17f44e587bf0b56 0x263e52784b5009a 0x1f2451685b5149d) (w 0xa6c2f3498f931e 0x17924e5c5b7137f 0x272c2ed49d38aba 0x263c1f689fd8b6e))) (q (q (w 0x280e3f78a10931f 0x1e740c385fd11a5 0x111c3be85e7062e 0x174450187c9009a) (w 0x263e4c7852707da 0x1762501c5b70bc5 0x265c2db85e70536 0xe14240498f931e)) (q (w 0x265e1f283488903 0x139a37ec6fd09cd 0xe41784a05984e 0x7f44638687046e) (w 0x28ae0fe853a941f 0x6263ce81890ef9 0x28fe1bd83731189 0x73c13f800b02d5)))))) (q (q (q (q (q (w 0x16742d78a5507da 0x2c8a520c4cf0b2a 0xd24521c3930ac6 0xfb2522c35b180a) (w 0x2a2e26785af1536 0x2d413a8a9d07d9 0x133c5228a8b0b2e 0x1ae41c98bb0948b)) (q (w 0x291410f82051646 0x1ae2522c35b06be 0x3d41cd83490812 0xd7c2678a450a9a) (w 0x148427b4a4586b6 0x2c8c2b38a4107da 0x16bc1a480f50726 0x133c52285950b5a))) (q (q (w 0x53a2b3c35b06be 0x424176879d060a 0x17cc3a78a851262 0x11c3df855d0fa2) (w 0x15340f98a55009e 0x24bc35c839b1646 0x101421284090f8e 0x29f4267880304ba)) (q (w 0x159c3ea8a430692 0x11e267835f06b6 0x17a20a7c0530411 0x150c0a78425843a) (w 0x29063a483488acf 0x103a2b3c2fd0acd 0xd241ca8361000e 0x2af420586b89487)))) (q (q (q (w 0x200c521834306ba 0x150c02985670b3a 0x8e21aec047099e 0xdc452045679252) (w 0x2906267835d01ea 0x29041cf800506c1 0x133c1ae80f506e2 0x26642ba435d808e)) (q (w 0x1df422c843f0da6 0x1f442ca85f307de 0x1404549855d0b62 0x1f1c25587c51546) (w 0x11c3e1834b099e 0xd74591854f0faa 0x2c8c3a48a92808f 0xdc402384cf06ba))) (q (q (w 0x15944878970808f 0x165c13a8a9d07da 0xd7626785ab016a 0x2c9c1f64047808e) (w 0x7ac002820503aa 0x11c46284cf09fe 0x165c13b8208840b 0x87c1f682778b66)) (q (w 0x231426784ff03d6 0x9da3a4c205008e 0x81610284cf0376 0xfb410e87490bd1) (w 0x133c27f81eb040a 0x169a102c047118a 0x904307845f0e72 0x15dc12285cf0b96))))) (q (q (q (q (w 0x19f433b89990e7a 0x1ee43be82cb0556 0x17cc27f81bf0f96 0x165c12e82750f7a) (w 0x1f441f682870b66 0xd742ae85650faa 0x13fc0f585010b0a 0x151c2a78047118a)) (q (w 0x1f52023c4cf040a 0xc642f642058bba 0x17f41628aca848b 0x23543a942758326) (w 0x11643c24277898e 0xde4298435d905e 0x14c622888ec88bf 0x14c43cd845310f1))) (q (q (w 0x1d2646c88528a63 0x19e627386790b1d 0x23561a2834707d5 0x1d26298874910bd) (w 0x23661a3856f0bd9 0x23b61ea83e701ed 0x1df2487c0470fa5 0xe8c4514a41819e)) (q (w 0xc843df4a438686 0x6543e44a45863a 0x15e2482c9050eba 0x158c2f44a5593f2) (w 0x2a2e03c880894fb 0xd22549cc031015 0xebc2f385b98b72 0x179c1d78a0a955f)))) (q (q (q (w 0x1d5a55dc3770bd2 0x12c407e4757801e 0x2b362548bce81fb 0x1d02535c4ab14d5) (w 0x12b447d47418956 0x2b4e2588b5e91f7 0x2eb256ac17315a9 0x129c60b4ae78962)) (q (w 0x27a60d589e89623 0x23e2599c5f90979 0x17f458d48f98be6 0x25ae0c3896a9637) (w 0x2a32590c4af1641 0x12b43924a8d8bf2 0x2960d280a48e4b 0x1cea5afc4671699))) (q (q (w 0x17dc57c473b930a 0x2be62598b3c930b 0x3b200ac4a50029 0x2bb2074c0e9000e) (w 0x12a45e940ed8946 0x2bb625283ba8947 0x278a599c4a51665 0x129454649e38bf6)) (q (w 0x2bfe2578afe951b 0x1d2a559c5f31565 0x1c09e4b3d8616 0x133c5504bad800a) (w 0x131c2744aa1918a 0x2efe1a784ea9763 0x15125e1c6f70995 0x14520a7c547029e))))))) (q (q (q (q (q (q (w 0x140c44845159682 0xc6c2f34bcf910a 0x3400786ee97a7 0x10b427f4c038012) (w 0x141cd8600885b 0x30661c2853e982f 0x1df260dc3f90b11 0x3c0d94c2788b2)) (q (w 0x6b2618c009001a 0x19443484c3f801e 0x2fbe5f7880a8d23 0x122a622c5030b95) (w 0x11645664c47825e 0x17a45e685ba98a3 0xddc2ee45bb8bce 0x92c3ae4bcd86f2))) (q (q (w 0x123e1be848e98a7 0x1f3a62ac1cf0859 0xab2023c7d3008e 0xb6c6184c5784d2) (w 0x7244ad4c5985b2 0x24fe49f832e92b7 0x3fc1f7894d05e5 0xcba4a6c48b090e)) (q (w 0x6ba332c2370cca 0x1f8262dc00f0012 0x1f86007800d0012 0x317642381c91011) (w 0x23ec62fc1030f51 0x14640164c6182c2 0x31962d585d898c7 0x21824f9c1fd13e5)))) (q (q (q (w 0x317a633c843070a 0x1ac4264c5f8226 0x36c063878a98d3 0x20140fe881498d7) (w 0x31be2fa88d098db 0x3400780090fd9 0x31ce2fa88d298e3 0x31d608481130f39)) (q (w 0x1e143df80c9103d 0x2a4e6358a9298ef 0x202263cc0c70f25 0x23ea2abc8150aae) (w 0x1b2263dc23711e6 0x31f6006800f0012 0xeea1b1c00f06c5 0x14f2494c2371252))) (q (q (w 0x19c63d4c7f86fa 0x269e4d385f098f7 0x320640d81c91115 0xefa47fc4b311fd) (w 0xaba641c34f00f2 0xec61c4c8581b6 0x15da643c239046a 0x27941974c899132)) (q (w 0x13a42cf8a2e93cb 0x24ac50485cb1216 0x9241994a2f9176 0x32360be878e9917) (w 0x323e162817d0661 0x254648c2670561 0x76c14881b49927 0x16dc4c3429189ba))))) (q (q (q (q (w 0x325e03c8842992b 0x17342e5836b0a25 0x91c03388b89933 0x253e1fc894e9937) (w 0xeec1a783851109 0x7244424c9d877a 0x327e11c8901102a 0x32862fd85f71129)) (q (w 0x328e3c9817d0f99 0xef2565c2c71595 0x1345744ca5869e 0x19c0b04ca78bfa) (w 0x31ea655c1131953 0x19c3e24c7b83fa 0x32be16a8b1a995b 0x173a658c8bd065d))) (q (q (w 0xec1014cb38e92 0x12fa65ac2350472 0x270419a4cb788c2 0x8dc00c81cc9383) (w 0x2a4c3e24cb9846a 0xb24160860e9977 0x32f60be878a8583 0x32ce27b85011965)) (q (w 0x32e265fc3750691 0x156265cc6070cb2 0x1c3429d45598752 0x330e1cb8c0e9983) (w 0x14fa012c0250859 0x1a1c4ce82f11616 0x331e08785fe998b 0x17c2664c5190bb1)))) (q (q (q (w 0x60c5714bdd97ba 0xe4c2a444a7894e 0x251c1cb892e9997 0x333e210846c999b) (w 0x334654182a714fd 0x334e2ce8803081d 0x13442f874918e5 0x35c2ff4cd590a6)) (q (w 0xc5c18c87e499af 0x336e28e851099b3 0x21424dcc59f1371 0x337607f81130916) (w 0x16a266fcabb0985 0x119c2614ce18832 0x167c4ef4ce3945a 0x339e08b8a8499cb))) (q (q (w 0x172a0a8c42902a1 0x20d4281854f11c2 0x33ae2d585e699d3 0x2342676c68713dd) (w 0x35c0b14cef892a 0x42c08785ff00e6 0x2c446688bfb0c2e 0x2c460c184a70e96)) (q (w 0x2c4658882bf094d 0x28b2668c1fb0bfd 0x33c642d8adf95be 0x8ec27681fd0995) (w 0x18ac06f8017003e 0x97c1338bfb0ca6 0x72415582af135a 0x13b41b4851699e7)))))) (q (q (q (q (q (w 0x324c5414cf589d2 0x324e2f8868104ce 0xd5a67bc3e70ed1 0x167c61243b7876e) (w 0x2e0c2eb885d098a 0x202c28c8c13056a 0x91c67b885a856b 0x7041554b838492)) (q (w 0x56415842c98592 0x42c6634c258476 0x335a67cc607198f 0x7044d94cd781a2) (w 0x33ee0fa81fb038e 0x71216fc1fd05bd 0x99c4d9860d1786 0x33f62fe8b109787))) (q (q (w 0x28246578cf3065d 0x1d4434f866f0d02 0x28a67fc5fd0be2 0x15740928b1f1496) (w 0x9240c6885b0f4e 0x17f41978331047a 0x257c67e8cfe9a03 0x1f8c42a883310be)) (q (w 0x33f64058853009a 0x17f41978b1b19e5 0x216412e82de9637 0x131467fc0b512de) (w 0x16ac2ec850109d2 0x202c3a88a090392 0x3416288885a9a07 0x13ac11e82490a02)))) (q (q (q (w 0x182c00b801f0472 0x21640fd81f5036a 0x9a416f82ed0562 0xb0c15f8d0310ba) (w 0x1a045048b1b057a 0x324c498869f0cde 0x1d3c58885f10ea2 0x1343f188551066)) (q (w 0x202c0e488530bfa 0x25c2588c81f19fa 0x7cc0fe88590aba 0x18bc06f80170476) (w 0x8fc12f885b036a 0x242c15782490486 0x19bc3408caf065e 0x17c42538c930d3e))) (q (q (w 0x202c40f87e310aa 0x2c6e42985fd009a 0x21744d686810be1 0x134405881f1636) (w 0x216258dc8530bfa 0x21440de8d010a7e 0x2fec08b80410ca6 0xbb4178825f1366)) (q (w 0x1f14197823f045a 0x129c49887090d3e 0x20cc2c2874f0be2 0x13440f87e310aa) (w 0x7040e388530bfa 0x8b41974c939016 0x24c434f82ed195f 0x2174134874f0be2))))) (q (q (q (q (w 0x202c40f8b1b1926 0x215c42985fd009a 0x2c6e588885f12be 0x8f4124808d10b5) (w 0x7f429d82350a9e 0x33f626284cf10b2 0x17c4384866f19fe 0x15a41a44cff8e9e)) (q (w 0x33fe67f88569a03 0x33fc405872b1925 0x207c02688530bfa 0x33fe2da8bb69927) (w 0x33862c58ce10b1d 0x183c32987390992 0xb0c15f8d038c0e 0x341c65782aa9a0f))) (q (q (w 0x1a7c34082ed03ea 0x1d3c2f88931137a 0x324c42e826905be 0x202c40f87e310aa) (w 0x16f442985fd009a 0x32be26780b49927 0x2c465888c931635 0x1a3c4b3841f0b4d)) (q (w 0x1b439c8cf308ca 0x5c12189b30c1e 0x26b4172823b046a 0x22ec504890b055e) (w 0x17c43a8866f0d02 0xc1c18485fd0392 0x1c41ec883e8d1f 0x90c4d9885b0ed2)))) (q (q (q (w 0x8d400b8249048e 0x242c15782e50476 0xc243f188551066 0x165c4dc84f692cf) (w 0x92448049b9899e 0x14ec1d3803d0ab6 0x26cc4dc88590a7e 0x1c64419825d05ca)) (q (w 0x1f8c18488550c1e 0x133c6594b1b860e 0x257c42f88530bfa 0x2a140208b8e9927) (w 0x324c42c81fd0a7e 0x194c0de8b1b150e 0x71c0e081b50c0e 0x1a0445d8967037e))) (q (q (w 0x17c43a887090cde 0xc242fe85850e9e 0x257c3478857060e 0x1344298b1110be) (w 0x21543f1881f1016 0x7ec67349679066 0x168404c84010c16 0x1d3c4de858b0b1e)) (q (w 0x64c66a46ad8d5a 0x2a14663809501be 0x194c35684c903fa 0x71c0da86070c5e) (w 0x2a1c34089ad0592 0x259c42e82690be2 0x1f8c42a88330d1e 0x214c2fe804d1016)))))))) (q (q (q (q (q (q (q (w 0x207c58883070612 0x242a347c95f10be 0x1ab60e488f91436 0xf0a33dc67b1215) (w 0x7ec00b860b0132 0xc940da82350472 0x9a44d682b10586 0x19bc3408ceb10ba)) (q (w 0x7243a785f1137a 0x1343f188551066 0xc2418288530bfa 0x310c6834967860e) (w 0x9a418482ab064a 0x199e02086669437 0x199c305809d0785 0x338426481fd150a))) (q (q (w 0x181c30786530e72 0x286c0e381c1036a 0x1c244de866f0d02 0x2174134874f0be2) (w 0x2154419896719d6 0x214c2fe804d0fc6 0x16f41838309060a 0x202c40f8b110d1e)) (q (w 0x14042818d048787 0x7c11c84eb047a 0x154c51544eb802e 0x14042bb885a8d1f) (w 0x25c427b89d90a9e 0x168c2c54967899e 0x286e37a81b50992 0x2c1a588c0171365)))) (q (q (q (w 0x182a58dc345068e 0x8d25c7c07300da 0x2bc13f4c4383ea 0x32ce2d885e69927) (w 0x339e10a82190af1 0x229c5e184eb055d 0x7ec0fa88c70cee 0x2e0c19789e50d2a)) (q (w 0x1f8c42a883310b2 0x2792275c1c90bee 0x13ac5e1c1fd1706 0x18e2275c1c90bee) (w 0x9a42754cf39706 0x13ae0e485f719e6 0x924682ca2d10b5 0x1c746748d049a0f))) (q (q (w 0x8d433488c71176 0x21742f385b11a0e 0x7242fb826905ca 0x216a674c4eb060a) (w 0x17a42a7855d0d5a 0x7f45c182348d5b 0x19f449e86ad10b2 0x13ac1828ce91216)) (q (w 0x143c58844eb8392 0x27642e582af10b6 0x7d42cf86771176 0x1a5434c81f303f6) (w 0xcbc49f89e50b2e 0x21544198b83099e 0x217412e85f70fc6 0x2f0c42c46ad84d2))))) (q (q (q (q (w 0x13ac42b85f70d5a 0x202c1e1885f12be 0x32c44dc46ad903e 0xe2a4dcc5f71706) (w 0x14fc2aa8479076a 0x1bd435d81bd1456 0xbc44d9860b0c1a 0x1a1c4ce8a0f1196)) (q (w 0x9a419786650d2a 0x21645c183b584ce 0x71c0e08cfb1372 0x9a442e86ad037e) (w 0x1f8c42a883304ba 0x257c27588570bee 0x207c40583c310be 0x286c4b3885c88f3))) (q (q (w 0x7cc0fd81f50c16 0xab417782ed012a 0x19dc343874d1332 0x2e0c19786950d36) (w 0x1f8c42a883310b2 0x71c0df84eb10ae 0x15562fb8cf30382 0x1a1c34a8b83065d)) (q (w 0x11e42aa81fd05da 0xf0c42f895f0bee 0x231223cc81f1016 0x1f941a4852306e2) (w 0x13ac42b8b790ac6 0x16c42f4885f12be 0xc2c3d385e70b66 0x217423c83050786)))) (q (q (q (w 0x148e40f880b04d2 0x111c2aac1710985 0x1a54332c5cd066a 0x8d433488c71176) (w 0x130a334c5f71a0e 0x17342238d071722 0x1c44385869f1176 0x181c32981bd1456)) (q (w 0x148c42c86690382 0x179c2a7859f0b62 0x9a4172885d0bd2 0x13ac2fb87e310aa) (w 0xc14405885f12be 0x207c23c83070612 0x16c465f45238786 0x25406f4669899e))) (q (q (w 0xbcc2e6815d01e2 0x1cf44d48335046e 0x2dfc34f866f0c32 0x21742c587330e9a) (w 0x18bc32984c90cd2 0x71c0e081b50c0e 0x1f8c42a867b037e 0x167c42c88570bee)) (q (w 0x19f44cc857881e3 0x182c060878a82bb 0xb2415681c7036a 0x3c40fd815d1216) (w 0x153c2ae856310b6 0x21645c185e90bce 0x17dc3f188551066 0x2e0c33d40c189d6)))))) (q (q (q (q (q (w 0x254333860a81e3 0x1d3c5438a850e12 0x1992317c7e31066 0x1c44385869f1176) (w 0x179c2a7859f1456 0x17dc2c281bd0bd2 0x199e1ea893a8ccb 0x14f438588bb1931)) (q (w 0x167c2a7894d06fa 0x216c33385e70bd2 0x19a60cd8cba8ccf 0x11b421482290add) (w 0x19a451a84c3075e 0x17a42a7815d055a 0x199442e86670ae2 0x70429984eb0bee))) (q (q (w 0x202c42f81fd01e2 0x199c659885c82bb 0x18bc0ae8d070492 0x181c30786530e0a) (w 0x3c40e381c1036a 0x1e9c29180c103fa 0xc14184830b060e 0x257c2fb84eb08f2)) (q (w 0x202c40f87e310aa 0x33aa060c85f0786 0x32bc42c40f1860a 0x70442b83b502bb) (w 0x20cc4f281c9038e 0x8a640587e310aa 0x13b428586b3076d 0x215c4d9860d09d2)))) (q (q (q (w 0x24fc1578cfd0196 0x8a40fd81f519f6 0x974133896f098a 0x202c3f188551066) (w 0x26744538677118e 0x32e19786951196 0x7240fe815d10ad 0x32c31c82ed02bb)) (q (w 0xcbc34a86871016 0x8a60c78cf68197 0x33f41dac9df09a1 0x2b7c42b43b78b56) (w 0x9744b783b70392 0x57415543b790b6 0x1a1c4ce83b705da 0xcb434a88c70cee))) (q (q (w 0x32c2fd885b0452 0x207c07881910f16 0x3041e18b831016 0x169423b84008197) (w 0x1b2c264858b0b1e 0x182c3068d030dea 0x2540fe81fb03ea 0x232c62b89ef05da)) (q (w 0x70433b86870e9a 0x18e434a81c9038e 0x2ea0aec269065e 0xebc04f85ed0b6e) (w 0x284423386250762 0xc2c3d3819b0986 0xad442c409f860a 0xbb40e481fd10ae))))) (q (q (q (q (w 0x19dc343874d135a 0x1e2c114832d0d2a 0x20cc0ae85fb10b6 0x2e0c2de87e310aa) (w 0x1cac04f880b04d2 0x207c19180cb10ba 0x27e06083c31016 0x27a05dc8f3046d)) (q (w 0x10b2060c7c50642 0x2d140b540cb899e 0xb6c3f2415d872e 0xf7c4cb419185b2) (w 0xad60fe82ec8453 0xede12c82570fc9 0x8f4466806b0ed2 0xbb404d8bae8787))) (q (q (w 0xa6c2f2440185e2 0x2e34207446d853a 0x16545d2827b06ee 0x11de2d5859712d2) (w 0x242223cc2d311d1 0xdec2ed44eb9196 0xdee5b685b70a5a 0xdb2285cca710a5)) (q (w 0x10041984523843a 0x173c20e85a68803 0x2c5c2ad452d8b96 0x18be1d3855a8b4b) (w 0x18e63848a2b0a7e 0x1c440f8869f16b5 0xd842628a2b006a 0x13dc27e854f14ba)))) (q (q (q (w 0x14740e7858307b2 0x7c6124874a806b 0x8221b0c55d1551 0x1d2c029830506da) (w 0xd8426989d90a8a 0x2c321b0c55d0bfa 0x2c7c3b4866587be 0x15741b0823d048e)) (q (w 0xe9c0e185a486c3 0x24f4515853f046a 0x131c3a787530e12 0xc241838ceb10ba) (w 0x1f8c42a874b060a 0x199e40f81fd0ae2 0x11dc12e82bd1225 0x11de04f881f12de))) (q (q (w 0x183c1d387190ab5 0x98c334ca2b0a7e 0x131c3a782df0e12 0x1f8c42a847710ba) (w 0x90c40f81fd0ae2 0x1d3a23bc667047e 0x1c6442e84c70c72 0xc14183860f19d6)) (q (w 0x199c121823f08ee 0xd8442c84d103fa 0x207c3f1885510ae 0x15221b0c5710bfa) (w 0x6440f985dd11be 0x20fc18282210786 0x178c2da85e9176e 0x2db42fe855d0a22))))))) (q (q (q (q (q (q (w 0xf0e04f83610a32 0x1da42b580350fc9 0x1d2c11e8247011a 0x27c28c8b6d103e) (w 0x33fc122403590b2 0x1f942b583711546 0x33ac26a8a9d09ea 0xd4182830b0f4e)) (q (w 0xd8428c8b6d0786 0x214c2fe804d103e 0x9242854245813e 0xd8666a824510b6) (w 0x232c38e8c2b029d 0x17f40268ceb09a6 0x15942f443c390a6 0x216c12483c30a17))) (q (q (w 0xdcc27e43c3848a 0x1f942da81cf08d6 0x6445b685d90bba 0x18e64ff834886e7) (w 0x158c1b986678a3e 0xf0c285809f0bd2 0x2ba21b0ccd506c2 0x33821b9c2490bfa)) (q (w 0x183c1e1c26d0e72 0x8d40ed803d014a 0x24f419a853f1202 0x1d4c34a8709137a) (w 0x217426388cb0e9e 0x7f43f188551066 0x1d2c184830719d6 0x216c12485bd10ae)))) (q (q (q (w 0x2f5c3f2450b90b2 0x142c67584d5153a 0x27c122885b06e6 0x207c02688530bfa) (w 0x1ab62fe866a8cf7 0x8d40df83750c71 0x13542f4856d0d5a 0xdcc285867b19d6)) (q (w 0x9241b0885903fa 0x207c66a824510b6 0x91642985fd009a 0x131c3a787090a7d) (w 0x214c4d7824486c3 0x183c3828cf4848b 0x142e190892e86e7 0x23ea31cc3c111b9))) (q (q (w 0xf5c41f467b80f2 0x58465580790ed2 0x32a43b446ad8226 0x207c1cb83d719ba) (w 0x1bd666e881e8d77 0x1da468380671201 0x245c244819f080a 0xbc407f81030f4e)) (q (w 0x1d360fe88c70d0e 0x30023f1c5f71381 0x9ec5c248a7971e 0x217c2fb87f291e7) (w 0x244c5c187e29227 0x1f12489c24510be 0x18ec04f83210d5a 0x1ab61228851103e))))) (q (q (q (q (w 0x158c0c88a1112d1 0x24fe2d58aa914c2 0xeec0b0837d0de9 0x1f1435d883f00f2) (w 0x1d3235dc09f0642 0x31fc5a646f581e2 0x179c2f485b50a9e 0x215c54e8cd88e9b)) (q (w 0x331408184c70f4e 0x13543a6830505e2 0x21640fe86f510ba 0x1ab419087c50d76) (w 0x18ec3438973133a 0x27c4898245103e 0x29f45e683488d5b 0xcd418282bd13fe))) (q (q (w 0x28dc19646bb8666 0x1574609897b057a 0x2e0c35d85fb10b6 0xd442b46bb848a) (w 0xccc124885b08ee 0x6444bd403590b2 0x11de2b4856b1422 0x92426a8cf109a1)) (q (w 0x1aec1228333006a 0xd648986ad0d2a 0x11dc683857910b5 0x179c2f485b50a9e) (w 0x91438e8035060a 0xd648986ad013e 0x1ab62f185b51459 0xd42fd885b08ee)))) (q (q (q (w 0xd6122809f1226 0x17dc28187451069 0x1aee1c289f088ef 0x1d1601a850b013d) (w 0xc843a6c3d5128d 0xa7a4a6c09f1227 0x2e9c46d85450b22 0xa7e4a385e3199a)) (q (w 0x7f4480815b05e1 0xc143e2829f10b2 0x231c34383210bd2 0x216c12483330d2a) (w 0x1d142f48305129a 0x17bc122809f103e 0x253401a415b806a 0x1fdc3f1429f848a))) (q (q (w 0x153c42f80350bde 0xa7c42d824902b6 0xa7e190894682b7 0x1f8e2f185b51451) (w 0x28443fbcb9d1451 0x27dc2ed494d8792 0x236c0c88a11181e 0x15942b1893f072e)) (q (w 0x1bd437d41918fc6 0x2d8c58340f181e2 0x21640788b9709aa 0x216c124894d0322) (w 0xc843e289471226 0xd42f7815b0e8a 0xd6122809f103e 0x245a078ca110985)))))) (q (q (q (q (q (w 0x3020adc19b024a 0x240201ac035197a 0x8da060c1fd0d12 0xb1c3d0419180d6) (w 0x9ce3ff8272848b 0x472344c24713a9 0x111208ec6050c6a 0x9ca37ac3370676)) (q (w 0xcd2139c1a90136 0xc3a128c2c304a2 0x1a46145830f8d22 0x181a37dc34f1375) (w 0x164c05a4745857e 0x89c110808c8fc7 0x244e0398bfc8fff 0x1e0a49fca8b0f79))) (q (q (w 0x29024b3c9c317e2 0x1e40b1497b9526 0x316a4d4c0c9132f 0x16ac3dd49af801a) (w 0x27062b18cca9373 0x279636f843108fd 0x15ea4f8cb990a89 0xe9453947218e42)) (q (w 0x25660e48958941f 0x290644a855d1121 0x295c3aa89e514fd 0x1b54239844093cb) (w 0x29ce3aa8a5714fe 0x2a2e0e4834f04ed 0x2b7e123806b1199 0x2ba63bc82c70ec5)))) (q (q (q (w 0x2c461998331048e 0x14e0298543165d 0x21a258bc25919b5 0x1c4a597c7b3020a) (w 0x12643554b7f8bfe 0x17f442944998936 0x2e0e08989e48937 0x159e0e485671949)) (q (w 0x172626e84d90b91 0x8da5c2cb1f185d 0xb1c5714b9185d2 0x17725ccc7d50f7a) (w 0xd9c1ac4baf8a32 0x2fc624988d09787 0x2012115c3050455 0x91c63d4c138226))) (q (q (w 0x316e4e288909857 0x1d6a070c62d01c1 0xc64318462d8616 0xa243414c7f8aca) (w 0xcdc19c88fe9933 0x17dc1248aca994f 0x2fec32c81cc9953 0x26c64d882b08cb3)) (q (w 0x10f20f8c5fb03e1 0x9a4541443d898a 0x1ec30186209963 0x181431a8118997f) (w 0x2efe0e48bbe8233 0x17f416384510b9d 0x332e1a784ec998b 0x213a122c2450f6d))))) (q (q (q (q (w 0xdba66ac809058e 0x1b9a1b7c319062e 0x33660068009001e 0x163a66ec18d0f49) (w 0x2cf2674c26907f2 0x182a59ec5fd031a 0x27c2678c115022e 0x12324f8c3490ac6)) (q (w 0x7f4556448d87de 0x29ae24a8a6a955b 0x33ce08883890905 0x29ae4148a6b0f45) (w 0x1dca67bc1c91761 0x32ae41487cf1956 0x209c4158c45105d 0x12544968c1e988b))) (q (q (w 0x307e62987d0925b 0x2232629c75719a5 0x1efa67dc82b03fa 0x1d9a67ec81d00f2) (w 0x23aa682c84b0496 0x219a475c1f30a9e 0x64c3cb4cab9956 0x25b60c1896c9a0f)) (q (w 0x29ce22980c914e5 0x314e0078c3118a5 0x1dea684c0c90f35 0x6260c4817f02f2) (w 0x221a685c14514fd 0x11944274d0d869e 0xb645ea4d0f8f12 0x1e240a28a5297ab)))) (q (q (q (w 0x344e1cb816a9a23 0x1eea68ac75712dd 0x14a423547bb974a 0x14a66328969174a) (w 0x1c92685c0f91a15 0x15740a74d1780ce 0x2b344a988b49a33 0x34760258c169a37)) (q (w 0x58c0af80790289 0x81e103854c9a3f 0x30fe0068009187d 0x1e467e81131081) (w 0x1a5a690c16302be 0x4a437746978b56 0x1c8628187209a47 0x216a692c1af0a99))) (q (q (w 0x207a693c79708a6 0x213a694c78508a6 0x1dda695c77900d6 0x6941484c6998d2) (w 0x25ee151897a8523 0x32921b7c31506dd 0x12ac2954ca5895e 0x12b62568cf28a57)) (q (w 0x23ba641c4af1905 0x129465b48ef8bf6 0x20d62f98834894b 0x156228ac4d90a29) (w 0x12bc4d4455989b6 0x326e0c08c9a9353 0x32722d2c4db0b49 0x17f425344a98952)))))))))) (q (q (q (w 0x26ce0d489b2894f 0x2a2a07cc4b301f1 0x128449644b3895e 0x12962fa84a48943) (w 0x2a52240c4ab0901 0x17ec56244ab8b62 0x1a262fb8688925b 0x1282545c5f71595)) (q (w 0xc641b6417982f2 0x1be61a286f88943 0xcdc41d84a31065 0x20d641a88689597) (w 0x1b6210fc21f135d 0x2d4c2dc46d98212 0x345c3b649af8bce 0x11643ac4c9d8f1e))) (q (q (w 0x3245364cb78ef2 0x33ce1ae881e94db 0x1d6a0a8c1510985 0x5d43be4d1782f6) (w 0x1f440b987b282eb 0x34be46f8b4c9a5b 0x5ce0ba81731a2d 0x20ca68bcb190985)) (w 0x6b421646f58dea 0x3e004800d001e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,8523413688831377244328),(8,657604719695413264),(10,32156760615999101144776266769758340247714883837966),(18,1040455772562309263),(19,71032730763035317487394954),(22,1044962122311057576),(23,14630510679),(24,299615645461923308780518637593),(25,16175161525),(26,1523798),(35,1040418382992457758),(37,129207784038539),(38,1835103),(41,130305953980587),(42,1121528813870399654),(44,16616688715103144019930474951534026758),(50,16174932063),(70,1121528814205984944),(71,136903694917816),(79,12483739734),(81,1094495119666118810),(82,255045873673483131460744527882),(88,8634058074443668545626),(89,1121529913046163639),(90,1121529913650462902),(93,157783140155406),(96,3947873480190300733454),(101,8966176092742692946054),(112,118477903405421912725274630),(114,1896045683048497174),(116,12215107735),(118,12618009843415447429145),(120,136904298823840),(122,129207784546474),(123,113260302041103),(124,576504185160458262),(125,1035951071812124711),(126,12617969311018801094687),(140,1338782645162543749576811622776838),(142,1825580289944514897476308764278790),(162,7600896314770914394139),(167,1062978719843827884),(168,8301994203254759858316),(173,123709756268701),(174,1058470171944542394),(180,1013427028307992727),(181,1058470170803519626),(185,711654512695451679),(186,711654512695451672),(188,4722803382063359827982),(196,86871888371745),(200,1360130521396756497),(209,80273610948643),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(218,14905419600110310195234),(222,194621209362531),(226,13208413748962376736809),(230,10847144912192706764806),(234,1040455772025569414),(238,8855274911783164182555),(242,6774919088359350094984720541106190),(248,62128715694112),(257,10994736881380184383498),(258,8560262128886417915934),(259,1058470170803527819),(260,102266125508746),(261,128654404575370),(271,130304208887976),(273,1450157),(276,16174973073),(277,8707655931444491026493),(290,1116992773615460380),(294,15089887040847741206545),(296,11806492698165737947153),(301,101716705247376),(311,11289668611578937106450),(312,11289920813158069854226),(313,282270278373146871828672757766),(314,436900844592824345),(315,38689869460746878073749542),(316,1657386792527921249),(318,1094477525801844870),(319,837769598330101906),(320,1089973376620331187),(321,1089971177462849682),(322,1089973376486105234),(328,1819518574713471015),(335,13825925215),(346,1414189110893436978),(352,123617129618052973334986786),(356,1396182408629731369),(367,4722848419710847377458),(368,1441222253261094929),(381,103915862712458),(391,247606446115881701997610811420),(416,14499591248083033849922),(427,12027664488512367419398),(428,12027736546106405347334),(430,1116994968142667834),(432,38689869460746878073782314),(433,1089970077414260850),(438,16174776493),(439,103915124400186),(441,487304290122605574901487157182466651111458),(442,127008761258150),(445,75264487744095128357609640),(451,2028466291749516073564784185065478),(453,12175256455500821782538),(454,12175328513094859710474),(455,12175328519691929477130),(474,134156593709283),(475,1085466478122246230),(481,1010270902122921203043815292947),(482,123155973406774),(489,6936696433977169420427),(497,15101231249),(502,810742502202261534),(504,2028466291749516060052333485178886),(512,3568546647687712776215439100349208780087820320),(513,12470512453668838203410),(530,15839109291),(534,1040455772562309254),(537,1094503917571063974),(540,1094503917638443174),(542,127004733890631),(554,122408203798455938494070850),(559,136355549880488),(566,15839207605),(571,931042135182645058132356423741),(572,2454441465010640245104871706296354),(576,12765628834750780792858),(582,120410080493651),(583,120410617364555),(588,123314123386407213708361757),(589,15033442390),(592,16174653597),(593,12618090910408166268998),(594,12987052816778052313120),(595,53330340937759),(596,100953940049925980071518222),(597,1094506666551582924),(598,12765628834200420605963),(601,38689869460746877604061239),(612,194620672491619),(613,194621209395299),(614,10551929453568162258970),(616,15705358563),(617,16242229475),(618,16242262243),(629,38690090848694061817528352),(636,1044962122311188519),(637,1117012560865607769),(645,14631231583),(648,132506923630768),(649,13282160193960348811304),(650,297137347494716228791800496162),(651,13282196226605859799080),(657,16174653611),(660,9187573047676655567017),(661,1504261105521385542),(662,931043344366741608341088698420),(663,9150670557827942449320),(664,136354474958935),(677,1062978719843696715),(682,15101263905),(683,827014676003959744623005843470),(684,32947139713123221101887532),(685,1639371844329504812),(691,31133308234819160626298894),(722,33853944681719847509622818),(723,1675403390463148084),(724,1675405039931916340),(732,134703866249397),(733,74962330121231250302075052),(736,111830102944390724457275474),(739,111225898316026437010137136),(740,1693423836756484184),(757,120410080534685),(760,28992077918),(767,14351864145614343323654),(768,1035941727305842822),(769,14499438098204019736582),(770,14647012050793696149510),(771,14315123789751604543522),(772,2312442300355490579888528234397714),(773,14942159955973048975366),(774,15089733908562725388294),(775,15089887040847405711394),(776,299616552599009877521965965362),(777,1896072624640409638),(778,4722875446805901213728),(779,3514655),(780,3547451),(781,1360145915297710094),(782,3350793),(783,3186959),(786,923341288442667156),(787,12215050379),(788,3547409),(789,3186967),(790,702640710801121296),(791,1639371844329496620),(792,136905507045564),(793,8486321992267675230262),(796,74962256293718162046279880),(797,3383583),(801,1117015865104793657),(802,19261292638),(805,3318049),(806,14499591230488700059682),(807,14647165183078376472610),(808,14794739135668052885538),(809,3187043),(810,3187015),(811,120410416038027),(812,2069053383902744706177133699153926),(815,11031603344631304355874),(818,1121528814205730961),(819,1121524415823708348),(820,492747478663925329136632426847865212829730),(821,20335034462),(822,86863633432593),(823,3547439),(824,282280554095039643588122443794),(827,3383607),(828,34760454700612563551961138),(829,10551947481162623221791),(832,3547447),(833,614054529363309102598229131288),(835,3383611),(836,1441218404903288849),(837,3039547),(838,120410818969754),(839,13355951674954057474093),(840,247606446115877198397983440924),(841,80273610948709),(843,9187573055373639614631),(847,3547457),(848,14647165200672710262850),(849,2028448957264014187361744988487686),(850,3318087),(851,3318091),(852,14942313105852063088706),(853,15052993570294320398402),(854,136905372827873),(856,3318109),(858,3187019),(860,711649014735487006),(861,13355929156955451023419),(862,3023183),(865,3481935),(866,3514703),(868,1035908187906162790),(870,3383639),(872,3449175),(874,3514711),(876,316941969865886788397945847837),(877,2842911),(878,3039579),(879,3514715),(882,711635268088307742),(883,1080944184179867760),(885,132502762274846),(886,13614273640482575417376),(887,1116972981198831736),(889,1053922586415644778),(890,188022797131798),(892,123159598186640),(893,13208332681419566997559),(894,1508763056686776390),(895,3481959),(899,129207314800794),(900,3416427),(902,3481963),(909,202318260609127),(912,4722911480553876996144),(913,3579060201952221806617),(914,284753715345052483775252078606),(916,1117021357562339383),(917,5771829303),(918,35063092006408789468790858),(925,9150666047628291555360),(927,193520556769311),(928,12322906983029065572431),(930,117269494108169190139822114),(931,136905574195416),(932,16644833369),(933,576512433376854048),(934,132506251935839),(935,27918336094),(936,28186771550),(937,28455207006),(938,28723642462),(939,98968060395688),(944,11806492700365767835677),(960,80273610948632),(989,1099011914909565145),(1004,819754099772031030),(1006,837749804301860922),(1008,927840490828922958),(1009,9187573052623585460403),(1010,98967590600790),(1012,981864992377716826),(1014,1008886590141939808),(1015,16376537293),(1017,21542994014),(1019,9187559539076864082127),(1021,4722875449005192904736),(1023,1121528813870096557),(1025,133605831123122),(1050,911196412506542171149054984240),(1100,1639370194860736556),(1101,1504255607157899334),(1102,196819561537603),(1103,196819561537571),(1104,14564360396),(1105,113813011112078),(1106,202318730371176),(1107,247607957051781775102520213519),(1108,2629919),(1109,11843233051280771596310),(1110,16309387477),(1111,9150621011627119288416),(1112,13208413754460270542886),(1113,1117024664016519257),(1114,10551947470165694996502),(1115,708176663915671796788658708502),(1116,316941061880069820791631560718),(1117,3449209),(1118,3088705),(1119,316949224232551299505336025136),(1120,11806425166162566578193),(1121,8264979067335235330075),(1122,1094503917638443206),(1123,3383599),(1124,38689205292352794718846998),(1125,27717009502),(1126,4722636725238385344526),(1127,4722911482202540408888),(1128,576514084926357536),(1129,576514084926324768),(1130,131955691208848),(1131,4722911475605470642232),(1132,9003092100537986285740),(1133,129207314825423),(1134,9150666051479267770566),(1135,14564360395),(1136,1933429),(1137,14228775057),(1138,3547423),(1139,1360143716006101034),(1140,269902968788123804504984715298),(1141,8744526876850935693326),(1142,132506251935759),(1143,175929444204576),(1144,8855419025868775497821),(1145,1094498968963309715),(1146,1080949679992578107),(1147,981834202628743191),(1148,1657391190910009447),(1149,10551947470165694996494),(1150,977397131509285006),(1151,23879015370781403396653070),(1152,1360145915297792014),(1153,91280762281327490861613070),(1154,123155906691105),(1155,1657395039200706577),(1156,124523824041332733221666848),(1157,1396182408629731366),(1158,837771247731761298),(1159,1058472916629209118),(1160,2629947),(1161,122407096840658888262115343),(1162,14564352203),(1163,123709756276890),(1164,12876277769596593307714),(1165,136905506832562),(1166,1121530463808848073),(1167,80273610948694),(1168,3514721),(1169,2892097),(1170,123155906568222),(1171,15033442328),(1172,3468343710913109770254),(1173,3449143),(1174,24696987756),(1175,14631026783),(1176,3416379),(1177,1008910230916694074),(1178,123157785616442),(1179,123159933100122),(1180,120410416455834),(1181,14631419999),(1182,3481903),(1183,927841589400092687),(1184,1378133375638200343),(1185,136904298848416),(1186,123709286899912),(1187,13825720415),(1188,12064621012759039246370),(1189,4464634531777025081376),(1190,1121528264047468751),(1191,111829918476942290041921591),(1192,120411087601874),(1193,2810143),(1194,232759326963731751916523438102),(1195,2547999),(1196,4722830405312002261006),(1197,1950115267191635982),(1198,136903090503775),(1199,136351656362041),(1200,1116992769656299574),(1201,1117015865104736310),(1202,14315123807345938333762),(1203,16644489273),(1204,136905506881720),(1205,34760122461037210118594582),(1206,10603995169),(1207,136905506963634),(1208,1094504467595583658),(1209,3383631),(1210,3416411),(1211,136350046101534),(1212,1121531013564801249),(1213,86867257516055),(1214,1098981124221419664),(1215,16644055126),(1216,136905507012824),(1217,2744607),(1218,1544801198547599392),(1219,16644833409),(1220,120410617798795),(1221,136350046027871),(1222,8633787858466026315806),(1223,1121528809910419486),(1224,8634085096041432768608),(1225,8265123215508995563547),(1226,4722789838828884639758),(1227,10551960991959693385750),(1228,3481969),(1229,15772237997),(1230,3383659),(1231,1414189110893436954),(1232,1878064824006098994),(1233,3449203),(1234,128657491845258),(1235,576512432571498534),(1236,10551929466762301792281),(1237,38690090848697360352739384),(1238,11437499272096421175334),(1239,9150675064174335721653),(1240,2029367051181713702926),(1241,2028404386284037923462673126735878),(1242,2028404384168011861222355525255174),(1243,264949393987766173110248816646),(1244,1121529913046417620),(1245,1612345298024710199),(1246,3416435),(1247,16376078517),(1248,129206509478058),(1249,16643465271),(1250,1116994970223206443),(1251,120410617634975),(1252,711635265403674654),(1253,16711622837),(1254,129207784136843),(1255,1058466322848465038),(1256,1117027414004408500),(1257,134156593750204),(1258,11806492734450561318944),(1259,113643749955255696299327544),(1260,132506923581610),(1261,1998909),(1262,958525),(1263,16376537323),(1264,284754923200821343185275166746),(1265,1441214006856777753),(1266,2596388618048186549767323752063002),(1267,1666395091361349714),(1268,29922832695026112912244742),(1269,2974011),(1270,1933493),(1271,11585073225236054728730),(1272,1058470171474780360),(1273,3984978645767349035034),(1274,1998957),(1275,134706416476306),(1276,1540205),(1277,892989),(1278,16711876789),(1279,16711852220),(1280,16107307057),(1281,16712040629),(1282,35063091988392191936053318),(1283,932356186828955783),(1284,3449191),(1285,134704738697416),(1286,14228750535),(1287,262471398731836522570574807046),(1288,136904298930380),(1289,119311240364231),(1290,113643749955257344492765209),(1291,123709554942107),(1292,111838994743435552883564642),(1293,549957784193497929607120731413282958934050),(1294,136904768684149),(1295,136903694680169),(1296,136903694032953),(1297,101717040849064),(1298,9187577558973267247304),(1299,1914089222441615402),(1300,15101231311),(1301,1630362445917470779),(1302,16175079636),(1303,8539496120686536751460354921783334),(1304,1117016416874725536),(1305,136905573728361),(1306,15101141152),(1307,1933373),(1308,15839469781),(1309,113259362115600),(1310,131955220676703),(1311,1094503917571219657),(1312,1117023007769755754),(1313,8634058125027780444298),(1314,12281397278),(1315,116010691780742),(1316,119310837670022),(1317,129207314784410),(1318,133605361361050),(1319,136905573990569),(1320,819734300642762767),(1321,10551929440923711389721),(1322,1657428025556213808),(1323,4722803383716721393696),(1324,4722789871818260496410),(1325,2028466290842674116885172300431366),(1326,15503794342),(1327,1099011915513651410),(1328,1999021),(1329,1053962723422486732),(1330,232749654376493142173167067150),(1331,8855450584058294812829),(1332,7505387856700126030729720984199195),(1333,7018293135022669957784852675117087),(1334,708130115437997659825648148505),(1335,1080994218401956029),(1336,1008859098927849495),(1337,316941969976580766386052390937),(1338,129207784661197),(1339,129207784562893),(1340,1085494518957400233),(1341,38689094625413994817773590),(1342,15772262588),(1343,4722789838828884672534),(1344,1121530463809020120),(1345,4722789854223926706202),(1346,4722789853673566847002),(1347,4722789852024635015190),(1348,38690090763120168722120729),(1349,544987235649716256),(1350,508960090381549647),(1351,1950088878576943126),(1352,1121523865061089449),(1353,12214067223),(1354,134156526633164),(1355,289712427268365160154757873716),(1356,13208413754460270772294),(1357,1121523315976634537),(1358,1121523315976364201),(1359,1121529913046130869),(1360,8966176093294126809288),(1361,1044962122311254216),(1362,1040455772629557383),(1363,1121530463808970968),(1364,16712098028),(1365,129207314825421),(1366,11585037213481465954335),(1367,130305551204533),(1368,1121529911972389045),(1369,61146942257474661218891842470466355266),(1370,7302553858654636807934968194465862),(1371,981897982156300423),(1372,11437373169657520209951),(1373,1777852),(1374,8707921672962785788108),(1375,120410617421983),(1376,12322888965331752706122),(1377,11584825526706189508647),(1378,202318730371180),(1379,1012661248707141040212998701062),(1380,9187573055923462799573),(1381,1540364119575298115),(1382,12618090910408166268950),(1383,12507189738243388162054),(1384,127000640020519),(1385,12618090908207934595091),(1386,10551947485558790660121),(1387,1878060425422848074),(1388,14698102867),(1389,14697521179),(1390,14698561741),(1391,4722722300228375150609),(1392,1508769654561849426),(1393,576512433376919584),(1394,1292603465826500640),(1395,10551929453568162258958),(1396,1116992772810154000),(1397,16376094877),(1398,1504255607157899278),(1399,16617195862012337906097615151594356742),(1400,2028466291749552967052931537059858),(1401,1666466567536140370),(1402,1544798451580813394),(1403,8892389113699881304268),(1404,3813882065300745560858799776974524327565475871),(1405,2271889873848535090615370251567138),(1406,262474119589653374185372729350),(1407,284758853980834210783664201807),(1408,851268850863530128),(1409,10551929440373620023313),(1410,2068998919981883390543564107759622),(1411,1121528264315732168),(1412,14698496027),(1413,14697455643),(1414,136905037021384),(1415,14697521227),(1416,96723215973965199523151904),(1417,7822266262949580742796),(1418,901329760518984575619112189995),(1419,1085496718316085393),(1420,136355684122841),(1421,136905305702613),(1422,1085494518957547718),(1423,132506990485680),(1424,103375480398456633684475911),(1425,1094504467595583690),(1426,133605830860978),(1427,133605830877365),(1428,1085497817022742734),(1429,12322848430735546228806),(1430,8296332500252447499213750187253778),(1431,8855419025868774957083),(1432,129207314366603),(1433,12987016787981905813536),(1434,247616118703174372530829410332),(1435,127558852591715),(1436,222108463186019),(1437,1085496717980950733),(1438,436900844861259805),(1439,1630361895557636173),(1440,13318999609771288756258),(1441,103916332474506),(1442,1058470171944501387),(1443,15839223963),(1444,133605830910133),(1445,1855553418979311648),(1446,133055605539018),(1447,133056679338189),(1448,14698102859),(1449,136355684163789),(1450,8929278094398979686604),(1451,1441222257354932256),(1452,96718788480640441486082080),(1453,1441253594174554144),(1454,136905572950073),(1455,9187568543526937108682),(1456,1085496717980852429),(1457,1121523315976560841),(1458,1044962122311344334),(1459,316941969755201792866391375897),(1460,133605360902291),(1461,1121528813870399704),(1462,136904768413877),(1463,15839223981),(1464,15772115117),(1465,16376094901),(1466,16711639221),(1467,4722888963654916227154),(1468,15772000413),(1469,1121528814205862057),(1470,1121528814138753193),(1471,13466420430076284846086),(1472,16376488141),(1473,2596388618048186549767325564010527),(1474,72846488503903778537603216),(1475,16376103021),(1476,130306826453197),(1477,1121529914053001416),(1478,9187573055922657452232),(1479,14942159955973921456143),(1480,11142108172536653242382),(1481,1090000317138542799),(1482,1058466323519676623),(1483,133055605498061),(1484,614073271440088721703009779742),(1485,1121530462130905270),(1486,1121528264047395029),(1487,134704336044232),(1488,112443752355270242096283730),(1489,136905641001160),(1490,133605831155925),(1491,1103511116020621519),(1492,6937391252185562137352696987500616),(1493,93696068076206599713513494),(1494,837756402579759239),(1495,1121528813870317752),(1496,13208386729564038815782),(1497,127006881923177),(1498,1121529913046376658),(1499,16174973135),(1500,132506923507916),(1501,86441553801713007995387935),(1502,851282596369686674),(1503,13208337187767973437495),(1504,14757656497436332810258),(1505,12027736552154121953286),(1506,1044962121035997319),(1507,15906537672),(1508,16376529130),(1509,1121530463137489065),(1510,16711753912),(1511,9150639029324163661929),(1512,5903674262249538740366),(1513,1098980575740788892),(1514,136903694672053),(1515,16711647413),(1516,1121523865128444088),(1517,1121528813467664597),(1518,4722789854223926640666),(1519,1950089428668301334),(1520,136904298930383),(1521,13761568335255637671942),(1522,74962367014719950362837190),(1523,116009685147786),(1524,2150183023526277184971203076702218),(1525,6715331001493094449206),(1526,100059182276625),(1527,136351656386614),(1528,4722803383716654194720),(1529,819708462119526429),(1530,1094503917571096746),(1531,100059182276637),(1532,123615100291544634567647238),(1533,1747451634491203618),(1534,122407096840658888262115334),(1535,11806492700365566509081),(1536,1819509228529131554),(1537,1116991675178483832),(1538,1094503917571219669),(1539,119861331779730),(1540,129206375235754),(1541,16376045747),(1542,262466865186225991416331493382),(1543,14698496147),(1544,16376045725),(1545,6863008500583537827867),(1546,136355885293768),(1547,1058472370161959051),(1548,13355924648408021327914),(1549,13651113095330339184727),(1550,61661120465599488792330378),(1551,1080950781651591198),(1552,1396172513092231190),(1553,127008761233447),(1554,767614100285683726121861111835),(1555,711635267551420446),(1556,12212194965348715659298),(1557,3948013091777675517969),(1558,238047488983054),(1559,1008919579853389968),(1560,124806650757288),(1561,38687655585709916623675414),(1562,98416425255046),(1563,8966135548799832473746),(1564,16616688737389691836617105506075492358),(1565,113254932619319),(1566,1085487370855989264),(1567,98967590600871),(1568,119852807692343),(1569,1360119526280503334),(1570,7626800101776549144912080545464376),(1571,120410080764061),(1572,123151745032221),(1573,1085490669390921744),(1574,123159194632241),(1575,11806425166162566520849),(1576,103367622207080622914215958),(1577,1094494568299462824),(1578,8523413688831578546310),(1579,11437499272096421175318),(1580,1121521114201645228),(1581,1117021362931564587),(1582,1035941176207327271),(1583,981870484633411611),(1584,708167594684214036332414230542),(1585,9187564043226314096808),(1586,136905507012792),(1587,8265123242997524987979),(1588,1089984369185931279),(1589,3691241495),(1590,1053944579600334891),(1591,544988887534764064),(1592,1008905284121591904),(1593,544988887534731296),(1594,711654509138894875),(1595,102265185058839),(1596,1035883993079472151),(1597,32342123247851514003447825),(1598,1035926881885814886),(1599,1121529913650028701),(1600,1117019163639873575),(1601,12322888959833657655327),(1602,11437373169657520111647),(1603,411077715929231053555777610326019267510278),(1604,7464827993182210142120247191535660),(1605,1441222257086529568),(1606,123151745032223),(1607,11806492700915456532505),(1608,11437247068317056942099),(1609,950361788171845811),(1610,134705208270977),(1611,1008919572671356943),(1612,614054529363309102048473317400),(1613,4722789852023024173073),(1614,4543616312709447863142046683627551),(1615,91282533493058972573630478),(1616,16644964481),(1617,126454441230369),(1618,1504258906229694478),(1619,2914887322415409610766),(1620,544997683627483168),(1621,5801348568476083368658189708673056),(1622,86867190095887),(1623,1121529913650503862),(1624,38689869402176441069002778),(1625,16309199036),(1626,91284894117785883143143462),(1627,1116971878398484496),(1628,50180425894264476946820392258879422498),(1629,100066162032663),(1630,5771632671),(1631,1582191367446992315706533235212294),(1632,1914089222441812010),(1633,129207314800787),(1634,13872496536165609562167),(1635,117570471193471488694116358),(1636,1121530463808970936),(1637,13208332681419566997542),(1638,129206240657503),(1639,136354006196424),(1640,117570471193476436697694214),(1641,1094498968896159890),(1642,1117005969499996217),(1643,117570471175457090184601610),(1644,1080962878159519856),(1645,1085496718316142761),(1646,927827291655487521),(1647,15101034656),(1648,112443752355270242096021554),(1649,136905372737696),(1650,16175161461),(1651,1657395039200321581),(1652,111829881506892948957519927),(1653,16712097980),(1654,15237528551830545948698),(1655,4722803383716653826077),(1656,122407096840672632358789126),(1657,136351924822074),(1658,891425031574052344718489354278),(1659,13208386729564038815799),(1660,16616688732437931716369072554770653190),(1661,1080992565912535083),(1662,927843788423381007),(1663,136905641304271),(1664,132507057684680),(1665,503637843795665278203456558679590902759458),(1666,1080977169930895409),(1667,131948912320545),(1668,1116958684124274711),(1669,4178636939805184104236677517795350),(1670,8855473044873370263623),(1671,1117005963795832910),(1672,5801279234161443803739097009487903),(1673,8670987648569691291786),(1674,9187573047673702678696),(1675,1117025764334379168),(1676,1085496717980680364),(1677,284753715345052498618726211606),(1678,1058472371437559947),(1679,5801279234161443803742942213169174),(1680,5801308950768048777618012655312918),(1681,74961481197161656525832312),(1682,8670987639219748421766),(1683,131948912320601),(1684,102261091672122),(1685,1117005966950203407),(1686,8855148809891132743705),(1687,133055605579988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2537134,get4 s2537134 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2537134 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34c642c84590f29 0x34ce3d7810910c9 0x34d640f84511045 0x1f525e0c0031781) (w 0x1e6c41787b714da 0x34b43cb4a6d90be 0x34de08182ee9a5b 0x19c432d80010399)) (q (w 0x28aa000c1a90c9a 0x76400084d709b6 0xbc411d82150516 0x24f40fe8901155a) (w 0x18f432089310e12 0x20d44364d398226 0x240c3e7483590ca 0x1e740c2875c9207))) (q (q (w 0x1f0a0b9c17302ea 0x191453641759a22 0x191669a882e830b 0x1f1a536c49510d9) (w 0x19ea688cc7518be 0x27ca69ac0791a72 0x3243cb4d3b860a 0x34fe12482349a7b)) (q (w 0x25b26a0c1930f09 0x1bb42bd4d438642 0x350c12484ea8ddb 0x12d4459873e89d7) (w 0xc843e888cb0dd2 0xc843e844eb89d6 0x35160c187c28e7f 0x351e0c681930ef5)))) (q (q (q (w 0x321a5adc30516b5 0x1e6c05f82d1014a 0x1f5445b88fb00e6 0x924441883d1002) (w 0xc1c1848037112a 0x185c190886d105e 0x7c42f8866f0eaa 0x2254465869511de)) (q (w 0x14fc27289a69a93 0x213c4488c5b1136 0x122c1be8399073a 0x1d3c36287091a92) (w 0x222c44a82490eaa 0x32221cec4eb063a 0x6d411a8507138a 0x1b45c780a50e2e))) (q (q (w 0xc843ea88fb17e2 0x24c441883d1002 0x1d5430b88cb0e3a 0xc1c18485f10cde) (w 0x1396124882f03e2 0xe5c4488c5b06c1 0x225c42f8ac1109e 0x21b46078b6906fa)) (q (w 0x2cf436287b709ca 0x1bbc41782490eaa 0x222c44a831d073a 0x113c469436189d6) (w 0x34c24886a2873b 0x1f5445b8b8301b2 0x33bc5f887b70242 0x220c41e880110da))))) (q (q (q (q (w 0xe743aa8617006e 0x94c64c44e5905e 0x2cf454184a7049e 0x1f543db8a530616) (w 0x185c2728135025a 0x20bc07f885f0eaa 0x13ac44a8361063a 0x279442f44e58546)) (q (w 0x1edc43684950e2f 0x4c409381390faa 0x13ac27286ef01fe 0xc1c138412786c2) (w 0x2f7454283f90263 0x183401e803b0906 0x124435486ab0cea 0x22dc38b88fb01b2))) (q (q (w 0x1b7c3db811f0faa 0x33bc5f8839d0c2e 0x20f4400885f0eaa 0x20bc04980ff1106) (w 0x139437782a310da 0x47e1b0812709d6 0x47c09981290309 0x13ac27286ef024e)) (q (w 0xc843ea411f86c2 0x47e275811f0306 0x163a093c7f305c1 0x31ca0c2c1a90356) (w 0xd8618e803508a2 0xd21cec42313bd 0x148c4ec44e588a2 0x285238bcd190a47)))) (q (q (q (w 0x1a545ac47f385aa 0x87468c483d9196 0xa64605489b93b2 0x1440248600938b) (w 0x279614d831a80a3 0x2b605580ad0b39 0x2d660ca81930eb1 0x2921b0cd4306c1)) (q (w 0x27fc5144c0b84c6 0x10145144c89809a 0x32240a3895c9933 0x29845e94c89975a) (w 0xa7c1908c8897a7 0x251c3fb804c9913 0x33be261804c8fef 0x17a2644c31d1911))) (q (q (w 0xf543fb4d43875e 0x1344a383c91422 0x24e45834d498642 0x147c28c87071a97) (w 0x35240e9835f09fa 0x142c19089471912 0x5c4018877c9913 0x2e9451440318962)) (q (w 0x134a6a4c04d19de 0xe5c4e7816b06be 0xb5445f4d4d800a 0x345c3be84470a9e) (w 0x35260188d48917f 0x33bc68b8a6f1575 0xf243e68d490062 0x262c4a3804d09a2)))))) (q (q (q (q (q (w 0x29be25887d10492 0x345e1e484ab1451 0x74c1af84ff09aa 0x251c644804d14de) (w 0x1341ea8321006a 0x1f42537c321128e 0x51c2f34c8987aa 0x2e545d38bad0986)) (q (w 0x29bc1cb8a290916 0xc741908947009a 0x35260be878894df 0x2622537ca6f0a15) (w 0x12c435c804d1932 0x23cc537831d006a 0x353e14f832109a2 0xc746898c0f0365))) (q (q (w 0x344e6a7839714de 0xe5c68980510915 0x142c14f8d4f14de 0x230431687648a17) (w 0x12c435c462d8662 0x12c43e648c1923e 0x12c43e8491f90ae 0x22fc6774d1390b6)) (q (w 0x17bc4c585030062 0xc62588249009a 0xd40188a110fed 0x142c4a38b97063a) (w 0x344c48f892f009a 0x26244fb8a948063 0x2c4978947172e 0x89c4e885e68a17)))) (q (q (q (w 0x15ba3fbcb190376 0x2e5c58c87f71726 0xd1c1d68b4c8adf 0x217c257884e8fef) (w 0x18b62f7862c917f 0xa7c03283210061 0x1aa40fb81b48063 0x132032c8311092)) (q (w 0x1c7452a429f8e9a 0x12c43df474d860a 0xc143fd481f903e 0xf0460748318a9e) (w 0x2c1c28588dd1182 0xc414f8a6f09aa 0x1344a383c9079e 0x20c42f14031925e))) (q (q (w 0x19b40188ba70bce 0x92401a84b10eba 0x24bc689831d1452 0x251c1eb829f0bde) (w 0x236c2554031809a 0xc44978a29080a 0x13414f89470792 0x2b7453140318642)) (q (w 0x142e34589ee853f 0x172a336cc2d0e65 0x1c7c34f88bb16ae 0x202a38fc5ef0e4e) (w 0x1c9e01887bd0962 0x13541e78639090d 0x18e64a3804d07aa 0x140c38d82c70e3d))))) (q (q (q (q (w 0x2a542118639123e 0x28a468987270792 0x15bc26181711316 0x18e64a3804d07aa) (w 0x9a44f7868b0b1d 0x12c44e687d3098a 0xc404f881f027a 0x51c17c80ff0e4e)) (q (w 0x122c1f785e7060a 0x236c5d38147981e 0x15bc2618639199a 0x1344a38a2907aa) (w 0x33340a388da8963 0x12c44ae8b070b6a 0xf541e783c91452 0x51e497804d128e))) (q (q (w 0x345a258c97b1975 0x1344a3856f87aa 0x326446d4639828e 0x51c0268639128e) (w 0x27844174147925e 0x242a31cc8970f6e 0x1014531468b8392 0x63c3ad471b868e)) (q (w 0x63c3cb471f830e 0xc7c04f47278eea 0xbc0a38031103f 0x20c609a8b30805f) (w 0x1e9e3d384af0f49 0x217642e84af1099 0x2022460c31f028d 0x2376018880b095e)))) (q (q (q (w 0x247e3c484af0f15 0x176c5278a230b2d 0x251e28c8b64925f 0x12bc067896b1039) (w 0x257646e8031013e 0x2e6c675496b863e 0x15bc026497b8b56 0x262e1d583a09313)) (q (w 0x66c3d3896b123d 0x217414f84210986 0x51c0268a2d0e36 0x285440f496b805e) (w 0x15e42a785e30b3e 0x1a6434d88bb1332 0x270c51d8c4f04aa 0xc42f7819d123e))) (q (q (w 0x28f445f88dd028e 0x130a40fc04d12d6 0xa7c40f8a35199e 0x1e5a40fc02f009a) (w 0x1341ea88170596 0xc7c41548bf8062 0x9a409b882a92d7 0x167c21186110912)) (q (w 0x262454a88bf1126 0x216c44a88170692 0xf2401781470062 0x13440f83cf07aa) (w 0x1e1421a8c568c23 0x28542e687830f32 0x206a21ac0310bde 0x19dc45d84350c72))))))) (q (q (q (q (q (q (w 0x18b404f86950d32 0x66c07f813712ce 0x108c261848902e2 0x28a44c4859f084e) (w 0xf541eb8611152a 0xc4026881f0792 0x217221ac02f028e 0x13043d3895d12f6)) (q (w 0x10d40a380310336 0x2aa2260c91f009a 0x28445af8611875e 0x130448b84c3090a) (w 0xbc0268435053e 0xf541e78b06853f 0x10d602684350792 0xa7e21a88c1053d))) (q (q (w 0x10d63d3895d10b9 0x13060a3815b0099 0x2bf2316c35f139d 0x16c4516433d867a) (w 0x13414f863993be 0x317452e8aa0903f 0x18546198501037e 0x92425780cf030e)) (q (w 0x28f404f82c50f4e 0xc7c46e891f0982 0x51c01885ef103e 0x247a018c93b053e) (w 0x13040a3831f086a 0x285a018c0311276 0xe5c2458a29172a 0x51c14f8031005e)))) (q (q (q (w 0x61c3d1402f809a 0x7f43ca40318f0a 0x51e0178b98809b 0x1b6c017811308fd) (w 0x3514421429f916a 0x12be0c18872886b 0x130642181950ecd 0x1f3a2f7c1830f8d)) (q (w 0x5fc3cb44af895e 0x207e0be877a8f4f 0x295a42ec1930f29 0xb543c448bf805e) (w 0x323c06388aa9183 0x217443948ab805e 0x1e3c0c7876c91bb 0x1b6c240491f96b2))) (q (q (w 0x724335823a8903 0x17bc430466b805e 0x24ee0c18c8c8bdf 0x1d624aec5271521) (w 0x27360c0898982fa 0x207a4f0cd0710e9 0x19ec3e4481f82ee 0x17dc4274a1790c2)) (q (w 0x28ee2fb886c9447 0x1f22465c02f1195 0x6260c487ab02ee 0x28f64b68c8d0f91) (w 0xcba52ac55d163d 0x26745154a578492 0x29be4b38334933b 0x2b8a3a5c02f0e95))))) (q (q (q (q (w 0x61c3ce4aa1805e 0x1d8a40fc81f0efa 0x58256ec7710392 0x208a240c02f0902) (w 0xbc1de4ae39a82 0x1e5c0638996877b 0x265e01788170fa2 0x28ba57ec0c70f2d)) (q (w 0x72440b4a2f858e 0xbc5454b31910e 0x2d5e66e88429517 0x2d666a38c490f55) (w 0x2e4e43c81830fa9 0x17a252cc02f14b1 0x30c468a4b998aba 0x57e017815e9867))) (q (q (w 0x10fa0b1c02f02c5 0xbc25f443f805e 0x12ee01784ba897f 0x5920b0c02f02c1) (w 0xbc23f4165805e 0x11f6017847c88ff 0x12e225ec02f0979 0xbc22144b9805e)) (q (w 0x111601784448887 0x120a220c02f0881 0xbc4844483805e 0xeee01783ba9213) (w 0xefa1dcc02f0771 0xbc4ca43bf805e 0x22e601788b8932b 0x2a22543c02f150d)))) (q (q (q (w 0xbc4674a89805e 0x17c601785f0919f 0x1d3a3a8c02f0ea1 0xbc3aa474f805e) (w 0x1d4e01787528eab 0x2a12596c02f1659 0xbc53f4a85805e 0x2cae0178b2a94ff)) (q (w 0x7925d4c02f1751 0xbc46941e5805e 0x9de017827691a7 0x9d25bbc02f16ed) (w 0xbc4684275805e 0x155e017855691a3 0x3182494c02f1251 0xbc5414c49805e))) (q (q (w 0x313e0178c729507 0xb7a630c02f18dd 0xbc4d342df805e 0x2e0e0178b82934f) (w 0x159a4acc02f12b1 0xbc5f84567805e 0x2f760178bdc97e3 0x2cf2637c02f1935)) (q (w 0xbc5394b3d805e 0x31ce0178ca894e7 0x7c2532c02f14c9 0xbc65841f1805e) (w 0x323e0178caa991b 0x235a4d5c02f1355 0xbc68548d7805e 0x326e0178d1e9933)))))) (q (q (q (q (q (w 0x1bd2654c02f1a41 0xbc37646f5805e 0xd8601783608ddb 0x47a093c02f024d) (w 0xbc275411f805e 0x1c86017872089d7 0x29ea4aac02f12a9 0xbc41e4a7b805e)) (q (w 0x20f60f68362805f 0x176c2f3829b06c5 0x15ac1a485b5149e 0x3244aa43638ad2) (w 0x16d41b185e292ab 0x32ae2da874686c7 0x2f6e516846717b5 0xd8e1a2846706c5))) (q (q (w 0x1ef2658c6d50885 0x2e2a258ca930962 0xefa48ec5ab123a 0x111237ec34f0dfa) (w 0x15f455e4cbb92a6 0x32b43b44ccd87b6 0x333e0348162995b 0x1aaa02ec05d0291)) (q (w 0xb7222ec45d08c6 0x7f44944463853a 0x2b441de4929870a 0x22a40b04cdd8472) (w 0x9241f3889299df 0x12f41d485789a17 0x1e62689c6e90e3a 0x14945cf4d1588ca)))) (q (q (q (w 0xef25cfc5dd0bb6 0x124c25e4d1780f2 0x260e4c183bc9a3f 0x20f2690c10302c1) (w 0x2ec0b1421b8436 0x1400580e68177 0x35060c98798907b 0x351631d86e9097d)) (q (w 0x30e26a3c1db0469 0x25401f801d03b6 0x58c0b08239046e 0x30e614788e50cde) (w 0x22626a7c5b5154d 0x78c28a4d5183fa 0x354e6a38cb88a2b 0x1a7c19a8c390665))) (q (q (w 0xafc183832e9873 0x7d40fd860b036a 0x8e411b81c1038e 0x12e26aac69f0cde) (w 0x17d422887551242 0x356647285f09aaf 0x1ddc6a08d0b10ed 0x2e1a6adc799031e)) (q (w 0x1c741978579060a 0x225c46582d50d2a 0xf8c2138a110bf6 0x5c41f384c31126) (w 0x1ddc6a0887707ba 0x35066ad8799031e 0xba6adc1fd1509 0x64c469402f8bee))))) (q (q (q (q (w 0x357643b85fd0f32 0x2d8c0f48bd90691 0x29ca5ecc52109ee 0x4dc2454d5f8bf2) (w 0x1b363668440826f 0x120a6b0c9750905 0xeea36ec58f0dba 0xfe452c46bd8d7a)) (q (w 0x19961f2866494b3 0x253a6b1c3f90905 0x263c3ea450b8a16 0x359e26388909acb) (w 0x156a36dc6db0905 0x23940b04b7f96fe 0x2c3c2224d698d8e 0x19fc36186d50772))) (q (q (w 0x260c667467d8cfa 0xc840d0498380d2 0x31c62fe8c70961f 0x1db44398c7b0f91) (w 0xf544c34c7b8bfa 0x31ee4828c7a9ad7 0x35b62fe85fb10e9 0x178a5cdcb9b0bcd)) (q (w 0xf546504d6f8ad6 0x17dc4174d71930e 0x35d62fb88969ae7 0x21c26bbc5b50bad) (w 0x17ec4494d798bfa 0x68419082dc9af7 0x35fe16287969afb 0x2c326c0c5fd10e5)))) (q (q (q (w 0x2a046b883d10796 0xf441e583490b6a 0x32542eb4d839ae2 0x361e2fe88769b0b) (w 0x7f46bc853b098e 0x203a6c4c9351b02 0x17ec66c4d8b8bfa 0x35b458784c29b1b)) (q (w 0x16d45cd4b0f9b06 0xf241a48d711737 0x363e6c18d6d079e 0x363a6c8c2691055) (w 0x246424f4b0f961e 0x2de4583491988ae 0x176c5cd82d91b1a 0x35c42da8b0f149e))) (q (q (w 0x35b41e783c90692 0x297c2554b0f9b06 0x2e6e1f783f91af6 0x266c2f3829b1b19) (w 0x360e25881629ae3 0x11a665084691ad9 0x2c3a6c7c5f71121 0x27cc49a4d9386ee)) (q (w 0x28e42a7837d05f2 0x122407f85e7060a 0x119c6c084270842 0x364c1c88349161e) (w 0x58449242f9872e 0xbe46b54d95920a 0x32845088d6c85f3 0xbe6587839105f2)))))))) (q (q (q (q (q (q (q (w 0x2c3c6508be11ad9 0x10845c684109b2f 0x364c5878487181e 0x365c6b58d9705f2) (w 0x365e2fb879a85f3 0x16643ff829718a5 0x13f426a81e919d6 0x314e664851909ea)) (q (w 0x28ac4f5c9eb0569 0x97417a84c5126a 0x16642ca83050a9e 0x36666c08ceb1552) (w 0xb6449a89ad1b15 0x17b26cdc2bd16ea 0x366c638856b0ffe 0x128c0df86d70d02))) (q (q (w 0x13546c38bd909ee 0x3324629834b1b32 0x24dc24d84470a32 0x109c1e58bb905f2) (w 0x2f665878bb70842 0x366e587856b1471 0x45c0d4801f17c5 0x128c5658ba1022a)) (q (w 0x268c17882b5159a 0x1c4438586190da2 0xfe449a8d8903fa 0x36046c384c70936) (w 0x254c22047119af2 0x15f44f68c709597 0x32725f1c5d90a4e 0xc7c48289250bfa)))) (q (q (q (w 0xc146c3849b0e22 0x31c40f685830a9e 0x17542f385bd0536 0x24dc2238d9b17c6) (w 0x10541e58bb905f2 0xf545ec8bb7084e 0x13442ca8d6b161e 0x2ee4213842117b2)) (q (w 0x35ac1ea83cb176e 0x25146b642f9961e 0xbe46508d6d08ce 0x1eda17ccd93161e) (w 0x44c4bb819b0bee 0x35cc4f985d58212 0x25162fd882a8e23 0x21a24f9c5fb0f65))) (q (q (w 0x17ec3e84b0f8bf6 0x2f8e2fd879697b3 0x35b264ec5fb10b5 0xbe617c83d907ae) (w 0x35ae17c85fd1085 0x1b761ff826d0db9 0x2dfa6c4c7130ab5 0x21ba5bfc20103f2)) (q (w 0x45436e4d938bfa 0x361c2d587ba8dbb 0x261c223893715fe 0x2d523ddc49b1ad6) (w 0xb6c4864d9b8b56 0x165414a80af18e2 0x1db214ac98712de 0x24366b5806b0bfa))))) (q (q (q (q (w 0x17a26cec31d1269 0x152463d4d9f85ea 0x30bc2f4832105f6 0x2bc244893705f2) (w 0xa14140800b0156 0x2aa411e8d9f126a 0x261c6b6857f1406 0x15246c040ab86ee)) (q (w 0x2f405d81f303fa 0x241463881e70576 0xc8411085d3124a 0x280c11e85e90bc6) (w 0xddc6178d6d0afe 0x36744c380ab05f2 0x35e44ad86c68157 0x13541c284f70776))) (q (q (w 0xbdc49b85491b02 0x31c45a381e70916 0x8f46b585e90442 0x16042bf8a031552) (w 0xddc61789871ada 0x2ee0558d8b05f2 0x13140f9866d0b15 0x24a46c08d190a92)) (q (w 0xc6c19185eb126e 0x17a42f182210b3e 0x362c05d893504d2 0x35ac17c8c2f0156) (w 0x361c501823d06ee 0x261c6b6857f1552 0x96412b8c708157 0x261c2bf8a030156)))) (q (q (q (w 0x19944c340ab9ada 0x251c6bc40bb9ada 0x14e426287bb03cf 0xe141dd86bf0e12) (w 0x36046b582f9126e 0x2ec2a783df1772 0x2ee45318d6d130e 0xbe411483df0842)) (q (w 0x267c49a40bb9ada 0x239430c8d95026e 0x167c26385890e66 0x36041f780ff060a) (w 0x121c24585e90bc6 0xfa41d78c2f1676 0xbe437c8b8b1b0e 0x360212bc9871ada))) (q (q (w 0xc1444d82f103fa 0x160a12cc9351ada 0xfa41d785e30ba2 0x261c17c80ab0176) (w 0x79a055c3771ada 0x35ac223854f15fe 0x298c49b8d810936 0x361c17c83df1772)) (q (w 0x8a421084270b2a 0x8a451c89871ada 0x366426a40bb9ada 0x109c2108bb90176) (w 0x2ac486822907be 0x363a055cd6d130e 0x288a05dc0ab1422 0x79e05582f91422)))))) (q (q (q (q (q (w 0x222a140cbdb1ae9 0x2d9405585f71422 0xbe42a7857d15fe 0x2ee405d81e712fe) (w 0x2c6422380ab07b6 0x2ee426a8a631476 0xa041ed82f908ce 0x28b405542fb8156)) (q (w 0xfa421082fa87d3 0x14e44f58d7285f7 0x9745d284c505ea 0x28ec18283850b32) (w 0x2ec53185e70a9e 0x2ee42138421115a 0x79c17d8bdb145a 0x2ee05582f907b6))) (q (q (w 0x17dc3cd80cf1035 0x86410982f083cf 0xfa62fb881a85f7 0x35ca2bfc5f71115) (w 0xc7c4a24581863e 0x17ec44345d38212 0x1eee19088168cdb 0x3240678bd90bf6)) (q (w 0x226e05d8c9d17c6 0xc745ec817d132d 0x1b5c4728be3063e 0x111c05d8c9d0882) (w 0x226c0fe89450bf6 0x24a605d8c9d07f2 0x1dd24a3c17d1351 0x17ec1f18a010322)))) (q (q (q (w 0x110436b866f1252 0x327422383f91136 0x2ac05d8ca108ce 0x226c3088d7a9137) (w 0x11a465084670692 0x302308c0ab0176 0x33ac4a280ff060a 0x28045a681370916)) (q (w 0x2ac650846707c6 0x2c3c03583ab0176 0xd241f187750c22 0x2ac650846708d2) (w 0x2bd421f40c18176 0x3062fd80c09137 0x3fc220895302bd 0xeb45c4848b07de))) (q (q (w 0x24a627a866c875b 0x29244de8589098e 0x104422080070d9e 0x13546bd82f907de) (w 0x17442cf85331552 0x3240be83ad0bc6 0x32740608bd917c6 0xd243088b0f088e)) (q (w 0x3284055846908ce 0xd3c49446cf8176 0x122407f89550696 0x178c26a85d10d9e) (w 0x3240be83ad1552 0x327422380c117b2 0x3284233834917c6 0x2c3c29980ab08d2))))) (q (q (q (q (w 0x212a060c0bb0c22 0x1c921d6c2f90bf6 0x1eea2e8c17d00f2 0x1b5c34f832d058a) (w 0x33c3dd46118bf6 0x28043938611159a 0x2c3c2e88bd907c6 0x17a46bd8b4f060a)) (q (w 0x17ec44685631552 0xd245f18c9d088e 0x2ac2348ca108ce 0x2ae05d83ad0182) (w 0xeea05dc19f0985 0x1b443618441070e 0x18fc3208351069a 0x30603481631306))) (q (q (w 0x11a62ed8a4f1ae1 0x434371849f08fd 0xeec1bf8a5b0d42 0x11a22e8c9750d86) (w 0xac2234cca10156 0x131c570461184d2 0x130a367c3f90e82 0x11342e846e3833a)) (q (w 0x30431e8641085e 0x324034813f199e 0x1fe42fe8bd90342 0x130c0b8887f1072) (w 0x2f8c5878d6d0156 0x17ec3ba834d06a2 0xc2c2858d7a8183 0x251440b897b0b3e)))) (q (q (q (w 0x223418f832108d2 0x17ec650837d070a 0x130c0cd89f3161e 0xfc20d0cd6d0156) (w 0x22c241805b00ae 0x1b1c35f862912ea 0x684500806b0776 0x2c3c0b8887f0ff2)) (q (w 0x17ec3ba834d06a2 0x130c060819b13e6 0x27cc2e98d6d0156 0x2ac26180c10336) (w 0x223202bcb0f1ada 0x120c1be83851ae2 0x176c527863d12ea 0x2cbc2da8b9b15aa))) (q (q (w 0xf741f18bd913e6 0x19b402b819d0176 0x130c2fd8ca1069e 0x2f8c5878d6d0156) (w 0x32465d8ad480af 0x27cc2da8b9d1736 0x2ec1ee83e317b2 0x2ac2618ca1033a)) (q (w 0x3244c1405b9ada 0x30603583bc8117 0x2ac40f782271861 0x26e45548ceb12f6) (w 0xfe46bd89691302 0x2c3c0558ca107de 0x41c24b86a2833b 0x113452d848308fa))))))) (q (q (q (q (q (q (w 0x10fc06180cd08ae 0x25d4368819d088a 0x27cc06086bf0d82 0x23540458bd90336) (w 0xbe402b805b0eea 0x17ec43f88390ff2 0x35b405584c302e2 0x363202bcbe3161e)) (q (w 0x32845ba85e70626 0x17ec02b885a80b7 0x2d545bc8d7c80af 0x29842d58b4d0756) (w 0x328417c89cb1b1a 0x2ac1f180570986 0xeac5a6408b9ada 0x22c4b48bcd07d6))) (q (q (w 0xf8c02b8ca105f2 0x3082045cd6d0156 0x33c336834f0cfa 0xaf40f4881709fa) (w 0xdc41bc8bcd1522 0x32745a683ab0692 0x22c52785ab17c6 0x15c05585fb1942)) (q (w 0x293c02d89e480af 0x16d42f38a610bb6 0x2ac17c805714ce 0xd202bcd6d1942) (w 0x66c261405b863e 0x16e1fc805a8117 0x261c26185d50b01 0x14641da40c18156)))) (q (q (q (w 0x361c4c085ab0b2a 0x2e2066c0ab17b6 0x10ac2cc80a1138a 0x35d40458a2d0b62) (w 0x16c06680ab130e 0x130a02dc05707de 0x2ac4c38a3b157e 0x2e66558a2c8143)) (q (w 0xfbc02d80a10156 0x8a45c2410780ae 0x17a42da831b0442 0x2ca417c85e313da) (w 0x121c24489c7024a 0x11b42ef419d85f2 0x24da0d0c0ab192a 0x16c0508107033a))) (q (q (w 0x15a02dc05707de 0x1042083c987033a 0x261c0558981068a 0x15742b483a10016) (w 0x35dc1a4419d85f2 0x261c0558569033a 0x179c4f285de833b 0x2ac1a485b5026e)) (q (w 0x175a1dac5eb130e 0xd146cd89870156 0x261c17c819d076a 0x6762ae85690ad6) (w 0x24d41a782690cf1 0x2dd42638d8b0936 0x31c46bc83211b0e 0x14942938519171a))))) (q (q (q (q (w 0x15746c0819d0a02 0x261c02d80570ad6 0x104605419d820e 0xbb4274853f0136) (w 0x186437f870d04b2 0x7f419b87330e5e 0x83449a8a050b12 0x31c41828313098e)) (q (w 0x17a46c3859f1b02 0x35e43f78b3b13da 0x14645868b8d09a6 0x261c28085250a4e) (w 0x8842c142599b26 0x24341dd43b58bd2 0x1cbc1be86c30452 0x16d418d858d0bd6))) (q (q (w 0x9a42f185e90b3e 0xed4638895d1b16 0x26046c381a1126a 0x16c083819d04b2) (w 0xc7c4c380ab00ae 0x178c2da840c820f 0x6764c381071552 0x261c055829512d1)) (q (w 0x120c1a98cf08343 0x1cdc273889f113a 0x1c3c2d48a090dbe 0x131c29c872d0e16) (w 0x2dd449a81a11b0e 0x134420a85b5050e 0x14641a48c711af2 0x15c28085250a4e)))) (q (q (q (w 0x36041c289870b7a 0x131c50e872c84b3 0x2ac4c08d87070a 0x353c2064295930e) (w 0x9644c082951af2 0x15ac2b4855d1b02 0x15c055819d0a9e 0x41c49b898700b6)) (q (w 0x157426a8b6a833b 0x103611085e884b3 0x96404681ed18e2 0x2a9c28c85b70bba) (w 0x67406685850156 0x2bda0f6c057130e 0x10ae17c85450756 0x178c24d859f0d9d))) (q (q (w 0x10ac6c08d79126e 0x3342c281ed09a6 0x15c0838987033a 0x139c1a7849a885f) (w 0x14e4280870b1412 0x36041c284c7052a 0x35e4217854f0aba 0x24dc0ce80cd03da)) (q (w 0x16c02b8987020e 0x3345168056819b 0x15c2be81079aee 0x2ac083419d8156) (w 0x41c4bc85e2820f 0x41e02b80cd033a 0x1c420cec2f91545 0x33408384c3063e)))))) (q (q (q (q (q (w 0x153c18283850156 0x277c2f185e71b1e 0x7b60838a3b00ae 0x1cc436f80c10905) (w 0x363c1c284c70b12 0xbe426f84d315ee 0x15c2c28b5300b6 0x7b42cf81071476)) (q (w 0x30608380c0852b 0xc14060850b0b01 0xc841f4859f0bd2 0x3060f681071476) (w 0x15fc060857d0339 0x41c2c284d5052a 0x25fc02b80cd07c2 0x315c2c040c1820e))) (q (q (w 0x1ccc340897f03ce 0x30457b84c50b12 0xbe419083e912ce 0x41c2c28b5300b6) (w 0x3060f6859f00ae 0xd0437f87031569 0xdac19c83810e5e 0x1cb42c484d90b8a)) (q (w 0x131c1a78a051136 0x13b4119853a83cf 0x1b0c37f870d194a 0x93419641ed869e) (w 0x1de45d080f30e72 0x16fc0d4828d0f36 0x1cbc222843f0b1e 0x13740f6869b0da6)))) (q (q (q (w 0x15c41a784c703ce 0x130c0b886e300b6 0x3340558057020e 0x16c0ce857e80b7) (w 0x363c26a854f0afa 0x277c2f1897f060a 0xf8420a84230bce 0x30423780a1145a)) (q (w 0x33402b81070b0a 0x17541c28d3a80b7 0x16c451d854f0bce 0x130c17c871b115a) (w 0x16c6ba80ab019a 0x15c51681071b1e 0xc7c0838d73019a 0x41c02d8d750c72))) (q (q (w 0x1eda02dc0cd00ae 0x17dc3bc40a1820a 0x3fc6b483ba8183 0x336243848906fa) (w 0x108c2f383e71601 0x16c4bb8171019a 0x2ac4c384c3145a 0x2a8c2bf410780ae)) (q (w 0x1c244de8a19098e 0x122c1be83bb0d7e 0x13546c7857d020e 0x10144ef85e30502) (w 0x25dc17c80cd0846 0x130c1f0817100b6 0x261c02b8a2d0156 0x58c0648d96820f))))) (q (q (q (q (w 0x306c140419d82e2 0x2bdc456859f098a 0xe146c7855d13be 0x19044de86c30776) (w 0x41c51d819d0c7a 0x25dc17c83db145a 0x15c4c384c300b6 0x302083c97f0156)) (q (w 0x25dc083806907ce 0x30602d8057130e 0x2492083c05717b6 0x41e02d810700f2) (w 0x29520cec5b51501 0x2db45aa8c710446 0xd0c1a28525123a 0x2ac060895d05f2))) (q (q (w 0x15ac1da41e780ae 0x3044ae8b6d18e2 0x95a0f6c0570156 0x15f46bc84d30cca) (w 0x3345c681ed0a32 0x41c060805703ce 0x27da066c05b124a 0x303c2438aa70b56)) (q (w 0xeec652837d1af2 0x362c57386410d86 0x30402b80ab019a 0x126c02d8925020e) (w 0x24940be8926819b 0x2e402d80cd03cf 0x2e606080570156 0x19044ef86c30951)))) (q (q (q (w 0x204c5168ae70b6a 0x41c6bc886510ae 0x263c055895d0172 0x30402b805b036e) (w 0x25740838d82819b 0x16c0db898f0156 0x32920f6c0c100ae 0x41c0f686410d86)) (q (w 0x16d41f3897c83db 0x126c01a8a2d0986 0x30402b805b0156 0x2a6c5be84d48447) (w 0x332126c5271302 0x304126822303da 0x79a066c0ab00ae 0x5c426180cd00b6))) (q (q (w 0x130a066c0ab019a 0x31c20f6c1710156 0x7b40f342238942 0x131c56b41e780b6) (w 0x23ec6c3854f0c7a 0x24d467585ed070a 0xcc5ba83171b02 0x12846bc8c71192a)) (q (w 0x41c06080570a32 0x16c49281e7019a 0x36120f6c0b9126e 0x15c0f682230156) (w 0x2dfa0f6c0cd0182 0x14e429f8b3f113e 0x1c2450483530dba 0x329c24088ff098e))))))))) (q (q (q (q (q (q (q (q (w 0x44c6c3863d0c7e 0x24d41c281a11892 0xcc5ba8d8109a2 0x41c2b881bb192a) (w 0x24dc02d892503ce 0x35e428081ed0172 0x68606080570a32 0xe1426386fd0935)) (q (w 0x361c269842b1b02 0x684638856b1552 0x15c28085191af2 0x24dc06681070182) (w 0x17f44c941a18172 0x120c1fc849a8447 0x6844c08d87126e 0x18f44ba80c10156))) (q (q (w 0x2e40f6822302c2 0x16c49281e7020e 0xe144cd8d8083db 0x2e449b81ed06fa) (w 0xaf41348a648173 0x177c4938d8b126a 0x31c464a8b6d16ea 0x6844c08d870172)) (q (w 0x33408380c10156 0x2f6c02d892503ce 0x35aa02bc0570182 0xeb417c8a230d5a) (w 0x28b42da8a8100ae 0xeb46b582f91446 0x17a202bc0ab00ae 0x9343f0856b0ffe)))) (q (q (q (w 0x353c5db8aa70b6e 0x2ae4658b4a80b7 0x201205cc06702c1 0x30664f882712b2) (w 0x1112066c2750f25 0x232c34a410787f2 0x79e02b8aa08343 0xf641ea8305120a)) (q (w 0xaf40478bb683db 0x1d843d541ed83da 0x2eda111c0571046 0x6760f685e9033a) (w 0x2af20f6ccff0e8d 0x1f8212bc5450756 0xa064ae8bd51ade 0x169412181c3134d))) (q (q (w 0x7f4515853f074e 0x1d8214ac74f0e12 0x8a425087a50e3e 0x207217cc8cb0d2a) (w 0xa042da82f9063a 0xbe64ae8bd50fc2 0x25745ea836d0fc1 0xa5440e432d83da)) (q (w 0x2124263832d0626 0x15c417c82cd0a46 0x213410688470fbe 0x15c14085ab09a6) (w 0x7b44ae8bd50fc2 0xa060f6878900b6 0x139c543843b107d 0x175c2ed8501057a))))) (q (q (q (q (w 0x163c2cf87511412 0x268c42382690b16 0x16c14088090ea2 0x1f8214ac05703da) (w 0xbe62f4831316f6 0x16dc14a881d1652 0x15c2cf8b7707de 0x192196c1ed109a)) (q (w 0xd241c181d706ca 0x15a429c853b0fc2 0xfd417c854f0ad6 0x1f7c422832d1082) (w 0x2074299874f0e12 0x2ddc2da85b7052a 0x268c2cf858b04c2 0x202442680570ea2))) (q (q (w 0x13a2032c1ed0502 0x1942eb850118ba 0xa043a88a09108e 0x19602b81ed00b6) (w 0xa5614085ab125d 0xa5442684c700c9 0x7b4423853309a2 0x277c424406580b6)) (q (w 0x1d2a14ac1ed00ca 0x28b4114823d0982 0x8743f085270a22 0x16dc2da85e9060a) (w 0x157402b89d9052a 0xa560f680651092 0x157414a8aa909a5 0x16c0f680651092)))) (q (q (q (w 0x1960be88aa80b7 0xa56551837109e9 0x1e2217cc9990ea5 0x324220432d8192) (w 0x26642e3433988b2 0x294a1a0c7530156 0x1b54222436582fa 0xeb60bb87a48707)) (q (w 0x1b140b2843b077d 0xf864d0874e876b 0x5821f4c07902c9 0x1f121fac7c5195a) (w 0x10ae01a8cbd063e 0x1762217ca270ea5 0x118c2ee42dd85ba 0x1c343a944578bae))) (q (q (w 0x11a639580aa88c7 0x11a2236c231055d 0x2aa234c80b0856 0x15c2344481858a) (w 0x92405544698492 0x2c1c5ca85da892f 0x126e1a383450b6a 0x1e2c25882c51171)) (q (w 0x12a63e2880b0856 0x12a2057c0af0505 0x153c23b44a9995a 0x78457d44778b3e) (w 0x142e1528cf48983 0x12a22bfc6c50ea9 0x6e466d823d076e 0x13521dbc46910b6)))))) (q (q (q (q (q (w 0xc442f444a996e2 0x13542ae84a90fca 0x134c18f8057076e 0x11a442d84d5013e) (w 0x12a65cc84d4876f 0x176a1fac0ff07e9 0x1d242da85e716b6 0x216c1f382290856)) (q (w 0x232c34a844708d2 0x216c1f3885311a6 0xfd22c0c42b08d2 0x4de215848b026e) (w 0x19ac11d84f910ad 0x21642a68ccd03e6 0x1ac09b8851070a 0x4de1be883f0ed2))) (q (q (w 0x91c12882750029 0xe941b386ab0c3a 0x214c46888d30836 0xeec1de834b026e) (w 0x1b142c0876900d6 0x188c374866f11ca 0x232c2f887550d2a 0x20cc42a809f107e)) (q (w 0x11a442d880b0856 0x257c0934015876e 0x11a442d842b03da 0x1da421588d3088e) (w 0x541ea885307b2 0xaaa00ac46910b6 0xc7c2584137864a 0x5602b801483db)))) (q (q (q (w 0x1da2128c385085d 0xede21586890452 0xaf44af852718c9 0xfd600a846910b6) (w 0x216c217c31306d9 0xeda27cc09f08d2 0x16ac2d8885f0342 0x54234885b1016)) (q (w 0x2a8200ac5e700ae 0x27c18887e507ea 0x54182805709f2 0x24f43a940158856) (w 0x5c0fc89b4813f 0x29fc0b082f10076 0x1d3c49887550c2e 0x112422786aa8343))) (q (q (w 0x17cc4eb8812876f 0x15c3a543f59036 0x62c27cc30b08d3 0xd3c65887548317) (w 0xfc61f8843e8a4f 0x1e5a2c0c1770ec1 0x15c3a745a982fa 0x118e231853e8b7f)) (q (w 0x2aa2e2c2c7105d 0x44c41545c780ae 0x2a3c2f845d190d2 0x6dc2b5852e8ba7) (w 0x17561348a848a5f 0x269a30ecbb900b5 0x105c201462380ae 0x224a314c443088a))))) (q (q (q (q (w 0xc8440c8d4118e6 0xc1468a894a8c73 0x35044ef85e90b3e 0x15741908819058e) (w 0xe0424e463d8c72 0x14f425e841504a2 0xf642a78229109a 0x1cd429685010b06)) (q (w 0xc1c60086510d62 0x1ddc37487610662 0x232c34f87091176 0x49c11e823f0486) (w 0x7f42f8874f0ea2 0x220431e888f1516 0xc7c4168d410ffa 0xc8440c82c700ae))) (q (q (w 0x62c3da42518c72 0x130c3bb819b048e 0x18e418f882d07ce 0x21da0c5c25110ee) (w 0x91c3bb8d0b189e 0xc8440c8d411516 0x28b20c5c18b088e 0x35740c5889706c6)) (q (w 0x4dc16f4251888e 0x90c03880771366 0x269c3358681047e 0x20ec44781fd0be2) (w 0x1c5c0e4882d1102 0x206418f84d31112 0x94402d80570642 0xeea09bc18b112e)))) (q (q (q (w 0x31a434a837d12e6 0x86c11483350a92 0xaf414e84d5047a 0x2dac55382590b06) (w 0x4dc6a78519175e 0x3504128805b0766 0x4de0c5889700ae 0x20646a084810f31)) (q (w 0x224c12480570642 0x8742a34137826e 0x1d343a5418b8bd2 0x86e02b8d411196) (w 0x3fc089870710d5 0x86a128c1370fa6 0x356447d421b8492 0x2fec183840084b3))) (q (q (w 0x8fc121801d198e 0x24044ca823b02c2 0x19bc465869503fa 0x15c2f8861911ca) (w 0x86c1ec889286c7 0x19c15183628437 0x33e40b043638646 0x35c15f82c30612)) (q (w 0x2654055874b11ca 0x181a200c0570be2 0x56466b82ef060e 0x2a1c66387448903) (w 0x18644d9848114fe 0x223a240c0570be2 0x1ff4440883b06c6 0x20b409b87d31a82))))))) (q (q (q (q (q (q (w 0x1f4a1b1c21b0eee 0x58224ec13700ce 0x94424e86399ab2 0x15c09b87d31a82) (w 0x20b410d877706c6 0x9461828b988437 0x3fc245837d0775 0x19ec0b0886b06c7)) (q (w 0x17c43aa88e50d8a 0x4dc3e98d4100f2 0x120224ec84d00ae 0xc24161806f00ea) (w 0x1a5419983350802 0x1272200c0571196 0x277a10dc82d0436 0xcca24ecbb7174e))) (q (q (w 0xe5c5a2463d99de 0x19e635e85788cdb 0x28d233ec0c714f5 0x8f466d46a38336) (w 0x16d450985dc8d5b 0x1e41df46b18bb2 0x1afe2bd87d08d7b 0x1d62360c99110e1)) (q (w 0x2b6422046cf88a6 0x3c2369c7510da2 0x41a078c3dd033e 0xeac6044107869e) (w 0x1bf602b87548dbb 0x23a381cd2710e9 0x4ac02e408f88ce 0x1760b88189120a)))) (q (q (q (w 0x207a095ca010e95 0x34e40b0470b862a 0x28a4404470f8226 0xb642d78cc88e23) (w 0xddc516846a8b5f 0x1c7e6648baf084e 0x142395c0cf0885 0xeac1e34051800a)) (q (w 0x19c65b8cac8e5b 0x1cc66a487c28e5f 0x34ba3a0c05715c9 0x1e52213c4c3084e) (w 0x10142cc474582fa 0x92467d47478b62 0x1da62d585948e9b 0x322a3dac3470955))) (q (q (w 0x17e425f47e58bf6 0x20b62fc8d129017 0x32a2429c1531935 0x17e4376485782a6) (w 0x130626c84c08ddb 0x1cba42fc34511c5 0x5fc539472f82a6 0x17ee2fd861490d7)) (q (w 0x17a230ac5f30e41 0x66426147218ad2 0x13ae2fc84ea9113 0x2dfa447c5fd11a5) (w 0x84c6a84897834e 0x17de2fb8a2e8427 0x1a54199c0570665 0x17cc4d5489b8c76))))) (q (q (q (q (w 0xdee16c837a8be7 0x33322fcc5f911a5 0x5fc6af489d87aa 0x13ae2de84ea82ff) (w 0x18f2455c9df18a5 0x134231ec067048e 0xc4461848ff8a42 0x27243de49058626)) (q (w 0x24762718358921b 0x2f1a492c4d909d1 0x2ee453148a39146 0x249e51683db0842) (w 0x3292494c06b0ee9 0x10845cf492f8afe 0x157e2af8256926b 0x24de3c282d5105d))) (q (q (w 0x20724a2c2cb119d 0x254e3e188410226 0x1d5a139c28904e5 0x25bc6758aa9044e) (w 0x256e12a834092ab 0x20124aec90d0fa9 0xb1c44a45c58b8a 0x157c57b495f902e)) (q (w 0x33ac1138aa892e7 0x25de6a28160844f 0x212a4bccc970f91 0x30424bdc7d100f2) (w 0xd3c21f45b38b66 0x151410f854c92fb 0x1b543a48440843f 0x260e686884a92ff)))) (q (q (q (w 0x261e40980db0f99 0x11024c8cb430a91 0xc843e4499387de 0x267e50885dc932f) (w 0x26863be82d50fa9 0x245a390c7210691 0x1164293412f825e 0x26ae3be87c50962)) (q (w 0x26d605d8a351415 0x92e035824b0acd 0x6dc1bc8ba308bd 0x20544ea88908acf) (w 0xd418e8014938f 0x272e1c283ba9393 0x20840828c750f45 0x16ac527410598be))) (q (q (w 0x275e18587a493ab 0x2f721dac6170769 0x27744a749e583fa 0x253e4de893113de) (w 0x30ca4eecc131019 0x60461c49eb93aa 0x20e402b8a010eea 0x1e5a4f9c7f910fe)) (q (w 0x1fcc3c64a05928e 0x1fce02b885110da 0x16fc37e83b51ac1 0x1f521dac079070a) (w 0xa744df4851984e 0x26fe0c3879a853b 0x282e084830b17b9 0x284e43c81950ef1)))))) (q (q (q (q (q (w 0x28663db81990ef1 0xb0c5fd8c430c0d 0x1c43354a1d857e 0x3546484a2383f6) (w 0x78c0ed84e8944f 0x62e2b2818a945f 0x25a44ea829b1865 0x133c056496999d6)) (q (w 0x26764ce8694815b 0x1e3a2afcb3b0abd 0xc6a4eac77b031a 0x2c9c1138ceb0166) (w 0x20a426388268167 0x18ce31988149477 0x239a532c45111a5 0x2e544504a7383fa))) (q (q (w 0x2a0602b85f09143 0x15fa547c6c5077d 0x198c1014a9180ae 0x2ac630b86fc9547) (w 0x89c4b44abd82ca 0x235c21b82ae92d3 0x13a426586f70582 0x17c434087530dfe)) (q (w 0xf5c1ea8a008583 0x2b562818cf6957f 0x153256bc1870f25 0x1f42475c54511d6) (w 0xd2256cc7750302 0x236a51fcc05147e 0x44c2414ae1880a 0xbe42bd4ae587f2)))) (q (q (q (w 0x864614838a85f3 0x30e257ac4db074e 0x1f4c3bb8af780ce 0x1b4563483b9076) (w 0x2bde1238af6958f 0x218c4408c1b10a9 0x1f4242ac4dd09ae 0x2aa57dc77500ce)) (q (w 0x5f43ea4aff9402 0xe4c0b54b018f36 0x2c3e57b85f08727 0x2fec3e88cc706c9) (w 0x1fe44158bff0642 0x9243cb883910fe 0x17c405586170d3e 0x2ca600980570dfa))) (q (q (w 0x15c4118d2911a5 0xd943cb4b3f863a 0x2d163e88b438ba2 0x181c4cb8cc714a5) (w 0x2ffc16881f10612 0x21bc3f5878f10ea 0x20de0098057106e 0x1aac53f8ac71871)) (q (w 0x1e443bf87870efa 0x113c3818453105a 0x265e46585f10892 0x1e1c3be8bf9076d) (w 0x265c41687910efe 0x223c465870308a6 0xd40098057064a 0x294a4cbc321063a))))) (q (q (q (q (w 0x8fc563cbff19f2 0x21fc3fc87d10486 0x7c43a587971072 0xc844cb85f10d3e) (w 0x4c59f8b29106e 0x1a7c37e8617006a 0x20de18e80570be2 0x1fe44158ac70fa1)) (q (w 0x20e63cb883910fe 0x11aa4cbc5191789 0x20e40ce837713fe 0xcc4121823f060a) (w 0x4c02b88ef066a 0x110241cc31d006a 0x16b42cc4ac78daa 0xae43968349080a))) (q (q (w 0x2f1428f835f0046 0x21d45b387968573 0xacc24d4b298fa2 0xd2420285ad0b32) (w 0x2f1428f872d0567 0x2ca224dc99706be 0xaec15e85fb0e06 0xf2407f8593147a)) (q (w 0xacc1c8848b090e 0x126c0408a01006a 0x147c55280570572 0xc840e98501132e) (w 0x22e2159cbc5063a 0x1e5c56c82bd0192 0x228417c85db0fa2 0x1c01a8b9713ee)))) (q (q (q (w 0x2804031850100ae 0x21c46d8081132e 0x2f1418e835f139e 0x20655282b309aa) (w 0x1f4438185d11651 0xae61908a3c8567 0x174431e830513fd 0x280417c87d10eea)) (q (w 0xbe456c449b8a02 0xf5c5148a010936 0xc845e2850100ae 0x126e4cb8081063a) (w 0xbe2159c2b30069 0x126c51e82b30492 0xc845e2850100ae 0x2064cb8081063a))) (q (q (w 0x204159c3d51299 0x126e0b889428103 0x20e22c9c1270ed9 0x1bc434f88e50642) (w 0x1d622fdc0810572 0x17ec25f8453024e 0xd41ec80570b26 0x17ee04082b9063a)) (q (w 0xa061d984470501 0x33fc2f6857d0bb1 0x234c626874b060a 0xae42fd82bd0502) (w 0x223a140c08100ae 0x8f4115457d888e 0x20da115c3350662 0x20415c82810102)))))))) (q (q (q (q (q (q (q (w 0xa0612486ec8103 0xd061248341189d 0x1f6090807d02dd 0x48661f8c3100a9) (w 0x1fd203ec19900f9 0x17ee0d381ab1832 0x26d40a8805f11b1 0x33e202fc3dd07c6)) (q (w 0x31c07c415197fe 0x20de02b84968ddb 0x213241cc05711a1 0x1f4c40c86ed07b2) (w 0x15c10d8137063a 0x86a376c7990326 0x9d410dc819063a 0x1e6437688930492))) (q (q (w 0x347c22e88d28ddb 0x2aa22ec7551242 0x20ea055c24305a2 0x22043fe85f1026e) (w 0x1ddc123819300ae 0x49a09bc6ed0f32 0x1bb60c7812780ae 0x86a3bbc7770f32)) (q (w 0x1e643bb821b858a 0x125e24b88928eef 0x1a543e9c0571195 0x4dc1f388768ffb) (w 0x350402b84970eee 0x120a09bc7990436 0x1b7c0868a7f0132 0x14c2f4421b8eaa)))) (q (q (q (w 0x125e16582ae80a7 0xee2395c4590e55 0x10dc1de477788e2 0xb9c54347998bf2) (w 0x206602b8a7f1542 0x20ee16a8459005d 0xfbc245837d14d1 0xfdc2c7484d8912)) (q (w 0x1c542ff86a104ca 0x15cc2ad85a50e26 0xf400d821703c2 0x2ec411d89a706d2) (w 0x1d4c37f85f10cde 0x118c1d3874f137a 0x259c5504265898e 0x156e123875887ef))) (q (q (w 0x14aa350c4750775 0x15c1fb452b8afe 0x15fe2118a9487ef 0xee2219c433026d) (w 0x11141c3c44f070e 0x1b54362834f0a4e 0x22943cb474f8eaa 0x1404662879b0a32)) (q (w 0x1cf43c9887789fa 0x2206465874f0e3a 0x11fa43bc5fd10ed 0x269a23fc4b70862) (w 0xef2449cbdd0652 0x11f452d807706a2 0x11262278449096e 0x12de248849312c9))))) (q (q (q (q (w 0x1124222809508fd 0x1d3a23fc34f12fa 0x11fc2188ca500ee 0x1d5436286d50dbe) (w 0x1d3e3bb84b888ff 0x1b141a786fd1242 0x1e2c3c785fd0dfa 0x1ddc23f878a8eef)) (q (w 0x1e3c2fe87910efe 0x1e54267816a88ff 0x1b141df837d070a 0x189c03e43bf8dfa) (w 0x1dc1c3874e8eef 0x4dc3c8877f077e 0x1b1446586e907f2 0x269a1c3c5fd0eaa))) (q (q (w 0xabc1958a1d19a2 0xd4421d8877037e 0xc7c57183870696 0xfec3c887870efe) (w 0x1a04337847f0f26 0x232c39e871d0be2 0x1ddc2fe878b0f06 0x247c3c7896d13aa)) (q (w 0x35541948bdc86a3 0xe1e03881fb022e 0xd342ff84b70971 0x1124220843f003e) (w 0x1ba436286d50dbe 0x17c44658755070e 0x33ac09b43878bfa 0x24c1c3878a877f)))) (q (q (q (w 0x1e443c3877f0f02 0xa4440878a87f7 0x1fc0b780bd0056 0x1e443bf83fb0026) (w 0x5c419087830bfa 0xf4e0b883d312da 0x153c2ae892d0f2d 0x120c1c287950bd2)) (q (w 0x232c3aa871d0dbe 0xf4e1e980ff0bfa 0xe1c13381151505 0x1e443c3877f0f16) (w 0x25b419087830bfa 0xc7c57183d3060a 0x25b44ea832106a2 0x12aa1a8c91f0f1e))) (q (q (w 0x217c267834907b2 0x25640fd8cbe870f 0xf643cb82491a7e 0x72451384ed06aa) (w 0x33a409b83870f26 0x1e243c3877f098a 0x1bfc2f886810cde 0xe1e3a889a30ea6)) (q (w 0x2b1205ac0b5026d 0x7cc3ca85470a9e 0x17f41248d3f14e6 0x1321e9c7830392) (w 0x6fc1e08d3f0a8a 0x14042a784f709ea 0xf4c3c982f9158a 0xe1c1ec87970492)))))) (q (q (q (q (q (w 0xc7c57183cd0f16 0x19bc3c181950306 0x1e24465871d0be2 0x247c4b6832106a2) (w 0x238a026c78f0bfa 0x1c1c2b884890afe 0xd441ec879686a3 0x1343c68125079a)) (q (w 0x247c3c7896d13aa 0xd3c43b879286a3 0xfbc5f384450696 0x1b5424480bd0f12) (w 0x232c3aa871d0e7a 0xc843c181250bfa 0x2b0c4d6438792da 0x2da409b43d384d2))) (q (q (w 0xca419583d307f7 0x1fc3c080931aaa 0x1a0430c816f00c6 0x1e1c3bf85f1070e) (w 0x1e0c09285fd0f22 0x2b8c0b8896d0642 0x1ddc026878d063e 0x25b44ea83210f16)) (q (w 0x1fe1a8891f0f1e 0x9a42ea8adb07c1 0x1d8c034880886a3 0x1de4034884e870f) (w 0x1e5c06788168893 0x12ae2fa84be88ff 0x12e61ea89270985 0x15fe63288ff0ed1)))) (q (q (q (w 0x11f22cec59d026d 0x26cc17645f187f2 0x17f64d18d028beb 0x171a3aac91b026d) (w 0x34b43a54777983e 0x1d2e02b882b11ea 0x18e602b80790c71 0x423c0c0cf00fd)) (q (w 0x15c52b478b832a 0xbe602b82f890ef 0x1df2440c9890eb9 0x2206440818f0302) (w 0x69c0d481a51361 0x232e5e7888c914b 0x23464158a99104d 0x174a469caf10775))) (q (q (w 0x15c2ea82690466 0x2b740358c5c8ba7 0x246e494884a91b3 0x1f52493c971026d) (w 0x161414246e58dca 0x165e2cb8136850b 0x4da2cac595026d 0x166c09b45998b32)) (q (w 0x133e26781368b37 0x135213ec27d026d 0x164409b44d58b0a 0xcd602b83348b23) (w 0xa0a197c057065d 0x15c25f42838b0a 0x12ee02b84ba897f 0x4da2d5c5ab026d))))) (q (q (q (q (w 0x15c2e645b18b62 0x173e02b85ce8b9b 0x4da2e5c0570b95 0x102409b4405880a) (w 0x10462c284108813 0x4da209c5850825 0x15c2bc440b8816 0x15d602b85748af3)) (q (w 0x12f22bbc0570aed 0x16b409b44bd80ae 0x9ee13d81368b5b 0x15ea198c0570661) (w 0x15c4ca457b80ae 0x22e602b88b89253 0x134a4a6c58513ed 0x16144e844d38b0a))) (q (q (w 0x22fe02b88be92db 0x2a1a4b8ca4d026d 0x2aa409b498980ae 0x265e02b8a88932b) (w 0x4da464c0571191 0x1ed409b48ad915a 0x269e56481368f6b 0x233a462c8c5026d)) (q (w 0x15c3a848cf80ae 0x1d4e02b87528ea3 0x4da4d8c0571509 0x15c53f48039006) (w 0x2756591813693a3 0x2d324fbc58516a9 0x161458c4a4d8b0a 0x296e2c28b5294af)))) (q (q (q (w 0x4da534cbe5026d 0x16145af4a7f974a 0x2a1e6028136950b 0x2332544c05717fd) (w 0x28c09b48cd80ae 0x9de02b82768147 0x4da54cc05716ed 0x18c409b496f92de)) (q (w 0x2a8659281368c63 0x28522ddc5850b75 0x319409b4a1580ae 0x2b0e61b81369553) (w 0x4da541c0571505 0x15c16f4ac59692 0x2b26593813685bf 0x4da54fca9f026d))) (q (q (w 0x32bc09b4ad999a6 0x14b602b852c95b7 0x339a56ec585172d 0x2fd409b4af180ae) (w 0x51e02b81469633 0x1722591c0571705 0x15c17045c980ae 0x256602b895885c3)) (q (w 0x2fc207cc05701f1 0x15c5ee4b2580ae 0x2b7e02b8ade964f 0x12ca594c05718dd) (w 0x15c43544b380ae 0x2cfe02b8c4490d7 0x32320bcc05702f1 0x297c09b4b4980ae))))))) (q (q (q (q (q (w 0x26be2c289ae94bf 0x4da36cc0570db1 0x1a5c09b45298a52 0x235e02b88d68d2f) (w 0x47a5a5c0571931 0x23cc09b411f80ae 0x29ee02b8a7a91e7 0x35323fbc5850fed)) (q (w 0x15c0324b4d8b0a 0x19ae02b866a80cb 0x4da537c05714dd 0x31fc09b471b8e36) (w 0x17de2fb8136969f 0x347a3f1c7e3026d 0x15c61c4b5380ae 0x296602b8a5896ab))) (q (q (w 0x3025adc0571aa9 0x26e409b40c180ae 0x1da63b481369373 0x4da4c0c981026d) (w 0x15c2c04b5f9716 0x27e02b809e8b03 0x6822eac0570ba9 0x15c33e41a180ae)) (q (w 0x1d8602b87608cfb 0x4da588c0571621 0x15c29344398872 0x19e602b86788a4f) (w 0x12a2231c05708c5 0x15c36944a98b0a 0x16be2d781368da7 0x109a35fc0570d7d)))) (q (q (q (w 0x15c1f044278b0a 0x1d1e3a3813687c3 0x18f2497c057125d 0x2ed409b463d80ae) (w 0x25de02b897696cf 0x4da113c227026d 0x27ac09b4b699866 0x16ce2d9813693d7)) (q (w 0x4aa4aac955026d 0x15c505412b80ae 0x256e02b895a9417 0x1fea4d5c0571355) (w 0x15c48347fb80ae 0x2dc602b8d5a920f 0x9624a2c0571289 0x15c4e3425980ae))) (q (q (w 0x288e02b8a22938f 0x2aa5bbccb3026d 0x15c58740ab80ae 0x279602b89e4961f) (w 0x4da056c0ad026d 0x15c2c94a3f947e 0x2bfe02b8afe8b27 0x21521a0c0570681)) (q (w 0x15c22e48558b0a 0x25a64b4813688bb 0x2bda475c05711d5 0x15c0a84af780ae) (w 0x8ae02b822a82a3 0x4da057c585015d 0x2cc09b456f8ade 0x161657081368167))))) (q (q (q (q (w 0xb0210dc0570435 0x15c53242c180ae 0x32e065813694cb 0x14aa132c05704c9) (w 0x15c449452b80ae 0x1d3e02b874e9127 0x4da02bc05706a1 0x92411c41378afe)) (q (w 0x15fe47a882a86a3 0x306247aca6d10f1 0xb140f34a6d898e 0x2dee162878495c3) (w 0x2dfe34a867718ad 0x16e25c1c9670b8d 0x16e62f485e70ad2 0x2e163a984c71981))) (q (q (w 0x2e26430845110d9 0x2e2e4148277104d 0x1f343e7898d1455 0xad414983e0971b) (w 0x2e56540861904c6 0xdea5cbc5031761 0x33dc402437b8372 0x1325cdc829104e)) (q (w 0x1cd4670404d8326 0x20ac2fc8822973b 0x2e861348988973f 0x2e963cb8817058a) (w 0x233a5dac26916e1 0x2f3e2cc8bc78b3e 0x2f663d08bf30af9 0x2b325edc30508d1)))) (q (q (w 0x203437e86d503da 0x50a0f6c015088e 0x2a2416880ef00b2 0x201418581090ec2) (w 0x201c3eb881103da 0x2fdc3e986370d2a 0x30c3d084a3003e 0x1bf436a8acd0f06)) (w 0x16600a8447101a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,8523413688831377244328),(8,657604719695413264),(10,1491030),(18,1040455772562309263),(19,71032730763035317487394954),(22,1044962122311057576),(23,66526359519264),(24,102265050841121),(25,16175161525),(26,1523798),(35,1040418382992457758),(37,129207784038539),(38,123151812616225),(40,126457729998987),(41,113263322300587),(42,1121528813870399654),(43,8080196385067437056042),(44,65894463875666181773246481),(45,136905372663886),(46,8264983605023549251617),(47,72544183266517527542603921),(50,270246216292581401),(62,716158662482206859),(63,15032655896),(64,136903090692231),(69,123709554942109),(70,1121528814205984944),(71,136904298897592),(79,303),(80,9150287688078612226075),(81,986400482003206258),(82,255045873673483131460744527882),(85,2751725593),(86,1058472916428152946),(87,950359589014364275),(88,8634058074443668545626),(89,1121520564311392370),(90,1121525514999611506),(92,1288047087694594065),(93,123709554925713),(96,91282533493061179851276302),(101,8671010159418250674290),(102,1035883995898241072),(112,118477903405421912725274630),(114,1896045683048497174),(116,12215107735),(118,12618009843415447429145),(120,136904298438801),(122,129207784546474),(123,113260302041103),(124,43432857034774),(125,1035951071812124711),(126,12617969311018801094687),(130,8043618172539943247899),(131,103367400792108542871592982),(140,1338782645162543749576811622776838),(142,1825580289944514897476308764278790),(143,9150666050926625734753),(144,9187564043223227007144),(147,3758358545),(149,131951059501088),(151,1013430325232271517),(152,92487031332919954129707026),(155,9187532506481231732850),(162,7600896314770914394139),(163,9150404802557564420126),(167,1062978719843827884),(168,3568255355678995814374085643310471410817900550),(173,123709756268701),(174,1058470171944542394),(175,1288047087694594070),(176,1288047087694594062),(177,1288047087694561294),(178,1288046537603203086),(180,1013427028307992727),(181,1058470170803519626),(185,86871888756769),(186,708163969013848120573620240416),(188,436899193714614286),(191,4169401059855831392281),(194,203417369329699),(196,123155906789409),(197,15772434605),(200,1360130521396756497),(206,1121528812863611038),(208,1193225992035504769351963476334033625973735442),(209,80273610948643),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(218,14905419600110310195234),(222,194621209362531),(226,13208413748962376736809),(230,10847144912192706764806),(234,1040455772025569414),(238,8855274911783164182555),(242,827016490278240978391219650574),(243,4026990624),(248,7583793184),(257,10994736881380184383498),(258,8560262128886417915934),(259,1058470170803527819),(260,102266125508746),(261,128654404575370),(265,1639370192847331371),(269,409868250168680467),(271,1058470170803470504),(273,96722330548270654896406560),(275,16711524466),(276,16174973073),(277,96722773211589328304013344),(290,1116992773615460380),(293,4169428079254035685393),(294,1121528813870317737),(296,16175161405),(299,1062978719844090062),(300,409860003831472142),(301,101716705247376),(306,19109863487005265641663498873737625634),(311,11289668611578937106450),(312,11289920813158069854226),(313,282270278373169389826809610246),(314,53330005327897),(315,517972787932479526),(316,1657386792527921249),(317,100617327632498),(318,842271545871089778),(319,837769598330101906),(320,508963939007791136),(321,819754100241612915),(322,837768498751094899),(328,1819518574713471015),(330,127558852821198),(334,1515701),(335,27808651527885493341773846),(345,136904634540239),(346,1414189110893436978),(348,15033884705),(352,1349350270884799217797039792347705817379946530),(356,1396182408629731369),(366,9187577554571999215784),(367,58827899101234),(368,175925618802705),(380,7584153648),(381,1414190210337841178),(391,247606446115881701997610811420),(406,927789357228875799),(407,175925887434800),(408,175925887434784),(409,175925887369248),(410,175925618933792),(412,12618117929806504124441),(414,32040297801453765893636102),(416,66528037576736),(424,166033839407118),(427,12027664488512367419398),(428,12027736546106405347334),(430,1116994968142667834),(432,12281913441),(433,1504322677366808590),(434,1288077324264357913),(438,16174776493),(439,103915124400186),(441,487304290122605574901487157182466651111458),(442,127008761258150),(445,1121528264047124661),(449,1932092074401251350),(451,7600878292668978028559),(453,12175256455500821782538),(454,12175328513094859710474),(455,12175328519691929477130),(457,8670987641972487307402),(462,132506923475155),(470,927827290380050463),(474,3948013107173992423450),(475,123314123386405015691821122),(476,183623744045126),(477,183623744045070),(478,183623744012302),(479,16711647346),(481,1010270902122921203043815292947),(482,123155973406774),(489,777520040665260331767880409137),(496,63779392602162),(497,15101231249),(500,1288072926217846806),(502,810742502202261534),(504,465522895143708307142464802077541291606022),(506,931005871429744064899861381174),(507,136351656149024),(509,120407060537458),(512,2028436574840827119644608366379039),(513,12470512453668838203410),(514,120410819158130),(516,117112149532786),(517,120410684416114),(518,15839142061),(520,116562393710707),(521,119860928594035),(530,15839109291),(531,1103505618462048371),(533,704545),(534,1040455772562309254),(535,16174768301),(537,1058472919313989746),(538,1008919576832491553),(540,1058473471284396146),(542,127004733890631),(543,1540279456911474758),(544,1540279456911474710),(545,1540279456911376406),(546,1540278906820018198),(548,9150512881256066441231),(554,122408203798455938494070850),(555,1121523865061081256),(558,123314123386406113793802265),(559,136355549880488),(561,58830449360938),(564,4026925088),(566,11437233557518913028111),(571,931042139757982528365619109949),(572,2454441465010640245104871706296354),(574,1558296054712647754),(575,1080963973643952151),(576,1115127104275570395223909618900013957127421958),(577,1558295504352788506),(582,120410080493651),(583,120410617364555),(587,11437526291493953937430),(588,123314123386407213708361757),(589,136904298848289),(590,132506923524303),(592,16174653597),(594,12987052816778052313120),(595,53330340937759),(596,132506386399347),(597,1585333595798175776),(598,12765628834200420605963),(599,1053965468711075873),(600,12215107607),(601,4243233078744013463607),(603,117269494288334069109948482),(604,132506252435616),(605,1585320401323098144),(606,193520556802080),(607,193520556769312),(608,277330306866150144393750085666),(612,194620672491619),(613,194621209395299),(614,10551929453568162258970),(615,129208120270962),(616,15705358563),(617,15436898419),(618,15705333875),(626,102262702350425),(629,1080964524003958881),(636,32438814507037),(637,1117012560865607769),(645,59822521210098784730594229708680224808),(648,132506923630768),(649,13282160193960348811304),(650,297137347494716231541116469282),(651,13282196226605859799080),(657,132506923581613),(659,463919145969901590),(660,9187496485380794163314),(661,58829979639878),(662,113652751966364216383176756),(663,1117025214175510701),(664,136354474958935),(677,1062978719843696715),(682,15101263905),(683,100953939941889617061920782),(684,32947139713123221101887532),(685,9664077848),(687,1085496717980844237),(691,1103513865739141293),(695,128657961640050),(698,202317723697256),(699,1657386792527921200),(700,202317723697200),(701,202317723664432),(702,14563418144),(703,1080966175620202557),(704,1441184320109928477),(706,1058466323251191922),(712,134705409843314),(713,1008885487811100704),(714,134155586912370),(715,134155586650226),(716,134154512908402),(717,1099002567986659442),(718,124258908258418),(722,33853944681719847509622818),(723,1675403390463148084),(724,131948911796255),(725,16712114290),(726,136905641074802),(727,9187564043223428407410),(728,16443416690),(729,12147990642),(732,132504574460085),(733,74962256307208068395270259),(735,416),(736,111830102944390724457275474),(738,1116994974383554617),(739,3758489632),(740,206716307021912),(741,1693419988130267192),(742,1693419988130136120),(743,1693419987324829752),(744,8855419042361449373723),(745,4243016879569526505487),(746,517946396431958042),(757,120410080534685),(759,1008926173902356513),(760,12765664863547799822410),(761,544997684231733304),(762,427411269541433626037819477481425268195334),(763,127243907139973097386860582),(764,62128917250080),(765,1630431714076123171),(766,573055446647536724749984978595671617896482),(767,14351864145614343323654),(768,1035941727305842822),(769,14499438098204019736582),(770,14647012050793696149510),(771,14315123789751604543522),(772,2312442300355490579888528234397714),(773,14942159955973048975366),(774,15089733908562725388294),(775,15089887040847405711394),(776,11437499272096353927190),(777,1896072624640409638),(778,66528037625904),(779,3514655),(780,3547451),(781,1360145915297710094),(782,1121528814138654798),(783,3186959),(785,3221569574),(786,923341288442667156),(787,12215050379),(788,846853145309220564801958363154),(789,3186967),(790,8671010166567827783815),(791,1639371844329496620),(792,136905036890226),(793,8634112154473641828406),(796,43432857034778),(797,3383583),(798,270233571908861969),(801,1117015865104793657),(802,1117015865373171770),(805,3318049),(806,14499591230488700059682),(807,14647165183078376472610),(808,14794739135668052885538),(809,3187043),(810,3187015),(811,120410416038027),(812,2069053383902744706177133699153926),(815,11031603344631304355874),(818,136905372827793),(819,1121524415823708348),(820,492747478663925329136632426847865212829730),(821,56628540162062),(822,1058470171944542347),(823,3547439),(824,282280554095039643588122443794),(827,3383607),(828,4169450592853790425102),(829,10551947481162623221791),(830,3357573164031870754841),(832,3547447),(833,614054529363309102598229131288),(835,3383611),(836,1441218404903288849),(837,1396182411850997810),(838,120410818969754),(839,13355951674954057474093),(840,247606446115877198397983440924),(841,80273610948709),(843,9187559539074112217202),(847,3547457),(848,12322843926036406820878),(849,123708548309149),(850,3318087),(851,3318091),(852,14942313105852063088706),(853,15052993570294320398402),(854,1085496718316085297),(856,1121523864255914168),(858,3187019),(860,711649014735487006),(861,13355929156955451023419),(862,1504245711217672223),(863,13577884589029197217822),(864,8634112177563386011744),(865,3481935),(866,3514703),(868,1035908187906162790),(870,1860035030454779926),(871,648571678628700176),(872,3449175),(873,986372986695770134),(874,3514711),(876,29319808829438023770046493),(877,1292583126337929242),(878,15772262570),(879,3514715),(881,123709554942097),(882,1116979575516766238),(883,1080944184179867760),(885,132502762274846),(886,3758301201),(887,1116972981198831736),(889,1053922586415644778),(890,22951780374),(892,123159598186640),(893,13208332681419566997559),(894,428),(895,3481959),(897,131956428636249),(899,129207314800794),(900,3416427),(901,103916399476769),(902,3481963),(903,2312459644815663473045341129138190),(904,1013426476605358134),(907,132506923581626),(909,1053962723623813234),(911,136905372786872),(912,132505379864764),(913,3579060201952221806617),(914,284753715345052483775252078606),(915,131951059927073),(916,1117021357562339383),(917,12618117929805699014681),(918,113813212414094),(919,1116971878398025743),(920,113260301500449),(925,9150666047628291555360),(927,131953677172766),(928,157783945576480),(930,128649974259743),(931,120410818887794),(932,16644833369),(933,8855274911783164182576),(934,1080992565912018987),(935,871610736541923761314897453126),(936,420),(937,424),(938,136903291977842),(939,98968060395688),(944,1441184320109936669),(948,136904365981810),(955,8855148803290304872478),(960,1008854148978057239),(965,5387097863744826122273),(972,826978101976098343806891646990),(979,1080925489729904671),(986,131957100552306),(989,131952066560054),(1001,413),(1004,819754099772031030),(1006,837749804301860922),(1008,927840490828922958),(1009,9187537010630480781426),(1010,175929444237344),(1012,981864992377716826),(1014,1008886590141939808),(1015,16376537293),(1017,1693489813963833434),(1019,130306826412147),(1021,508966135547691040),(1022,321),(1023,1121528813870096557),(1025,124259109585010),(1029,1585329197751664672),(1036,2176968032515577339926),(1039,10604478497),(1046,15200626076826045120544),(1048,129207314407563),(1050,911198831170329092483483123760),(1051,7583760416),(1052,6510313504),(1053,66526292213785),(1054,10604437643),(1062,7505387888133931411227947395670043),(1064,1116979574979878942),(1065,86445796998759649072373782),(1066,203424281813093),(1067,86446239810705903323439126),(1070,128649974784033),(1071,13893181585),(1077,436899197472727065),(1083,175929444237368),(1088,10604380193),(1092,1013428674085757073),(1095,6510280736),(1097,265735470309449754),(1099,2271899778879121177442568313651206),(1100,1639370194860736556),(1101,157783945510944),(1102,8892389117548709028058),(1103,196819561537571),(1104,1058466323519627468),(1105,1067469673812541582),(1106,30238918754318),(1107,247607957051781775102520213519),(1108,2629919),(1109,75264635367613154807398598),(1110,15839436914),(1111,9150621011627119288416),(1112,13208413754460270542886),(1113,1117024664016519257),(1114,10551947470165694996502),(1115,708176663915671796788658708502),(1116,2066251526631850164238),(1117,3449209),(1118,3088705),(1119,53332488683552),(1120,113257818472505),(1121,8264979067335235330075),(1122,1058473471284658290),(1123,3383599),(1124,3579064684661128249366),(1125,9150666053128802877545),(1126,270242368740130830),(1127,66528238829624),(1128,886437612163849164542370693178),(1129,55497297290311987246700995496735031310),(1130,131955691208848),(1131,66527433523256),(1132,8486430115494854189071),(1133,129207314825423),(1134,128657893703713),(1135,14564360395),(1136,1933429),(1137,14228775057),(1138,3547423),(1139,1360143716006101034),(1140,269902968788123804504984715298),(1141,8670987639217533091854),(1142,132506251935759),(1143,175929444204576),(1144,8855419025868775497821),(1145,1017933924591100018),(1146,9150593986731289845789),(1147,981834202628743191),(1148,1657391190910009447),(1149,10551947470165694996494),(1150,977397131509285006),(1151,1121524965713928361),(1152,1360145915297792014),(1153,91282533294887394091450382),(1154,124807254859944),(1155,202317723697169),(1156,15200662114420499284000),(1157,1396182408629731366),(1158,819742001720664094),(1159,1058472916629209118),(1160,2629947),(1161,122407096840658888262115343),(1162,14564352203),(1163,123709756276890),(1164,16617297288917148088337256800034455577),(1165,1080977169931173903),(1166,98531328466168114862940166),(1167,15033565217),(1168,3514721),(1169,2892097),(1170,1612345298226266150),(1171,1062978720179241074),(1172,17594266599438),(1173,3449143),(1174,24696987756),(1175,56630687948814),(1176,3416379),(1177,1008910230916694074),(1178,9187564033329702994104),(1179,136351924568121),(1180,120410416455834),(1181,15032655903),(1182,3481903),(1183,927841589400092687),(1184,1378133375638200343),(1185,136904298848416),(1186,544999332492271641),(1187,1288077327485624345),(1188,12064621012759039246370),(1189,4464634531777025081376),(1190,134704335569011),(1191,126034759855837443466387482),(1192,120411087601874),(1193,8043708259925788049435),(1194,1121520564110164082),(1195,2547999),(1196,56628540211214),(1197,544997683291750417),(1198,1116992773749678110),(1199,1117024661197946937),(1200,1116992769656299574),(1201,1117015865104736310),(1202,14315123807345938333762),(1203,16644489273),(1204,16711876722),(1205,131952066560058),(1206,1117027412326383731),(1207,136904365719666),(1208,120410818691186),(1209,1085496717980942542),(1210,3416411),(1211,3579064684661128249358),(1212,1008919576832638991),(1213,1080977170870697999),(1214,12618036865563303231567),(1215,15828423431101524623382),(1216,136904768684146),(1217,8855473096552094556231),(1218,1544801198547599392),(1219,8486322015906839584791),(1220,30790016974870),(1221,128656686538890),(1222,8633787858466026315806),(1223,1121528809910419486),(1224,8707921659766699933834),(1225,1540347076943732758),(1226,16712040562),(1227,544983387359035417),(1228,3481969),(1229,15772237997),(1230,1445714861195280443),(1231,1121523865665241272),(1232,136350045511710),(1233,3449203),(1234,128657491845258),(1235,9187564043225643262066),(1236,10551929466762301792281),(1237,6715326478098767667230),(1238,11437499272096421175334),(1239,9150670538033914617971),(1240,32438948806682),(1241,2028404386284037923462673126735878),(1242,9039918018194763391121),(1243,264949393987766173110248816646),(1244,1121520566660661362),(1245,1612345298024710199),(1246,3416435),(1247,136347495178269),(1248,129206509478058),(1249,16643465271),(1250,1482931),(1251,96723216208173269390852128),(1252,86),(1253,1504261105521385486),(1254,9663946783),(1255,1058466322848465038),(1256,17594266632214),(1257,134156593750204),(1258,1062978720179503218),(1259,927827290380279867),(1260,132506923581610),(1261,1998909),(1262,8043618185727237677083),(1263,16376537323),(1264,131956428636193),(1265,1441214006856777753),(1266,58827899101210),(1267,1666395091361349714),(1268,29922832695026112912244742),(1269,1121515066552057970),(1270,1933493),(1271,11585073225236054728730),(1272,1058470171474780360),(1273,15975961310915394265102),(1274,1998957),(1275,8634062631376522936435),(1276,1540205),(1277,892989),(1278,16711876789),(1279,16711852220),(1280,16107307057),(1281,16712040629),(1282,10552618535650922717215),(1283,932356186828955783),(1284,3449191),(1285,50031738830877),(1286,14228750535),(1287,262471398731836522570574807046),(1288,136904298930380),(1289,1117015862554853409),(1290,13872496542762007986201),(1291,708169410360627974136431861792),(1292,9150310227519171952656),(1293,549957784193497929607120731413282958934050),(1294,960732748074450556284108587042),(1295,136903694680169),(1296,136903694032953),(1297,463914196288331787),(1298,9187577558973267247304),(1299,11437373171306787553299),(1300,15101231311),(1301,1630362445917470779),(1302,16175079636),(1303,1612345298024603689),(1304,1117016416874725536),(1305,136905573728361),(1306,15101141152),(1307,1933373),(1308,15839469781),(1309,8634112156672665083962),(1310,15033679905),(1311,1058472920589369458),(1312,1117023007769755754),(1313,8634058125027780444298),(1314,12281397278),(1315,116010691780742),(1316,119310837670022),(1317,129207314784410),(1318,120410751975539),(1319,136905573990569),(1320,819734300642762767),(1321,10551929440923711389721),(1322,132506923376816),(1323,136355281313907),(1324,517964540790104090),(1325,136355616759923),(1326,15503794342),(1327,1099007517198532722),(1328,1999021),(1329,1053962723422486732),(1330,66526963752992),(1331,8855450584058294812829),(1332,74962256311735308865028210),(1333,7018293135022669957784852675117087),(1334,109412029908202684592807978),(1335,1441288232414609440),(1336,1008859098927849495),(1337,11142315362309506523184),(1338,129207784661197),(1339,129207784562893),(1340,1085494518957400233),(1341,409860003831472150),(1342,15772262588),(1343,124259378307186),(1344,432),(1345,32989308665882),(1346,9187491979034602586227),(1347,1058472920589443186),(1348,1441184319908610073),(1349,66524144861216),(1350,508960090381549647),(1351,1932087675817869326),(1352,335),(1353,12214067223),(1354,134156526633164),(1355,289712427268365160154757873716),(1356,63779392733266),(1357,1121523315976634537),(1358,1121523315976364201),(1359,1121520564311597170),(1360,124256962101362),(1361,14905446625006609326090),(1362,1040455772629557383),(1363,1121530463808970968),(1364,136904768422002),(1365,129207314825421),(1366,11585037213481465954335),(1367,130305551204533),(1368,287),(1369,61146942257474661218891842470466355266),(1370,7302553858654636807934968194465862),(1371,981897982156300423),(1372,11437373169657520209951),(1373,1777852),(1374,17044175241230),(1375,15101190193),(1376,12322888965331752706122),(1377,8338874179505261527154),(1378,124257364779122),(1379,1932092624492707862),(1380,124257096343666),(1381,1292581477406097430),(1382,12618090910408166268950),(1383,12507189738243388162054),(1384,127000640020519),(1385,12618090908207934595091),(1386,108203325485551235583762487),(1387,126450682568733),(1388,1017933374499733618),(1389,1121525515335155826),(1390,120410416455795),(1391,355817358729936913),(1392,32989040082969),(1393,123157785034785),(1394,104576326557677776622018591),(1395,10551929453568162258958),(1396,1116992772810154000),(1397,16376094877),(1398,1504255607157899278),(1399,16617195862012337906097615151594356742),(1400,202317723312173),(1401,1666466567536140370),(1402,2211005499581924213504224828604426),(1403,130869909619354619324129297),(1404,3813882065300745560858799776974524327565475871),(1405,1080950781652107279),(1406,1080925486911315991),(1407,131951059468320),(1408,136350046027809),(1409,10551929440373620023313),(1410,2068998919981883390543564107759622),(1411,1121528264315732168),(1412,14698496027),(1413,14697455643),(1414,136905037021384),(1415,3689646071011162185745),(1416,11807033199946923212832),(1417,7822266262949580742796),(1418,901329760518984575619112189995),(1419,1085496718316085393),(1420,1058472919582457970),(1421,136905305702613),(1422,1085494518957547718),(1423,132506990485680),(1424,103375480398456633684475911),(1425,29319845736439718850330655),(1426,53332421484576),(1427,32989308600346),(1428,30788406132753),(1429,1504253408134668358),(1430,1012735900356279738309762277394),(1431,8855419025868774957083),(1432,1080990366620844071),(1433,12987016787981905813536),(1434,247616118703174372530829410332),(1435,127558852591715),(1436,222108463186019),(1437,1085496717980950733),(1438,53330273763357),(1439,931005871798895159290219675704),(1440,13318999609771288756258),(1441,86447051521488347441324063),(1442,86447051521488350528536663),(1443,15839223963),(1444,517946946456313882),(1445,62266542610603327629811734),(1446,71032472508611135775236211),(1447,1121525511442636914),(1448,14698102859),(1449,1585320401255899168),(1450,1072086299601816092997629239310),(1451,1008919576698273825),(1452,15033663521),(1453,8782530966338483356790588807725070),(1454,136905572950073),(1455,1121528812595118194),(1456,1085496717980852429),(1457,1121523315976560841),(1458,1044962122311344334),(1459,1121520566325100658),(1460,1121495274805854322),(1461,1121528813870399704),(1462,136904768413877),(1463,15839223981),(1464,58827831918618),(1465,16376094901),(1466,16711639221),(1467,14295728242),(1468,15772000413),(1469,102258474164279),(1470,1121528814138753193),(1471,11843327641718031310870),(1472,16376488141),(1473,136351656050720),(1474,517973337956999210),(1475,16376103021),(1476,9150593986729276547159),(1477,70730646787462470421659686),(1478,896339319089276680710371368990),(1479,14942159955973921456143),(1480,11142108172536653242382),(1481,1117015863494377505),(1482,517972786523103285),(1483,108203325485551235583762470),(1484,16175161532),(1485,886435798775119776134854410298),(1486,120906233092572646318964786),(1487,8855446063957603205152),(1488,517946396499173398),(1489,136905641001160),(1490,8855256873742201479190),(1491,1103511116020621519),(1492,846849518089030855946956030024),(1493,93696068076206599713513494),(1494,837756402579759239),(1495,1121528813870317752),(1496,13208386729564038815782),(1497,127006881923177),(1498,517972784979566618),(1499,16174973135),(1500,132506923507916),(1501,86441553801713007995387935),(1502,851282596369686674),(1503,13208337187767973437495),(1504,1338782651207984607975840436797446),(1505,12027736552154121953286),(1506,1044962121035997319),(1507,134698295296056),(1508,16376529130),(1509,1121530463137489065),(1510,16711753912),(1511,7748434218219788238904),(1512,5903674262249538740366),(1513,134152902312092),(1514,136903694672053),(1515,16711647413),(1516,977381185167302710),(1517,12683968544),(1519,1950089428668301334),(1520,136904298930383),(1523,116009685147786),(1524,2150183023526277184971203076702218),(1525,6715331001493094449206),(1526,100059182276625),(1527,136351656386614),(1531,100059182276637),(1532,123615100291544634567647238),(1533,1747451634491203618),(1534,122407096840658888262115334),(1536,1819509228529131554),(1537,1116991675178483832),(1539,119861331779730),(1542,262466865186225991416331493382),(1543,14698496147),(1546,136355885293768),(1547,1058472370161959051),(1548,13355924648408021327914),(1550,61661120465599488792330378),(1551,1080950781651591198),(1553,127008761233447),(1554,767614100285683726121861111835),(1557,3948013091777675517969),(1558,238047488983054),(1560,124806650757288),(1562,98416425255046),(1565,113254932619319),(1566,1085487370855989264),(1567,98967590600871),(1568,119852807692343),(1571,120410080764061),(1573,1085490669390921744),(1575,66526963761184),(1576,103367622207080622914215958),(1578,8523413688831578546310),(1579,11437499272096421175318),(1580,1121521114201645228),(1581,1117021362931564587),(1582,1035941176207327271),(1584,66526963793952),(1585,9187564043226314096808),(1587,8265123242997524987979),(1589,3691241495),(1590,1053944579600334891),(1593,66528037232672),(1595,102265185058839),(1596,1035883993079472151),(1598,1035926881885814886),(1600,1117019163639873575),(1601,12322888959833657655327),(1602,11437373169657520111647),(1603,411077715929231053555777610326019267510278),(1604,1013423726215954462),(1607,708172432675303145588157923360),(1609,950361788171845811),(1617,126454441230369),(1618,1504258906229694478),(1626,91284894117785883143143462),(1628,50180425894264476946820392258879422498),(1629,1292580927314640918),(1633,129207314800787),(1634,13872496536165609562167),(1635,117570471193471488694116358),(1636,1121530463808970936),(1637,13208332681419566997542),(1642,1117005969499996217),(1643,117570471175457090184601610),(1644,1080962878159519856),(1645,1085496718316142761),(1646,100956448811631300242178062),(1647,15101034656),(1648,112443752355270242096021554),(1649,136905372737696),(1650,16175161461),(1652,111829881506892948957519927),(1654,15237528551830545948698),(1656,122407096840672632358789126),(1657,136351924822074),(1658,891425031574052344718489354278),(1659,13208386729564038815799),(1661,1080992565912535083),(1662,927843788423381007),(1663,136905641304271),(1664,132507057684680),(1665,503637843795665278203456558679590902759458),(1666,1080977169930895409),(1667,131948912320545),(1668,1116958684124274711),(1671,1117005963795832910),(1672,981871590654828571),(1675,183623744012319),(1677,284753715345052498618726211606),(1678,1058472371437559947),(1680,10551803340134145040398),(1681,74961481197161656525832312),(1682,8670987639219748421766),(1684,102261091672122),(1685,1117005966950203407),(1686,1080950782457413665),(1688,128650981490777),(1689,8486484144393913065499),(1690,2312459644815663563120083932020767),(1691,11584825526706189361181),(1694,1080925489058799639),(1695,166033839439910),(1697,1679548),(1699,1360118426768850985),(1700,113254932422687),(1701,75264487762128769931346074),(1705,50180425894265383714990096123265630242),(1707,66526963794007),(1713,12765664862997775466522),(1714,1085462078800461854),(1715,9150638968851158327395),(1719,16376537261),(1727,131948911992887),(1732,1747458235386396716),(1736,8855274888140710928435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2537134 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2c0f883e7102d 0x3bc18f880481df 0x2fdc25880590ec6 0x111c37e86d5159a) (w 0x2f64407880d002a 0x108452640598f42 0x20ec3c140ef890e 0x3ba0a1c0151036)) (q (w 0x25420f6c059122a 0x203c02c81ed08ce 0x61c0a1405997b2 0x16602c87830f42) (w 0x1ef44948be1070d 0x1d8c0bd805901e2 0x1643de80f11526 0x3fc1b241438f06))) (q (q (w 0x2b341f7880d0912 0x1bf430b86d50672 0x1ef422380151526 0x50e0a1881b0f06) (w 0x894022809100c1 0x1160a4814b02de 0xdf45778a071011 0x11407f8beb1ac6)) (q (w 0xd2c00f80bd0186 0x1b5436f843f0882 0x10a400a86fd07f2 0x1f5c4088347082a) (w 0x56c4068783088e 0x1160a180590336 0x2b7c0f986dd18d9 0x1b443a84061831e)))) (q (q (q (w 0x1e0a061cacd0123 0x1d8c351834900c2 0x114514880907c6 0x48e0a180590246) (w 0x189458982a10bd9 0xec41d78123060a 0x66c35180450692 0x182091c14300b2)) (q (w 0x48c0a6831f060a 0x28a41d887631012 0x1a8c022834907c6 0x1e0c02c81430336) (w 0x16601e8d62808b 0x204a030c1870f41 0x1843c141238be6 0x205c52f812280c3))) (q (q (w 0x206c4b384210f6a 0xf9c4da8447008a 0xf7405d80f107c6 0x1e0c0b88193101e) (w 0x2fb43b1406180c2 0x9742cc406180c2 0x50e25889288247 0x259c19888bd07e9)) (q (w 0x2ddc3da8305150e 0x1841f383e3102e 0x2ec02280f117de 0x53651a8c148293) (w 0x1d8c0308967024d 0x2ac40b041ed8292 0x204c4ea8556868f 0x1bf4362806b125e))))) (q (q (q (q (w 0x237c1d78711002a 0x1d8c508846717c2 0x56c40681ed0292 0x11404543af8116) (w 0x287c2bd43af875e 0x2e0c2e3871d057a 0x2ec3b182550fa6 0xec60228061102e)) (q (w 0x1841ea83870285 0xe1e0a483af0f7a 0x2f6c1df43af8762 0x1d8c1d7806104aa) (w 0x7b41c388170292 0x179c17a827e8293 0x316c17641ed938a 0x247c1828b10870f))) (q (q (w 0x17a41518a2d0452 0x2a0434f856b115a 0xa942c543b1844e 0x20a451d8bb103ce) (w 0x1d444d18a09104e 0x163407f848c87eb 0xfd220ac2691692 0x8a41d58415123e)) (q (w 0x14043a889a30b3e 0x27645168525161a 0xc143ff821d09a6 0xec4217856b0bd2) (w 0x8842c18a610b6a 0x208a1fac56b0bd2 0x79c0b8818d0972 0xcba0c6c7a30b8a)))) (q (q (q (w 0x1a7c62d82c707a6 0x9a430c82ed0d02 0xdb418983051502 0xa8c0c683b107ea) (w 0xdb418c8313060a 0x1d04429418d87ea 0xc4c18286eb01b6 0xdb40c6849d0632)) (q (w 0x1a54676882e882b 0x12e43a4822b1296 0x105424480ff02ce 0xc4c18282a3002a) (w 0x108c2cf821d044a 0x277c58f8a5b0692 0xdb4110818d0ad6 0xc20b3c3b107ea))) (q (q (w 0x59c24480ff1692 0x277c1a484231386 0xc641108b1f031a 0x296c1b683050626) (w 0x59e2b583b107ea 0x1b5439e8acd0fe5 0x1e0462b867f0cee 0xa8c00a8ae30e92)) (q (w 0x6360b884c302ce 0x2982112c9bf0f6d 0x29820c6c18d0b3e 0x2dbc0dd818d12da) (w 0x22b4516418d8ad6 0x2d641d8c56b0457 0x270c0c6836d0632 0xfd60b88ce2831b)))))) (q (q (q (q (q (w 0x2d6220ac19300fd 0x6360c683f50942 0x2c721fac1b718c5 0x29cc445446786e2) (w 0x1bfc3a9448d905e 0x79a2abc4e90947 0x142c67046258616 0x194430787350e0a)) (q (w 0x79a285c2bf0586 0x20943ed850b146e 0x6342b5820d0ae2 0x18de3a889a31412) (w 0x7241b9c24306e5 0x15c42e381c9124a 0x19de3a88a09041a 0x19dc28582a51249))) (q (q (w 0x167c2c581a904c2 0x15c431b83130bca 0x28240c6856b041a 0x28ea189c7511346) (w 0x16f42b5831316de 0x79a189c4d30a46 0xdb45b785c5060a 0xb143c946378ad6)) (q (w 0xc4c21788268cef 0xc4e0c682a30c6e 0x34cc3d7830b1691 0x2764058850a885f) (w 0x4240d381f310c6 0x1d844f782ed058e 0x63410685710616 0x186434f826909a6)))) (q (q (q (w 0x1d444d18a091502 0x59c2508313085e 0x142c26387b08163 0x8740f389d9058e) (w 0x1e7c3d6836d060a 0x28244d1842f0162 0x15c426983130ea2 0x59c250818d041a)) (q (w 0x91411e808c8163 0x88a122c1e708d2 0x23842c543138c86 0x10be3a889a3098a) (w 0x276462d82c703cd 0x1ffc10e82ed085e 0xb8c134836d060a 0x1864058818d0ad6))) (q (q (w 0x1ffc254421d9502 0x23842e543f587ea 0x171419886991176 0x10be2c18501105e) (w 0x172e2e588bd0661 0xc14110821d085d 0x2c41fa836d16de 0x2c60c6856b0546)) (q (w 0x91210ec2c70b95 0xa8c41c821d11ea 0x1404250818d02ce 0x59e2b5852f0b06) (w 0x14040b3821d10f1 0x89c0c6856b0b06 0x59e2b5840d0162 0xec40b3859f1add))))) (q (q (q (q (w 0x2c62b58a370162 0x59e43881930f25 0x201440682590f79 0x88622885f2831b) (w 0x182122c5d31579 0xca41e9436d8642 0xf4e56581628763 0xd22091c59f0245)) (q (w 0x2cec2ae88ad08ce 0x15744ca43f5899e 0xfcc20f8a98881b 0x111c030888e87e7) (w 0x25da022c045101e 0x268c3a8442f81fe 0x14be1848d0288cf 0x1db221ec43d0b1d))) (q (q (w 0xb1409345838d9e 0x247c3c7880f0eda 0x1e0441b847e8b97 0x93422b45d39312) (w 0xb6462c800e849b 0xb1c19842d985b6 0x2a0434f832e8c6f 0x1ae404088508cff)) (q (w 0x1c4604884408d9f 0xfbc05e883d0d9e 0x1f42367c7c50152 0x44c36d4741906e) (w 0x20dc41546db916a 0x1cbc1eb87488f63 0x24a43a886d10882 0x39c040831d006a)))) (q (q (q (w 0x1b3c05483ef017a 0x297420283488d9f 0x13fc4e7872d09aa 0xf5c44040238046) (w 0x1b3e3678a3d0e5f 0x1db21c1c3830df9 0x3a23f9c45112b6 0x15042f140e98d9e)) (q (w 0x20f64b388368d9f 0x214e3e8895d106d 0x5a6514816901d1 0xbe436a84e30889) (w 0x9240fe86fd0c46 0x21d4439882310e2 0x12fc36686e8916b 0xf6448f8583097f))) (q (q (w 0xc84074458387de 0x21d41ec85928d9b 0x203c3c782c5106e 0x12fa2c9c6cd02d2) (w 0xfbc05e80150e92 0x160a25fc6cd02d2 0x5a405e8015024e 0x24d22c1c5930d9a)) (q (w 0x21c0158bb70e5a 0x1b3407480a901d6 0x1b342c182bd12ce 0xa401189a48b07) (w 0x1b3407586270056 0xd1451248bd8152 0x23f44b48411129a 0x3a40438593097e))))))) (q (q (q (q (q (q (w 0x22f405480eb0056 0x12fa45ec6cd0b06 0x10cc1a28423144a 0xe5c47e8413081e) (w 0xa4043802b117a 0x2a42c9858301d6 0x291a014c6cd01d2 0x2aba075c6cd0056)) (q (w 0x200c103827f177a 0x2c6426789d5035e 0x7f433541af868a 0x3ac0b683c684ff) (w 0x392014c0e90052 0xc7c3ee875104d2 0xa403081c9017a 0x39607480a90d9a))) (q (q (w 0xa440188e30f15 0x2a43f681b3186a 0xe0a072c0e502d2 0x1b2400a81d50696) (w 0x1b341f780bd01ca 0xe8a072c0a90366 0x8c27f8413099e 0x1cb41e38be70152)) (q (w 0x3a407280870056 0x28944bf86fc8047 0x103c1a2891f07b2 0x134c2688591139e) (w 0x1d22075c8fd07de 0x1c443668169016a 0x1b3400a83ef017a 0xe8e1d180a90826)))) (q (q (q (w 0xf6436a80ed1169 0xc7c48f807f0dfa 0x3ac1d184850e0e 0xf1c39680150046) (w 0x2f407280870056 0x5a407480a907de 0x8e366802900c2 0x8e01186cd0c4d)) (q (w 0x30b2014cb610abd 0xae3118a8111b2 0x100a072c0cf092d 0xe0c20b809d159e) (w 0xe403a834f0a4e 0x2ae2074c92913a2 0xfbc3aa40eb8c86 0x262436a825d0882))) (q (q (w 0xef2076c0cf0dfa 0x13f43e6416991a6 0x6fc1a584e30a02 0xb2c072872b11ae) (w 0x1b5454086810efa 0x111c4b443a38dfa 0x1f1442883a28807 0xaa42e343a38b7a)) (q (w 0x1bd406787868553 0x94431b44139066 0x12162d68348882f 0x10ca24bc21117d1) (w 0x133c0ae44bf83a2 0x246048841289fb 0x7c4209c305077d 0xe0c06487868abf))))) (q (q (q (q (w 0xc843e0833b066e 0x34da048c091100e 0x24441943378616 0xcee06488b88123) (w 0xe7c51485ad08bd 0x87c49380f50ac2 0x2b0c14c82fd0eae 0x23140f585950b3a)) (q (w 0x74c2678007000a 0x227453441eb8866 0x133c1a288030fc6 0x1c0f5840f118a) (w 0x7520f5c43303a6 0x2d9a14cc1eb099e 0xadc2ce45618812 0x200a2c1c433099e))) (q (q (w 0xa6421984cf056e 0x2c14c8583081e 0x8242a18424881f 0xa64267831d02d6) (w 0x9ec0d64209881e 0x28a41cf44259006 0x10941048b1901ea 0x10cc0f58299081e)) (q (w 0x3d450641eb899e 0xc6a104c1eb099e 0x271417a83c114ce 0x27642b285b10bce) (w 0x3d451f82091006 0x7ac26789271632 0x2ec2d88bd28413 0x27141b883eb0692)))) (q (q (q (w 0x226c17c8b448533 0xc8427b8abf0a02 0x102418281af056e 0x5c42d88a5f0bce) (w 0xd6c26183491392 0x133c17e829906be 0x28fc2ae82090a86 0x28320d7c1eb0ac6)) (q (w 0x133c2b181af1006 0x28a412b41af83d6 0x6be26781af115a 0x5820f5c51f08ad) (w 0x2d72088c06f0222 0xf844c480c30b3e 0x1e241b2883e8413 0x9540c085c684af))) (q (q (w 0x58445483348533 0x122c607813c856f 0x321401c8272827b 0x1a042668ae70562) (w 0x2aa2139c09111ca 0x26e217ec52911fe 0x174c40b440994fe 0xca441c440f906e)) (q (w 0x93c129830f092a 0x124c2488a96884b 0x90c2d244338122 0x183a249c2170492) (w 0x79c055823f0516 0xb1413a845d1312 0x1d820c9c0910326 0x63c1704187830e)))))) (q (q (q (q (q (w 0x1f944af81e684eb 0x20da294c7d30d2a 0x2d522a1c84b19aa 0x8e40d282a91022) (w 0x24f454080f900f2 0x17fa2c1c0910ea6 0x164e048807700e2 0x24431c803f19ad)) (q (w 0x165418f87d08b2b 0x164c11d82e51056 0x2a2c04b828b17f6 0x22544af82af0556) (w 0x21fc3fc88171662 0x1d444958543107a 0x16562948753127a 0x24a22e9c8b3005d))) (q (q (w 0x181a313c81715fa 0xabc1558cd70516 0x90c313823100da 0x14a4545892b047e) (w 0x205c3fc887f0ea2 0x189e048895f112a 0x183a0ccc19917a1 0x1176048845d0156)) (q (w 0x171c039823104e5 0x9ce06d89291502 0x2440b1891302bd 0x43400d8b048d9b) (w 0x27441c1844f0072 0x2441fc80c31252 0x178451982788deb 0x167c2cb45e18a9e)))) (q (q (q (w 0x332c3f8472d84ba 0x12aa3c3c1a50356 0xd9c29544ab88a2 0x57a295c091096e) (w 0x235a0afc2ad12ae 0x2a4468b42ad9766 0x1f062bf81e68f17 0x2c9c30b822f1a41)) (q (w 0x20ac3e886fd0e96 0x1d2e696857f0f66 0x4a4099813901fe 0x102c09cc4890267) (w 0x60c381888e8817 0x2e1c29e47c590ea 0xf84245859f06fa 0xc14386813907de))) (q (q (w 0x223467d82df0ea6 0x102c41582690266 0x27cc54047e39986 0x201e18f87d115f6) (w 0x201e403840711c5 0x201c19087e3102d 0x27c48047e395f6 0x1c1c419c88d013f)) (q (w 0x201c41581331402 0x229c31141338fc6 0x2443a9893d0c36 0x101c47181328fc7) (w 0x28143e841338272 0x212c37e861710b6 0x4e618f81338266 0xec2403c4c71119))))) (q (q (q (q (w 0x5bc0318b5b0656 0x4ca1d8c09102e2 0x11fc42d41338642 0x4e44158133174a) (w 0x2dfc3b041338816 0x133c01381d48273 0x28044198959110e 0x205c00580070106)) (q (w 0x2232013c0631056 0x9d2205c84b1396 0x2cc41574275858a 0x61a419c2a3058a) (w 0x1a543cb87b3058a 0x61e19088170fa6 0x9d401381990ee9 0x11fc1718797174a))) (q (q (w 0xc8440b87d30d2a 0x2252013c18710b6 0x285452183cd090a 0x9d42cf84cf0eea) (w 0x2e9416285990b3a 0x1cf4340883302da 0x216c3e98a810d2a 0x38c05480a7102e)) (q (w 0x1e5c0058027017a 0x2f3c44a40278266 0x222407880a9088e 0x97443a87750332) (w 0x2e944c481930dda 0x21fc3fc885b08fe 0x205c162813310d2 0x1302053c7970642)))) (q (q (q (w 0x265c2e7834d04be 0x225423f84430a4e 0x2224078885b088e 0x1cf440b87970ff2) (w 0x38e37e86d50fa6 0x21d46838a8908b9 0x1a545ad823f01c6 0x18c04487d31502)) (q (w 0x205c1628187014e 0x24c00580070642 0x21a43cb887f0ff2 0x244013884b0266) (w 0x2260e480e4804f 0x216a013c02712d5 0xb8c0be82c504e6 0x48a053c0270fa2))) (q (q (w 0xce44a2899707de 0x2ec42d8895088e 0x5ec36a877501e2 0x29c415867d0dfa) (w 0x9c3e8813310d2 0x32453d40a78f2e 0x21a418e882b10b6 0x9c3e8817d0266)) (q (w 0x29e3cb80a7102e 0x2ca2071c30500c9 0x67c3ba8797058a 0x5b62d487d08247) (w 0x24620c3c091161d 0x1b441d28441089a 0x32431f829f0db6 0x21a443f83f9168a)))))))) (q (q (q (q (q (q (q (w 0x2443cb882b0fa2 0x12d4013813310b6 0x16a418e80a7027e 0x30720c9c0270fa2) (w 0xf2451480ff016e 0x1b5c42588e51606 0x111c3928acd00d2 0x1dd40bd885b0986)) (q (w 0x29c09988690016 0x9c3e88c6b0f2e 0x30a05bc193102e 0x9c3e88c6b088e) (w 0x21a40538193102e 0x216c05b80bb0266 0x1744134815e814f 0x48c05340b79056))) (q (q (w 0x1f440c9881718d6 0x34f43e840a7804e 0x1f4459789d1004e 0x9c0538d2d0266) (w 0x2c5460c40a790b6 0x13c45544123870a 0x10ca0bdc69712de 0x285439185cf06d2)) (q (w 0x22ec43f889505aa 0x18ec37484bb0c7e 0x64e0c1885b06ca 0x2a462c817b0575) (w 0x64c3aa822712de 0x1a5418e882b1512 0x216c38183650c76 0x21a413d81830f2e)))) (q (q (q (w 0x21d401387d10266 0x2bf446440a9814e 0x9c3e880a710ea 0x1f443d380a9102e) (w 0x22cc0538875004e 0x38c1df417b814e 0x2a440b817b0f2e 0x26da054c0270fa2)) (q (w 0x24422a40e38122 0x64e048860482f7 0x182a001c0910005 0x24430641998122) (w 0x9ee0488ab284eb 0x1aa214fc0911669 0x2444b243658122 0x10ce04886aa8793))) (q (q (w 0x180a221c0910bfd 0x244596444d8122 0x11760488af888ab 0x2fe2242c09117f9) (w 0x24405244bb8122 0x13c60488c86814b 0x335a2cec091171d 0x2444d945ff8122)) (q (w 0x18160488cc68c07 0x12622acc0910ab1 0x24408e44998122 0x182e0488cf0823b) (w 0x2d5208cc0910231 0x24444b460d8122 0x19f60488b5a8c7f 0x12020d0c0910341))))) (q (q (q (q (w 0x24420044818122 0xede04883b68803 0x54234bc09115ed 0x2445e041518122) (w 0x99604882648d53 0x12da2fac0910be9 0x24407444b78122 0x2cc45ef8a808123)) (q (w 0x54c08240e9902e 0x13625a804c820b 0x2d2a25ac57109d5 0x9b45b844eb82a6) (w 0x7bc14282ba8d57 0x1dd20dcc45f0372 0x1f442bf863d11c6 0x18c434141ef81fe))) (q (q (w 0x3cc0f183050432 0x20dc0f887f3051e 0x111421f82f90af2 0x238c1a58a291402) (w 0xa8c1cc83c71146 0x1c74024803507de 0x7bc3a886d10fa6 0xc84202812d103e)) (q (w 0x3ce2028bb7063a 0x5840f7cb910665 0x2a0430b869f0cde 0x18f43b946838dfa) (w 0x3cc24346d78f9e 0x1f22079c3990cae 0x2c9a31ec76d0c7a 0x14c444746db8206)))) (q (q (q (w 0xf641ea881f0c7a 0xaec279815d152a 0xc1414b8bd50536 0x3fc19085e717a6) (w 0x3bc01a8add025a 0x1441e38a4d0846 0x3cc18e84870046 0x14632b80490732)) (q (w 0x11a4198825515d1 0x1332079ca810d3e 0x180212ac0db1976 0x195c0248399000a) (w 0x36c5288160800b 0x9ac158429b8c2e 0x4d4096818889e7 0xf5c0b946018cae))) (q (q (w 0x195c09a812d0c02 0x18061f7848682e7 0x19b426284670b1e 0x3fc5da82690f9e) (w 0x1efc1cc80510f7a 0x119e32b813b026a 0x9743a388a30bd1 0x11c4f28b71060a)) (q (w 0x4ec07f87bf08ce 0x195c0248005026a 0xa6c4e840478732 0x5407f88e30dfa) (w 0x11c0b980510cae 0x4d42028486826b 0x276c59341358732 0x253412a8c6d100a)))))) (q (q (q (q (q (w 0x3fc005848707de 0x11c0b983c70696 0x1440248399002a 0x4d632b813b026a) (w 0xd2c07f860104a9 0x540238173078e 0x195c024839900a2 0xf5c52883468277)) (q (w 0x29942eb881a84ab 0x2e9c09d8255101e 0x1b7427788a31142 0x11c09a866d0a92) (w 0x141e3801502e6 0x195c07f804f0092 0x3492002c39900a2 0x140d980051986))) (q (q (w 0x60c5324047981e 0x13e12381908093 0x2b1a028c4a31761 0x25144c486fd0b0e) (w 0x173209ac2cb019e 0x15da09dc2c71756 0x1f4c311871d09c2 0x6464a3878482e7)) (q (w 0x1e120d9c07904ad 0x6443df425582fa 0x7743a54191903a 0xbb401f82ee83bb) (w 0x2a0c15389d08537 0xb1406380b6854f 0x110c30340b78f2e 0xe661cb8046868f)))) (q (q (q (w 0x1efa233c4cf1585 0xc9c17644e18306 0x2a04495861918ae 0x2e12277c2690ea2) (w 0x2a3c37e426584ca 0x11ec1c14587869e 0x18066c888168baf 0xaf422385010409)) (q (w 0x171c2fc82f91212 0xdac28a42058fa6 0xccc19a880b051e 0x57a28ac6950dd2) (w 0x9a43c482cb018e 0x18da31ec84f1012 0x16e232bc9ef1222 0xe9441c466d862e))) (q (q (w 0x1c9637e86c50776 0x9bc166828b0661 0xb3605f819884df 0x12da350c6a118c1) (w 0xeec00d83670886 0x44408684750772 0x1e9e02082748e97 0xf22070c44d01c1)) (q (w 0x4442ff888f08b6 0x3e23f9c6fd0c2e 0x13743034833818e 0x216e16585f2907f) (w 0x2c9c0fa81fb0c05 0xbbe540861905de 0x1aba444c59d0369 0x3ec3114897889a))))) (q (q (q (q (w 0x21cc04f88229137 0x1dc40ca8870813f 0x13862708822913b 0x1a54197830519bd) (w 0x63c3b248a18fa6 0x228e3c58848831f 0x229e3d181770f7d 0x22a65a483271741)) (q (w 0xc0a45ac2530c0d 0x6044ae42838506 0x223c43948b995d2 0x7bc01c80a4917b) (w 0x19bc3e986950c46 0x183454048c59502 0x184c3a848c98492 0xa9417642c18582))) (q (q (w 0x164c3038a1d03ea 0xb0c15f83270cfa 0x1fca309c66f0656 0x1f4c3748a7b16a6) (w 0xf2432a835891a7 0x169c14689888cab 0x216246cc3650e6e 0x4344e8485988a2)) (q (w 0x6400d827691c3 0xcfe19f838a91eb 0x10601f804108c5 0x21920efc1df1a8d) (w 0x21b247ec7e70122 0xc246a948ff959a 0x244618483329213 0x1102489c4cf12e5)))) (q (q (q (w 0x22ec49586d10276 0x149c44788428277 0x22ee25684428a4f 0x245613483f91041) (w 0x582461c8c310c1 0x185c5928d63181a 0x23fa48cc6fd0dbe 0x1842368c6d10276)) (q (w 0x2cac22e461181b6 0x22cc4458b33069e 0x4cc373445d88a2 0x1e1c22e888e8267) (w 0x282437e86d50d8a 0x36413a445d8ea2 0x1bd459283b701a6 0x1b7c25648ff911e))) (q (q (w 0xa42256c6fd11fe 0x36445d429186ca 0xfe459184b701a6 0x22dc3ea88911002) (w 0x113c22886451712 0x110c3804365806a 0x69c0d2823a896f 0x23fc02c82589177)) (q (w 0x1b7c407880513ba 0x16fc4de81850dfa 0x1bd4461405987f2 0x61402c80db099a) (w 0x16fc30b89bd10aa 0x16600a83f90dfa 0x1d3a004c0090859 0x21b4445897d069e))))))) (q (q (q (q (q (q (w 0x9d437b442d909e 0x1d3411c44cb8996 0x1724441474d8476 0xccc3568c028b93) (w 0x2e6418283170632 0x12844f68c308633 0x201425287f28d5b 0x24845a98825105e)) (q (w 0x17fc295474f8dfa 0x220c40d8891111e 0x14ae37e86170222 0x1c4c26b812310f9) (w 0x230c350882e8fe7 0x1b1430b863911f6 0x732350c0790dfa 0x144c2d08307043a))) (q (q (w 0x1c142198bfb0cb6 0x7413a8443089a 0x7c35e421d8486 0x286c3538199071e) (w 0x208a1c7c23b05d6 0x86c22144338e9e 0x204440a83c9070a 0x144e37e86170222)) (q (w 0x144c46985ff0fe5 0x20e42958491094a 0x4442fd892116a6 0x185c0b0807513a2) (w 0x2ddc39040758dfa 0x1a82289c3050923 0x12401a452b9276 0x126295886110da)))) (q (q (q (w 0x61c295c3e70ec9 0x168602487db104a 0x16842fdc1130c71 0x1a861f389cc8b43) (w 0x1daa2d0c0490b42 0x5f43c6474f87ce 0x1f9c0c3874e8fe7 0x16843f9874f90c6)) (q (w 0x31ac0af40498092 0x23ee06d80348b43 0x2114492c8ff0069 0x207412c806d0fbe) (w 0x24bc1f38842925f 0x54c40e825901ee 0xf643b2492f89be 0x20943ed8187126b))) (q (q (w 0x358c0c28a0e928b 0xd41fc8a5901a6 0x1b7c4de806d00e6 0x1bf42df8a7b04b2) (w 0x14cc4a289478226 0x171a497c049125e 0x6d4600894b85a6 0x9b413183090b3a)) (q (w 0x96430c8aad13ca 0x254c42788491502 0x54c42287df103a 0x24bc4a2894d8092) (w 0x61447f8c4a92a3 0x19c01a885507f2 0x16fc12c89bd00da 0x2534024895109be))))) (q (q (q (q (w 0x24bc4a683d5125e 0x213c20b8808925f 0x7641008480929b 0x17544d680d70612) (w 0x29ec12c86571516 0x213c424880919aa 0x21143ef881d12a6 0x806540868102a6)) (q (w 0xcca02cc4df00b1 0x8f439989518d3e 0x167c1828cdb0b12 0x167433a46ad8d5a) (w 0x34c145827184e2 0x29ec12c8b7113ca 0x20743ef82a3006a 0x244c424815312a6))) (q (q (w 0x2062399c049125e 0x1ccc4048cd511f6 0x2514399c049103a 0x255e26787169227) (w 0x179c18289e50dad 0x44c1ec8bb70b62 0x1ccc4ab81531226 0x25c13846d7925e)) (q (w 0xc8a399ca7b0516 0x61c61e491382a6 0x2542497c8630fce 0x1dac18286f1048e) (w 0x21841ec8b990956 0x24bc42046f190da 0x218236bc0490dae 0x28f2497c86d0956)))) (q (q (q (w 0x1246a4895187aa 0x20aa024c6d702a6 0x86a36bc8230682 0x1ad41c6c1fd071a) (w 0x23fc3038d5301c2 0xb3c16983090cde 0x2c94036807305aa 0x20dc0f88a7b1502)) (q (w 0x1f7c42782491192 0x137c2fd884b108a 0x18e442146b58546 0x1ad608986b512af) (w 0x21844adc4fb0bf1 0x1ad44b5c86912cb 0x109235ac0490e76 0x10cc0f3898904c2))) (q (q (w 0x1714411882b1516 0x1f6c40e882f100a 0x17fc303496d904a 0xc24183803b04a6) (w 0x26c4200825914f6 0x206c44a82691506 0x100608988831002 0x234e4698461111d)) (q (w 0x2de02480b7102d 0x10044bbca650069 0x25b4089863d0092 0x1202200c0490d6a) (w 0x964545806f04a6 0x195c0af830901ae 0x21bc43c887504d2 0x210c40786430fd6)))))) (q (q (q (q (q (w 0x1244b681130802 0x57e024896b0d6a 0x2322200c19f19bd 0x120631c80f902b2) (w 0x20943ed881d1056 0x95a32bc0490c7b 0x44c12bc6fd0c2e 0x2ea32bc6570bf6)) (q (w 0x241c3b5819f029a 0x4142f485e70a9e 0x21a43f28639060a 0x1f4c38e8a810d3e) (w 0x57c0a6c6571082 0x1b4492415f8092 0x20940c387648caf 0x24dc41b46b58fb6))) (q (q (w 0x25ae024882b124b 0xecc26f865704b1 0x220c40088790caf 0x1fe443f865692db) (w 0x6a46a9497d90ea 0xc2442a8b7103fa 0x1f941248947059e 0x1a7c33789bd11de)) (q (w 0xecc26f8a810b7e 0x25f44a3c1130546 0x25ac0af804912da 0x256e4ad886892db) (w 0x25b64b688610092 0x54c12c83d715f5 0x1de420087b692fb 0x19c182830b12ff)))) (q (q (q (w 0x2a0412c869f0fca 0x25ac4b6897d128e 0x1bb24a3c04902be 0x10043c6876b05aa) (w 0x1f94182830b0f52 0x21a44368a810d3e 0x25ac4b689470ddb 0x2de05b89478092)) (q (w 0x1624b5c88f1045 0x1664a3815f0766 0x21824b6c64512d5 0x1644d2c86d12ee) (w 0x9a44b385a080b3 0x1686417881b0226 0x2dc2d08c731009 0xebc3d045a1928e))) (q (q (w 0x239418580351776 0x16841eb8a8101e6 0x1644a3815f016e 0x21a4639880c80b3) (w 0x1244a3805910da 0x16402485a880b3 0x13241f9849e816f 0x110c13a86e10dee)) (q (w 0x57e0a98b0081e7 0xd9c00d844b0ca9 0xfa41c180c302ca 0x120c1d28a8111ca) (w 0x29641fc86fd0dbe 0x240402180f28037 0x55c06c80d3046e 0xe940af82490036))))) (q (q (q (q (w 0x26f42418855030a 0x16fc52c866f0dbe 0x5dc0c18a810dfa 0x2dc3c2811307f2) (w 0x137c02c842b02fa 0x6e02c817d0f1a 0x1242e886391095 0x2de28a857a80b3)) (q (w 0x3ce42785fb105d 0x20e447286c50e95 0x18e454086fd0bf2 0x17ec41287db1046) (w 0x1a9c1c6859c82af 0xb4c18481b51972 0x7c4124806d059e 0x2a04592866f106e))) (q (q (w 0x1f7c40e884304b2 0x137c0798157108a 0x1092079c9650546 0x2a2c0f389890516) (w 0x20bc3ed88250866 0x55e2e28823100a 0x29ec4bb88fb1035 0xc2418388b482cb)) (q (w 0x203c0f385c70bfe 0x5943f5886f0c86 0x55c12c8a7b00de 0x3cc2a1805901e6) (w 0x1664d2804900b2 0x16602c80490299 0x15e40f9854f124d 0x23bc18483071aa6)))) (q (q (q (w 0x266449e86950fca 0xa8c26f86410c76 0x30ac3bc406f8492 0xc1418587b70802) (w 0x1a1c62d82f081e7 0x3cc0a6c7e50d2a 0x1e5a079c1131122 0xf1c01a834b0e46)) (q (w 0x2a94373839b0096 0x12e43a80a9099e 0x2dc44f287330e1d 0x1fe42e8804b111a) (w 0x12e15184df1056 0x55e41783411045 0x110c59287130425 0x200443c85791aa6))) (q (q (w 0x20dc14782491106 0x2a0433781f10612 0xd1a0b2c7d30e3a 0xb4c53287eb10de) (w 0x1b401a80d302ca 0x29ec147830900e6 0x55c41b81f104b2 0x12402582a309be)) (q (w 0x20aa025c0590036 0x12c492815792fa 0x22220b2c04900b2 0xe363388b710fea) (w 0xe9626c84db0aed 0x1c7401a80d3071a 0x29ec16782d30612 0x7c412486830fa6))))))))) (q (q (q (q (q (q (q (q (w 0x59408980f3106e 0x12402581af02ae 0x12e02c82a30036 0x92402cc1fd1aa5) (w 0x1f941848307106e 0x3ce540869f0cde 0x12c4ad415790ce 0x1bb443041658092)) (q (w 0x124025882102ca 0x203c4b1888e8097 0xfce639882a82cb 0x20f402580490c4d) (w 0x18943d0404b8096 0x95402544838292 0x2c6407a8ab684ab 0x8dc0df81f30196))) (q (q (w 0x1e4540866f0472 0x133c21a88750492 0x32e0c18153035e 0x32c3a283b50e61) (w 0x10ac02482550226 0x1e34025801b02a6 0xf8a065c04b02fa 0x6bc51e40f58f6a)) (q (w 0x956025801b02a6 0xc1c000850f05f1 0x2dc44f288930612 0x21bc257824903fa) (w 0x13845c988751186 0x6c0a9804909be 0x954151804b0306 0x41eb89cc8003)))) (q (q (q (w 0x180a000c0cb0096 0x21dc03681c10612 0x1a7c3408c850032 0x190c55e8a811312) (w 0x138443a88c310de 0x18406d818302a6 0x3d44e640cb8856 0x12c00082550196)) (q (w 0xd8a000c0490036 0x20743b2863900d2 0xe3a00dc6fd0d8a 0x1b14087810b043a) (w 0x19bc45d89290dfa 0x18e411f82431502 0x1de43b784a50e4a 0x1a0c123876d0ece))) (q (q (w 0x1ba44de801b01ee 0x137c0a987d30b7e 0x15c4000853308de 0x277c21184888037) (w 0x8f452d8a550692 0x18e407f8cfd0c1a 0x54c41287db103a 0x8bc59340499502)) (q (w 0x122423480ff02c2 0x277c2f48423060a 0x296c2ae83e50692 0x6c0248a8111ca) (w 0x664331401b8002 0x12e00d873a8093 0x1f4c034c71d016d 0x225440084df0612))))) (q (q (q (q (w 0xa7c08182fa816f 0xdac20d83a90ab2 0x24842bd8b331016 0x1a6c34e86871332) (w 0x2dc3f287fb0d2a 0x2254441853308de 0x1f1205bc8950492 0x405b83410036)) (q (w 0x223a025c04b0036 0x1202025c04b1a1e 0x2de43a886f0fd6 0x6c02580cb9086) (w 0x12e1fa80008037 0x1b1c57642558036 0x924475860d06fa 0x1e44418801112a))) (q (q (w 0x95400d84cf12ee 0x1a54488806886c7 0xd8c12a80b680d3 0x213c46085c6816f) (w 0x2dc025884b0492 0x1274000401b8036 0x18c217404b8036 0x122c5a68d22816f)) (q (w 0x232459e80630f6e 0x220c00283970492 0x21e444a882f1002 0x956025801b0002) (w 0x4cc24580b71699 0x11441a08005072e 0x6c0258255006a 0x4a43f640b78002)))) (q (q (q (w 0xc2c2458b4d0f56 0x21d446481f100c6 0x2dc41187eb10de 0x6c00283970096) (w 0x36c09d404b8002 0x6c02584fc816f 0x342407c401b8002 0x121a025c035109e)) (q (w 0x3e209dca4d073a 0x95640e815318ee 0x1e437e86c50775 0x1e2416a833a86c7) (w 0x23b41f38767048e 0x4ec1be836302a6 0x6c00080350096 0x4ee31c82568097))) (q (q (w 0x32412bc2490f2d 0xd403c80f90d06 0x275a19dc2550096 0x7c43b383050802) (w 0x21143ef884b030e 0x6c02582550676 0x36c16388188097 0x402583f484ab)) (q (w 0x315405d8bac8677 0xde422f80a307d6 0x133c53a8a3f052a 0x400d833b06c7) (w 0x119a19dc04b02a6 0x2b64b88405015a 0x29d41a483790529 0xcec1b5c0ad099e)))))) (q (q (q (q (q (w 0x6e2025c0010096 0x236c0118cc307aa 0xe5c02381d3178a 0x171406d82448047) (w 0x18c01182b7075e 0xf5450083c714d2 0xf3c1eb835f01fe 0xd4023848b027a)) (q (w 0x6c0258397000a 0x28f400dc1530002 0x92433c404782a6 0x295c1be80790a9e) (w 0x130c0b6873101de 0x11c0a986a102e2 0x1d92025c0010036 0xf5c07f80db048a))) (q (q (w 0xe5c011848b00c2 0x11c0c0842b0096 0x3212011c0010036 0xe0c495834b1846) (w 0x18426788b90ea2 0x119c1f7842b1526 0x207c1fd86a106c6 0x40a9801b008e)) (q (w 0xd8c05683e30046 0x54c00d80470d42 0x28a200dc0230002 0x8c00d88db080a) (w 0x2a6200dc001008e 0xdc4f48443107e 0x74c0d68243047e 0x36415d8469030a)))) (q (q (q (w 0xc144d180bd01a6 0x13ac143829d138a 0xd45e985e70ea2 0xfbc00084070846) (w 0x452d8a6313ee 0x19b400740238036 0x3c1a289f6801f 0x29e426a8a5b0942)) (q (w 0x400d802309aa 0x1edc1348336801f 0xfda011c82f1036 0x27dc21185e7060a) (w 0x40078a5b14c6 0xc2c0a640478036 0x8da025c82f0206 0x1e41248069118e))) (q (q (w 0x20bc43c889518b6 0x186a056c801109e 0x92443f888d043a 0x22ec392810f0216) (w 0x18e407c84a50d06 0x2a0433784df00f2 0x212a09ec7d30dd2 0x4f609e814d8682)) (q (w 0x21d40d6c9791191 0x1b5c09e87eb10de 0x6c26f8153015a 0x136c13c4047808e) (w 0x28f4023413d89b2 0xf643bc404782a6 0x200444186970373 0x19740e641d39502))))) (q (q (q (q (w 0x11a4039859d09e2 0x19643f1421d8d06 0x7f416982cf043a 0xd453281d2843b) (w 0x1a5c6254245808e 0x2a04122886f0fd6 0x316c4844245808e 0xa3c4418801105e)) (q (w 0xade122873a853b 0x21cc3f5886f00b1 0xa7415b830914ca 0x20dc12481f1051e) (w 0x137c1518aa50266 0x19bc01a8001000a 0x135402382451502 0xd6422242458036))) (q (q (w 0x1b4c35983ef089e 0x6407f84bb0912 0x36c30884cd15ce 0x185c40088791036) (w 0x1d4449586fd0daa 0x114405b8164853b 0x9a455c40b78ea2 0xa7405b880f0c86)) (q (w 0x1d44495824512da 0xecc00084df006a 0x101c5db4047808e 0x11a05bc1290912) (w 0x14fa023c153147a 0x3fc3848c5b16a2 0x224426286390b7e 0x6c0a98b93109e)))) (q (q (q (w 0x12843db41298002 0x18e456481031806 0x2e4c023812914f2 0x2b4427882f02a6) (w 0x6c0a98b9309be 0x14043a48280815b 0x1edc1fd86ef178a 0x140e988950096)) (q (w 0x2e4c0238001015a 0x12e00d887902a6 0x40c18582a70b01 0x3e2056c7d30d2a) (w 0x54c5c9803501b6 0x40e427804b1036 0x18a2094c0ad1035 0x1acc365844f06b2))) (q (q (w 0x3fc08584bb0da6 0x1bbc06d84cd0026 0x185c36a83fb006a 0x1409487b70dfa) (w 0x12c40d81030766 0x20045c9882f10f2 0x11c23784df02a6 0x12e4bb80478002)) (q (w 0x1e3a081c9d713c9 0x11c01a804b1076 0x1fac0a981ac808f 0x28f4023404b90de) (w 0x3fc051404782a6 0x165a094c3e507be 0x34fc3fc4165898a 0x95401a41ad834a))))))) (q (q (q (q (q (q (w 0x213c240889483a7 0x3da122c8831002 0x54c0b184eb0176 0x23ba12ac6fd0c2e) (w 0x228c422884b043a 0x10c421b81850f16 0x111c12a80d301b2 0x1f4c34a804709be)) (q (w 0x2a0433787511346 0x87600d863d048a 0x2fea12ac0f90f11 0x5840f788bb0c0a) (w 0x6ce0ac81b283df 0xb3c12a80d903de 0x20ec10e85c9005e 0x1cf434a82a3006a))) (q (q (w 0x19bc37e86170fa6 0x3c31e82451502 0x6c38d8a2c801f 0x3e000800f008e) (w 0x95412b81b30d05 0x91431e86171076 0x3e00780350dfa 0x6ce25c84271791)) (q (w 0x245c077812d1315 0x40a9881f0986 0x3c0b880470036 0x5c451a8a3081df) (w 0x11c00780ef0e36 0xf54007c01b0002 0x153c49640ef808e 0x7c4182812d8bd2)))) (q (q (q (w 0x3bc09987d30e3a 0x13545528001000a 0x6ca077c00f0036 0x11c00d80ef02e2) (w 0x6c2b740018002 0xc8c000800f008e 0x29ac411400182a6 0x40a007c821103a)) (q (w 0x319c6b140478c72 0xd8440240ef90c2 0x2122081c82f1046 0x1bf430b88670cf6) (w 0x9561b2888e843b 0x1bf436f861702a6 0xa063a889a310aa 0x87414088c301dd))) (q (q (w 0x25cc01a86fd0dbe 0x3be081800109a6 0x1c5a10ec30b0db5 0xa9e000829d89a6) (w 0x54c4248145008d 0x22445ca8bfa808f 0x7c1b084431106 0x1a0c245837d0d7a)) (q (w 0x1e407f810f0216 0x1bf436280f90c72 0x5163a889a3030a 0x7f426389e71709) (w 0x268c0a28849108e 0x51653183ef0ea2 0x2e5430d81cb03dd 0x21cc437887112f2))))) (q (q (q (q (w 0x54c53183ef028a 0x1bf430b87d30d2a 0xa9c0818a810cde 0x51600080ef14b6) (w 0x2e1416982eb0341 0x178c182854f094e 0x9b4131859f0bce 0x298c1f7858f0b12)) (q (w 0x206c3eb88150c66 0x514409880f1022 0xa9c3a889a30206 0x3be00080ef14b6) (w 0x20bc081c7fd082d 0x15a15bc0ef028b 0xadc4ef80578b3e 0x134c4ec897303e6))) (q (q (w 0x234a15bc0ef0002 0x275c0d387a90f5a 0x8c4f785d5015a 0xa8c082800f0626) (w 0x1bf436f87d30d2a 0x1a42007ca810c32 0x29b40e28989041e 0x28ec2198a8b0c6e)) (q (w 0x20bc41485c5104e 0x208441287db103a 0x28243e986950546 0x42df87090ea2) (w 0x1d2007c00f027e 0x80442040238226 0x219c03c827e80eb 0x285c151802310ca)))) (q (q (q (w 0x185c151800f00ea 0x54c2df87090dfa 0x126425e400f8002 0x162a011c30d0c1e) (w 0x8c18785a30516 0x18dc25281c5042a 0x208c4138a3b1516 0x20943ed881d105e)) (q (w 0x28243e986e90d2a 0x222a03ac7511346 0x79c31b8729098e 0x16342cf85e7060a) (w 0x1a5453183ef0b1e 0x9a43a889a30fa6 0xadc0078a5b00ea 0x3e2b8800101de))) (q (q (w 0x86c31f4075928a 0x96400b84630a72 0x1b7c12a40ad94f6 0x54c44186fd0c2e) (w 0x416153836101df 0x21cc1ec8c2b0ed9 0x11c42e0420190c2 0xd2c6308c4f09ce)) (q (w 0x1c24056837d078e 0x16fc5928a091346 0x18cc0c680630ea2 0x414409880d102a) (w 0x40a9820101de 0x1d4153800f0ae2 0xa9c0e980ee815b 0x21ca077c075015a)))))) (q (q (q (q (q (w 0x2b407788c3176a 0x118a056c075054e 0x2ad2077c89118b6 0x1c0435b834b067e) (w 0xf42218193078e 0x58406c80d300c6 0xdf401a8b0913a2 0x220c23783b30ae2)) (q (w 0x282437e86171002 0x224426380ef0ea2 0x2b44bb80011116 0x2132007c00f054e) (w 0x294c3c740ef81fe 0x3bc37e8617006a 0x1d442df89a30e12 0x2b400786c110e6))) (q (q (w 0x3e00082a700ea 0x18dc59f85a30849 0x1d640285c51516 0x1f4c34a873d096a) (w 0x20bc411882b1042 0x3c00088250fb6 0x4161a085d0815b 0x91408286390299)) (q (w 0xa8c2ca4105801e 0x41450b8842829b 0x41637e861702a6 0xd40c6c0d31231) (w 0x22dc0898259002e 0x185c0a9880110da 0x11e20e9c3b30dfa 0x20dc47c83070612)))) (q (q (q (w 0x203440b8b250a52 0x1c7440988110fae 0x181a100c0010fa6 0x956089860510c6) (w 0x76412a823102c1 0xc1c18481a5003a 0xb1c31b890b1032 0xd8410082691516)) (q (w 0x185c3e9869503a6 0x74e3a8892b0dfa 0x1c740f889fb11f1 0x21c443a82018fa6) (w 0x408281d310f2 0x2b60568533001e 0x416269815d0489 0x1c7422d846104f5))) (q (q (w 0x212c22e803483a7 0xd0400087d30dd2 0x2b4082846f0a66 0x134c0ae8001001e) (w 0x161a12ac001015a 0xfbc1be838302b2 0xd3c07f84890916 0x95400780ca84f7)) (q (w 0x15142a7857484ff 0x140c38e827f072e 0x95443888750fa6 0x3c00084d3020a) (w 0x41614080ad815a 0x20bc41580751041 0x1cf434a88250fb6 0x9b405240758fa6))))) (q (q (q (q (w 0x2ab40368553060e 0x9645cb88f903e2 0x21bc43c887110ea 0x41443088731046) (w 0x1d4450487d30e3a 0x3c0568a810c32 0x22cc44741058002 0x91600782450682)) (q (w 0x1b41198af508c5 0x2e5c0f882cf05a6 0x28ec3d888c911f2 0x20bc414882b104e) (w 0x1f4c38e88250fb6 0x95600087511412 0x1b41838a2f15e9 0x7c441b84630a76))) (q (q (w 0x225462d88c9098e 0x220c400888b1122 0x169213fc7511412 0x2e5417d84931296) (w 0x121c24583ef01fe 0x118c29d837d074e 0x221c4468cfb098e 0x1c2454086190ff2)) (q (w 0x1fc402c42818b7e 0x26c202cc88510f6 0x1814221821304da 0x136c30786070e32) (w 0x16428188f9113e 0x1a0c41682d300da 0x92441b83070612 0x95413f828103e2)))) (q (q (q (w 0x1c74151811f0026 0x19bc3a88a090fa6 0x42df87091502 0xd5a08fc3b308de) (w 0x8412782931292 0x18dc5328b3f08c2 0x23445cb81c51516 0x28ec40285c512d6)) (q (w 0x20bc414882b104e 0x1cf434a88250fb6 0x863a88a090fa6 0xfbc24383911529) (w 0x9a42c5858f0b3e 0x222c448881b098e 0x204a0e2c7511346 0x2bd212ac88718e6))) (q (q (w 0x70c231830700da 0x844bb81c484ff 0x2b412283b3023e 0x860828001001e) (w 0x23e40fe827f03e1 0x12c1d987d30e3a 0x21d40778b9702c2 0x208c3f5887910e2)) (q (w 0x11bc01086c110e6 0x28244d18709020a 0x1bf43a885bf0c2e 0x3e000800f015a) (w 0x98c010c0a50fc5 0x279416f810f0216 0x2244400888318b6 0x11241dd884e8097)))))))) (q (q (q (q (q (q (w 0x1b143db80bb07aa 0x2ee41be86fd043a 0x276452d854503e6 0x118a056c4d30aba) (w 0x3384172853b0c5e 0xc2430787190e72 0x4163a889a3060e 0x47e0fc82170a75)) (q (w 0x28bc08284690096 0x131c2b888011106 0x1d44504888b1122 0x142025c82f015a) (w 0x171c08281e103b2 0x12c0e2c4c703ce 0x2b444885bf0e12 0x2004441800f0ae2))) (q (q (w 0x12e41780011116 0xc942f4854f0af1 0x1f4c38e81f1060a 0x1d84182897e815b) (w 0x20bc05681e70532 0x662056c7d30d2a 0x5842318017007a 0x9b417382e513a2)) (q (w 0x183c0da873919c2 0x1bf430b83070612 0x22520ecc7511346 0x12e007804b015a) (w 0xf540a981910069 0x79a056c6fd0c2e 0x2b400741f9926e 0x1e41ea8788815b)))) (q (q (q (w 0x3c16a83250d06 0x131c0fe8668842f 0x1dcc3b8875f0ede 0x171c123824307ce) (w 0x3c1838309042e 0x1c2415385710096 0x2b605680010b7e 0x11a416a83e70ab5)) (q (w 0x12c00780ad03ce 0x140c192857a815b 0xb543cb8793042f 0x916477857e843b) (w 0xbc22380bb1401 0x171c3e98695048a 0x8763e9871d043a 0x79c23482d504ad))) (q (q (w 0x4056804b043a 0x67c02f400f801e 0x25c13181a08097 0xba02fc9d11506) (w 0x2b6417893719e6 0xc142f484770bcd 0x313a0d0c1f9033f 0x7e6089886d09f6)) (q (w 0x230c3a7820110d1 0x44c436886503f2 0x1de20fcc001015a 0x200444181870452) (w 0xc1c18488c4843b 0x316c0f88249048b 0x2b0442783971106 0x1bf4362837d0216))))) (q (q (q (q (w 0xf8c0c3877884ff 0x87444a827f10f2 0x2c242448405006a 0x3fc44188011116) (w 0x9fe5db8842843b 0x1d643c8877f030d 0x320c13f83e7030f 0xdf43c986fd0d8a)) (q (w 0x101401a83390916 0x44bb848907de 0x1bf436a80ff001e 0x3c0fc80ad043a) (w 0x25dc10e427f8002 0x400781f9015a 0x9240fe82448503 0x210c1cb887303e2))) (q (q (w 0x21d4438886f04f6 0x91607f848b0216 0x412283e3030d 0x3c01a8339080a) (w 0x1b5407f848907de 0x2b410e82810dfa 0x9fc000800f03f2 0x2e449a8cfc815b)) (q (w 0x1bf430b816102a6 0x1c740d08826830f 0x61c41587d30e7a 0x61e00080ad105e) (w 0x68630787390a59 0x2b401a8d0913a1 0x8761ec875883f3 0x274430b80c90172)))) (q (q (q (w 0x4ee09d80350dfa 0x1f944778217108d 0x1a540a9897b0c72 0x2ac40b087d30e3a) (w 0x9ee223802e848b 0x2d0c0f8819f0f25 0x3243e9873d0e3a 0x274437e8617006a)) (q (w 0xe3426d88f8833f 0xc1c18482d300b2 0x9fe0f888370492 0x7e409d8001033d) (w 0x259c241419f815a 0x279433a813083f3 0x2244098c59d16e2 0x9143cd42819002))) (q (q (w 0x4ec01a89d10192 0x28a4298843e848b 0x121c1a5858507de 0x1bf436a8397139e) (w 0xa02149c03500c6 0x4c444642818546 0xa4c140827f0ff2 0x58401a80d3048a)) (q (w 0x274438e86170cde 0x4ec3e986fd1502 0x3c00081870546 0x17ca007c19f015a) (w 0x2a4c4e84131888e 0x3182007c0ad001e 0x2b63e985f903a6 0x21b209dc93b001d)))))) (q (q (q (w 0x130a083c88b020e 0x54c6514187888e 0x6000800f033f 0x15ea0afc15f001d) (w 0x130c22385f30656 0x5b40e9c50302e2 0x1a843e9871d02a6 0x3c09d800102be)) (q (w 0x2e042c88a748003 0x944234400f9556 0x146409dc511047a 0x1574332415f8002) (w 0x135428c8294848b 0x57e000815f04a3 0x1be42f183771a01 0x57c28c85ab1302))) (q (w 0x1c524427f8002 0x1d5445582d903da 0x108428c85d914c2 0x9fc11485ad134e) (w 0x2bfa003c00102be 0x22ec30641ed857a 0x2298cde 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(1,1805962143481282566),(2,14698537099),(3,596756922666759280339043221535),(4,69823804938906642385535142),(6,98967590600843),(7,129207314784370),(8,657604719695413264),(10,1491030),(13,1117021915707818015),(16,145657968880994446161649843402404968677386),(17,58488060295678794111627699401722691613),(18,1040455772562309263),(19,131952066846832),(20,132506923581645),(21,8486430115494854262826),(22,1044962122311057576),(23,66526359519264),(24,102265050841121),(25,16175161525),(26,1523798),(32,58830448975883),(34,119309226369078),(35,579418204928159521902023671839),(36,1346594981489491974),(37,8855491121401065349265),(38,6510305313),(39,166031557738513),(40,517972787999858726),(41,113263322300587),(42,1121528813870399654),(43,9039890947661952901162),(44,50183103494211076549645555246727299116),(45,136905372663886),(46,8264983605023549251617),(47,19109822904841900322993826641530314778),(48,12214255649),(50,270246216292581401),(52,8356649896469834682718156923093024),(55,47690821287024325795433372722959499296),(58,41210936217155579852372203733181218848),(62,716158662482206859),(63,15032655896),(64,136903090692231),(68,11437526317885521584153),(69,123709554942109),(70,1121528814205984944),(71,136904298897592),(72,2312449737668424247267662166745110),(79,8634085135073625374734),(80,9150287688078612226075),(81,986400482003206258),(82,31133529438102815655477258),(83,131956496031856),(84,1080944732324888602),(85,2751725593),(86,36574175484941382955311136),(87,950359589014364275),(88,16174653495),(89,1121520564311392370),(90,1121525514999611506),(91,1085487920612352147),(92,1288047087694594065),(93,123709554925713),(96,91282533493061179851276302),(97,517963990832963606),(101,8855446074953256140831),(102,1035883995898241072),(112,212942008510136900825406062598),(113,32342455257716895141478406),(114,11437526309087280939033),(116,8855473083357954768918),(117,6288161063098064325695458599387167),(118,75259838525024071626186777),(119,916185044938048404438043287579),(120,136904298438801),(121,279806791407756816896328220704),(122,1080992568530051186),(123,113260302041103),(124,43432857034774),(125,1035951071812124711),(126,12617969311018801094687),(129,1085496710933176352),(130,492748808054210104164257477494990757494818),(131,6937198172229634782358807857717270),(136,10551947481160811274251),(140,143611321533501596293037899782),(142,222846737750257574251306500102),(143,13355924648405873598509),(144,9187564043223227007144),(145,901329760518984575620118863948),(147,3758358545),(148,1085487916451250203),(149,131951059501088),(150,24697602161),(151,1013430325232271517),(152,977347647177023544),(153,1080984316354281584),(154,4464630028179209642009),(155,9187532506481231732850),(156,34758794281953104350126102),(157,132506923630624),(158,202317723639905),(161,819741995747762190),(162,74962293205198707741876256),(163,9150404802557564420126),(164,123707273224246),(166,9150666050928168591392),(167,1062978719843827884),(168,435578046205519662110949182453532078579718),(171,38884340721807665523239063332728356896),(173,123709756268701),(174,1058470171944542394),(175,72846303955387247126380575),(176,1288047087694594062),(177,1288047087694561294),(178,134152364900451),(179,126458870415393),(180,6774572423133787505700802631188494),(181,1058470170803519626),(182,131951999451169),(185,4169450606049607680042),(186,708163969013848120573620240416),(188,436899193714614286),(189,14942407690241203429452),(191,4169401059855831392281),(194,203417369329699),(195,15100805209),(196,123155906789409),(197,15772434605),(198,1282437144757820672137991676139454007936737286),(199,837748699420696601),(200,10552465453950287142970),(201,1787947744971800582),(204,1823976541990764550),(206,1121528812863611038),(207,126450682568735),(208,62476170255734852596577957397422997538),(209,80273610948643),(214,166042362265635),(215,1058472921126355058),(216,98416089710726),(217,1053966022560972915),(218,14905419600110310195234),(220,1117025212631547920),(222,194621209362531),(226,492748808054210104164368166965532556541984),(230,10847144912192706764806),(233,13577817014694425976865),(234,1040455772025569414),(236,163354645944955315847611964280853858877471),(238,1080966175754780784),(239,166030081343529),(242,827016490278240978391219650574),(243,4026990624),(245,9187518998982025461928),(246,131953811652640),(247,53175245827228865514298202925385760774),(248,7583793184),(252,9150598470535613956128),(256,66528037625888),(257,10994736881380184383498),(258,5829680087379646611486),(259,1058470170803527819),(260,616528899539132577154924429334),(261,128654404575370),(265,1639370192847331371),(267,13577348635934461501497),(269,409868250168680467),(270,132505042878480),(271,1058470170803470504),(272,4464621029226963460152),(273,96722330548270654896406560),(274,136349911810081),(275,16711524466),(276,15975330754185635553294),(277,132506990682226),(290,136905372819601),(293,4169428079254035685393),(294,9187564043776405733558),(296,9187564044875917279347),(298,8855473083358559125536),(299,16106528792),(300,409860003831472142),(301,101716705247376),(306,284758551601791832739608313890),(311,792374110107909430037184716818),(312,282266651374322586111426314255),(313,34457595853725325345423391),(314,1841990940500246534),(315,517972787932479526),(316,1657386792527921249),(317,119305132245024),(318,842271545871089778),(321,465521978768795551508016021619),(322,837768498751094899),(328,289708195437664667596891717671),(333,1414163272303001611),(334,1085496718249115763),(335,30226576990133590396829724),(340,247724370401951767),(342,8523287566047618203704),(345,136904634540239),(346,1414189110893436978),(348,15033884705),(352,164715609238867092016240209018022726516770),(356,1396182408629731369),(358,122404993754203550075928582),(366,9187577554571999215784),(367,58827899101234),(368,175925618802705),(375,30225359365397191783038982),(380,7584153648),(382,9187532514177813127282),(391,247606446115881701997610811420),(396,792356587435848599388837314592),(406,927789357228875799),(407,175925887434800),(408,175925887434784),(409,175925887369248),(410,175925618933792),(414,32040297801453765893636102),(416,66528037576736),(419,247603725516224686323537100806),(424,166033839407118),(427,12027664488512367419398),(430,1116994968142667834),(432,12281913441),(437,71032915284523098402373746),(438,10670751777),(439,103915124400186),(441,487304290122605574901487157185215698616354),(442,127008761258150),(445,1121528264047124661),(451,777501306705948881646967545906),(453,12175256455500821782538),(457,8670987641972487307402),(460,129207314800774),(465,86869539217438),(466,202317723639856),(470,927827290380050463),(472,39555389699240286043962857525161479241204752457746),(475,15052993577442018517068),(476,183623744045126),(477,183623744045070),(478,183623744012302),(479,16711647346),(481,1010270902122921203043815292947),(482,123155973406774),(484,1747451636638908488),(489,26599578134303431016497166),(496,63779392602162),(497,15101231249),(500,1288072926217846806),(502,810742502202261534),(504,465522895143708307142464802077541291606022),(505,8855274891435621933088),(513,16711041113),(516,1121520566660702322),(517,100954161428932486692036622),(518,136905372819570),(519,72543814137925737057239072),(520,116562393710707),(521,16711041085),(522,15033180193),(523,11807001703885046210592),(533,704545),(534,479174403896440057110419891295303877984343),(538,1008919576832491553),(540,1058473471284396146),(542,111834161457776018038775858),(543,1540279456911474758),(544,1540279456911474710),(545,1751918947952836614),(550,1769933346462318598),(554,123624987836459926845317138),(555,1121523865061081256),(561,58830449360938),(564,4026925088),(566,11437233557518913028111),(574,1558296054712647754),(575,1080963973643952151),(576,4169414564054086975519),(578,14942272545964605792262),(582,747790745615525802462866235440),(583,120410617364555),(584,132504574460018),(585,490934144315301922),(587,2150183024433192946639856491315210),(589,136904298848289),(590,132506923524303),(592,16174653597),(593,359),(596,132506386399347),(597,1585333595798167584),(598,1282438506718238419706582565438009349387845663),(600,12215107607),(601,4243233078744013463607),(603,1625818158386462726),(604,132506252435616),(607,8671010155020405497970),(608,277330306866150144393750085666),(612,194620672491619),(613,34458297014635613919461382),(615,129208120270962),(616,15705358563),(617,15436898419),(618,15705333875),(626,102262702350425),(631,4243016879570600337430),(632,50180385232885341968700090921890496518),(633,11437499269896189689875),(636,32438814507037),(638,8671010166567828144242),(645,4126125166018348756271647798104106132606124066),(648,132506923630768),(649,132504573853757),(651,13282196226605859799080),(657,132506923581613),(659,67707446420896748088328214),(660,1117024661197520928),(661,1085491217737138192),(662,113652751966364216383176756),(663,4125801216374089959042716460785138797541392418),(673,9150666037732418633760),(677,1062978719843696715),(682,15101263905),(683,57181517660198),(685,9664077848),(687,136896848994336),(688,1121520566324584562),(691,1103513865739141293),(695,128657961640050),(698,202317723697256),(699,1657386792527921200),(700,202317723697200),(701,202317723664432),(702,14563418144),(705,819698566112215071),(707,463918595677175822),(713,1751943688038268943),(714,9150666050928169631776),(716,134154512908402),(717,1099002567986659442),(718,1823976542863245327),(722,33853944681719847509622818),(723,1675403390463148084),(725,16712114290),(727,9187564043223428407410),(728,16443416690),(729,12147990642),(732,132504574460085),(733,74962256307208068395270259),(735,416),(738,1116994974383554617),(739,3758489632),(740,206724829847640),(741,123157517303904),(742,1693419988130136120),(743,1693419987324829752),(744,8855419042361449373723),(745,74962256262135233917681696),(746,517946396431958042),(747,3357699275819103510550),(752,111230362950551619314262113),(757,120410080534685),(759,1008926173902356513),(760,12765664863547799822410),(761,544997684231733304),(762,52174227224088951577941800193437548550),(763,127243907139973097386860582),(764,62128917250080),(765,409871000759697439),(766,573055446647536724749984978595671617896482),(767,14351814606019314769930),(768,8855274924974552252467),(769,247605841542286926641138581510),(771,14315123789751604543522),(772,2312442300355490579888528234397714),(773,14942272559708702466054),(774,130869909538289826031460366),(775,15089887040847405711394),(777,71950834196086004564417656595941695506),(778,66528037625904),(779,3514655),(780,3547451),(781,1360145915297710094),(782,1121528814138654798),(783,3186959),(785,3221569574),(787,9150666024533581103135),(789,3186967),(790,8671010166567827783815),(792,136905036890226),(793,8634112154473641828406),(795,1441218405239021600),(796,43432857034778),(797,3383583),(798,8855364999162297057311),(801,1117015865104793657),(802,1117015865373171770),(805,3318049),(806,14499591230488700059682),(807,14647165183078376472610),(808,14794739135668052885538),(809,3187043),(811,314455304582151017653340428168087105437727),(815,11031603344631304355874),(819,1121524415823708348),(821,56628540162062),(823,3547439),(827,126450682765367),(829,10551947481162623221791),(830,1072086299343593208859802615822),(831,4026990640),(832,3547447),(833,265738768441663502),(836,1441218404903288849),(837,1396182411850997810),(838,120410818969754),(839,13355951674954057474093),(841,80273610948709),(843,15975330746489054158865),(847,3547457),(849,123708548309149),(850,3318087),(852,143617366974359995321851920390),(853,517972784979329043),(854,2732169358238705933425692238418129832624406560),(856,1121523864255914168),(858,837748699420688415),(860,711649014735487006),(861,13355929156955451023419),(862,1504245711217672223),(863,13577884589029197217822),(864,8634112177563386011744),(865,3481935),(866,3514703),(868,1035908187906162790),(870,122414291183437625738649622),(871,134156191031499),(872,1042420474522404676952757035030),(874,3514711),(876,29319808829438023770046493),(878,15772262570),(879,3514715),(881,123709554942097),(882,1116979575516766238),(883,1080944184179867760),(885,132502762274846),(888,5030634339837206844034429850673184),(889,1053922586415644778),(890,19109721485375612037220243545558081558),(893,13208332681419566997559),(894,428),(895,3481959),(897,131956428636249),(899,129207314800794),(900,3416427),(901,103916399476769),(902,3481963),(904,48384350765078),(907,132506923581626),(909,1053962723623813234),(911,136905372786872),(912,132505379864764),(914,436892599731879950),(915,131951059927073),(916,1117021357562339383),(917,12618117929805699014681),(918,124252666609715),(919,123708950954017),(927,131953677172766),(928,1080950775745871902),(931,120410818887794),(932,16644833369),(934,11142914413086481104910),(936,420),(937,424),(938,136903291977842),(939,98968060395688),(944,1441184320109936669),(948,136904365981810),(955,8855148803290304872478),(960,1008854148978057239),(963,1612415116274950179),(972,826978101976098343806891646990),(979,15089774440959975768070),(984,1080966169043075104),(986,131957100552306),(989,131952066560054),(992,8855274910680699306016),(1001,413),(1004,819754099772031030),(1006,837749804301860922),(1008,927840490828922958),(1010,175929444237344),(1012,981864992377716826),(1015,16376537293),(1017,119852807495711),(1019,130306826412147),(1023,1121528813870096557),(1025,124259109585010),(1027,8855491060922825105507),(1039,10604478497),(1046,15200626076826045120544),(1048,129207314407563),(1049,355814609279770649),(1050,911198831170329092483483123760),(1051,7583760416),(1054,136351656583200),(1064,1116979574979878942),(1065,9150666024536668110878),(1066,203424281813093),(1067,86446239810705903323439126),(1068,1053908840372510809),(1069,4464621029226359218201),(1070,128649974784033),(1071,13893181585),(1077,436899197472727065),(1083,175929444237368),(1088,10604380193),(1092,247603725516224686324409581583),(1095,6510280736),(1099,1472695771055865862),(1100,1639370194860736556),(1101,8486511180284925706282),(1102,1035951069262037025),(1104,123705796001840),(1106,30238918754318),(1107,837756402578964513),(1108,4243016879569996300310),(1110,15839436914),(1111,9150621011627119288416),(1112,13208413754460270542886),(1117,20267163662),(1118,1053965465221267488),(1119,53332488683552),(1121,8265123232001669980187),(1122,17115838832783799473094385795219021842),(1124,4169414539314941124622),(1125,9150666053128802877545),(1126,270242368740130830),(1127,66528238829624),(1130,131955691208848),(1131,66527433523256),(1132,2373324204182447391987775830417430),(1134,128657893703713),(1135,14564360395),(1136,409845160357314579),(1137,14228775057),(1138,3547423),(1139,1360143716006101034),(1140,269902968788123804504984715298),(1143,175929444204576),(1144,8855419025868775497821),(1145,1017933924591100018),(1146,517972787932028935),(1147,981834202628743191),(1150,4665493985154719288114523450630166),(1151,156546838469059099109592730127791477219338),(1152,1360145915297792014),(1153,91282533294887394091450382),(1154,124807254859944),(1155,202317723697169),(1156,411078048925831928424854919469011013287970),(1157,1396182408629731366),(1158,819742001720664094),(1159,1058472916629209118),(1161,12483739679),(1162,65893319875754501448589363),(1163,123709756276890),(1164,1282437144757820672137991676139454007936696326),(1165,1080977169931173903),(1166,98531328466168114862940166),(1167,15033565217),(1168,3514721),(1169,2892097),(1172,17594266599438),(1173,3449143),(1174,24696987756),(1175,106394622720074096650674208),(1176,3416379),(1177,1008910230916694074),(1178,1085481322132488208),(1180,120410416455834),(1182,3481903),(1183,927841589400092687),(1184,1378133375638200343),(1185,136904298848416),(1190,792356587435848585646619344928),(1191,126034759855837443466387482),(1192,132505043976225),(1193,8043708259925788049435),(1194,1121520564110164082),(1195,8265069139323823317018),(1196,56628540211214),(1198,1116992773749678110),(1199,1117024661197946937),(1200,1116992769656299574),(1201,1117015865104736310),(1203,16644489273),(1204,16711876722),(1205,1008908577018429472),(1206,1117015865372917792),(1207,136904365719666),(1209,1085496717980942542),(1210,3416411),(1211,102262702350368),(1212,1008919576832638991),(1213,1080977170870697999),(1216,136904768684146),(1217,8855473096552094556231),(1218,1544801198547599392),(1219,8486322015906839584791),(1220,30790016974870),(1222,8633787858466026315806),(1223,1121528809910419486),(1224,8707921659766699933834),(1225,1540347076943732758),(1226,16712040562),(1227,544983387359035417),(1228,3481969),(1229,15772237997),(1230,1445714861195280443),(1231,1121523865665241272),(1232,136350045511710),(1233,3449203),(1236,10551929466762301792281),(1237,6715326478098767667230),(1238,11437499272096421175334),(1239,9150670538033914617971),(1240,32438948806682),(1245,1612345298024710199),(1246,3416435),(1248,129206509478058),(1249,16643465271),(1250,1482931),(1251,96723216208173269390852128),(1253,1504261105521385486),(1254,9663946783),(1256,17594266632214),(1257,134156593750204),(1259,927827290380279867),(1260,132506923581610),(1261,1998909),(1263,16376537323),(1264,131956428636193),(1265,1441214006856777753),(1266,58827899101210),(1268,29922832695026112912244742),(1269,1121515066552057970),(1270,1933493),(1271,11585073225236054728730),(1272,1058470171474780360),(1273,15975961310915394265102),(1274,1998957),(1275,8634062631376522936435),(1276,1540205),(1278,16711876789),(1279,16711852220),(1280,16107307057),(1281,16712040629),(1284,3449191),(1285,50031738830877),(1288,136904298930380),(1289,1117015862554853409),(1290,13872496542762007986201),(1292,9150310227519171952656),(1293,549957784193497929607120731413282958934050),(1294,960732748074450556284108587042),(1296,136903694032953),(1297,463914196288331787),(1299,11437373171306787553299),(1300,15101231311),(1301,1630362445917470779),(1302,16175079636),(1303,1612345298024603689),(1306,15101141152),(1308,15839469781),(1309,8634112156672665083962),(1310,15033679905),(1311,1058472920589369458),(1312,1117023007769755754),(1314,12281397278),(1317,129207314784410),(1318,120410751975539),(1319,136905573990569),(1320,819734300642762767),(1322,132506923376816),(1323,136355281313907),(1325,136355616759923),(1326,15503794342),(1327,1099007517198532722),(1328,1999021),(1330,66526963752992),(1331,8855450584058294812829),(1335,1441288232414609440),(1336,1008859098927849495),(1337,11142315362309506523184),(1338,129207784661197),(1339,129207784562893),(1341,409860003831472150),(1342,15772262588),(1343,124259378307186),(1344,432),(1345,32989308665882),(1346,9187491979034602586227),(1348,1441184319908610073),(1349,66524144861216),(1350,508960090381549647),(1353,12214067223),(1354,134156526633164),(1356,63779392733266),(1357,1121523315976634537),(1358,1121523315976364201),(1359,1121520564311597170),(1360,124256962101362),(1361,14905446625006609326090),(1363,1121530463808970968),(1364,136904768422002),(1373,1777852),(1374,17044175241230),(1376,12322888965331752706122),(1378,124257364779122),(1382,12618090910408166268950),(1384,127000640020519),(1385,12618090908207934595091),(1386,108203325485551235583762487),(1387,126450682568733),(1388,1017933374499733618),(1389,1121525515335155826),(1390,120410416455795),(1392,32989040082969),(1393,123157785034785),(1394,104576326557677776622018591),(1397,16376094877),(1400,202317723312173),(1401,1666466567536140370),(1402,2211005499581924213504224828604426),(1405,1080950781652107279),(1408,136350046027809),(1411,1121528264315732168),(1413,14697455643),(1414,136905037021384),(1416,11807033199946923212832),(1419,1085496718316085393),(1421,136905305702613),(1424,103375480398456633684475911),(1425,29319845736439718850330655),(1427,32989308600346),(1428,30788406132753),(1432,1080990366620844071),(1435,127558852591715),(1436,222108463186019),(1438,53330273763357),(1440,13318999609771288756258),(1443,15839223963),(1444,517946946456313882),(1447,1121525511442636914),(1449,1585320401255899168),(1451,1008919576698273825),(1455,1121528812595118194),(1457,1121523315976560841),(1458,1044962122311344334),(1460,1121495274805854322),(1461,1121528813870399704),(1462,136904768413877),(1464,58827831918618),(1465,16376094901),(1466,16711639221),(1467,14295728242),(1468,15772000413),(1469,102258474164279),(1470,1121528814138753193),(1472,16376488141),(1473,136351656050720),(1474,517973337956999210),(1475,16376103021),(1476,9150593986729276547159),(1477,70730646787462470421659686),(1478,896339319089276680710371368990),(1480,11142108172536653242382),(1481,1117015863494377505),(1482,517972786523103285),(1483,108203325485551235583762470),(1484,16175161532),(1485,886435798775119776134854410298),(1486,120906233092572646318964786),(1487,8855446063957603205152),(1489,136905641001160),(1492,846849518089030855946956030024),(1495,1121528813870317752),(1498,517972784979566618),(1499,16174973135),(1500,132506923507916),(1503,13208337187767973437495),(1505,12027736552154121953286),(1507,134698295296056),(1509,1121530463137489065),(1510,16711753912),(1511,7748434218219788238904),(1513,134152902312092),(1515,16711647413),(1533,1747451634491203618),(1536,1819509228529131554),(1539,119861331779730),(1546,136355885293768),(1547,1058472370161959051),(1548,13355924648408021327914),(1551,1080950781651591198),(1554,767614100285683726121861111835),(1557,3948013091777675517969),(1560,124806650757288),(1565,113254932619319),(1567,98967590600871),(1568,119852807692343),(1571,120410080764061),(1573,1085490669390921744),(1575,66526963761184),(1576,103367622207080622914215958),(1579,11437499272096421175318),(1580,1121521114201645228),(1581,1117021362931564587),(1582,1035941176207327271),(1585,9187564043226314096808),(1590,1053944579600334891),(1593,66528037232672),(1596,1035883993079472151),(1598,1035926881885814886),(1600,1117019163639873575),(1601,12322888959833657655327),(1602,11437373169657520111647),(1604,1013423726215954462),(1607,708172432675303145588157923360),(1609,950361788171845811),(1617,126454441230369),(1618,1504258906229694478),(1626,91284894117785883143143462),(1628,50180425894264476946820392258879422498),(1634,13872496536165609562167),(1636,1121530463808970936),(1642,1117005969499996217),(1644,1080962878159519856),(1646,100956448811631300242178062),(1648,112443752355270242096021554),(1649,136905372737696),(1650,16175161461),(1652,111829881506892948957519927),(1657,136351924822074),(1658,891425031574052344718489354278),(1659,13208386729564038815799),(1661,1080992565912535083),(1662,927843788423381007),(1663,136905641304271),(1665,503637843795665278203456558679590902759458),(1666,1080977169930895409),(1672,981871590654828571),(1675,183623744012319),(1677,284753715345052498618726211606),(1678,1058472371437559947),(1680,10551803340134145040398),(1684,102261091672122),(1685,1117005966950203407),(1688,128650981490777),(1690,2312459644815663563120083932020767),(1695,166033839439910),(1697,1679548),(1700,113254932422687),(1701,75264487762128769931346074),(1707,66526963794007),(1713,12765664862997775466522),(1714,1085462078800461854),(1715,9150638968851158327395),(1727,131948911992887),(1732,1747458235386396716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2537134 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21044a984ad1231 0x10dc2188d17030a 0x21543628153111e 0x34c06c87511346) (w 0xd437e861710ae 0x32e00384df0196 0x4da13fc2530669 0x301c5b48a5f05b6)) (q (w 0x23c44b482270b66 0x16ac05480351646 0x16cc5b440a98226 0x2c8c24a82270f4a) (w 0x34d40378872826f 0x210c43088750cf6 0x137c41187eb10de 0xdbc1df406f8546))) (q (q (w 0x208467e81790f46 0x2a4434417982a6 0x2f2c2fd81368153 0x1f4c03441378b56) (w 0x92401a81370fce 0x2f2c03781790152 0x1be2d584df0b7a 0xefc18280650f1d)) (q (w 0x25a2032c8c3101e 0x19603780650afa 0x192037c2c304fd 0x1e00080070196) (w 0x1c4c22183530d79 0x1c245a981110246 0x86c37486170d8a 0x1f4c37e83850b7e)))) (q (q (q (w 0x209c40e8a3b1052 0x41402f40658fb6 0x282438481c5145e 0x21243a885bf098e) (w 0x16f442388450fbe 0x44c31c805f8002 0x134c2b8897300ca 0x277c268840880cb)) (q (w 0x1c03285ab12d2 0x1c942d240658002 0x1e415a8a2b04c6 0x11a408f8a810c32) (w 0x131c0e28a2f020a 0x15c42de897310ce 0x210443187e71042 0x21943a88a0909a6))) (q (q (w 0x1c00085bf0e12 0x23dc47e40a980ca 0x292065c841006a 0x32a088c10f0216) (w 0x1e00380650152 0x2222032c5fb0c79 0x2a2405f80ab0612 0x96434a87890fca)) (q (w 0x212c3ef87d314f6 0x1c31e8065108a 0x2104240886880cb 0x1c03287e710c6) (w 0x1c4618956800f 0x19620185f8800f 0x16ac1138bcb0241 0x34a444740a98b5e))))) (q (q (q (q (w 0x146409d82508197 0x26a43cc87968227 0x1b1430b807901f2 0x47e0af80350dfa) (w 0x2de42a08a9d0fc1 0x29342db87f713ee 0x275c4ff85e70bd2 0x1f4c34a87e5060a)) (q (w 0x40af811f1096 0x25a2065c0cb000e 0x2a7c10f8395147e 0x11aa08fc4cf153a) (w 0x44b4811f0e36 0x4841a18a948243 0x2a4000811f0b56 0x32e00380cb0002))) (q (q (w 0x320c06c87a7076d 0x1c9404a8035111e 0x54c67e863901f2 0x1bf436287db104a) (w 0x27fc3904121904e 0x73430d4123860a 0x122c1be8587110a 0x90c3c3844d0cb6)) (q (w 0x3fc087810b01b2 0x3e43418a090cde 0xd43a88a810c72 0x134c15180790e2e) (w 0x36606580070242 0x21fc3cb80c502a1 0x1a0c1248243047e 0x1e431c80f91176)))) (q (q (q (w 0x1f4c54086950cde 0x24a2062c0d90c7a 0x36637e86c50f32 0x149a087c32d1251) (w 0x1c5c223805f02b2 0x211c269800100b6 0xd40878571103a 0x6d416689d080bf)) (q (w 0xb44183830902a2 0x7c43c4807300da 0x1f7c42288c9106e 0x212c40e87d30d2a) (w 0x17e06580c500be 0x3640b08b0b03c9 0x31637e86c50c2e 0x14944aa82db1551))) (q (q (w 0x1c6c0598b5f062e 0x16ac20685e709a2 0x403c8035018a 0x2ce003805f0196) (w 0x12845b482db05f9 0x10342688047153e 0x2cc02f8001103a 0x157c00040478196)) (q (w 0x17c05980471096 0x17e2408874808f 0x21bc3f580010226 0x3ba059c0471086) (w 0x1c5c31c88730d82 0x1d444d184d31046 0x1fac003805f1086 0x16fc384884310de)))))) (q (q (q (q (q (w 0x233202fc0470166 0x25e412481fd13b6 0x21d408f88730b56 0x2ce41181530152) (w 0x21c401a8a710121 0x1fac421805f0166 0x1c2378001008e 0x11e1228250800f)) (q (w 0x1d9202fc0071225 0x74461f409181e2 0x3160df82ac8167 0x27e480885d013d) (w 0x1e12065c59f07c1 0x28d41f540d9826a 0x47e0aa8b908227 0x582090c1ab0995))) (q (q (w 0x185c04b828b04e2 0x1bf45b889e513a2 0x34444b8356826f 0x38a0a8c0db01ae) (w 0xac4039826b04c2 0x5563a8892b1252 0x984132835501c5 0xac45c5850704d6)) (q (w 0x1f6c41281c91736 0x24ac4148805104e 0x2a8a0afc7511412 0x256401f820f0332) (w 0x34406b81590cd6 0x6ae2a0859a82f3 0x20ba0e6c2cb0b9d 0x209c415878510b6)))) (q (q (q (w 0x1ec226862083a3 0x33a2107c01703cb 0x83a10dc0dd067a 0x2e1a107c039012a) (w 0x11d41f0853d0b3e 0x9462df870908e6 0x966674860b1671 0x98c5ca847b05e5)) (q (w 0x1aaa131ca810c32 0x98c0da80a50c16 0x2e1429f85530712 0x1c243eb88110c66) (w 0x204c0e581c30b7e 0x9c64d587cc84c7 0x9fe4b78c930ed1 0x7363c281cd105d))) (q (q (w 0x163c1f7848f08c5 0x4d2140c7511346 0x260c4dd413588b2 0x74667981d08517) (w 0x341409081fb0055 0x22c45df855706aa 0x289c3a88a090a06 0xae54086810392)) (q (w 0x486425891b1949 0xac427824b0ef1 0xae37e86c50242 0x2ee2090c54f0a95) (w 0x3dc481424b87b6 0x3644174293983e 0xa5601a80d999e6 0x1df214cc3a30fa9))))) (q (q (q (q (w 0x21460b42a78112 0x8261fc8208810b 0x22156cba30bb5 0x33a426740099862) (w 0x114c00a42b7898a 0x1cac56880e4859b 0x20bc3c2835d039a 0x3161a580c4839b)) (q (w 0x167c22083ef0b31 0x265c50a80cf04ba 0x1f4c39e80151a62 0x33e3ca86fd0daa) (w 0x25743e886e50be5 0x1f243ea87cd0546 0x10ac05642d18002 0x28f420b40ad8442))) (q (q (w 0x1f5416887d30d2a 0x134c0ae42d18002 0x1d603a882285ab 0x2a0412a86810d15) (w 0xa8c03a82690546 0x209c110882a80eb 0x358c41a42559046 0x151c2a6854f06fa)) (q (w 0x17544f781f30652 0x21540d283b101fe 0x268c05e80d51216 0x1c7436f86810c32) (w 0x1bf454087511312 0x10ac16384d30fa6 0x1d4215825504d2 0x1d616882d5058e)))) (q (q (q (w 0x151c03d854f120d 0x5c01d81f30c3e 0x256447382b1143a 0xecc12488ef0392) (w 0x1f4c38e869504d2 0x13454086810cde 0x220c43688951116 0x1d441788791002)) (q (w 0x136269800105aa 0x208c41380ad1055 0x10aa03ac2c7104a 0xb1c4c4814d0f02) (w 0x134299807504d2 0xedc06a845480eb 0x21b4216810706fe 0x2b041a7837d0bd6))) (q (q (w 0x1b540a6842b044a 0x1f4c37e86e90d8a 0x2004441884f1116 0xb44026807510f2) (w 0x1a62026c4d30e2e 0xa8c2e288ef0bee 0x1d60e4882f0a06 0x33143a189990af5)) (q (w 0x140c12480750856 0x208c413882b105e 0x90411a4075809a 0x2a04160866f03ea) (w 0x682056c1c90a06 0x1cf4129824f060e 0xb1c3e98a8b03ce 0xb1c63985d2820f))))))) (q (q (q (q (q (q (w 0x169c20c8ba88343 0x194432687350d5e 0x21c405688748483 0x10ac20a87eb10de) (w 0x1d402685330342 0x84c483807a809b 0xac430f8715002e 0xb940fd8a1d0c9e)) (q (w 0x20b433786810612 0x188c16182bf0e3a 0x1f4c540852912b2 0x412482a3106e) (w 0x225444188010766 0x21e44458c81082a 0x1d61518075009a 0x13443c84150299))) (q (q (w 0x1d6081804d80ea 0x2b643886fb1085 0x282427485010275 0x1d44458c810ea2) (w 0x13438b84c50546 0x4ee25186fa80eb 0x5362288ce5119d 0x13403a83d9123d)) (q (w 0x53450480ac8343 0x131416381a10ea2 0x1d4215804d0e2e 0xf6409d884e815b) (w 0x10ac056888b1426 0x13438b84c500ea 0x1d65138612809b 0xbac0b780630cd5)))) (q (q (q (w 0x2f406e82ef01fe 0x1a040e4890b055e 0xb1c33f82431502 0x111c05d879c815b) (w 0x79c2f987770616 0x25743e681030fa2 0x43df804d0546 0x17cc12587d08177)) (q (w 0x25743e68555088e 0x402680bb0546 0x4ee13d808a8177 0x1cb4155414d858e) (w 0xb1c63987c08343 0x1f4c34a8417029a 0x1e5a0a6c0bb009a 0x1a0404484c30262))) (q (q (w 0x53421581711502 0x2f1a044c04d058e 0xc1404585e7088e 0x221c56b88770f5e) (w 0x1f4c34a82c70112 0x226026814d0176 0x2ee38b84d30455 0x22602680890aba)) (q (w 0x2f4c24382970355 0x305421088ad0bce 0x130c51a800f0692 0xf8c015400f82b6) (w 0x153c51c8a571452 0x10ac112808b125a 0x14cc151824914de 0x43ea882f009a))))) (q (q (q (q (w 0x1c7434a88951116 0x2ea015c0890fa6 0x2242b885331482 0x13c2015c04d0056) (w 0x374278404d80e6 0x239c1588a27034e 0xa8c19140898392 0x239c01d84968177)) (q (w 0x4c63ed882712b2 0xc2404487f11a05 0x20dc147813104d2 0x1a5412481f100de) (w 0x2a04340866f0fa6 0x110a044c7511346 0x28744a78013022e 0x21a437389ad144e))) (q (q (w 0x1fe4013882b1662 0x5404288550112 0x14cc15184d302ba 0x1a0433785bf0b7a) (w 0xac3a889a31502 0xd2c36783c68027 0x221c37389bb010e 0x1314042855f004e)) (q (w 0x2ec00985ab016a 0xac3a88a090546 0x137426b858a8027 0x21ec5df8844810f) (w 0xa8c00a808909b2 0x45e3a88a090b7a 0x26b20a6c0dd0885 0x20ac0d5cb311afe)))) (q (q (q (w 0x2a0434082a3022e 0x7ee1458886822f 0x2d426280150abe 0x14cc1518013022e) (w 0x4e01587511412 0x84410180970091 0xabc01d8017034e 0x256447389ad0556)) (q (w 0x70468140498392 0x9a418489ad060e 0x21dc02488270fe2 0x7d468141178492) (w 0xb1403f421385da 0x1a5429981170457 0x2a04340866f0fa6 0x4c3a889a310aa))) (q (q (w 0xac2de84d302ba 0xcac107867c8497 0x26b451382b1129e 0x18044348153032a) (w 0x21d43fc882b1662 0x57442a824b02da 0x1a042df82a309a6 0x10ac3a889a31502)) (q (w 0x1fa107c3b30026 0x2aa422382bd01da 0x155a03fc42b1302 0x1fc28081670392) (w 0xa8c10780b5098a 0x21da076c0130056 0x2b02024c2490092 0x208c40e892d0242)))))) (q (q (q (q (q (w 0xac40a686068243 0x9a451381f5010e 0x12416182bf0242 0x239c01d81a703e6) (w 0x134c29981c912b2 0xafc10941218492 0x9a408b83270586 0x48441387f110f6)) (q (w 0x10ac01585bd0a66 0x212c03a89ac8243 0x21fc41580759662 0x1a5415181210ff2) (w 0x1a0433787d30e3a 0x1bf43628a810c32 0x4c21587511346 0x6540f2412181da))) (q (q (w 0xd5401d8153144e 0x10d440e88430fbe 0x1bec4dd895911ce 0x2a04340866f0392) (w 0x59c21587511412 0xa8c05a84c50492 0x2d426281fb0056 0x4c21580ed0242)) (q (w 0xac15187511412 0x158c50885548027 0xd3c1dc837d0a8a 0x250c2158827103a) (w 0xf7444040b582e2 0x25a2076c5551422 0x4862d58b811422 0x7c403782bf0261)))) (q (q (q (w 0x209441587b10492 0x2a0433787d30d2a 0xa8c04480148263 0x1d444d180870b7a) (w 0xa8c09882690356 0xac54086810a66 0x1b1405a80128113 0x224269802b0dfa)) (q (w 0xac400b8442816b 0x181c0e48959144e 0xbb40d381f51a06 0xc9c16182bf0536) (w 0x21c2158249022e 0x1fe403a411784d2 0x9a40438943022e 0x2240b8842b016a))) (q (q (w 0x4c2de85330546 0x1a0433787d30d2a 0x1d444d18a810c32 0xac00981210056) (w 0x2f406a83b08027 0x1d630c86810856 0x1efc45381810121 0x2460cd89428113)) (q (w 0x207a05acae10f2d 0x29dc30e413181e2 0xf2c30e414d8766 0x1bec40e41678766) (w 0xa740094181904e 0x4e009802b081a 0xae20b89230955 0x17520d5c3e71101))))) (q (q (q (q (w 0x6d411981990072 0xc1c4d682c90cfa 0x1a0406e80d50612 0x2a044c4842b0cfe) (w 0x1f2c41b824904d2 0x24343e887bf0f72 0x20ba0f2c2a30faa 0x103c00a41fb87e6)) (q (w 0x7ec13482a3058e 0xafc18485fc841f 0x20dc0f887510586 0x200444188950427) (w 0x137c299820f0497 0x83e0fd82690026 0x11fc4c28c5110d1 0x22c223815b0f2e))) (q (q (w 0x1ecc23f813882b7 0x31cc16382a302b6 0x6c0f282a3002a 0x92c10781fb0026) (w 0x137c29981fb04d2 0x8cc33e41398026 0x3fc54185d50652 0x26b404381a50762)) (q (w 0x18644d180bd01aa 0x2a043a889890d02 0xa540adc2690856 0x4c00d81e5058e) (w 0xff42c741fb8272 0x194c0e384c90332 0x1d40da86070562 0xbb414d80ff03ea)))) (q (q (q (w 0x1a0430c89a31506 0x1d4419382c3057e 0x220c134815b1502 0x10ac0fd882f1002) (w 0x137c29981e50272 0x340a09cc0130036 0x2cf416182bf047e 0x14cc18c87b70ec2)) (q (w 0x21c3e9869509be 0x200413487511346 0x4c0a2810310f2 0x40c09c41458272) (w 0x1b8c58841e5905e 0x296c3db8bb90616 0x1a5420b87d50632 0xa8c0a281e50fa6))) (q (q (w 0x51609c80130036 0x79606e81c70561 0x4fc11282c91435 0x64c0cc86350236) (w 0xa6c0d381f503ca 0x274c1828a8305da 0xadc2c583fd0b3e 0x18644d180870b1e)) (q (w 0x14cc54087510d02 0x1314134842b09be 0x4e4009801b0e2e 0x21d208dc295028a) (w 0xa8c00a883714ca 0x133c38b8139858e 0x22520a2c0130236 0x46c2678717106e)))))))) (q (q (q (q (q (q (q (w 0x23a42bc41f58026 0x14a438e882d0612 0x92444188010fa6 0x7d416182bf112a) (w 0x14cc0a2882f10f2 0x4c08d84cf0e2e 0x13f41b541458546 0xa8c0098145035e)) (q (w 0x1a040d041458236 0x10e20d0ca81119e 0x68446b81bf0a02 0x4c1638749099e) (w 0x105443c41a18236 0x6860a281a103eb 0x243c0d0800f035d 0x5c408d80130036))) (q (q (w 0x20c44c8400f828a 0x6e2b183950bd2 0xd244ff83050169 0xb4280851f04f2) (w 0x2d63e9871d0546 0x46e2908b651535 0x147c586854f0169 0xa8c0ae811b005a)) (q (w 0x27b205ac013001e 0xb142f387970bc2 0x1f4c207871d057a 0x27f42238b9f04d2) (w 0xa8c00a8c310b6e 0x3c05d801b016a 0x20ac4f187848237 0x176415e840e828b)))) (q (q (q (w 0x514134858b0b3e 0x1f4c3a886951346 0x4c00785210546 0x147c2cf82dc8343) (w 0x15941348b0d0b16 0x268c08d81450376 0x1f4c3a881a10d2a 0x6c00a80b5098a)) (q (w 0x3c00980bb0546 0x21a423f82088037 0xa8c01685010aea 0x1ac2016c7d30e3a) (w 0x148427b84f503d2 0x1a541348144816b 0x2d42a787d3005a 0x4c007814f0ac6))) (q (q (w 0x6c0c582a3002a 0x21a46208836805b 0x4c00a8145056e 0x1a54151801b005a) (w 0x6e3a889a30fa6 0x21bc43a82690425 0x14cc00d88230fd6 0x3c00985bd09be)) (q (w 0x111c44785ca8037 0x1444122825b175e 0xa8c00d85190162 0x105400dc013001e) (w 0x162c48a8a98805b 0x56a08dc7511346 0x208c00d8a3d0456 0xe5c004401b805a))))) (q (q (q (q (w 0x2d44fe8c3f043e 0x2653a818b1422 0x87c27f83c1073d 0x2d44fe800d187e) (w 0x158c0a7400d9422 0x62c004c009001a 0x27b42b18a10801b 0x29741a4402d93fa)) (q (w 0x267c52781e90b6a 0xc6a05ac5211422 0x292c53e80bb024a 0xb40068c31016a) (w 0x2d600780130036 0xe541a48a1103d5 0x6dc530899b0b6a 0x4c007801b016a))) (q (q (w 0xb461840b58546 0x542cf811a824b 0x342628a11149e 0x3c05a82a30036) (w 0x46c00a41458026 0x178c2cf80b5098a 0x3409281450ac6 0x6c1518013001e)) (q (w 0x29842b38456801b 0x3450880b1036e 0x6e151800f0036 0x3400d83ab1335) (w 0x20ac5bd8836801b 0x1bc15f852e8037 0xc205ac83703e2 0x2a12018c0890122)))) (q (q (q (w 0x3c426188d511be 0x46e0c787848113 0x2c2b083930691 0x4c56d800e8017) (w 0x221a006c00d0546 0x18dc1c3400f900e 0x2a0430c87d30d2a 0x362009c269001a)) (q (w 0x2e7206cc42b0062 0x496071865104d6 0x1d3469f821111ea 0x140c28387e5057e) (w 0x20a441587b10392 0x20944138a3b1736 0x1f4c34a82a30fb6 0x268c5048a810cde))) (q (q (w 0x1e520a2c00d0ea2 0x1a5444689e3001a 0x26b20a7c00d0fa6 0xb7c0e48a73064a) (w 0x4b4443418f84d2 0x53c16f8305031e 0x1f4c38e814504d2 0x4b654086810cde)) (q (w 0x38c2c7828d1531 0x37406a8d3f0876 0x57c0e489bb0a0e 0x28ec5cd88291056) (w 0x19bc1518825104e 0x1d444d18a091502 0xb1c0244145801a 0x1a544468885022e)))))) (q (q (q (q (q (w 0x1864340866f0fa6 0x343a889a31502 0x45e096842b028a 0x6b407f8075130d) (w 0x7f45da818f09de 0x5141348087022e 0x19bc151812d0856 0x1d444d18a810d02)) (q (w 0x4b656e8b06822f 0x2c8401c80d50231 0x111c4e5844101fa 0x358c23e81410986) (w 0x2074410838507f2 0x20a457180d90366 0x1b1421581710fb6 0x36637e86df0daa))) (q (q (w 0x10c06a85370435 0x1b7c2ea88a91ac6 0xfe40c28ce90dfa 0x10e3a889a30856) (w 0x179a08cc1a70359 0x9244e3405780ae 0xa8c41e4141911a 0x4e609c8894828b)) (q (w 0x2d44464145828a 0x9a404387d30d2a 0x19bc08c87511346 0x32c2f240b59502) (w 0xe42a78443013a 0x24043038579038e 0x1a54124806f1a7e 0x268c04387d30e3a)))) (q (q (q (w 0x2a0433781190ea2 0xc1c1828bb503fa 0x32e13482df0612 0x94445f82cd0f2d) (w 0x13545b18d4b10d2 0x1044244414f81fe 0x17c20c2c9ff02bf 0x614434838504a2)) (q (w 0x9c0a7884b002a 0x3fc18280cb10ea 0x2d40fe8bb505be 0x137c15181450b7a) (w 0x9e13486fd0dbe 0x22540258a011515 0xc1418580cb0f66 0x1a5415185290282))) (q (q (w 0x246c20541458fa6 0x15c048804b10d2 0x32c182830b0f66 0x16f405a81fd05be) (w 0x45c26f8027028a 0x2ec00686fd0d8a 0x364013c01b04d2 0x7041a3404b801a)) (q (w 0x34fc183830901aa 0xb7c01cc03909de 0x237404f81fd176a 0x1d444d180870cde) (w 0x2a04340826903ca 0x15e124842b001a 0x268c43382590085 0x2402021c42b0ea2))))) (q (q (q (q (w 0x7f45da82df0072 0x92402b81b30086 0x268c04381710cde 0x1a0413481e50ea2) (w 0xe6215800d1502 0xca408f80750fa1 0x2ed416f84ef01fe 0x21c01c888d19f6)) (q (w 0x137c08c804b04d2 0x268c540866f022e 0x9e013800d0ea2 0x25bc13f829717ad) (w 0x10e01382a30073 0x742025cae30035 0x15e00684d10086 0x241c03585350775))) (q (q (w 0x73402b406b809e 0x2a0434087d30e7a 0x6c21586fd0daa 0xf8c035876480af) (w 0x1b1402b8031103a 0x2a0437e871d0cde 0x20a401387b50fa6 0x12c00d882b001a)) (q (w 0x232c08388908037 0x1232018c87d0fea 0x9c63980310492 0x34540866f0036) (w 0x257411040318272 0x10ac3e487cd1726 0x2e1c496404b8fa2 0x233c43b859f060a)))) (q (q (q (w 0x226c2468451058e 0x1c7434a82a30492 0x10ac540866f0fa6 0xc446e801b03fa) (w 0xca45394057801a 0x21fc4438895015a 0x10ac46e804b00ae 0x2a04337803102e2)) (q (w 0x34000801b0546 0x31cc03488788063 0x2a0433781190492 0xc426f801b0fa6) (w 0x107c6ab404b8272 0xc2432887350b4e 0x21dc28788cf060e 0x1ee43e58cc508a2))) (q (q (w 0xa8c3e48b9312ba 0x1f4c39e86950856 0x193c0de868e80af 0x1a632386490ca6) (w 0x1aec29e8381053d 0x3542c9409183fa 0x23641e48901013f 0x107c04885510ae6)) (q (w 0x19bc46b88cf0a1a 0x2462df87091502 0x1724467850d0481 0x1f4c39e8451198a) (w 0x2d616386fd0daa 0xf40bd83f115e9 0x14fc286891d0aa2 0x1ce40de852d1456))))))) (q (q (q (q (q (q (w 0x183c0da86f70d66 0x1b5439e80b510de 0x24042df87090dfa 0x34fc0e381c10492) (w 0xc1c540866f03fa 0x1a5416388770612 0x24454640b58fa6 0x1f4c38e8451027a)) (q (w 0x180c4cb81968123 0x1c4048886f00d2 0xc1c18480b500d6 0x24040e081c70616) (w 0xb1c1248d3f10ee 0x1a5421584df0232 0x2a0433787d30e3a 0x16fc38486fd0d8a))) (q (q (w 0x21b2034c8dd03fa 0xf42f5807b1832 0x187c0de853f06fa 0xc2430786070dee) (w 0xf64008883060e 0xf443b82a50569 0x65448081c1038e 0x89443c82491a7e)) (q (w 0x1c240fe805700d2 0x16fc34a866f0c32 0x400d87d31502 0x2374013803109be) (w 0x10fa018c00d0096 0x2f3c26083ef069a 0x8fc15a825d04be 0x186446b842b0652)))) (q (q (q (w 0x27c4c440579502 0x2782034c6030c0e 0x124a018c04b0062 0xc140f38469057e) (w 0x14fc2a783a70c62 0x157c4468cfb1456 0x16fc33787090232 0x1314013801b1502)) (q (w 0x34018804b8086 0xcbc152862280d7 0xad40d4825f0926 0x153c1d38631060a) (w 0x1a5430c87091456 0x1f4c54085bf08c6 0x131403588dd03fa 0x9c00680310086))) (q (q (w 0x31439540318036 0x1d541f787108087 0x29bc1f18a0080d7 0xa8c3da87d30d2a) (w 0x12c0068031004e 0xa8c067404b801a 0x44a03dc7291122 0xb1c43b83051a86)) (q (w 0x15bc12489011a56 0x5c400d80f500f6 0x19bc3e98695004e 0x3402580311502) (w 0x16ac4fa892c8037 0x1f4c38e80270036 0x6c1f187268037 0xc4013800d0f6a))))) (q (q (q (q (w 0x114406f401b8096 0xc24303888f0c56 0x242c00e80010026 0x9a44c48a810d02) (w 0x2574372802e803b 0x28f400087d50546 0x1d72013c0010f92 0xf543e1804f07ce)) (q (w 0x7f4540866f004e 0x400687bf0f9e 0x114401740278036 0x57a025c0150063) (w 0x5449780b70d1a 0xe842f5407b8546 0x1ec00a892f14b6 0x2543058443006e))) (q (q (w 0x2fec0da85d501fe 0x21c0d281c7045a 0xc1c1348c57135a 0x248401382a312da) (w 0x268c54086810dfa 0x2a2c121823f0ea2 0xb1c00d81e7060a 0x8c3d14037801a)) (q (w 0x72011c7db104a 0x2ed43d6879f012a 0x8c185830718ae 0x223c42c846508c2) (w 0x79c00680370446 0x1a5437e8921058e 0x8fc54086810fa6 0xba00eca8b0486)))) (q (q (q (w 0xa8c02540238c8a 0xb1c0938c4b058e 0x289c2c9402f8036 0x3ec4218bfb0c36) (w 0xc43f5886f10e6 0x34151802f002a 0x2a04340866f1516 0xb1c0f38023060e)) (q (w 0xdc459b8a2a805f 0x153c28d83e50ee6 0x8c01785e90e42 0x1c24093800d16ee) (w 0x6c0f383050b7e 0x186a00ec01d058e 0xc1c2fa40238b26 0x164c511807717f6))) (q (q (w 0x541ec8a27109e 0xa8c64088011106 0x1de4121823f1116 0x1234640861b048e) (w 0x316c448882f0546 0x2a0430c86810cde 0xbe00d800d003a 0x2f40b780830049)) (q (w 0x315c3bc8a19037e 0x2a043408127135a 0x13545da80ff1386 0x74448882f004e) (w 0x9609f802f001a 0x1de418283e50921 0x1c8201bc12703ce 0x2c441828b7707a2)))))) (q (q (q (q (q (w 0x12e3e9869507b2 0x2fec13382a50045 0x2a04337846905be 0x6401e4023857e) (w 0x8c19289010c46 0xb0c025884f009e 0x41518025006e 0x2244441882f004e)) (q (w 0x2a043378c5b1002 0x3400e85bf0e12 0x8e01784df0036 0x2c444f2812910d9) (w 0x1edc1858a0b0026 0x316c3e986950046 0xa8c00e882f1122 0x60200ec01b001a))) (q (q (w 0x208c51d8195126a 0x34215801b02b6 0x38c11f86228047 0xa3404b80dd0c12) (w 0x233c284890b055e 0x209c3228cc50392 0xb1c3ed88251046 0x2a0434087d30e7a)) (q (w 0x22743b780ac804b 0x5c433f824707b2 0x332017c2c70856 0xbc194889b14e6) (w 0x7f4540866f0546 0x1d445048023004a 0x10ac00d8027058e 0xbe006801d11ba)))) (q (q (q (w 0x17240568057108d 0x1f4c39e842b02e2 0xb7c0d482c70cfe 0x21bc0568870807b) (w 0x10ac0b8803d08a2 0x704034403d91ba 0x211c00cc01900e2 0x240431187f110f6)) (q (w 0xca4184830714e6 0x19bc163842b007a 0xbc46e81fd1502 0x1b545048023004a) (w 0x6c2b886fd0ea2 0x7446e842b004e 0x72011c2c7001a 0x9740b2402595c6))) (q (q (w 0xc142a782df1456 0x2eda017c5e70bc6 0x10fa01ec02f0b62 0x2f3c26083ef06d2) (w 0x1f4c39e8451198a 0x11640cb404b858e 0x210c0da80570c96 0x97412f804b10de)) (q (w 0x91c11f82430352 0x2374215867f05be 0x6fc52e404b858e 0xca45bb86230e42) (w 0x4fc01e804b060a 0x137c2df87090ae2 0x2e2201ec8dd03fa 0xf941ef80570146))))) (q (q (q (q (w 0x12c0d480ff0212 0x15c433f82df13ca 0x137c16388dd0856 0x1eb43cf80188097) (w 0xc2c18389010c46 0x2d5c02583290612 0x56c01e891f07b2 0xb1c011802503fa)) (q (w 0x237421580270002 0x2a0433786fd0daa 0x66006801d0036 0x9a4011c32705bd) (w 0x640fa402582b6 0xf9c3ad4019803a 0x1a5429587610276 0x6401387d3024e))) (q (q (w 0x52a00ec2c70036 0x66c0458a2d0852 0xc1418580ff0f6e 0x640138013176a) (w 0x74448882f0036 0x270c01b4013801a 0x4e00d801d0026 0x33a00ec3e70235)) (q (w 0x16fc38482a3005e 0x130c22388cf0b3e 0x740b8800d02b6 0x6c01380190026) (w 0x30540174037858e 0x89401284c30d46 0x16fc01b87091122 0x640098171003a)))) (q (q (q (w 0x4e00d800d004e 0x145a00cc261061d 0x90c00c40259682 0x79c2e382ab042a) (w 0x239a00cca810d02 0xdca013c1f7047e 0x79c2e38019061a 0x6c2b88a3b0a16)) (q (w 0x72441287db0b7a 0x9c3a889a31412 0x209c0098a810cde 0xe401bc00d1052) (w 0x4c00682a309a2 0x318c0f4871e807b 0x2602025c51909ee 0x146402584d50afa))) (q (q (w 0x341518823007a 0xe8201ec0130036 0x48c2f583d90686 0x182c4c7886500fa) (w 0x8c460085d503de 0x1dc43d78307045a 0x6940e481c7017a 0x49c3b081e70b8e)) (q (w 0x1a5405889ad18ae 0x1a04472866f0fa6 0x268c13480871502 0x4c01e801b0ea2) (w 0x63c3ca404f801a 0xb1454086810cde 0x13c02bc2c50f26 0x134401c803d001a))))))))) (q (q (q (q (q (q (q (q (w 0x13e009800d0546 0x111c447802f10e5 0x12c26a85ab1302 0x16fc384804f0a32) (w 0x6c00682a3007a 0x1354025403d8026 0x6c009800d0546 0x7241f38770809f)) (q (w 0xf400d89ad05c2 0x2a0434087d30d2a 0x3401b8057006e 0x3415184d10072) (w 0x284412640378026 0xf401b851907b6 0xde009801b0546 0x1e044c4403d95c6))) (q (q (w 0xdc215803d04d2 0x237401e82690046 0x72011c037001a 0x8c00980ed02b6) (w 0x30201ec0370036 0x69c03a82b10466 0xc9c5a482ed01fe 0x74134803d0656)) (q (w 0x1a0430c89a310aa 0xa8c54087510cde 0x12e400980ed001a 0xdc0b8801b0046) (w 0x3415184d10072 0x76027800d8026 0x26043f78a1100fd 0x3428c801d0b56)))) (q (q (q (w 0x3600d8013006e 0x1a04165804301c9 0x4e37e86d51502 0x6e4b387610f41) (w 0x85a00ecd210ef5 0x1f4c29488370e3a 0x74c15c40239026 0xde3e887d50f9a)) (q (w 0x34030883d102d 0x1f444d08836807b 0x10e01e83210002 0xc843e9871d006d) (w 0xde000803d0086 0xf543e489770fa9 0xf541b087c8807b 0x343de87d5006e))) (q (q (w 0x2584627404f8002 0x52400d40579036 0x1a544028057101e 0x13c190800d0fa6) (w 0xdc1ea82b88037 0x6e006801b00c2 0xbe201bc00d06d9 0x1bdc264858b0b86)) (q (w 0x268c65c860f05ca 0xc1c18482d30cde 0x7c441b8a810ea2 0x1ab44ef404f8492) (w 0xfe436c85e90f3a 0x157424e84c50de2 0x1f2427280350e2e 0x14cc487804f0fa2))))) (q (q (q (q (w 0x3426f87b90f96 0x400d87d50f7e 0x243c0278c8880af 0x1efc3dc87cb0a66) (w 0x3400d84df0faa 0x2422027c0570002 0x7c441b866f060e 0x1f4402bc2491502)) (q (w 0x7f43e587b909be 0x6c027803d0f9e 0x6e00087bf001a 0x6e00d872f147a) (w 0x203c00689771035 0x3cc43a403d801a 0x3443787eb10e6 0xf6190803c809f))) (q (q (w 0x7e440240698036 0xc840348071801a 0x3400d836d0036 0xd40bf87848037) (w 0x20ac3df88231042 0x15d2034c4d302ba 0x181c38985071132 0xc24039806d0886)) (q (w 0x2324049882d060e 0x21a43f4824903e2 0x1f4c38e8ae510ca 0x1d6540866f0232) (w 0xc1c18482e91189 0x9240f88d630126 0x1f443e687c70d72 0x2b9403a886080ef)))) (q (q (q (w 0x26f41be885500ee 0x34742df816b12ea 0x6c1918081006a 0x1a4269815d0a66) (w 0x1d62af801a80d3 0x7745a7857d13d5 0xdec034807510ea 0x632034c01b0646)) (q (w 0x232437a807302b2 0x20ac3df88231042 0x1de1d987db104a 0xdf43be8ae50f19) (w 0x153c68185490156 0x15c2bc81f305ca 0x1c7433788550232 0xc1c1848975137a))) (q (q (w 0x9242df87d31502 0x14cc2de800d03e2 0x20401a839909be 0x346a03dc01b0646) (w 0x21a438187970192 0xd403b807b0fa2 0x6c19180810732 0x1de03484df0a66)) (q (w 0x87c1cd81b115b1 0x2a745b18a9f0016 0x1a403b84cf09fa 0x2e00d83230102) (w 0x2a034c30b03e1 0x1ad203bc01b0566 0xaea03ec7bf07ae 0x316466c81cf01ce)))))) (q (q (q (q (q (w 0xa141cd899b0012 0x1f403d80a70dce 0x1dc1918081005a 0xe62004c00b0036) (w 0xb600d83230102 0x1dc0168009035d 0x126c51e80098016 0x3382004c01b0012)) (q (w 0x1b42ce86a90e6e 0x26f4147800b80e6 0x24c2df81f11192 0x209451d87b10fba) (w 0x242de800d0fb6 0xc8c00d80810266 0x24c010402d800a 0x1dcc008876f03fa))) (q (q (w 0x1b408c805911c6 0x19bc183830900ce 0x2a040f888370d06 0x2040998249001a) (w 0x2458d8323000a 0x2e32008c02d0036 0x1c2418287bf13f2 0x242df81f10022)) (q (w 0xc8c00d80810266 0x25c2c74011800a 0xa3c00588e107fe 0x16fc0f888c9137a) (w 0x1efc51d87b11042 0x343ed88251056 0x86004801b0b7a 0x16740da850705f1)))) (q (q (q (w 0xb63e9871d074a 0x2dc44e880bf0f29 0x16203bc26d0216 0x1a0c1478309005a) (w 0x3412481f1106e 0xbc2016ca810cde 0x17440e281df03b2 0x221c67d888d001e)) (q (w 0x46403b802d10fe 0x2a0449887090cde 0x2400d85bd0b7e 0x292016c0110042) (w 0x26f41c4860f0786 0x118c14783090386 0x171c23486230b7e 0x1f1c3e7824903fa))) (q (q (w 0x1f2c3e887cd131a 0x16f4010802d0f72 0x4600880090036 0x188c18383090221) (w 0x9240f881fd026e 0x1f7436481a30d26 0x1447981330de6 0x134400d8081001a)) (q (w 0x6c2af882a8043 0x33ec2e889b0805b 0x13444b7825d0abe 0xc8c00d8021005a) (w 0x1f42010c0110012 0x6c00880210abe 0x4b447f88208023 0x208c464806d006a))))) (q (q (q (q (w 0x137c1d988251056 0x2d8c540866f0232 0x4b2010c01b09aa 0x16600d84d516c6) (w 0x9241d2865702ad 0x1f4c38e84df001a 0x21fc32b886880ef 0x84027805900ee)) (q (w 0x2a04337811909be 0x174400281328043 0xb403a888d026e 0x2a0433781190042) (w 0x4400d8081001a 0x1f3a010c3230012 0x1ee43e587d101e6 0x4426f80210f7e))) (q (q (w 0x762010c009001a 0x19bc0fe84c703be 0x23c514402d9502 0x8400d8837057a) (w 0x30ac1eb8774809f 0x2234373800510d2 0xc8c040882b014e 0x13c01080090036)) (q (w 0x1ee426f8056800b 0x1f4400680110f96 0x1efc00487cf03fa 0x126c51e8005800a) (w 0x534002c0050036 0x25aa004c01b09a6 0x6c002819d088e 0x8622388bc8023)))) (q (q (q (w 0x6c002857d0339 0x3bc0168b26809f 0x1fac43886c1038a 0x840fe804f10de) (w 0x16f42df8709137a 0x140ce80090ae2 0x323a010c0110036 0x185c002802107b2)) (q (w 0x2792004c0090dfa 0x21c446181c5005a 0x24027886f0fd6 0x15c42de85bf0e12) (w 0x84008801b000a 0x1ffc67f85ec8013 0x15454e8c3f0ad6 0x14645b6816709aa))) (q (q (w 0x14191801b0012 0x6c0b380048013 0x134453f8b5e8023 0x6c0ce83770022) (w 0xc8a008c009000a 0x6c00280110152 0x13c3e440098012 0x1600283d50012)) (q (w 0x6c002849b147a 0x345228804800b 0x2312004c00502a6 0xdf46b182e9022a) (w 0xc2401a808502d6 0x1bf423486df060e 0x205c409880d0492 0x14004800d1022))))))) (q (q (q (q (q (q (w 0x1419084d302ba 0xdf42f5880c8023 0x188c23187a104c6 0x31b440a824909f2) (w 0x1400688170c66 0x8419080048043 0x1eea004c0090022 0x24002800d00ea)) (q (w 0x270433385dc8013 0x7c40f982bd060a 0x137c0228057106e 0x20443eb88050036) (w 0x6c56d800d102e 0x4600283210012 0x204440b8c6d00ad 0x137c00688050fae))) (q (q (w 0x1419080110012 0x460b3801a8013 0x144c198854f1339 0xf4466482bd132a) (w 0x16ac01c84c509a2 0x6c1d9805b008a 0x440068815100a 0x2600283210012)) (q (w 0x205c0a480690f41 0xdb40044011900a 0x1ef2002c00d000a 0x26002800d00be) (w 0x1f443e482490409 0x1e0048005000e 0x92441b8a2105f1 0x205c1a0881b008a)))) (q (q (q (w 0xf140038321001a 0x206a004c007001a 0x1c190800d0682 0x6c00480648037) (w 0xf14003800d0f76 0x17ca003c00d000e 0x263ea89a110a2 0x46003800d0021)) (q (w 0x1f543e682010fa1 0x7b45e6401b8002 0x29d45088a670692 0x8600380f1000a) (w 0xb6002863d0f7d 0xb434180210525 0x1c0788a0101ee 0x6c3a9893d09a6))) (q (q (w 0x12043ce4021800a 0x7c41d289d70616 0x46401680398492 0x266449e802103ba) (w 0x4aa010c0050ea6 0x13e00380f10826 0xb4027803903b9 0x1d4c4cc893d0232)) (q (w 0x8601080050036 0x1450080f70d05 0x275c0f84039805a 0x3c468881dd0c72) (w 0x1401680070072 0xef2010c0210036 0x3dc35f835109c6 0x7c4185879d01e2))))) (q (q (q (q (w 0x1f343e187d10492 0x24f4361802d0042 0x1c00d87531332 0x6e0088321000a) (w 0x8e407b80f10ef5 0x24f400280ab03b6 0x8641b82490ea6 0x153c0108d030c61)) (q (w 0xc240fe82e50af2 0x15c18283070616 0xb408c81f1074a 0x137c003800d0492) (w 0x24f44cc85bd0036 0x10c3a889a30ea6 0x27ca00dc0110642 0x1f444bd81dd01e2))) (q (q (w 0x6c19080051502 0x1e00380110086 0x464d480790039 0x228200dca3d000d) (w 0x1c12481711342 0x184190801b0002 0x1cfa00ec00d000e 0x3400380610002)) (q (w 0x4c400d401d803a 0x1a00dc007003a 0x1c01b801b1102 0x1f24372888e800f) (w 0x6e000800707ce 0x6c3ae89a1024d 0x6ac51e40018002 0x17a000c001000e)))) (q (q (q (w 0x3c407b401b800a 0x185c0028175021e 0x156a00ec0010dfa 0x444d4868301e2) (w 0x7437e861700f2 0x437e86170322 0x1601a801b000a 0x263a008c227131d)) (q (w 0x1400080070dd6 0x5c46718a3c800b 0x60038001000a 0x2002c2cf0925) (w 0xc84038401b807a 0x341b6801b0002 0x124c234401b8002 0x28ac082853f074e))) (q (q (w 0x1c5c319881518da 0x1c343c180ab1512 0x134c3e987530d2a 0x201401b85bd0ae2) (w 0x6c00088110fae 0x93200ec00d000e 0x1c00d801d0a32 0x4190800d008a)) (q (w 0x74206801a803b 0x16ac0174007800e 0x1c40a87530e1a 0x34402801d0036) (w 0xb8c000c0010642 0x361888000800f 0x200dc27d0001 0xc54000401d8606)))))) (q (q (q (q (q (w 0xb600382028043 0x2017c31d0001 0xbfc0004035863e 0xe61808000806f) (w 0x201ec2f50001 0x1c499404385ee 0x1565ba8000809f 0x250202bcb470001)) (q (w 0x1c65a4059800e 0x196562800080bf 0x472034c007061d 0x81c0004071800e) (w 0x17602e800080eb 0x203bc9050001 0x1c2c000407b825e 0x1fe575800080fb))) (q (q (w 0x9ca040cc470001 0x2dcc0004083800e 0x61418000810b 0x5e2045c00704dd) (w 0x1c00c408f800e 0x1e003800a8033 0x2e01080530101 0x25c04c86330b1d)) (q (w 0x359c445405381a2 0x1ee03d881e8103 0x185c0b0801713a1 0x3ac40740178dfa) (w 0x320416380228123 0x1d4c49e8d3f106e 0x214c31381f30047 0x9244738ca2812f)))) (q (q (q (w 0x1843a9893d03e6 0x257c642409f812e 0x27c053c7d11662 0x24ac04b842b00c2) (w 0x23c0b040978ea2 0x8e0118626811f 0x23c494409f90a6 0xa3c119804c811f)) (q (w 0x21c41b82491192 0x1d5c04981d70c4e 0x74000818b04ba 0x27c0d38529060a) (w 0x1d4c42989bd127a 0x13604b84d30b7e 0x153c0da81e30ae9 0x6642dd85e9041a))) (q (q (w 0x4039806d0126 0xc1414783a51192 0x14a441b82490232 0x1d4c49e87d30e3a) (w 0x25c02688530c4e 0x1e4c4b38048809b 0x122043c06102fa 0x21c3e687d5121a)) (q (w 0x1d4434a893d1256 0x12603087d30ea6 0x7401089170311 0x860b88489015e) (w 0x111c67b8555115d 0x60c0be86d10f26 0x1f52043c42b01b6 0x12404387cd15aa))))) (q (q (q (q (w 0x1d4437f892b014e 0x10ac03080210ea6 0x72010c097009a 0x239c3c9404d84ba) (w 0x24c27840878492 0x7cc11980978002 0x278c0378087013f 0x20dc14783050d2a)) (q (w 0x2a04306807303e2 0xe943a9893d0232 0x21e3e9871d0492 0x5cc2718ad3000d) (w 0x9243e9871d0aea 0x2a63a9893d1a7e 0x6d405280d30d99 0x24f469f80a90432))) (q (q (w 0x7c441b828f0ea6 0xe94540860d00da 0x27c3e9871d0492 0x20343ec801503ae) (w 0x204c40487070316 0x160c3068073010e 0x2a0401085bd09a6 0x26f437e86d50c2e)) (q (w 0x1d4c49e81190b7e 0x7c441b828f060a 0x1f4c38e8249074a 0x84432f805e813f) (w 0x724473806f00bf 0x14cc04f87cd0f7a 0x1d4c49e81190d2a 0xe940f88837051e)))) (q (q (q (w 0x27e3e9871d0492 0x20340f9809b0501 0x14c470800113a2 0x18cc40a80070126) (w 0x842de860d010e 0x4642df89bd1502 0xa3c1828753127a 0x9241d281f1106e)) (q (w 0x1e04f87d30e3a 0x1bc0f988f5012d 0x1f3c0e488e712b2 0x27c00387cd0f7a) (w 0x464182828f074a 0x24f40f888370492 0x1f4c3a986950e3a 0x21e4f1877c800f))) (q (q (w 0xafc60084f108d1 0x36c64286cd11c2 0x21a466c801503ae 0x25ec03987070316) (w 0x185c49e892b011e 0x134c37e87530ea2 0x205c3e8887f0ff2 0x14cc0038b31110e)) (q (w 0x35c18680e2812f 0x3a40f3824300a6 0x9c28580190b8e 0x26f449e86ff04ca) (w 0x22342df875304ee 0x221c5988097001e 0x1fe443f87d1102e 0x1e01085bd000e)))))))) (q (q (q (q (w 0x6613082bf0555 0x8400380ed1479 0x157402185e8800f 0x8600384d313b2) (w 0x8c404bcc791251 0x27e64081c91516 0x3004485826b0b39 0x2a63fa889110fa)) (q (w 0xdf413283c70fbd 0x144231834b09b2 0x1e405484c704ee 0x24f433588e700c6) (w 0x1d4449580190ea6 0x14426c80e28153 0x23c02980d70486 0x1bf430b892912b2))) (q (q (w 0x1d4449580191346 0x2042854051834e 0x11a454582111106 0x69c028822f0b8e) (w 0x1d4c37f85710152 0x8ea040c7511346 0x300406b80e30b3a 0x2a2c0eb82af04d6)) (q (w 0x221463e82c71216 0x2043f8887b1116 0x24f4058809f0032 0x27e3a8892b0ea6) (w 0xc1423480050661 0x118c2a783a70bd2 0x163e98695170a 0x2a6119822d0451)))) (q (q (w 0x168c339808b0b15 0xd3c071800301c2 0x24a44048053003e 0x1f4c34a822f07b2) (w 0x1a5c3b187511346 0x13b440a81ff0fae 0x204405484e90a12 0x1d4c37f86331502)) (w 0x39026 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,56826228947471803238989939),(1,328071086296066243156408671549475363487775),(2,299616250072443103528712683552),(3,72544035498905755708506227),(4,9150296691430382034974),(5,120410349068445),(6,1548469),(7,8855491124144945102947),(8,1121528808970534942),(9,8522940745993075220505),(10,1491030),(11,17594266632199),(12,1396179110094872614),(13,98415552807026),(14,103366039781530),(16,71032878224387469240123507),(17,74962256289190362088734751),(18,2434166482744992814041768730624034),(19,1360145918250639405),(20,132506923581645),(21,72846451146484938330005536),(22,1342130966025822218),(23,183),(24,544988887064707104),(25,16175161525),(26,159),(27,1466523),(28,1400987),(30,1548467),(32,58830448975883),(33,1548459),(34,119309226369078),(35,9187564043224971616371),(36,614087779435502932328415313953),(37,1121528813870399670),(38,103365502779443),(39,123157987172448),(40,318542514434560523338573462231230783414286),(41,916146359717950851494646571027),(42,2039989),(43,1933467),(44,168229104672791),(45,136905372663886),(46,1008893187882836001),(47,50180507023905007173686413099050254370),(48,12214255649),(50,15168086130),(52,30225396227354094496661532),(53,9187280252119097729046),(55,1441214006856851488),(56,27202085446041802861789190),(58,129207784521867),(59,15235260584),(61,1013430323420315681),(62,12684869665),(63,1999005),(64,337600155725597331029268999393696794542111),(65,4206249492763375829023),(66,1999029),(67,11806627838041335791646),(68,616566683415317489398374965363),(70,1121528814205984944),(71,708133742805734300772947189774),(72,767597786022712930382746370079),(75,8485961671307103035406),(79,41210956509472330448201553975399677983),(80,9150287688078612226075),(81,986400482003206258),(82,31133529438102815655477258),(83,6288161067935538878933655857324087),(88,16174653495),(89,1040430481513177223),(92,1288047087694594065),(97,517963990832963606),(113,32342455257716895141478406),(116,8855473083357954768918),(118,136904298446881),(120,136904298438801),(123,113260302041103),(124,43432857034774),(126,12617969311018801094687),(129,1085496710933176352),(140,20268843043),(144,136904970084466),(146,33798563564536711057407633580128467764726517219334),(150,75264487762128769931346035),(154,544998782669348889),(160,96723216235223459558146080),(161,819741995747762190),(163,9150404802557564420126),(168,193140409412957761349448032266),(170,19109822904840388575423500195379535894),(176,1288047087694594062),(177,1288047087694561294),(179,136905372819663),(180,6774572423133787505700802631188494),(182,131951999451169),(195,15100805209),(196,123155906789409),(197,15772434605),(201,1787947744971800582),(204,1823976541990764550),(206,1121528812863611038),(207,126450682568735),(218,14905419600110310195234),(220,1117025212631547920),(234,1040455772025569414),(248,7583793184),(260,75259875432023017860251670),(261,128654404575370),(267,13577348635934461501497),(270,132505042878480),(299,16106528792),(301,101716705247376),(306,284758551601791832739608313890),(312,8486322015908114587678),(314,1841990940500246534),(315,517972787932479526),(328,289708195437664667596891717671),(332,136350045495326),(339,93697580736253238857621534),(340,247724370401951767),(342,1121515068162900152),(396,792356587435848599388837314592),(409,175925887369248),(427,12027664488512367419398),(442,127008761258150),(453,12175256455500821782538),(460,129207314800774),(466,202317723639856),(470,927827290380050463),(479,16711647346),(489,26599578134303431016497166),(496,63779392602162),(497,15101231249),(500,1288072926217846806),(502,810742502202261534),(523,11807001703885046210592),(533,704545),(538,1008919576832491553),(542,111834161457776018038775858),(544,1540279456911474710),(545,1751918947952836614),(561,58830449360938),(566,11437233557518913028111),(575,1080963973643952151),(578,14942272545964605792262),(589,136904298848289),(590,132506923524303),(596,132506386399347),(600,12215107607),(601,4243233078744013463607),(603,1625818158386462726),(607,8671010155020405497970),(615,129208120270962),(617,15436898419),(618,15705333875),(632,50180385232885341968700090921890496518),(633,11437499269896189689875),(645,4126125166018348756271647798104106132606124066),(657,132506923581613),(660,1117024661197520928),(673,9150666037732418633760),(682,15101263905),(695,128657961640050),(698,202317723697256),(699,1657386792527921200),(700,202317723697200),(705,819698566112215071),(714,9150666050928169631776),(718,1823976542863245327),(732,132504574460085),(735,416),(739,3758489632),(742,1693419988130136120),(747,3357699275819103510550),(759,1008926173902356513),(767,14351814606019314769930),(778,66528037625904),(779,3514655),(782,1121528814138654798),(785,3221569574),(787,9150666024533581103135),(790,8671010166567827783815),(793,8634112154473641828406),(796,43432857034778),(797,3383583),(801,1117015865104793657),(821,56628540162062),(823,3547439),(827,126450682765367),(832,3547447),(836,1441218404903288849),(843,15975330746489054158865),(847,3547457),(850,3318087),(863,13577884589029197217822),(866,3514703),(870,122414291183437625738649622),(872,1042420474522404676952757035030),(874,3514711),(878,15772262570),(890,19109721485375612037220243545558081558),(894,428),(895,3481959),(900,3416427),(916,1117021357562339383),(919,123708950954017),(928,1080950775745871902),(931,120410818887794),(936,420),(937,424),(938,136903291977842),(939,98968060395688),(1001,413),(1004,819754099772031030),(1008,927840490828922958),(1017,119852807495711),(1025,124259109585010),(1039,10604478497),(1049,355814609279770649),(1051,7583760416),(1054,136351656583200),(1064,1116979574979878942),(1066,203424281813093),(1071,13893181585),(1077,436899197472727065),(1083,175929444237368),(1088,10604380193),(1106,30238918754318),(1117,20267163662),(1124,4169414539314941124622),(1138,3547423),(1143,175929444204576),(1146,517972787932028935),(1157,1396182408629731366),(1158,819742001720664094),(1172,17594266599438),(1173,3449143),(1180,120410416455834),(1182,3481903),(1183,927841589400092687),(1190,792356587435848585646619344928),(1192,132505043976225),(1196,56628540211214),(1198,1116992773749678110),(1201,1117015865104736310),(1203,16644489273),(1204,16711876722),(1212,1008919576832638991),(1213,1080977170870697999),(1220,30790016974870),(1222,8633787858466026315806),(1223,1121528809910419486),(1225,1540347076943732758),(1227,544983387359035417),(1232,136350045511710),(1233,3449203),(1239,9150670538033914617971),(1245,1612345298024710199),(1249,16643465271),(1250,1482931),(1251,96723216208173269390852128),(1254,9663946783),(1256,17594266632214),(1260,132506923581610),(1268,29922832695026112912244742),(1272,1058470171474780360),(1281,16712040629),(1284,3449191),(1306,15101141152),(1310,15033679905),(1320,819734300642762767),(1322,132506923376816),(1344,432),(1349,66524144861216),(1353,12214067223),(1357,1121523315976634537),(1360,124256962101362),(1363,1121530463808970968),(1373,1777852),(1374,17044175241230),(1382,12618090910408166268950),(1385,12618090908207934595091),(1400,202317723312173),(1401,1666466567536140370),(1405,1080950781652107279),(1408,136350046027809),(1414,136905037021384),(1419,1085496718316085393),(1428,30788406132753),(1457,1121523315976560841),(1461,1121528813870399704),(1467,14295728242),(1470,1121528814138753193),(1473,136351656050720),(1474,517973337956999210),(1483,108203325485551235583762470),(1484,16175161532),(1505,12027736552154121953286),(1510,16711753912),(1511,7748434218219788238904),(1515,16711647413),(1533,1747451634491203618),(1536,1819509228529131554),(1554,767614100285683726121861111835),(1565,113254932619319),(1582,1035941176207327271),(1593,66528037232672),(1602,11437373169657520111647),(1617,126454441230369),(1642,1117005969499996217),(1646,100956448811631300242178062),(1648,112443752355270242096021554),(1649,136905372737696),(1658,891425031574052344718489354278),(1659,13208386729564038815799),(1695,166033839439910),(1700,113254932422687),(1714,1085462078800461854),(1732,1747458235386396716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2537134 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xc2c183d91011 0x205434b8763000a 0x204440986331036 0xe540809f0fae) (w 0xc14026c1f30099 0x26340e480050556 0x1f543e7890d028e 0xc3dc87cd0f7a)) (q (w 0x1c01087511256 0x160c11e8a548007 0x15744c7861d161a 0x2122002c5230052) (w 0x1d7a010c77307b2 0x136413287df07b2 0x19c0108cf704ee 0xa60e4866b00f2))) (q (q (w 0x33dc01384d90a15 0x8bc01085c7098e 0x69c028807900ce 0x16f42b881c90052) (w 0x268c3a986ff127a 0x20cc3c940218ea2 0x1a5c3b883d9108e 0x2a0401087f110f6)) (q (w 0xe9c2218d888043 0x8ec5c284630396 0x12da014c753127a 0x8b413b8cf506a6) (w 0x104121823f0052 0x3e403c8583012a 0x18cc40a805b0c72 0x843eb8813008a)))) (q (q (q (w 0x1d4c37f85bd0ae2 0x1ef40588d648043 0xc2de80050042 0x23a001c00709a6) (w 0x24f437e86171176 0x17fc15740058ea6 0x1f7c00c8a8b17f6 0x1d444958cd5108a)) (q (w 0x3212014c06d00f2 0x33d41b4835703c6 0x1460e489bb09d2 0x19ac0f081f70049) (w 0xcac4ac402592b2 0x27341ec8d4880b7 0x24ac157805b00f2 0x18406d81c90ea2))) (q (q (w 0x67c00380030856 0xa9c3ea405b8006 0x1d4449580610856 0x134c291898f0f9a) (w 0x12cc4a887c28117 0x16c3e6808b0f9e 0x1c001842b00c2 0x2e0c11780228007)) (q (w 0x222a002c533000a 0x154002888718e6 0x17c69f40058006 0x9240f888ef0586) (w 0x1f343e881c9000f 0xa1c00287b90f96 0x24f43e986950006 0x15da002c5330ea6))))) (q (q (q (q (w 0x16dc2a785df0a02 0xaf410b881b1406 0x9240f888ef0047 0x144098045102e) (w 0x1f4c38e86950006 0x16e1b48150800b 0x55467b827703fe 0x34fc19283b3074a)) (q (w 0x23bc08c82c30282 0x2f5c29485950c4e 0x1f4c38e8695001a 0x7243a986ff127a) (w 0xc145eb888a80bf 0x221c0f888ef058e 0x17e3e9869500be 0x9ac15880990b1d))) (q (q (w 0x34fc4ac88f501c6 0x72467b85070492 0x1f343e887cf131a 0x24f4143805f0f96) (w 0x268c49587530dfe 0x2f5c40d405f8ea2 0x7c412483050c2a 0x1402f8813102e)) (q (w 0x72431140058006 0x1d4c49e823680bf 0x1401980028117 0x25606884f2811f) (w 0x167204cc6770b8d 0x300404b8231012a 0x24ac00182870132 0x1f3443d87f10ea2)))) (q (q (q (w 0xb41088332812f 0x1acc3828051098e 0x1e40c982750cc2 0x7242b8809500e6) (w 0x263c01d81a70b7a 0x2044ae402d8376 0x7412e82ab005a 0x1a5402f895903e6)) (q (w 0x24ac3a986ff0fa6 0xb600681c90ea2 0x994135801f01c5 0x257413b890b055e) (w 0x1ee43e587cf1aca 0xb402a82430102 0xa1c0dd80970392 0x1d4449580050006))) (q (q (w 0x14c052402d811e 0x8e449481ff03ee 0x268c3a9893d0116 0xf64528403b8ea2) (w 0xa1c01d893f00a3 0x20543de88131022 0x29400f84ec8077 0x58402980410332)) (q (w 0x1bfc37e86171252 0x1063a889a30ea6 0x8c4117826509d9 0xec11f8c010082) (w 0x204c3de8633102a 0x1bfc01687d71022 0xa1c002808f0ea6 0x17410540058006)))))) (q (q (q (q (q (w 0x16e400e82a1146a 0x3401989c5010a 0x140b880030376 0x1f5404a8198803b) (w 0x136428381b506aa 0x9dc0ff8b970232 0x12469f8cf7004e 0x328c5eb81c9014e)) (q (w 0x24f437f892b001a 0x18400e87530ea2 0xc14380050856 0x134c01c89d88007) (w 0x7606d8014800b 0xc07f802793a2 0x148c20b8d64805b 0x24ac00c80070fa2))) (q (q (w 0x1d4c3a88695127a 0x1f2c3dc85330fa6 0x134c01687cd0392 0x66434282d6805b) (w 0x75c00a80d30192 0xa3c10b80230fb2 0x1b4124883703e2 0x185c38e81610316)) (q (w 0x1bf43e989d1002e 0x1ef43eb80ff09a6 0x1440b8813008a 0x542002c02d0006) (w 0x5e67b82770a0a 0x3c4dd805b09d1 0x7243a986ff0ff2 0x8e1328276801f)))) (q (q (q (w 0x860e480210101 0x1a00bc1c9002d 0x46400b887d0032 0x1e4c0e48021001e) (w 0x18e40b080c700da 0x1f4c34a80ff13a2 0x2a0434088e50cde 0x492003c7511412)) (q (w 0x8bc54585c703c6 0x282467b89a311ea 0x6401181f70ea2 0x3e54086810392) (w 0xabc135801f0331 0x300401282c71216 0x6400782390492 0x7fc54086810cde))) (q (q (w 0x282467b83690046 0x26340e482770ea2 0x1f343dc87cb0f9e 0x1e0028003000e) (w 0x164147861519c1 0x1a5447781f10492 0x3e3a889a30fa6 0x3c00bc3d9102d)) (q (w 0x2e43b188130c66 0x1cdc33a86391012 0x268c4e880530b3a 0xc07f81610ea2) (w 0x1f5c0028a8111ca 0x13c2002c0070f7a 0x7c40378249074a 0x19bc3e9871d0d2a))))) (q (q (q (q (w 0xac415782891502 0x4643408073012a 0x175a003ca810cde 0xe9c1e3838b0696) (w 0x1c24231853b06fa 0x1c742bc400f8b7e 0xafc4c4401f8fa6 0x1adc00789e904c2)) (q (w 0x1cc03680630326 0x704119815900f2 0x10741b38290801f 0x2b4c4c4844107c2) (w 0x1544007809b013a 0x8c41d2801f0aa6 0x1b543e9871d000e 0x2a0433781190dfa))) (q (q (w 0xf5c43a400782b2 0x4b4434800f8dea 0x1c57d862716c6 0x1e426a84df002a) (w 0x564540866f0232 0x6d2003c005004e 0x2c3d2401f95e2 0x24c08088410002)) (q (w 0x2f5c00f859d0d9a 0x7c403782bf060a 0x2114425854311de 0x1f4c38e869500f2) (w 0x2a04337811911ca 0x7a000c15901fe 0x4b415f8867090a 0x23bc0f8806f16c6)))) (q (q (q (w 0x1c446887d0282 0x1408c80270002 0x1c7434a807309aa 0x6540866f0fa6) (w 0x220c0718c010469 0xabc00c82c70586 0x8c454581b8800f 0x19c039859d000e)) (q (w 0x12c54086810cde 0x2622003c15909aa 0x564003809b1386 0x3092003c4d50096) (w 0x1c0d381a9034a 0x2a04340866f004e 0xa41188a8a800f 0x11b2005c079109e))) (q (q (w 0x1c0ac89c70e52 0x4025800b004e 0x1f4c54086950d02 0x8e2000c4d5000a) (w 0x7449440078552 0x21a000c0010017 0x663e887d30d2a 0x26bc1f640218002)) (q (w 0x13540df84f70a3a 0x2a0434084b1055e 0xf940a3830512ba 0x1a243ae84d50096) (w 0x1f4c34a80b11aca 0x601080050002 0x8600081430f79 0x8449f80510f79))))))) (q (q (q (q (q (q (w 0x15b42f440238002 0x2f5c2da87d90692 0x20f45b18a9b0bb6 0x20dc0f882bd060a) (w 0x8449f8023102e 0x1426a8001008a 0x2c40818d648003 0xe6200cc0190002)) (q (w 0x1a544a640218c5a 0x740b180f90c76 0x1f8200ec0010032 0x3dc5cc800d162e) (w 0x64002801d00f2 0x1b72006c0010162 0x12a45e683490086 0x11c2f1825b0b6a))) (q (q (w 0x1574006804b011a 0x3600280010162 0x19bc0638257000d 0x3400c8a811252) (w 0x1e461d8836800f 0x64006800712f6 0x2b4c5e180fc800f 0x7c352859d07fa)) (q (w 0x19bc38e8119074a 0x1f4c16182bf0daa 0x20dc0f886fd1502 0x3a006c0730492) (w 0x1fe406d83b309be 0x840068afb10d2 0x540b3800b00c6 0x64002800109be)))) (q (q (q (w 0x62007c0070766 0x34313400b8016 0x6400284df0016 0x5400780070766) (w 0x21b418c80a08017 0x2a044e8869f082e 0x5406d800b093a 0x400c8007001e)) (q (w 0x1f5c4644007800a 0x1dc2f4400b9022 0x205c2ae804b16fa 0x114000893f0016) (w 0x1600280070f7a 0xaf41e6885f0559 0x92446485c714a2 0x114002819d102e))) (q (q (w 0x1c40887d70f7a 0x202454980f8800b 0x1ef2005c0070f7a 0x1c40887d71192) (w 0xf4c1ea8962801b 0x20341fc84b1002a 0x40068817093a 0x2c00a80050f7a)) (q (w 0x20f400b4001800e 0x14005800114a2 0x1df2000c0070f7a 0x2bcc5534005826a) (w 0xfe4566844716d6 0x60178000800f 0x136426d857510fd 0x361cd80748017))))) (q (q (q (q (w 0x9ac1fe843d15a5 0xfc0df81c700e2 0x25e41f4808b0472 0x1b5430b80db086a) (w 0x268c540866f0dfa 0x207a007c42b0ea2 0x19bc08c800f0112 0x60c0b8846f1502)) (q (w 0x40b6824902ee 0x22c07f804c801f 0x13c4bc83e90412 0x3b40c484350bde) (w 0x10ac37e861701b6 0x5b40c18249001e 0x1ea007c00100c2 0x451e800102e2))) (q (q (w 0x22c1088068802f 0x92443b82610382 0x21d44bc8091190a 0x60c03085550c86) (w 0x464340869f02ee 0x1c740058a810cde 0x1b44223842b0fa6 0x36c00780170ea2)) (q (w 0x2e000842b00c2 0x1c0b4844b1601 0x1b544d1810d10aa 0x1d4455e80c30d8a) (w 0x229400b87f30dfa 0x36c0058d4900f2 0x1e000842b00c2 0xeb464280f119a9)))) (q (q (q (w 0x3dc03c897918ba 0x60c5408abd0d02 0x4215806101b6 0xbc003800301fe) (w 0x1e51e80008007 0x5c43a881870da1 0x5c215806101b6 0x1c00080030936)) (q (w 0x167c03f4003805e 0x2e3e9873d0b9a 0x3c407b8cdd0d7d 0x1b141248007103e) (w 0x1c74540866f0dfa 0x1f0c00087d10fa6 0x14030400f8006 0x421580030faa))) (q (q (w 0x1c397800f005e 0x3b400440058002 0x421587d1000e 0x1600180050f9a) (w 0x1f544d088510015 0x1c002881f19c6 0xc000842b02e2 0x2ddc1f14001806a)) (q (w 0xe000888100fa 0x20c3c482c51011 0x5425880f91012 0x1e51e80058002) (w 0x1f4405880311ac9 0x1ef41628015106e 0x28f4003877d0f92 0x1c0018004800f)))))) (q (q (q (q (w 0x4400987d4800b 0x443ea885104e2 0x400a88370fa2 0x1ef43be82c50f86) (w 0x1b544c98bce8013 0x21444cb86fd04ba 0x220425880f11602 0xb14004842b103e)) (q (w 0x1c002877d0f7a 0x1601a802f0002 0x3a2003c0010241 0xefa004c83708fe) (w 0xddc235400b807a 0xf455d400f8842 0x44b4800f0eaa 0xdd405981d4801f))) (q (q (w 0x200c0c589f106b6 0x401784cf1542 0x4e00480148023 0x6c3ab835f097d) (w 0x44032800d0316 0x4a006c001099e 0x34017800f12ce 0x259c004400f800a)) (q (w 0xbc00a800f000e 0x1f52003c005001a 0x263de87c90056 0xf643b6886b0ed5) (w 0x540048b29043a 0x59c1ea89670962 0x140178007093a 0x111c005806a800f)))) (q (q (q (w 0xbc258801512d2 0x20dc40b40098002 0x2c04187408017 0xbc0048967002a) (w 0xdc3a3400b8002 0x3600083490146 0x342b480571271 0x3e0008082801b)) (q (w 0x1e0c406886b101d 0x1ef2007c02f001e 0xf44006800f0532 0x244b3800b002a) (w 0x42b78005005e 0x28f2000c005000e 0x1a80010006 0x0))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h32 h55 h59 h61 h76 h95 h96 h97 h104 h107 h110 h114 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2537134 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4013,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1043,Z2086,Z3318⟩,⟨⟨Z333,Z4147,Z333,Z333⟩,Z1283,(R Z2300 u61 61),Z3579⟩,⟨Z619,(R u95 Z1487 95),Z2647,Z3793⟩,⟨(R u32 Z785 32),Z1855,(R u104 Z2904 104),(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4055,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1113 82),(R u98 Z2145 98),Z3384⟩,⟨(R u65 Z440 65),(R u82 Z1334 82),(R u63 Z2385 63),Z3620⟩,⟨Z646,(R u127 (R u95 Z1598 95) 127),Z2682,Z3829⟩,⟨(R (R Z824 u76 76) u96 96),(R Z1901 u97 97),Z2968,Z3944⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4104,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u23 Z1186 23),(R Z2193 u59 59),Z3464⟩,⟨Z515,Z1398,(R u104 Z2479 104),Z3683⟩,⟨Z675,(R u34 (R Z1729 u2 2) 34),Z2732,Z3861⟩,⟨(R u23 Z922 23),(R u104 Z1985 104),Z3085,Z3967⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4124,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1239,Z2240,Z3521⟩,⟨Z536,(R (R Z1445 u76 76) u96 96),Z2598,Z3742⟩,⟨(R Z748 u31 31),(R (R Z1794 u97 97) u107 107),Z2783,Z3899⟩,⟨(R u18 Z983 18),(R u104 Z2054 104),(R u126 Z3221 126),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4038,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1070 u87 87),Z2100,Z3324⟩,⟨⟨(R Z349 u87 87),Z4155,(R Z349 u87 87),(R Z349 u87 87)⟩,(R u18 Z1290 18),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3591⟩,⟨Z628,(R u32 Z1502 32),Z2656,Z3803⟩,⟨Z790,Z1872,(R (R Z2933 u59 59) u61 61),(R Z3928 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4060,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1121 82),(R u98 Z2158 98),Z3399⟩,⟨(R u65 Z447 65),Z1349,(R u63 Z2394 63),Z3639⟩,⟨Z651,(R u32 Z1620 32),Z2693,Z3833⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1922 34),(R Z2991 u62 62),Z3951⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4109,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 (R u23 Z1191 23) 32),Z2224,Z3471⟩,⟨Z519,Z1403,Z2511,Z3704⟩,⟨(R Z719 u110 110),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2750 u119 119) u125 125),Z3875⟩,⟨(R u23 Z935 23),(R u104 Z2039 104),(R Z3092 u59 59),Z3972⟩⟩,⟨⟨⟨Z309,Z4129,Z309,Z309⟩,Z1248,Z2266,Z3539⟩,⟨(R (R Z561 u76 76) u107 107),Z1455,(R (R Z2616 u55 55) u59 59),Z3758⟩,⟨(R u95 Z756 95),(R u34 Z1802 34),(R u126 Z2793 126),(R Z3907 u107 107)⟩,⟨(R u82 Z998 82),(R u104 Z2059 104),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z3998⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4042,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1081 18),(R (R Z2114 u97 97) u107 107),Z3331⟩,⟨⟨(R u104 Z383 104),Z4160,(R u104 Z383 104),(R u104 Z383 104)⟩,(R u18 Z1303 18),Z2330,Z3602⟩,⟨Z633,(R u126 Z1533 126),Z2666,Z3809⟩,⟨Z795,Z1880,Z2946,(R Z3932 u76 76)⟩⟩,⟨⟨⟨Z159,Z4079,Z159,Z159⟩,(R u23 Z1135 23),Z2174,Z3434⟩,⟨Z460,(R (R Z1367 u31 31) u59 59),(R u63 Z2401 63),Z3649⟩,⟨Z656,(R u32 (R Z1629 u31 31) 32),(R Z2699 u114 114),Z3840⟩,⟨(R u82 (R u65 Z864 65) 82),(R u104 (R u98 Z1944 98) 104),(R u126 Z2997 126),Z3956⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4114 u107 107),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1199 32),Z2229,Z3491⟩,⟨Z524,(R u32 Z1411 32),(R (R Z2537 u97 97) u114 114),Z3719⟩,⟨(R Z723 u110 110),Z1764,Z2756,Z3883⟩,⟨Z953,(R u104 Z2043 104),Z3111,Z3977⟩⟩,⟨⟨⟨(R u23 Z316 23),Z4135,(R u23 Z316 23),(R u23 Z316 23)⟩,Z1259,Z2281,Z3553⟩,⟨Z572,(R (R Z1471 u31 31) u61 61),Z2624,Z3764⟩,⟨Z777,(R u104 (R u98 Z1826 98) 104),Z2859,Z3912⟩,⟨Z1021,Z2065,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4047,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1094 18),(R u34 Z2125 34),Z3339⟩,⟨(R u1 Z421 1),(R u82 Z1323 82),Z2342,Z3616⟩,⟨Z639,(R u126 Z1546 126),Z2678,Z3817⟩,⟨Z805,Z1893,(R (R Z2961 u123 123) u125 125),(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4095,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2183,Z3452⟩,⟨(R (R Z506 u66 66) u76 76),(R u95 Z1379 95),(R Z2456 u40 40),Z3668⟩,⟨Z663,(R u34 (R u1 Z1666 1) 34),(R (R Z2721 u55 55) u61 61),Z3849⟩,⟨(R u82 Z907 82),(R (R Z1979 u40 40) u55 55),(R u126 Z3010 126),Z3961⟩⟩,⟨⟨⟨Z261,(R Z4119 u107 107),Z261,Z261⟩,Z1227,Z2233,Z3498⟩,⟨Z530,Z1424,(R u34 (R u18 Z2557 18) 34),Z3733⟩,⟨Z735,Z1769,(R Z2778 u62 62),(R Z3895 u76 76)⟩,⟨(R u18 Z971 18),(R u104 Z2047 104),(R (R Z3119 u123 123) u128 128),Z3984⟩⟩,⟨⟨⟨(R u23 Z320 23),Z4139,(R u23 Z320 23),(R u23 Z320 23)⟩,Z1274,Z2291,Z3574⟩,⟨Z588,(R u95 Z1476 95),(R Z2643 u119 119),Z3784⟩,⟨Z781,(R u104 (R u98 Z1837 98) 104),(R (R Z2883 u40 40) u55 55),Z3916⟩,⟨Z1032,Z2076,(R u63 Z3272 63),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4014,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1048,Z2089,Z3319⟩,⟨⟨Z335,Z4149,Z335,Z335⟩,Z1285,(R Z2302 u61 61),Z3582⟩,⟨Z621,(R Z1498 u125 125),Z2652,Z3794⟩,⟨(R u32 Z787 32),Z1860,(R (R Z2907 u119 119) u128 128),(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4056,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1115 82),(R u98 Z2151 98),Z3392⟩,⟨(R u65 Z441 65),Z1341,(R u63 Z2388 63),Z3632⟩,⟨Z647,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2683,Z3830⟩,⟨Z830,(R Z1903 u97 97),Z2969,Z3945⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4105,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u32 (R u23 Z1187 23) 32),(R Z2195 u59 59),Z3465⟩,⟨Z516,(R u32 Z1399 32),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3684⟩,⟨Z692,(R u98 Z1735 98),Z2736,Z3862⟩,⟨(R u23 Z924 23),(R u104 Z1991 104),Z3086,Z3969⟩⟩,⟨⟨⟨Z300,Z4125,Z300,Z300⟩,Z1242,Z2241,Z3524⟩,⟨Z550,Z1447,Z2604,Z3745⟩,⟨(R Z749 u31 31),(R (R Z1796 u97 97) u107 107),(R u126 Z2787 126),Z3901⟩,⟨(R u18 Z985 18),(R u104 Z2055 104),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),(R Z3995 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4039 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1072 u87 87),Z2109,Z3325⟩,⟨⟨(R Z377 u40 40),Z4156,(R Z377 u40 40),(R Z377 u40 40)⟩,(R u18 Z1293 18),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3593⟩,⟨Z630,(R u32 Z1503 32),Z2657,Z3805⟩,⟨(R u32 Z791 32),Z1874,(R (R Z2934 u59 59) u61 61),(R (R Z3929 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4061,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1126,(R Z2166 u110 110),Z3422⟩,⟨(R u65 Z449 65),(R (R Z1363 u31 31) u59 59),(R u63 Z2396 63),Z3641⟩,⟨Z652,(R u32 Z1623 32),(R Z2695 u114 114),Z3835⟩,⟨(R u18 (R u1 Z840 1) 18),(R u104 (R u98 Z1932 98) 104),(R u126 Z2992 126),Z3952⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4110,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u23 Z1192 23),Z2226,Z3473⟩,⟨Z520,Z1404,Z2512,Z3706⟩,⟨(R Z720 u110 110),Z1746,(R Z2751 u125 125),Z3880⟩,⟨(R u23 Z936 23),(R u104 Z2040 104),(R Z3093 u59 59),Z3973⟩⟩,⟨⟨⟨(R u23 Z310 23),Z4130,(R u23 Z310 23),(R u23 Z310 23)⟩,Z1251,(R (R Z2271 u76 76) u107 107),Z3540⟩,⟨(R (R Z562 u76 76) u107 107),Z1464,(R (R Z2619 u55 55) u59 59),Z3760⟩,⟨Z761,(R u34 Z1813 34),(R u126 Z2794 126),Z3908⟩,⟨(R u82 Z1000 82),(R u104 Z2060 104),(R u126 (R (R Z3228 u110 110) u125 125) 126),Z3999⟩⟩⟩,⟨⟨⟨⟨Z88,Z4044,Z88,Z88⟩,(R u18 Z1083 18),(R (R Z2116 u97 97) u107 107),Z3333⟩,⟨⟨Z406,Z4162,Z406,Z406⟩,(R u18 Z1306 18),Z2331,Z3613⟩,⟨Z634,(R u126 Z1535 126),Z2670,Z3810⟩,⟨(R u32 Z796 32),Z1881,Z2958,(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4081 u107 107),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u23 Z1141 23),Z2175,Z3437⟩,⟨Z471,(R u95 Z1368 95),(R u63 Z2402 63),Z3651⟩,⟨Z657,(R u32 (R Z1630 u31 31) 32),Z2700,Z3841⟩,⟨(R u82 (R u65 Z866 65) 82),Z1958,(R u126 Z2998 126),Z3957⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4115 u107 107),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 Z1200 32),Z2230,Z3493⟩,⟨Z525,(R u32 Z1412 32),(R (R Z2538 u97 97) u114 114),Z3721⟩,⟨Z724,Z1765,Z2757,Z3884⟩,⟨Z963,(R u104 Z2044 104),Z3113,Z3978⟩⟩,⟨⟨⟨(R u23 Z317 23),Z4136,(R u23 Z317 23),(R u23 Z317 23)⟩,Z1260,Z2283,Z3559⟩,⟨Z575,(R (R Z1473 u31 31) u61 61),Z2636,Z3765⟩,⟨Z778,(R u98 Z1827 98),Z2872,Z3913⟩,⟨Z1023,Z2067,(R u63 Z3269 63),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4048,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1103 82),(R u34 Z2128 34),Z3341⟩,⟨(R u1 Z423 1),(R u82 Z1325 82),Z2344,Z3617⟩,⟨Z640,(R Z1547 u96 96),Z2679,Z3823⟩,⟨Z807,Z1894,(R Z2963 u125 125),(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4097,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2185,Z3460⟩,⟨(R (R Z509 u66 66) u76 76),(R Z1391 u123 123),Z2458,Z3670⟩,⟨Z664,(R u34 (R u1 Z1668 1) 34),(R (R Z2722 u55 55) u61 61),Z3854⟩,⟨(R u82 Z910 82),(R (R Z1982 u40 40) u55 55),(R Z3015 u114 114),Z3962⟩⟩,⟨⟨⟨Z262,(R Z4120 u107 107),Z262,Z262⟩,(R (R Z1229 u87 87) u96 96),Z2235,Z3500⟩,⟨Z531,Z1429,(R u34 (R u18 Z2560 18) 34),Z3735⟩,⟨Z739,Z1778,(R Z2779 u62 62),Z3896⟩,⟨(R u18 Z972 18),(R u104 Z2051 104),(R (R Z3120 u123 123) u128 128),Z3985⟩⟩,⟨⟨⟨Z322,Z4141,Z322,Z322⟩,Z1277,Z2294,Z3575⟩,⟨Z590,Z1478,(R Z2644 u123 123),Z3786⟩,⟨Z782,(R u98 Z1839 98),(R (R Z2884 u40 40) u55 55),(R Z3918 u76 76)⟩,⟨(R u23 Z1037 23),Z2077,(R u63 (R u32 Z3273 32) 63),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4034,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1059,Z2096,Z3321⟩,⟨⟨Z341,Z4153,Z341,Z341⟩,Z1286,Z2320,Z3586⟩,⟨Z622,Z1500,Z2653,Z3800⟩,⟨Z788,Z1866,Z2912,(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4057,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1119 82),(R u98 Z2152 98),Z3395⟩,⟨(R u65 Z443 65),Z1343,(R u63 Z2390 63),Z3633⟩,⟨Z648,(R u32 Z1617 32),Z2690,Z3831⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1910 34),Z2975,Z3949⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4106,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u23 Z1189 23),(R Z2196 u59 59),Z3467⟩,⟨Z517,(R u32 Z1400 32),Z2488,Z3686⟩,⟨Z697,(R u98 Z1736 98),(R (R Z2747 u119 119) u125 125),Z3866⟩,⟨Z926,Z1997,Z3088,(R Z3970 u107 107)⟩⟩,⟨⟨⟨(R u23 Z306 23),Z4127,(R u23 Z306 23),(R u23 Z306 23)⟩,Z1245,Z2242,Z3536⟩,⟨Z555,Z1452,Z2610,Z3747⟩,⟨(R Z750 u31 31),Z1799,(R u126 Z2788 126),Z3902⟩,⟨(R u18 Z986 18),(R u104 Z2056 104),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R Z3996 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4040,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1076,(R (R Z2111 u97 97) u107 107),Z3327⟩,⟨⟨(R Z378 u40 40),Z4158,(R Z378 u40 40),(R Z378 u40 40)⟩,(R u18 Z1297 18),(R (R Z2327 u110 110) u125 125),Z3594⟩,⟨Z631,(R u32 Z1512 32),Z2664,Z3806⟩,⟨(R u32 Z793 32),Z1875,(R (R Z2935 u59 59) u61 61),(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4062,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u23 Z1130 23),Z2171,Z3424⟩,⟨(R u65 Z450 65),(R (R Z1364 u31 31) u59 59),(R u63 Z2398 63),Z3642⟩,⟨Z653,(R u32 (R Z1627 u31 31) 32),(R Z2696 u114 114),Z3837⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1937 98),Z2994,Z3953⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4111,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1196 32),Z2227,Z3488⟩,⟨Z521,(R u32 Z1406 32),Z2513,Z3716⟩,⟨(R Z721 u110 110),Z1751,(R (R Z2752 u119 119) u125 125),Z3881⟩,⟨Z941,(R u104 Z2041 104),(R Z3094 u59 59),Z3975⟩⟩,⟨⟨⟨(R u23 Z314 23),Z4131,(R u23 Z314 23),(R u23 Z314 23)⟩,Z1254,(R (R Z2273 u76 76) u107 107),Z3542⟩,⟨(R (R Z563 u76 76) u107 107),(R (R Z1469 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3762⟩,⟨(R u95 Z767 95),(R u34 Z1814 34),(R u126 Z2799 126),Z3909⟩,⟨(R u82 Z1007 82),(R u104 Z2063 104),(R (R u126 (R Z3229 u110 110) 126) u128 128),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4045,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1087 18),Z2117,Z3335⟩,⟨⟨(R u1 Z417 1),Z4163,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1316 82),Z2333,Z3614⟩,⟨Z637,(R u126 Z1536 126),Z2671,Z3813⟩,⟨(R u32 Z797 32),Z1886,(R (R Z2959 u123 123) u125 125),(R Z3935 u76 76)⟩⟩,⟨⟨⟨Z173,Z4083,Z173,Z173⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2177,Z3445⟩,⟨Z472,(R u95 Z1372 95),Z2435,Z3661⟩,⟨Z659,(R u32 (R Z1631 u31 31) 32),Z2710,Z3847⟩,⟨(R u18 (R Z900 u2 2) 18),Z1973,(R u126 Z3003 126),Z3958⟩⟩,⟨⟨⟨Z247,(R Z4116 u107 107),Z247,Z247⟩,(R u32 Z1202 32),Z2231,Z3495⟩,⟨Z528,(R u32 Z1413 32),(R (R Z2539 u97 97) u114 114),Z3722⟩,⟨Z726,Z1766,Z2763,Z3885⟩,⟨(R Z964 u87 87),(R u104 Z2045 104),Z3117,Z3979⟩⟩,⟨⟨⟨Z318,Z4137,Z318,Z318⟩,Z1265,Z2285,Z3560⟩,⟨Z580,(R u95 Z1474 95),(R (R Z2641 u119 119) u123 123),Z3773⟩,⟨Z779,(R u98 Z1828 98),(R (R Z2880 u40 40) u55 55),Z3914⟩,⟨(R u23 Z1025 23),Z2070,(R u63 Z3270 63),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4053,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1107 82),(R u34 Z2131 34),Z3359⟩,⟨(R u1 Z424 1),(R u82 Z1329 82),(R Z2354 u62 62),Z3618⟩,⟨Z643,(R u127 (R u95 Z1592 95) 127),Z2680,Z3826⟩,⟨Z812,Z1898,(R (R Z2964 u123 123) u125 125),Z3940⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4099,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1182,Z2188,Z3462⟩,⟨Z512,Z1394,(R Z2459 u40 40),Z3680⟩,⟨Z665,(R u34 (R u1 Z1669 1) 34),(R (R Z2724 u55 55) u61 61),Z3858⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z1983 u40 40) u55 55),Z3071,Z3964⟩⟩,⟨⟨⟨Z275,(R Z4121 u107 107),Z275,Z275⟩,Z1235,Z2236,Z3505⟩,⟨Z532,(R (R Z1441 u76 76) u96 96),(R u34 (R u18 Z2561 18) 34),Z3737⟩,⟨Z742,Z1782,(R u126 Z2781 126),Z3897⟩,⟨(R u18 Z974 18),(R u104 Z2052 104),(R (R Z3122 u123 123) u128 128),Z3986⟩⟩,⟨⟨⟨Z328,Z4143,Z328,Z328⟩,Z1280,(R Z2297 u61 61),Z3577⟩,⟨Z591,(R u95 Z1484 95),(R (R Z2645 u119 119) u123 123),Z3787⟩,⟨(R u32 Z783 32),Z1852,(R u104 Z2897 104),(R Z3919 u76 76)⟩,⟨(R u23 Z1038 23),Z2080,(R u63 (R u32 Z3274 32) 63),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1069,Z2097,Z3323⟩,⟨⟨Z344,Z4154,Z344,Z344⟩,Z1288,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3589⟩,⟨Z627,(R u32 Z1501 32),Z2654,Z3801⟩,⟨(R u32 Z789 32),Z1867,Z2922,(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4059,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1120 82),(R u98 Z2157 98),Z3397⟩,⟨(R u65 Z446 65),Z1344,(R u63 Z2392 63),Z3635⟩,⟨Z650,(R u32 Z1618 32),Z2691,Z3832⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1911 34),(R Z2990 u62 62),(R Z3950 u107 107)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4108,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u32 (R u23 Z1190 23) 32),Z2223,Z3469⟩,⟨Z518,(R u32 Z1401 32),Z2499,Z3688⟩,⟨Z700,(R u98 Z1739 98),(R (R Z2748 u119 119) u125 125),Z3868⟩,⟨(R u23 Z934 23),(R (R Z2010 u111 111) u119 119),Z3091,Z3971⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4128,(R u23 Z308 23),(R u23 Z308 23)⟩,Z1247,Z2261,Z3538⟩,⟨(R (R Z560 u76 76) u107 107),Z1453,(R (R Z2615 u55 55) u59 59),Z3756⟩,⟨(R u95 Z753 95),(R u34 Z1801 34),Z2789,Z3906⟩,⟨(R u82 Z997 82),(R u104 Z2057 104),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4041,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1077 18),(R (R Z2112 u97 97) u107 107),Z3328⟩,⟨⟨(R Z379 u40 40),Z4159,(R Z379 u40 40),(R Z379 u40 40)⟩,(R u18 Z1299 18),(R (R Z2328 u111 111) u125 125),Z3596⟩,⟨Z632,(R Z1525 u62 62),Z2665,Z3808⟩,⟨(R u32 Z794 32),Z1877,(R (R Z2938 u59 59) u61 61),(R Z3931 u76 76)⟩⟩,⟨⟨⟨Z146,Z4063,Z146,Z146⟩,(R u23 Z1132 23),Z2172,Z3428⟩,⟨(R u65 Z452 65),(R (R Z1366 u31 31) u59 59),(R u63 Z2399 63),Z3644⟩,⟨Z654,(R u32 (R Z1628 u31 31) 32),(R Z2697 u114 114),Z3839⟩,⟨(R u82 (R u65 Z862 65) 82),(R u104 (R u98 Z1943 98) 104),Z2995,Z3955⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4112,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u32 Z1197 32),Z2228,Z3489⟩,⟨Z522,(R u32 Z1407 32),Z2525,Z3718⟩,⟨(R Z722 u110 110),Z1763,Z2753,Z3882⟩,⟨Z952,(R u104 Z2042 104),(R Z3096 u59 59),Z3976⟩⟩,⟨⟨⟨Z315,Z4133,Z315,Z315⟩,Z1256,Z2276,Z3543⟩,⟨Z568,(R (R Z1470 u31 31) u61 61),Z2623,Z3763⟩,⟨(R Z772 u111 111),(R u34 Z1815 34),(R Z2802 u114 114),Z3910⟩,⟨(R u82 Z1011 82),Z2064,(R u63 Z3235 63),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4046,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1089 18),(R u34 Z2119 34),Z3337⟩,⟨⟨(R u1 Z420 1),Z4165,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1319 82),Z2338,Z3615⟩,⟨Z638,(R u126 Z1545 126),Z2673,Z3816⟩,⟨Z799,Z1892,(R (R Z2960 u123 123) u125 125),(R Z3936 u76 76)⟩⟩,⟨⟨⟨Z194,Z4085,Z194,Z194⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2179,Z3451⟩,⟨Z492,(R u95 Z1378 95),Z2448,Z3665⟩,⟨Z660,(R u34 (R u1 Z1663 1) 34),Z2719,Z3848⟩,⟨(R u82 Z906 82),Z1976,(R u126 Z3004 126),Z3959⟩⟩,⟨⟨⟨Z249,(R Z4118 u107 107),Z249,Z249⟩,Z1224,Z2232,Z3496⟩,⟨Z529,Z1418,(R u34 (R u18 Z2551 18) 34),Z3724⟩,⟨Z729,Z1768,Z2769,Z3886⟩,⟨Z970,(R u104 Z2046 104),(R (R Z3118 u123 123) u128 128),Z3983⟩⟩,⟨⟨⟨(R u23 Z319 23),Z4138,(R u23 Z319 23),(R u23 Z319 23)⟩,Z1268,Z2289,Z3572⟩,⟨Z586,(R u95 Z1475 95),(R (R Z2642 u119 119) u123 123),Z3774⟩,⟨(R u32 Z780 32),(R u104 (R u98 Z1836 98) 104),(R Z2881 u55 55),Z3915⟩,⟨(R u23 Z1027 23),Z2074,(R u63 (R u32 Z3271 32) 63),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4054 u107 107),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1109 82),(R u34 Z2134 34),Z3382⟩,⟨(R u65 Z437 65),(R u82 Z1332 82),(R Z2355 u62 62),Z3619⟩,⟨Z645,(R u127 (R u95 Z1595 95) 127),Z2681,Z3828⟩,⟨Z818,(R Z1900 u97 97),Z2965,Z3941⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4103 u107 107),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u32 (R u23 Z1184 23) 32),(R Z2191 u59 59),Z3463⟩,⟨Z513,(R u32 Z1395 32),(R Z2460 u40 40),Z3682⟩,⟨Z671,(R u34 Z1719 34),(R (R Z2726 u55 55) u61 61),Z3860⟩,⟨Z917,(R Z1984 u55 55),Z3083,Z3965⟩⟩,⟨⟨⟨Z287,(R Z4122 u107 107),Z287,Z287⟩,Z1236,Z2239,Z3517⟩,⟨Z534,(R (R Z1443 u76 76) u96 96),Z2594,Z3739⟩,⟨(R Z747 u31 31),Z1791,Z2782,Z3898⟩,⟨(R u18 Z981 18),(R u104 Z2053 104),(R Z3123 u128 128),Z3993⟩⟩,⟨⟨⟨Z331,Z4145,Z331,Z331⟩,Z1282,(R Z2299 u61 61),Z3578⟩,⟨Z618,(R u95 Z1485 95),(R (R Z2646 u119 119) u123 123),Z3789⟩,⟨Z784,Z1854,(R u104 Z2901 104),(R Z3920 u76 76)⟩,⟨(R u23 Z1039 23),Z2083,Z3317,Z4012⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
