import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2577395 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16107044894) (lf 90119) (lf 90119)) (lf 63225878454323) (lf 52232775720983) (lf 133056612221114)) (node (node (lf 3154370567) (lf 123157785346106) (lf 3154370567) (lf 3154370567)) (lf 4228309039) (lf 14698569931) (lf 3162419)) (node (node (lf 48929945346069) (lf 16107044965) (lf 48929945346069) (lf 48929945346069)) (lf 14027399305) (lf 827491) (lf 3309923)) (node (lf 1482921) (lf 53331750363153) (lf 7315742765) (lf 113259361976336))) (node (node (node (lf 2617319431) (lf 14630469667) (lf 2617319431) (lf 2617319431)) (lf 1482805) (lf 118761685827734) (lf 8657969249)) (node (node (lf 5570256915) (lf 1876035) (lf 5570256915) (lf 5570256915)) (lf 1679555) (lf 6241820701) (lf 3522875)) (node (lf 32437673615379) (lf 120410416455883) (lf 128108608643239) (lf 3285391)) (node (lf 127005875364007) (lf 132505178546321) (lf 64329148424243) (lf 102264782405656))) (node (node (node (lf 110511187435657) (lf 11677491246) (lf 110511187435657) (lf 110511187435657)) (lf 11437260579666835947542) (lf 103972048106303450790821912) (lf 3178773)) (node (node (lf 86321931657363) (lf 126457662455886) (lf 86321931657363) (lf 86321931657363)) (lf 56630687883271) (lf 6510338127) (lf 3260747)) (node (lf 14832345237) (lf 7315628109) (lf 108807456308923179341512744) (lf 3408249)) (node (lf 1400875) (lf 133605092925651) (lf 66528306159701) (lf 10940022812))) (node (node (node (lf 13624500363) (lf 113261912113206) (lf 13624500363) (lf 13624500363)) (lf 1531963) (lf 136903761928345) (lf 3244321)) (node (node (lf 47832446984211) (lf 15369715802) (lf 47832446984211) (lf 47832446984211)) (lf 1646665) (lf 106390194929471083827036192) (lf 3359067)) (node (lf 18143888220177) (lf 114363102478534) (lf 59930565173323) (lf 3383707)) (node (lf 34637770743847) (lf 7852433429) (lf 13872528070710125199416) (lf 136349911810076)))) (node (node (node (node (lf 1138823) (lf 11678277678) (lf 1138823) (lf 1138823)) (lf 63225878437907) (lf 47834326425623) (lf 208915800162412)) (node (node (lf 1187857) (lf 128655343566906) (lf 1187857) (lf 1187857)) (lf 1597507) (lf 53332555817045) (lf 3408183)) (node (node (lf 84628054252200188107210772) (lf 16643981413) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8560262142083443769480) (lf 1876195) (lf 3424615)) (node (lf 1368103) (lf 132505178595533) (lf 132507057873101) (lf 15369109520))) (node (node (node (lf 2617434119) (lf 1876003) (lf 2617434119) (lf 2617434119)) (lf 1482931) (lf 66526426882133) (lf 3227907)) (node (node (lf 10403111059) (lf 15704342595) (lf 10403111059) (lf 10403111059)) (lf 1876169) (lf 123709890977997) (lf 3178821)) (node (lf 50031738740763) (lf 129206375243915) (lf 1044962122311188646) (lf 3457393)) (node (lf 8486285992611741450374) (lf 1728595) (lf 1666395090623021106) (lf 117657945423896))) (node (node (node (lf 1138699) (lf 119858445107246) (lf 1138699) (lf 1138699)) (lf 100617260679318) (lf 123709622509769) (lf 3490073)) (node (node (lf 117108525703317) (lf 136353267253326) (lf 117108525703317) (lf 117108525703317)) (lf 118211393167559) (lf 6376087583) (lf 3457359)) (node (lf 2214846487) (lf 14832771277) (lf 132506789404873) (lf 3506553)) (node (lf 32438747488267) (lf 120410953375891) (lf 8121131093) (lf 10469531676))) (node (node (node (lf 86321394720907) (lf 12214640694) (lf 86321394720907) (lf 86321394720907)) (lf 1414164371814629402) (lf 1794139) (lf 3309861)) (node (node (lf 47832446984199) (lf 133055537627226) (lf 47832446984199) (lf 47832446984199)) (lf 5973352521) (lf 15101296856) (lf 3490139)) (node (lf 10625473221738958618640) (lf 13960339654) (lf 1630362445917470762) (lf 3506559)) (node (lf 11745444006) (lf 14295916693) (lf 136905574121688) (lf 12214255646)))) (node (node (node (node (lf 1204363) (lf 12483584058) (lf 1204363) (lf 1204363)) (lf 102816619602099) (lf 12617996332616565440534) (lf 1056831)) (node (node (lf 1204243) (lf 13825065027) (lf 1204243) (lf 1204243)) (lf 811075) (lf 6241869909) (lf 3522871)) (node (node (lf 972861642219094152) (lf 133056342933606) (lf 972861642219094152) (lf 972861642219094152)) (lf 58829979623499) (lf 1892455) (lf 3211625)) (node (lf 56628540203047) (lf 114912858284177) (lf 13577380161132188991568) (lf 133050571571216))) (node (node (node (lf 11208302727) (lf 16107044899) (lf 11208302727) (lf 11208302727)) (lf 2007221) (lf 66526426882121) (lf 3350935)) (node (node (lf 14161240211) (lf 16241279043) (lf 14161240211) (lf 14161240211)) (lf 1026937276964864194) (lf 123709890928797) (lf 3293509)) (node (lf 120407060603027) (lf 8634058123378647646346) (lf 1908841) (lf 3359091)) (node (lf 2751782921) (lf 63228026216531) (lf 134706483716275) (lf 15369175064))) (node (node (node (lf 614411) (lf 126455514972206) (lf 614411) (lf 614411)) (lf 100617260679318) (lf 119311441666201) (lf 3490077)) (node (node (lf 47830433718291) (lf 15369683030) (lf 47830433718291) (lf 47830433718291)) (lf 118210990497927) (lf 1843297) (lf 3342675)) (node (lf 6375596055) (lf 8707854109071898132620) (lf 136905372803273) (lf 3375485)) (node (lf 90067113590792198824411146) (lf 8929206032956583854226) (lf 134706483601589) (lf 119857237147676))) (node (node (node (lf 2080514055) (lf 131953610063926) (lf 2080514055) (lf 2080514055)) (lf 1532075) (lf 12765570287955625000986) (lf 3309863)) (node (node (lf 118207768879239) (lf 126458870415456) (lf 118207768879239) (lf 118207768879239)) (lf 7047028745) (lf 63229100089443) (lf 3375457)) (node (lf 811043) (lf 53331750412361) (lf 15772442827) (lf 9663922192)) (node (lf 16174669969) (lf 16443482325) (lf 16712007896) (lf 13825064990)))) (node (node (node (node (lf 1597587) (lf 13825064995) (lf 1597587) (lf 1597587)) (lf 133603213631667) (lf 118211661586583) (lf 1056881)) (node (node (lf 1812127763) (lf 14630469699) (lf 1812127763) (lf 1812127763)) (lf 1859779) (lf 53332555767837) (lf 3359035)) (node (node (lf 17044376608779) (lf 136355146301546) (lf 17044376608779) (lf 17044376608779)) (lf 58829979607051) (lf 1612345848116297766) (lf 3391851)) (node (lf 100617059377319) (lf 132506252353741) (lf 16175145169) (lf 10200834072))) (node (node (node (lf 13745036271623) (lf 16643981347) (lf 13745036271623) (lf 13745036271623)) (lf 31339772796967) (lf 66526963769417) (lf 3514795)) (node (node (lf 29139004497941) (lf 119860592590926) (lf 29139004497941) (lf 29139004497941)) (lf 56630687899719) (lf 1008927827197264028) (lf 3342663)) (node (lf 1286173) (lf 7315497035) (lf 66527500755017) (lf 3506547)) (node (lf 15637749927) (lf 102157552558725185994768402) (lf 16309182643) (lf 133051108442136))) (node (node (node (lf 11476770955) (lf 136351119769646) (lf 11476770955) (lf 11476770955)) (lf 66524279136281) (lf 136903762026649) (lf 3440927)) (node (node (lf 47830433718279) (lf 133055269191766) (lf 47830433718279) (lf 47830433718279)) (lf 127008023044231) (lf 53332555735073) (lf 3473751)) (node (lf 53328528793629) (lf 5436465223) (lf 8855486620552901755048) (lf 3473789)) (node (lf 837765199679471754) (lf 6241820755) (lf 2039929) (lf 126454307012636))) (node (node (node (lf 5301854225) (lf 13087752250) (lf 5301854225) (lf 5301854225)) (lf 12483723420) (lf 14832853203) (lf 3408175)) (node (node (lf 819738705199775878) (lf 136354475212896) (lf 819738705199775878) (lf 819738705199775878)) (lf 15638012103) (lf 8634112179769926238370) (lf 3490145)) (node (lf 1859747) (lf 62127843434513) (lf 7584194667) (lf 100065222246416)) (node (lf 131953073651856) (lf 52232775721043) (lf 1990843) (lf 827422))))) (node (node (node (node (node (lf 286727) (lf 16241279006) (lf 286727) (lf 286727)) (lf 32439284424723) (lf 48934106488855) (lf 8658002029)) (node (node (lf 5301854215) (lf 12483076154) (lf 5301854215) (lf 5301854215)) (lf 4228309023) (lf 14698504347) (lf 3277107)) (node (node (lf 31338296188951) (lf 16108003440) (lf 31338296188951) (lf 31338296188951)) (lf 15638143177) (lf 860261) (lf 3342691)) (node (lf 1876137) (lf 62127843385361) (lf 7584194637) (lf 117657408552976))) (node (node (node (lf 188423) (lf 14631067738) (lf 188423) (lf 188423)) (lf 3825639475) (lf 118211594469526) (lf 3162371)) (node (node (lf 5570453523) (lf 1876163) (lf 5570453523) (lf 5570453523)) (lf 1745091) (lf 6241755165) (lf 3309887)) (node (lf 50029859659795) (lf 129206509478091) (lf 128108608413863) (lf 3375473)) (node (lf 127005338427527) (lf 132506252353681) (lf 1666395641519816786) (lf 10201096216))) (node (node (node (lf 900812294115631238) (lf 13087653934) (lf 900812294115631238) (lf 900812294115631238)) (lf 11437260579666835849238) (lf 123709622509781) (lf 3277077)) (node (node (lf 117108257235091) (lf 128656685744206) (lf 117108257235091) (lf 117108257235091)) (lf 98530627489893313900199942) (lf 6510338079) (lf 3342667)) (node (lf 990878240020267148) (lf 14027432139) (lf 108807751456828358694338600) (lf 3424633)) (node (lf 32438747504683) (lf 118211795902611) (lf 66528306159669) (lf 95667980976156))) (node (node (node (lf 1155085) (lf 117659958689846) (lf 1155085) (lf 1155085)) (lf 34638576050203) (lf 8265118743802991411352) (lf 3178789)) (node (node (lf 30238650327047) (lf 126458467762266) (lf 30238650327047) (lf 30238650327047)) (lf 5436416071) (lf 106390194929469984315408416) (lf 3391835)) (node (lf 53328528777241) (lf 114363102478534) (lf 59930565173291) (lf 3408255)) (node (lf 3154468903) (lf 14564368595) (lf 13872528070710125068344) (lf 286750)))) (node (node (node (node (lf 1204359) (lf 12214255651) (lf 1204359) (lf 1204359)) (lf 92484965266054652776169490) (lf 12617996333166656897094) (lf 208915800162396)) (node (node (lf 5436088337) (lf 131953878499386) (lf 5436088337) (lf 5436088337)) (lf 581699) (lf 53332555817037) (lf 3424567)) (node (node (lf 84628054252200188107210760) (lf 16644874360) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1663051) (lf 1908965) (lf 3457383)) (node (lf 30239724216359) (lf 114912858316945) (lf 130307833233612) (lf 126453501706256))) (node (node (node (lf 4764917767) (lf 15436374118) (lf 4764917767) (lf 4764917767)) (lf 12148170901) (lf 53332287348809) (lf 3260675)) (node (node (lf 12013723795) (lf 15705071722) (lf 12013723795) (lf 12013723795)) (lf 1745101) (lf 123709890977949) (lf 3195205)) (node (lf 50031738707987) (lf 129207314800843) (lf 1044962122311188646) (lf 3482023)) (node (lf 8486322021408760414342) (lf 50033618231379) (lf 16443662563) (lf 119856968712216))) (node (node (node (lf 106507) (lf 123156980039726) (lf 106507) (lf 106507)) (lf 12282380454) (lf 136904298930391) (lf 3522841)) (node (node (lf 117110136316053) (lf 119861129461846) (lf 117110136316053) (lf 117110136316053)) (lf 127007486189767) (lf 6376054863) (lf 3490127)) (node (lf 2080595991) (lf 15906513101) (lf 132506789404841) (lf 3539321)) (node (lf 58827831894059) (lf 133605092909203) (lf 8121131061) (lf 13087506460))) (node (node (node (lf 85771571798154) (lf 15369420854) (lf 85771571798154) (lf 85771571798154)) (lf 1414164371814563866) (lf 52233044189267) (lf 3326245)) (node (node (lf 100615582834835) (lf 136354072559706) (lf 100615582834835) (lf 100615582834835)) (lf 7047094345) (lf 15101296848) (lf 3539291)) (node (lf 319523) (lf 13893189830) (lf 1630362445917274154) (lf 3539327)) (node (lf 1433769) (lf 14832836821) (lf 16712106216) (lf 12482723870)))) (node (node (node (node (lf 1335435) (lf 1597475) (lf 1335435) (lf 1335435)) (lf 100617462112403) (lf 119311441748167) (lf 778303)) (node (node (lf 1543675923) (lf 13826023502) (lf 1543675923) (lf 1543675923)) (lf 1630403) (lf 6241869901) (lf 3211577)) (node (node (lf 118757524684936) (lf 136354877866086) (lf 118757524684936) (lf 118757524684936)) (lf 58829979639883) (lf 57731273482311) (lf 3309929)) (node (lf 56628540137479) (lf 132506252353743) (lf 1657395039200706664) (lf 136349106503696))) (node (node (node (lf 11208417415) (lf 16107462768) (lf 11208417415) (lf 11208417415)) (lf 16443154581) (lf 66526426882073) (lf 3416479)) (node (node (lf 14161436819) (lf 16241942642) (lf 14161436819) (lf 14161436819)) (lf 1630279) (lf 123709890863261) (lf 3342661)) (node (lf 120407060603019) (lf 1679437) (lf 66528037642343) (lf 3391859)) (node (lf 7046766631) (lf 50033618214931) (lf 134706483585203) (lf 126454038577176))) (node (node (node (lf 2885902347) (lf 128654538260526) (lf 2885902347) (lf 2885902347)) (lf 66524279136309) (lf 136903762043033) (lf 3522845)) (node (node (lf 30238650343447) (lf 126458199326806) (lf 30238650343447) (lf 30238650343447)) (lf 127008023109831) (lf 53332690018385) (lf 3359063)) (node (lf 86441664369572614550798358) (lf 1695823) (lf 136905372803241) (lf 3391869)) (node (lf 90068884478223274941366282) (lf 8929206034056095482002) (lf 136905641074869) (lf 123155772080156))) (node (node (node (lf 3154255879) (lf 133053121708086) (lf 3154255879) (lf 3154255879)) (lf 1532085) (lf 12765570287955624935450) (lf 3309867)) (node (node (lf 118209782161559) (lf 128657893703776) (lf 118209782161559) (lf 118209782161559)) (lf 99135754527527676485877768) (lf 106993846205060452603936802) (lf 3408225)) (node (lf 1368227) (lf 62127843434569) (lf 15772442795) (lf 9663963152)) (node (lf 1384593) (lf 14832803989) (lf 136905574121688) (lf 14362001438)))) (node (node (node (node (lf 873787397950750854) (lf 13825761358) (lf 873787397950750854) (lf 873787397950750854)) (lf 133602945163411) (lf 118761685926086) (lf 1056865)) (node (node (lf 3422740499) (lf 14631329882) (lf 3422740499) (lf 3422740499)) (lf 630857) (lf 6510321741) (lf 3391803)) (node (node (lf 32437673631771) (lf 133057014022256) (lf 32437673631771) (lf 32437673631771)) (lf 99739700883462732043010058) (lf 1612345848116068390) (lf 3441003)) (node (lf 127005338443943) (lf 123709085556881) (lf 132506990739664) (lf 10939990040))) (node (node (node (lf 40133852274697) (lf 16644333688) (lf 40133852274697) (lf 40133852274697)) (lf 31339772698647) (lf 53332287234073) (lf 3547567)) (node (node (lf 46731190542357) (lf 123159127523406) (lf 46731190542357) (lf 46731190542357)) (lf 56630687948871) (lf 995415378645057692) (lf 3424585)) (node (lf 51129505521691) (lf 6241787981) (lf 66527500754985) (lf 3539315)) (node (lf 1384585) (lf 102158438002440724053245970) (lf 1099011914909499570) (lf 136349643374616))) (node (node (node (lf 13624254603) (lf 102266795671606) (lf 13624254603) (lf 13624254603)) (lf 66524279119897) (lf 136904298930377) (lf 3490079)) (node (node (lf 47832447000599) (lf 136353804124246) (lf 47832447000599) (lf 47832447000599)) (lf 7896134315035445444742) (lf 106390194929471084095537232) (lf 3490135)) (node (lf 18144022437905) (lf 5302214727) (lf 9150634525732254580904) (lf 3506557)) (node (lf 1053944578863022218) (lf 7852433491) (lf 66528306077785) (lf 128653330300956))) (node (node (node (lf 5301985297) (lf 113262180548666) (lf 5301985297) (lf 5301985297)) (lf 4228341815) (lf 121510733439131) (lf 3440943)) (node (node (lf 963853893275631750) (lf 15436914790) (lf 963853893275631750) (lf 963853893275631750)) (lf 13490512009) (lf 8929260084949279064226) (lf 3514795)) (node (lf 10773348927599370633250) (lf 62128917192781) (lf 62129722712141) (lf 102264245534736)) (node (lf 1466419) (lf 48934106587207) (lf 1925339) (lf 1875998))))) (node (node (node (node (node (lf 548871) (lf 16643981342) (lf 548871) (lf 548871)) (lf 63225878470707) (lf 52232641470535) (lf 7852630109)) (node (node (lf 5301985311) (lf 15369453626) (lf 5301985311) (lf 5301985311)) (lf 4228243487) (lf 990912328639266970) (lf 3309875)) (node (node (lf 48930482233367) (lf 16241279077) (lf 48930482233367) (lf 48930482233367)) (lf 14564270217) (lf 893029) (lf 3359079)) (node (lf 1876149) (lf 62128917192721) (lf 7584194605) (lf 119856431841296))) (node (node (node (lf 319495) (lf 15033172003) (lf 319495) (lf 319495)) (lf 7852171315) (lf 1777753) (lf 3187075)) (node (node (lf 10134659219) (lf 15435874371) (lf 10134659219) (lf 10134659219)) (lf 1679561) (lf 105180088500219139439820828) (lf 3350935)) (node (lf 32437673615371) (lf 113813212455051) (lf 127558852821190) (lf 3408241)) (node (lf 127005875298439) (lf 8855378520966094717072) (lf 1666395641519816754) (lf 13087473688))) (node (node (node (lf 900812294652502150) (lf 113261375242286) (lf 900812294652502150) (lf 900812294652502150)) (lf 11437260579116744491030) (lf 136903762043093) (lf 3375385)) (node (node (lf 117108525670547) (lf 131955220676686) (lf 117108525670547) (lf 117108525670547)) (lf 98531217785703672605851654) (lf 6376087639) (lf 3359055)) (node (lf 18144022454295) (lf 14832738507) (lf 108807751488355205353373736) (lf 3449251)) (node (lf 58827026571307) (lf 133605361361107) (lf 7852679253) (lf 100066027552796))) (node (node (node (lf 15944059559947) (lf 119858981978166) (lf 15944059559947) (lf 15944059559947)) (lf 32439015923739) (lf 9150562459341049888920) (lf 3195173)) (node (node (lf 47830836371463) (lf 128657491050586) (lf 47830836371463) (lf 47830836371463)) (lf 5973286983) (lf 123709890961617) (lf 3440987)) (node (lf 53328528777233) (lf 114363102478534) (lf 59930564976683) (lf 3441023)) (node (lf 1360121175480811558) (lf 14832804051) (lf 13872528070709319761976) (lf 1335326)))) (node (node (node (node (lf 1335431) (lf 12215148598) (lf 1335431) (lf 1335431)) (lf 92487031301390908245950482) (lf 12617996333166656897046) (lf 208915800096860)) (node (node (lf 14026940553) (lf 133053390143546) (lf 14026940553) (lf 14026940553)) (lf 614467) (lf 6510321755) (lf 3473719)) (node (node (lf 84122707067016) (lf 128658296356966) (lf 84122707067016) (lf 84122707067016)) (lf 50033081294923) (lf 1941733) (lf 3506535)) (node (lf 56628540153895) (lf 123709085573321) (lf 1974385) (lf 128652524994576))) (node (node (node (lf 4765048839) (lf 15704342563) (lf 4765048839) (lf 4765048839)) (lf 16443154611) (lf 66526963769431) (lf 3293443)) (node (node (lf 14161207443) (lf 16107044931) (lf 14161207443) (lf 14161207443)) (lf 1876173) (lf 121510733455517) (lf 3227973)) (node (lf 50031738707979) (lf 120410416439435) (lf 127558852591782) (lf 3506545)) (node (lf 1384489) (lf 63227757764691) (lf 16443662547) (lf 123155503644696))) (node (node (node (lf 221195) (lf 11677769774) (lf 221195) (lf 221195)) (lf 12282380438) (lf 123709622509721) (lf 3244315)) (node (node (lf 954862087519248530) (lf 123159664394326) (lf 954862087519248530) (lf 954862087519248530)) (lf 113812943986823) (lf 6376054815) (lf 3162451)) (node (lf 4228112411) (lf 15906611405) (lf 136904835915977) (lf 3187075)) (node (lf 58827026554891) (lf 8043744303020015894674) (lf 136905641320661) (lf 113260167282716))) (node (node (node (lf 112159850864778) (lf 126456051843126) (lf 112159850864778) (lf 112159850864778)) (lf 11584834533905444192282) (lf 51133398278171) (lf 3211559)) (node (node (lf 118207768879251) (lf 15033213024) (lf 118207768879251) (lf 118207768879251)) (lf 5436416009) (lf 15101264080) (lf 3244381)) (node (lf 352291) (lf 1712209) (lf 1630361895557480490) (lf 83572547584016)) (node (lf 1433745) (lf 16443449557) (lf 16712106200) (lf 548894)))) (node (node (node (node (lf 1597579) (lf 1335363) (lf 1597579) (lf 1597579)) (lf 133602945179827) (lf 119311441748119) (lf 210015311609918)) (node (node (lf 1812111379) (lf 14362001475) (lf 1812111379) (lf 1812111379)) (lf 1663171) (lf 6241869853) (lf 3277113)) (node (node (lf 118757524668552) (lf 131957099724906) (lf 118757524668552) (lf 118757524668552)) (lf 50033081278475) (lf 57731273252903) (lf 3342697)) (node (lf 88858040197222780681601030) (lf 123709085573265) (lf 1657395039200706640) (lf 85772107743256))) (node (node (node (lf 13355901063) (lf 16241279011) (lf 13355901063) (lf 13355901063)) (lf 1499191) (lf 66526963769429) (lf 3449251)) (node (node (lf 1220629) (lf 16644595832) (lf 1220629) (lf 1220629)) (lf 47834058006599) (lf 1008927827197329612) (lf 3162439)) (node (lf 120409073868939) (lf 5436448843) (lf 62129454243913) (lf 3424627)) (node (lf 7046897705) (lf 63227757748243) (lf 16309313747) (lf 128653061865496))) (node (node (node (lf 5033385995) (lf 131953073193006) (lf 5033385995) (lf 5033385995)) (lf 31339772715033) (lf 136904298930389) (lf 3359007)) (node (node (lf 47830836387863) (lf 128657222615126) (lf 47830836387863) (lf 47830836387863)) (lf 118211393151111) (lf 53332555800657) (lf 3408215)) (node (lf 18144022470681) (lf 44535523139655) (lf 136904835670185) (lf 3416479)) (node (lf 129205167055019) (lf 1744981) (lf 1103514964915290292) (lf 10469810204))) (node (node (node (lf 5301739527) (lf 136351656640566) (lf 5301739527) (lf 5301739527)) (lf 1532061) (lf 12765570287405265141786) (lf 3326251)) (node (node (lf 118209782145171) (lf 131956428636256) (lf 118209782145171) (lf 118209782145171)) (lf 14027399367) (lf 106994141352965631956762658) (lf 3440993)) (node (lf 1400995) (lf 62128917192783) (lf 1062978719843958954) (lf 10939924496)) (node (lf 1974441) (lf 9003002018649834406036) (lf 1990891) (lf 14630469662)))) (node (node (node (node (lf 1105927) (lf 14362001443) (lf 1105927) (lf 1105927)) (lf 6863008549520194945170) (lf 972895731106496662) (lf 8658034801)) (node (node (lf 5570224147) (lf 15033172035) (lf 5570224147) (lf 5570224147)) (lf 11953940565911115726914) (lf 53332555702301) (lf 3473723)) (node (node (lf 50029859676187) (lf 136355548954736) (lf 50029859676187) (lf 50029859676187)) (lf 99740291179273090748661770) (lf 1612345298024710182) (lf 3457387)) (node (lf 127005875314855) (lf 132506252353737) (lf 1990771) (lf 95667712540696))) (node (node (node (lf 92919001325703) (lf 100067235512366) (lf 92919001325703) (lf 92919001325703)) (lf 30239992635415) (lf 66526963769369) (lf 3383707)) (node (node (lf 46732801187861) (lf 13825253454) (lf 46732801187861) (lf 46732801187861)) (lf 47834057990151) (lf 6510338139) (lf 3162443)) (node (lf 10478164982626875818004) (lf 7315529805) (lf 66528037642313) (lf 3252619)) (node (lf 1908905) (lf 102158438020455122562727954) (lf 2007157) (lf 10469228572))) (node (node (node (lf 11476885643) (lf 12214362166) (lf 11476885643) (lf 11476885643)) (lf 66524279021593) (lf 123709622395033) (lf 3522847)) (node (node (lf 30238650327059) (lf 123159932829786) (lf 30238650327059) (lf 30238650327059)) (lf 8486430125394151096454) (lf 106390194929471084095537184) (lf 3539287)) (node (lf 53328528793625) (lf 12322848423588720623686) (lf 9150666052578913616040) (lf 3539325)) (node (lf 7315234859) (lf 6241853525) (lf 66528306077753) (lf 131951865233436))) (node (node (node (lf 3154370571) (lf 117660227125306) (lf 3154370571) (lf 3154370571)) (lf 4228341807) (lf 14832853195) (lf 3457327)) (node (node (lf 963870385950048390) (lf 15704342629) (lf 963870385950048390) (lf 963870385950048390)) (lf 14564335817) (lf 8929278099347788546210) (lf 3539297)) (node (lf 1384611) (lf 62127843418129) (lf 62129722712109) (lf 9664225296)) (node (lf 32439284441139) (lf 48934106587159) (lf 1925307) (lf 15435874334))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 11677319203) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 63225610002451) (lf 52232641470487) (lf 1711438234930479196)) (node (node (lf 9961593105863934033926) (lf 126456320278586) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 11732412989545260630046) (lf 1810525) (lf 3359031)) (node (node (lf 48932092846103) (lf 16242221170) (lf 48932092846103) (lf 48932092846103)) (lf 15638012041) (lf 958565) (lf 3408231)) (node (lf 125356406538402) (lf 123709085573325) (lf 7315497005) (lf 123154966773776))) (node (node (node (lf 581639) (lf 15033720928) (lf 581639) (lf 581639)) (lf 7852204085) (lf 53332287348821) (lf 3195139)) (node (node (lf 12013707411) (lf 15436636262) (lf 12013707411) (lf 12013707411)) (lf 1745097) (lf 123709890978005) (lf 3547567)) (node (lf 50029859659787) (lf 120410282221707) (lf 127558852821158) (lf 3441009)) (node (lf 6715398561535624495238) (lf 8855446076609772716176) (lf 1666395641519685682) (lf 113259898847256))) (node (node (node (lf 900812294652559497) (lf 117659421818926) (lf 900812294652559497) (lf 900812294652559497)) (lf 100617327796375) (lf 119311441764505) (lf 3424537)) (node (node (lf 99516339658901) (lf 133054732320846) (lf 99516339658901) (lf 99516339658901)) (lf 98531217821732469624815622) (lf 6376087631) (lf 3408207)) (node (lf 2214846491) (lf 15906480331) (lf 136905372803303) (lf 3473785)) (node (lf 58827831877675) (lf 133605361377491) (lf 7852679221) (lf 102265050841116))) (node (node (node (lf 24740957921293) (lf 123157516910646) (lf 24740957921293) (lf 24740957921293)) (lf 1414164371814629418) (lf 9150593986187708924056) (lf 3227941)) (node (node (lf 47832447049751) (lf 131956025983066) (lf 47832447049751) (lf 47832447049751)) (lf 7047028807) (lf 123709823844560) (lf 3473755)) (node (lf 53328528744465) (lf 13960339658) (lf 1630362445917470794) (lf 3473791)) (node (lf 11745452199) (lf 16443416787) (lf 136905641238745) (lf 11677319198)))) (node (node (node (node (lf 1597575) (lf 12482723875) (lf 1597575) (lf 1597575)) (lf 92487031319405306755432466) (lf 12617996333166656798742) (lf 1056863)) (node (node (lf 114358941221000) (lf 136351925076026) (lf 114358941221000) (lf 114358941221000)) (lf 680003) (lf 53332555816989) (lf 3506487)) (node (node (lf 118757524684948) (lf 131956831289446) (lf 118757524684948) (lf 118757524684948)) (lf 58829174317131) (lf 2007269) (lf 3539303)) (node (lf 30239724199943) (lf 132505178595529) (lf 62129722695761) (lf 131951059927056))) (node (node (node (lf 10134560903) (lf 15704809578) (lf 10134560903) (lf 10134560903)) (lf 1482901) (lf 53332287348761) (lf 3326211)) (node (node (lf 12013756563) (lf 16107724912) (lf 12013756563) (lf 12013756563)) (lf 1876181) (lf 121510733389981) (lf 3260741)) (node (lf 85232590957988797898440714) (lf 129206509461643) (lf 127008761233574) (lf 3539313)) (node (lf 3825541159) (lf 63228026200147) (lf 16443662515) (lf 10201374744))) (node (node (node (lf 352267) (lf 15369355310) (lf 352267) (lf 352267)) (lf 12282282134) (lf 136903762043081) (lf 3375389)) (node (node (lf 1237015) (lf 14362124374) (lf 1237015) (lf 1237015)) (lf 127008023060679) (lf 6375989279) (lf 3277139)) (node (lf 6375596059) (lf 14832738445) (lf 136904835915945) (lf 3219847)) (node (lf 58827831861259) (lf 8929188018558074372242) (lf 136905641320629) (lf 117658213859356))) (node (node (node (lf 2080514059) (lf 128655075131446) (lf 2080514059) (lf 2080514059)) (lf 1532083) (lf 12765570287955625001034) (lf 3260711)) (node (node (lf 100615582834823) (lf 15369764960) (lf 100615582834823) (lf 100615582834823)) (lf 7047159881) (lf 1859683) (lf 3318163)) (node (lf 417827) (lf 53331750412365) (lf 15906726091) (lf 85771570872336)) (node (lf 1974447) (lf 14564368533) (lf 136905574121688) (lf 1597470)))) (node (node (node (node (lf 1335443) (lf 1597603) (lf 1335443) (lf 1335443)) (lf 102816619585683) (lf 119311441649815) (lf 1056889)) (node (node (lf 3422724115) (lf 14362894422) (lf 3422724115) (lf 3422724115)) (lf 1728707) (lf 6510321749) (lf 3309881)) (node (node (lf 1269787) (lf 133056611369066) (lf 1269787) (lf 1269787)) (lf 58829174300683) (lf 1612345848116297798) (lf 3359083)) (node (lf 88859811084653856798556166) (lf 132505178595473) (lf 1657395039200673872) (lf 10200793112))) (node (node (node (lf 13356032135) (lf 16241680498) (lf 13356032135) (lf 13356032135)) (lf 34638441930803) (lf 53332287332377) (lf 3482023)) (node (node (lf 15944596496403) (lf 117661569302606) (lf 15944596496403) (lf 15944596496403)) (lf 56630151028807) (lf 1008927827197329564) (lf 3211591)) (node (lf 837755303000948874) (lf 6241755211) (lf 62129454243881) (lf 3473779)) (node (lf 1384615) (lf 63228026183699) (lf 16309313715) (lf 131951596797976))) (node (node (node (lf 5033517067) (lf 133052584837166) (lf 5033517067) (lf 5033517067)) (lf 66524279136297) (lf 123709622493337) (lf 3408159)) (node (node (lf 30238247673863) (lf 131955757547606) (lf 30238247673863) (lf 30238247673863)) (lf 127007486173319) (lf 53332555800609) (lf 3424599)) (node (lf 18144022470673) (lf 5436465227) (lf 9150666052579048063144) (lf 3441021)) (node (lf 129204361715851) (lf 5973385299) (lf 1117027413064843444) (lf 15369207836))) (node (node (node (lf 3154370577) (lf 12482797626) (lf 3154370577) (lf 3154370577)) (lf 1482909) (lf 121510733439179) (lf 3359023)) (node (node (lf 118209782145159) (lf 133055940280416) (lf 118209782145159) (lf 118209782145159)) (lf 14564270279) (lf 106994141370980030466244642) (lf 3473761)) (node (lf 1466531) (lf 53331750412305) (lf 1941613) (lf 95667175669776)) (node (lf 1974417) (lf 1761367) (lf 1990875) (lf 15033171998)))) (node (node (node (node (lf 73735) (lf 14362632278) (lf 73735) (lf 73735)) (lf 8929061900174174208146) (lf 118761685926038) (lf 8658034785)) (node (node (lf 3422773267) (lf 15033983072) (lf 3422773267) (lf 3422773267)) (lf 1646787) (lf 6510321693) (lf 3506491)) (node (node (lf 50031738724379) (lf 136355683172466) (lf 50031738724379) (lf 50031738724379)) (lf 99740291233316286277107722) (lf 128108608643271) (lf 3539307)) (node (lf 100617059360903) (lf 123709085524113) (lf 64329148555347) (lf 100065759117336))) (node (node (node (lf 92919001391241) (lf 102266258800686) (lf 92919001391241) (lf 92919001391241)) (lf 11437260579666835947558) (lf 66526426767385) (lf 3244303)) (node (node (lf 10182981059645553156114) (lf 15369617486) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 56630151012359) (lf 6510338135) (lf 3244363)) (node (lf 10478164982626875817996) (lf 5436448781) (lf 66528037642281) (lf 3375481)) (node (lf 15637749897) (lf 120410953392339) (lf 8121131123) (lf 10469269532))) (node (node (node (lf 13624369291) (lf 13087719478) (lf 13624369291) (lf 13624369291)) (lf 11511308765289616048152) (lf 136904298930329) (lf 3178785)) (node (node (lf 47830836371475) (lf 14630559834) (lf 47830836371475) (lf 47830836371475)) (lf 8486466154191170060422) (lf 106390194929471084095471648) (lf 3211609)) (node (lf 53328528793617) (lf 114912858300615) (lf 1925227) (lf 3359103)) (node (lf 1433647) (lf 6241820693) (lf 13872528070710125199448) (lf 133051376877596))) (node (node (node (lf 5301854219) (lf 119859250413626) (lf 5301854219) (lf 5301854219)) (lf 4228341791) (lf 14832853147) (lf 3522863)) (node (node (lf 1253401) (lf 15705350250) (lf 1253401) (lf 1253401)) (lf 15638077641) (lf 1876069) (lf 3162467)) (node (lf 1482915) (lf 62128917192777) (lf 7315742797) (lf 13087408144)) (node (lf 63225610018867) (lf 52232775721031) (lf 1794235) (lf 15704342558))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac2490c3c70835 0xdb41b3492385fa 0xdac17a8366924b 0x24a603b878a924f) (w 0x1952495c7610e09 0x1d1433d46558ec2 0x14cc47c492d8e12 0x10f43d9492f91e2)) (q (w 0x23d421e87b69263 0xe2c1b34933923a 0x244c49888f0926b 0x24de3a287429263) (w 0x24e63a187450e4d 0x4a4440493b8b2e 0x24fe17e8466927b 0x19da4a0c4510561))) (q (q (w 0x14cc2ef46778ec2 0x238c09488869287 0x251e32a86f0928b 0x252631e875f0c29) (w 0x1bc24a5c7610e7d 0x1d843af494d8ec2 0x18544a8c6f1129f 0x1cfa4aac4e112a7)) (q (w 0x14cc4a185171256 0x1a663b0869892af 0x1e2a4acc26b0de2 0x1dc24adc90f070a) (w 0x19a24aec801070a 0xa740bd86b10dde 0x258631b870a92bf 0x253c39f49638a3a)))) (q (q (q (w 0x250c4b2c615129f 0x252e4a5868692cf 0x15724b4c2b306d5 0xb541b5496b8372) (w 0x25be1a1892292db 0xd0c1b4497186d2 0x25d63b0872292e7 0x18542cb89778ebe)) (q (w 0xe2c1c882b092f3 0x25f619282b092f7 0x7a24bfc63b0cb9 0x6440f241d583aa) (w 0x24ee49d89429303 0x1c8a4c1c36d06d1 0x185233bc1e50cee 0x18ec3b549858ed2))) (q (q (w 0x197632e89878c2a 0x102c4c4c2b306d1 0x2636067824c9317 0x263e1c2816709c1) (w 0xdaa4b8c97106d5 0x130c3fa4991865a 0x13243fb4993897a 0xda24c9c99311ba)) (q (w 0x1d343404995872a 0xbe4291855a8d03 0x26661928360932f 0x266e30b85cb0c11) (w 0x267617a82fd0841 0x267e01b82cf0351 0x1644382c9750e09 0x268e49c85929343))))) (q (q (q (q (w 0x185c2bc85330bca 0xb741c482b0934b 0xe4c2cd49a785ea 0x1bb439e86ac9353) (w 0x17c2252c4a5053a 0x1d5437946ed88a6 0xe4c27649ab8ea6 0x225c40f801a935b)) (q (w 0x26c631e8750935f 0x1b224d9c6fb0df1 0x117c2f949b58e56 0x26de285850f1216) (w 0x1b2a4dcc39d09d9 0x18d434546cb8df6 0x26ee4a384de8d17 0x1faa4dec4c50fe9))) (q (q (w 0x1d8437049bf84f6 0x1a7a4e0c6f10dc3 0x1d5434d49c38c72 0x1ba24e2c6570d37) (w 0x208c00d49c39386 0x1b843a848239136 0x209c44f801a938f 0x21e4408801a9393)) (q (w 0x272e1c682b09023 0x272a4e6c2d306c1 0x1d9430a49cb8952 0x261e4c386908ecb) (w 0x19f24a0c4471281 0xe1c158467d8c6e 0x1fc426688b6939f 0x5400c813693a3)))) (q (q (q (w 0x133c26587f2826f 0x1d8434349d193a2 0x274e31c868e8d0f 0x1b5a4eac65b0486) (w 0x1d8436946d78e8a 0x196634586588da7 0x203642f880d0035 0x19fa4ebc72b0ecd)) (q (w 0x10b443a467f8c76 0x1bc24ecc86710c6 0x1d543a949db8da6 0x18e631c865a93bb) (w 0x17aa32dc4530bd9 0x1d3c33249df837a 0x61a332c17b0d26 0x211c139869383d6))) (q (q (w 0x278643e88d1103e 0x207e468881f030d 0x1f9a4f1c6a90539 0x1fa24f2c83d0506) (w 0x27964f282850502 0x18c60bd86310cd5 0x19ae26684bf0fed 0x279e14982970845)) (q (w 0x9a44f4c69b0d11 0x26c436249eb848a 0x1b163b086c493db 0x1b544f7c7550dc5) (w 0xda24f9c47113e3 0xb241b449f585a6 0x186c30b88f893ef 0x200c1d887f493f3)))))) (q (q (q (q (q (w 0x27f64b086d893f7 0x61a4ffc40f0a36 0x17b42f88231037a 0xd9c1a284ea9403) (w 0x281630c87b69407 0x281e0b981770495 0x176422f89b71402 0xfcc0a080cc936f)) (q (w 0x13344234141845e 0xa4c16f4a098fce 0x1fec26688d09417 0xa541a282b0941b) (w 0x92a507c4eb06c2 0xe1c5074a118452 0x285605281409427 0x285e3f3827f107d))) (q (q (w 0x285c142827d0fd5 0x68450886929433 0x133c3f34a07940e 0x26f43f94a1b908a) (w 0x133426488ca937b 0x68429649bd937a 0x1fbc2668896943b 0x28860d081e8943f)) (q (w 0xda41b382df00c2 0x24441d888e285bf 0x17fc2fc89fa9447 0xa4c14c852e93f7) (w 0x201426488ea944b 0x28a6299851a944f 0x2322515c7fd1002 0x236a516c805099e)))) (q (q (q (w 0x165a517c805099a 0x20042998a2b0e0a 0x210c00d47058ffa 0x206c00d4a2b9012) (w 0x130c3f9481b9126 0x1ff2518c66b119a 0x1ffa519c8f10986 0x28de4018a3589e2)) (q (w 0x130c47b84f111e5 0x8ac0664a39946e 0x1fec26188ee819b 0x209c26187e48457) (w 0x1c163828804904f 0x28ee3e9811d11b9 0xf0e22383c3083d 0x87a0d4c1730351))) (q (q (w 0x1f6251ec22d0b5e 0x28fe44387fd0236 0x17aa3b4c6fb0ed1 0xe9a520c50b0a1e) (w 0x18dc3944a438686 0x2162394c5970c6f 0x2372522c847085a 0xe9a523c7d3092a)) (q (w 0x1c5a524c2a70556 0x293639f8a4b8ec2 0x293e2c889390bc9 0x1cd2528c1cb04d5) (w 0x25d438b47358e8a 0x25d63b087308e2f 0x1072529c2d506d1 0x238a20ec293052e))))) (q (q (q (q (w 0x1d4252ac8650322 0x29662b38a579496 0x1a2252dc9750e45 0x1cc252ec7330eaa) (w 0x8142d2860b1362 0x1c5c2b549b18c1e 0x18d43ab47178b2a 0x162a31ac7430c16)) (q (w 0x14cc52747438a1a 0x25a2527c60f0af2 0x1d3431149698616 0x5ec003866314bf) (w 0x7160e281cd14c3 0x178a0e6c5c10bc5 0x16fc4024a63887a 0x299e3aa873294cb))) (q (q (w 0x184c2d28a5d0481 0x178c200824094bb 0x18f4319873f0d12 0x184c30787310e66) (w 0x9044a585e28803 0x10042d3840707f2 0x1472200c6130c1e 0x1d5438344078312)) (q (w 0xc1402146338e66 0x1a2618585668c7b 0x188e3128623000d 0x138a312c2f51415) (w 0x27743924731887a 0x29ae01a836894d3 0x169a200c2590801 0x252c2f24a6d8b7e)))) (q (q (q (w 0x18941b34a6f8486 0x1d5433c462586d6 0x293e12c8a4e94e3 0x29ce44781cb10b1) (w 0xac253ac20514b9 0x8141364a77871e 0x18ec3504a798c26 0x1a862df860a8c77)) (q (w 0x29ee307849f0c15 0x13ea531c25914c5 0x1d4227dc1790a12 0x127c3034a7d8d32) (w 0x2a06197836a94ff 0xdaa541c5770c11 0xe142cb4a858656 0x130426187f0950f))) (q (q (w 0x22ec26787f69513 0x264c1958a899512 0x1e5c26187ac9517 0x219c26187e8951b) (w 0x2a4610285a8951f 0x6c4e484c30fdd 0x7bc4004827904e 0x1b343a686629527)) (q (w 0x29c4399466382f6 0x212c26187e68e67 0x2a5603b878694e3 0x130c3ff4a978fee) (w 0x1cac38e4a9991e6 0x9a254dc69d0e3b 0x72c2b54a9d840a 0x1c663aa8718953f))))))) (q (q (q (q (q (q (w 0x2a6e1358a9b0ad1 0x99a550c38f06d1 0x15242cd4aa38c76 0x2a9e2bb859a954b) (w 0x1aa4366c74d0d99 0x2aae14e83b91553 0x1aa435ec74d0d79 0x272a556c29d0636)) (q (w 0x2abe27689cb894e 0xe4c2734ab189d2 0x2ad62bc860c9567 0xac255bc2cb06d1) (w 0x108c20f82c90886 0x112416484209573 0x139c1af84209577 0x2ae415883e307ca))) (q (q (w 0x15e42ca4abd9576 0x1c263a28708957f 0xac2560c2d306d5 0xfac1584ac38952) (w 0xd244ce841f158b 0x2b261648360958f 0x2b2e01980370841 0x2b362cd81bd0ab5)) (q (w 0x2b3e22184490561 0xac2568c2d50845 0x139c210834305ea 0x2b5622d82b095a7) (w 0x2b0a56bc3e50561 0x10cc2f14ad9894e 0x2a6e3098a9a95b7 0x2b7620d847706c5)))) (q (q (q (w 0xac41c68adf8592 0x27a41204ae1894e 0x2b8e190836293d3 0xd9a572c35f0835) (w 0x14c42f84ae780be 0x2bae0de85f095d3 0x18320ebc1d703d1 0xda252cc60f14b2)) (q (w 0x2bbe2768aed85ee 0xd824e7c38d139d 0x1e6c00d4af18726 0x8144f4479b8f4a) (w 0x1aa24f4c61314f2 0x297e14e800714be 0x2ec05b803b0072 0xe60b081090216))) (q (q (w 0x298201dc2290439 0x13a205dc1fd0406 0x29e620f81fd87ca 0xac20bec17d0035) (w 0x72c54d4af3873a 0x13b41a484e895eb 0xa94155846515ef 0x146429885ea95f3)) (q (w 0x13ac17e84e895f7 0x2114265884695fb 0x211c262884895ff 0x2c0e24a860c9603) (w 0x13e2582c60f0af2 0x130442544f98a12 0xbdc16d4b07908a 0x12dc15584b89613))))) (q (q (q (q (w 0x12e61c284e0896f 0xd82585c6fb0e59 0x1dc3bc4b0d8656 0x251c26e4b0f907a) (w 0x54a588c153128f 0x932589c4cd01aa 0x1a4e3498b158426 0x92a58bc7550cad)) (q (w 0xe6c2754b198342 0x18544a785e29637 0x137258ec5bf129f 0x27bc3b14b1f92a6) (w 0x2c8e30a846f1643 0x2c9625e861b091a 0xc36186831514bd 0x46c58989c504d5))) (q (q (w 0x162e1a6858a964f 0x9962b682650b51 0xfd620c841707e9 0x1382594c5790acd) (w 0x54a4edc40f13b6 0x1b8a595c12904fe 0x11cc59586e3962e 0xeac52f4b178252)) (q (w 0x115c1584b2d8766 0x115456a4b2f88ba 0x2bce1cc8af295ab 0x2cc6189811d08e5) (w 0xf42599c58b0b35 0x54a59ac5fb0bea 0x2ce613f8b378236 0x2cee3b681570f29)))) (q (q (q (w 0x11ca59ec2d30845 0x6dc0f44b3f891a 0x2d0e18583669683 0x2d1623889c109b9) (w 0x1ce25a3c3971529 0x2d2637485a30df6 0xc7431786a50d85 0x2c2c37c4b4b800e)) (q (w 0x14d41bf85909617 0x261e4c38240969b 0x1dda4e9c9d30db5 0x19740a94b4f80f2) (w 0x1f9a5a9c11d16a3 0xdc42704b5582ba 0x2d6621e84dc96af 0x1e725adc1b70351))) (q (q (w 0x1da436d4b5d82ba 0x2d7e20787698c2a 0x18525b0c65d1655 0x127c58f4b638ec6) (w 0x1d4c3aa8b6296cb 0x2c7a5b4c60716cf 0x1d543b14b6b891a 0x32c08847538ea6)) (q (w 0x1ace359829c8197 0x1d56073828316bd 0x145c30a89d70e15 0x139a385c8550a66) (w 0xe4c1b3476386da 0x26864d0851693af 0x25363af894d09b5 0x183236dc6fb0db5)))))) (q (q (q (q (q (w 0xd725afc6150ea6 0x1e43f34b6d86da 0x18ec3b54b6f8eee 0x2dce30a826d16e3) (w 0x2dd64a189390b21 0x214442a8b778a66 0x1a46353869096f3 0x2dee06d8259130d)) (q (w 0x16425bec39306d1 0x4743f34b7f86da 0x106c01a841e9703 0x2e161d18b6e9707) (w 0x1d4e30a87530c11 0x18325c3c3671089 0x1be637c86fb0eb6 0x106a5c4c6910489))) (q (q (w 0x106a5c5cb8305ba 0x112c2f64b8d884a 0x2e4622584e6971f 0x92c12680330351) (w 0xa0c10c883c9727 0x57c3f34b959432 0x2e660738152972f 0x2e6e1a6834b09cd)) (q (w 0x1aa24bbc9770c29 0x1aa614e86ff0e9a 0x1dda37fc5330a2d 0x2e7e0af8b9d83ee) (w 0x149a5d0c54f0be1 0xa725d1c54f033a 0x29a430346ad8d5a 0xb6a5d3c591174b)))) (q (q (q (w 0x2ea62928527006e 0x14ba5d5c2d70a5d 0x17a24b5c52512d6 0xcbc1b34bad8a8e) (w 0x2ec61b68b42975f 0x1f9a5d9c6f109bd 0x6c0768b5d96ba 0xd9a5dac8431012)) (q (w 0x2ee64e78bb78646 0x28025ddc12904d9 0x1d8437884db084a 0x202424686150ebe) (w 0x5643f3475f909e 0x20265dc82b08ec3 0x17c4500c1b90ab1 0x2ef61b684ea9773))) (q (q (w 0x1e721b2c2b306c9 0x109422f840f01aa 0x2f060948472977f 0x1852358c6b10539) (w 0x1d9c30a4bc38992 0xd9a395c72b0ecf 0x6cc2a24bc58712 0x2e2a2a2c5170a3a)) (q (w 0x3b43ce4bc78896 0x2f26212843d083e 0x21124a6c94d0c29 0x2aa414e4bcb96de) (w 0x1ba637d86e89553 0x9025b8cb710c29 0x259c42a4bcd81ce 0x1c2e3858850979f))))) (q (q (q (q (w 0x136a5e7cbcf10a1 0xe4c5664bd19306 0x2e565ca87e697a7 0x2c1c57f84431715) (w 0x2dc41344aff9086 0x2f561d18b4e960f 0x12345e1895109bd 0x2f0e4a984de92a3)) (q (w 0x11c2364c72b0d91 0x13b2395c6151642 0x2532590c4eb07d6 0xaec1ae4bd786da) (w 0x2f6e29885de97b3 0x182a5eec2d30835 0x151c2cd4bdf94fa 0x2e065c0847097c3))) (q (q (w 0x2c4a5f1c1890a31 0xa6427d4be582aa 0x29e05380cc89f7 0x87a066c17909f1) (w 0x5cc0d3421f82ee 0xf3614b83cc834f 0x13f227cc50f0ba9 0xa4c16d44fd82f2)) (q (w 0xf4614b83d085b7 0x76a0ecc17503b1 0xa5c1e741db82ea 0xf4e14b83d2879f) (w 0x265a0d5c1730355 0xa4c16e45d58a16 0x8760bb821c85bb 0xcc22ebc50f0bad)))) (q (q (q (w 0xa544b74331852a 0x155e285855692df 0x15722acc50b0ab1 0x142c2ad455d8a16) (w 0x265e0bb8a3c8ab7 0x2cd251ec2931611 0x5b40e94b09852e 0x267e0b9899e83a7)) (q (w 0x15024a1c61d1285 0xa2c16345418a06 0xc7e146831e858f 0xc6a18ec28d0639) (w 0x140c2a1431b851a 0x83e0b7820e8a87 0x82a106c16f0419 0x5ac0ca420b82de))) (q (q (w 0xef614783bc832b 0xeea1dcc28f0771 0x5b40e843bb851e 0x65e0b5819683a3) (w 0xb0a162c28b0589 0x5c427a42c38516 0x13ce0b884f289eb 0xf0a27bc17109ed)) (q (w 0x187c53143c381da 0x2cae2648b2a94c7 0x263a59ac4bd167d 0xa4c4d3498f8c42) (w 0x255e30e8956934f 0x12e201dc1770075 0xa0c5cc44b98c42 0x2b1e4f38ac6967f)))))))) (q (q (q (q (q (q (q (w 0x13a2349c0170d25 0xa345a54b998962 0xb7e00a82de9697 0x2ae24f5c27b13d5) (w 0x5b40e24ab993ce 0x276e25f89da838b 0x2c9a186c28d0619 0x12f45b54b2784fe)) (q (w 0x2cb61478b2c96d7 0x284a5a2c4bd1689 0x279c55e4a13854a 0x25462618950957b) (w 0x2caa5dfc4cd177d 0x18b40034be782b6 0x18be31780068c5b 0x1a313c627000d))) (q (q (w 0x18ac00346298c52 0x18ae333817a800f 0xa1a0bdc66902f5 0x1aac14e42878d46) (w 0xa76357829c8ccf 0x1852179c6bb05e5 0x1d1432346158ed6 0xbce3a282f28c8f)) (q (w 0x1942324c6fb0c91 0x1a9c32546518df6 0x194e35386528c97 0x189a334c74d0d69) (w 0x1d3c33346278e9e 0x18a639e86288ccf 0x1ab2315c73d0c55 0x1c8433746a38e7a)))) (q (q (q (w 0x1a9e39086c08cdf 0xa72003c721000d 0x1bbc316429d8e42 0x1aae37786b08c5b) (w 0x18ba33ac6a50ce9 0x5cc00d462f8d4a 0x5fe0bf801a82e7 0x6a0bcc1790035)) (q (w 0x5dc00d417582ea 0x1a9640a801a82ef 0x6a356c7e50035 0x20dc00d46af9056) (w 0x1ad6419801a8d63 0x6a35dc7c10035 0x20bc00d46c19076 0x6e3ba801a8ddf))) (q (q (w 0x61a006c00d030d 0x5c0c340138026 0x61e40b8186802f 0x13ca27ac29109e9) (w 0xa4427b44f38522 0x13d628084f489ef 0x13da279c50109e5 0xa6406644f78a02)) (q (w 0x13f628484fc8df7 0x5e22eac1b90ba9 0xa2435241798532 0x61e45181868513) (w 0x1aba352c7ef0d59 0x22cc35846ad914e 0x1ac645786b48d5f 0x1b0235ac7cb0d75))))) (q (q (q (q (w 0x22ac37746bb916a 0x6e3bf801a8d83 0x2942377c4cd167d 0x132458b472184fa) (w 0xb7e00482de8e7b 0x2daa3a2c155164d 0x13343aa474d8c36 0xab61568a128e9f)) (q (w 0x10423aac61b12a1 0x27bc36b84750296 0x2f623b5cb630eca 0x1f0642287758626) (w 0x14cc3f2c5790b21 0x1b1a40ac5f510a6 0x2e54583481793de 0x7ec25887c3023e))) (q (q (w 0x20be5de88149057 0x20ce1b683930f81 0x20cc41bc7431599 0x26d431b882f10aa) (w 0x21644158b950ece 0x2124421884f0562 0x2c0441f85f510a6 0x9a2415c851108e)) (q (w 0x11542f6482f823e 0x213c158882b1077 0x15dc5e9482b9086 0x1d44582860d10aa) (w 0x9a434d869916c6 0x121c25887c3023e 0x17d442984e9109e 0x2e2c5ca85ed03f6)))) (q (q (q (w 0x213c158882b0886 0x17e441f85bb1092 0x20ae2fa8843019a 0x20ac30b883b10b1) (w 0x20ae421884f0562 0x1f9a41dc5f91431 0xfc427448a38992 0x213c158882b07da)) (q (w 0xf8c0fe482b9086 0x210c42782b11056 0x340bb482b8bee 0x205442a49518026) (w 0x13ac40ac36d0732 0x294619283669427 0x20bc3e184b31425 0x1d9c5b186370d36))) (q (q (w 0x17e441f81fb1146 0x20ac42180cd0b76 0x214441d85f51092 0x2c1624384ea9427) (w 0x211258bc8a31091 0x11d4185831306c6 0x1f0a593c7e70252 0x121c2598471023e)) (q (w 0x102c1598b26967f 0x2c9a5b5c425108e 0x2cfc2738b6b0826 0x18dc36d86e9102a) (w 0x17d44298767130a 0x2b4a40ac3a910b2 0xd9c2098419068a 0x2c04422838706d2)))))) (q (q (q (q (q (w 0x17e441f8815098e 0x213c42188591426 0x212441582ab10a2 0xe1c3e048159076) (w 0x12cc3e0c4eb06da 0x26d434d882f0f86 0x211c580876716c6 0x7ec41f8af70896)) (q (w 0x33442885bb0bf2 0x214c424882b1086 0x284e40a883b0bea 0x2c8a569c9ef16c5) (w 0x2bdc4154b238626 0x36c126883c964f 0x2cc4c286db081a 0x2c041e6879d015a))) (q (q (w 0x1094225845f108e 0x205450983a9164e 0x205641d882b0556 0x13ac259822904f1) (w 0x17e430c88550732 0x25fc5f24a138b76 0x1f0c37587e7023e 0xe6427584b3167e)) (q (w 0x17e441f861910aa 0x112c22f88470f3a 0xea430b8859164e 0x20ec40a860f1426) (w 0x21244158843019a 0x131c42240cd8bea 0x20561cc8387179e 0x109442488a3179d)))) (q (q (q (w 0x14e429d895e9427 0x15dc451875296d7 0x286440a8a13159a 0x216459384250bf2) (w 0x16f4424882b109e 0x1b243ba4815819a 0x21145c584c7108e 0x1b26273836d070e)) (q (w 0x1d444a484c7170d 0x121c1a283490c16 0x210c41d86c91092 0x214c424882b10a2) (w 0x1b2606685bd0bea 0x1f04509c4870c15 0x25243b38751136a 0x112c4238b011432))) (q (q (w 0x214440a85f90d92 0x17d442988491056 0x3342d680cd0b7a 0x1f064bb85948d93) (w 0x216240ac4150499 0x2c6c5b74b278c2e 0x2f66259827897a7 0x21541cc85f909d6)) (q (w 0x20ac59385cf0c32 0x2f9631686849057 0x336066882b0d91 0x1032364c32106cd) (w 0x186442a482b8ed2 0x3325f5c39917d3 0x1a4412040cd8bee 0x2fbe0268b2c97db))))) (q (q (q (q (w 0x1ba45f8cb310fcd 0x2f744224bf3930a 0x2fde2638b0117eb 0x1d9a5fcc7430b35) (w 0x214c42a8b290e3a 0xf141e08b0097f7 0x39406f862e878b 0x27bc50c8b6297fb)) (q (w 0x12c43e1811f08e6 0x2ffe189883f090e 0x47c30689c708e5 0xacc4b54c01892a) (w 0x1b2c277835d1807 0x3016427898517f6 0x2ef45cc8ad51432 0x21542bc8c010f86))) (q (q (w 0x21145ff8313107e 0xac42fc85f71092 0x214c0668843109e 0x17345d64c078bea) (w 0x11d42498b2c9813 0x2e142754b2d88e6 0x214c4228bff180e 0x210c42782b10bea)) (q (w 0x2ffe2fb88490bf2 0x18344ee883b16c5 0x301e42988550af2 0x147c2dd81fb160d) (w 0xe4c5788bf91076 0xfc4243830b180e 0x12c43e1811f07ca 0x15e44d688548a3f)))) (q (q (q (w 0x12c43e1851f1802 0xf045ee451f90a6 0x147e28f84e8980f 0x302e275836d0b29) (w 0x15e441d89490e46 0x30362fa885310aa 0x3034607c39309d5 0x17d45ff851f07d6)) (q (w 0x210c42782b1019a 0x17dc42485f9107e 0x131c2218bf48a3f 0x212428f83c51602) (w 0x213c15880cd0bee 0x53459643c59086 0xd7415e82b500fe 0x147e4bb8590829b))) (q (q (w 0xd9a4bbc4951661 0x2cc62738b2d868a 0x1c0a5fac0ad0799 0x12cc58d4bff8c5e) (w 0x30465348608981b 0x1b42609c313170d 0x345154c158c5e 0x30660098c17802e)) (q (w 0x306e29881890a59 0x30761cd83871795 0xf1260fc259129d 0xe6c5a74c21983a) (w 0x308e08e8b12969f 0x21545afc57916bd 0x304c4294c2590a6 0xf141a483450bea))))))) (q (q (q (q (q (q (w 0x30a65698472984f 0x47c243883b184e 0x17e441f84b30f86 0xc4c6024c27878a) (w 0xdb41cc8387108a 0x17d442983c5019a 0x4a43f3483b9076 0x309c41d84ea980b)) (q (w 0x309e2a38b329077 0x21542bc8c131801 0xd1425987c3184e 0x3084429884f09d6) (w 0x17d42fc883f1076 0x1f0241dc3c5019a 0x3cc20f4c138af2 0x30ae0db824a9843))) (q (q (w 0x212232ec65d1625 0x20ee41d8c2d8bee 0x2114617c38713e9 0x2c064248b01098e) (w 0x2c02618c2d90845 0x3341e2883b0bee 0x216422a8c08878b 0xac430c861710aa)) (q (w 0xf14066884f1086 0x185c61388589077 0x17d4427861910aa 0xf1441d8beb019a) (w 0xf1441d8beb09d6 0x20cc40b846e878b 0x211418984c70762 0x277438348338726)))) (q (q (q (w 0x2c064e384709077 0x35423889f10819 0xd725f5c3b10866 0x15e4189860713da) (w 0x30265b3860a93db 0x21225c0c3b11701 0x1ba43864bf797ee 0xc4c15d851708de)) (q (w 0x182c39487588e1b 0x21542df88510a66 0x13f460189ec9867 0x16fc427884310a6) (w 0x27b642a885710b2 0x2c0608f8b010c15 0x181c3a886e11701 0x20fc2fe88530af2))) (q (q (w 0x21642df83b11602 0x28644a44b8190aa 0x17f4601c60b0ea2 0x211c5ee884513da) (w 0x121c1b68c331702 0xf1442b88590b7e 0xf941f588a309da 0x129c42484b10f86)) (q (w 0x228e421884f0562 0x1cd42bb87570c0d 0x13c441985a3159a 0x2c0441f85fd10a6) (w 0x21642df884f0762 0x20ce42883c510ae 0xd9a5c0c58b1599 0x2b345c08c358ade))))) (q (q (q (q (w 0x211c5c58c378726 0xf941f584871066 0x129c42484b10f86 0x228c421884f0562) (w 0x15fc35582869067 0x178430382b5046e 0x1d441ae8bd50b4e 0x1b844da8735126e)) (q (w 0x14c423786e70dca 0x21145d4831317e6 0x2134421836d0726 0x211c1d88b011082) (w 0xf1442b84870b7e 0x168c2b08606846f 0x1b844ba89dd08de 0xa1e2df873f0e82))) (q (q (w 0x214c27e823709d9 0xec4580883f0bfa 0xfac24383d5108e 0x129c42484b10f86) (w 0xf1442b88590b7e 0x228c421884f0562 0x16fc60142379066 0x27bc4bb87e68dcf)) (q (w 0xc4c1b6835d0d8e 0x1b9c2fe885309da 0x2f7420d88450566 0xfac2438833046e) (w 0x212425887c307ca 0xf1442b8859094e 0x8de421884f0562 0x8dc5fb8c3715fd)))) (q (q (q (w 0x129c1f283eb1146 0x8de421884f0562 0x24363ca0b06d1 0xfc42f682368dcf) (w 0x210c42782b107d6 0x20bc2d08470846f 0x168430548338c16 0x2bfe5d488509147)) (q (w 0x16525eac0db0819 0x15e45bc4bf38e46 0x14c457f4b798b7e 0x26360fd898c97ef) (w 0x1b6c41e85a7081a 0x2d8c4c28c1f14ce 0x3544154c038b7e 0x18d42f1482b8fce))) (q (q (w 0x30de5c28844983f 0x1032415c4251055 0x13ca61cc7e701aa 0x1c7436c4bff97fe) (w 0xaec278840b0ace 0x215261dc3b10626 0x29345944b7996f2 0x29362df84f11286)) (q (w 0x103a61ec3bf1715 0x1d4a61fc6d71312 0x56c58947538af2 0x310e2218a089883) (w 0x13a2622c3391695 0x27bc0a64c47846e 0x1b6436a8313136a 0x3542fe840d10a6)))))) (q (q (q (q (q (w 0x201c42687e71432 0x26d624a8b00829b 0x213c0fa8277182d 0x1e74212814c9603) (w 0x8dc275836d08ae 0x311c22188470762 0x215c421884f0562 0x30e20a6c845078a)) (q (w 0x1da260bc8470762 0x1e742128c17029a 0xac4623844308ae 0xf1442b8843109e) (w 0x15e431b8c0a829b 0x17f420688530db2 0xec43f38a1901aa 0x1b66275839310aa))) (q (q (w 0x302e2c2858312bd 0x115c3ce84250db1 0xac46238443108e 0xf1442b8843109e) (w 0x165a0a6c237029a 0x1c8c39f85e50bba 0x216236cc73f0bbe 0xec40a688571806)) (q (w 0x211c21283c510ae 0x311c22b879d0886 0x536421884f0562 0x14e42bf858112bd) (w 0x14c45d488510c12 0x1d4412d825d0bbe 0x28644a4894f0e7e 0x201c420884d1086)))) (q (q (q (w 0x21641e288570b7e 0x3540ad8b509807 0x121408b87e71432 0x1ddc5bc896b06be) (w 0x13f460183950726 0x21242fd85ff10a6 0xf54275836d029a 0xf1442b8859046e)) (q (w 0x110c42383e3084a 0xac462384570f3a 0x2c5c0a6c843109e 0x14cc27889a0962f) (w 0x2f7442a88510af2 0x106c1598a1b1566 0x139c1b68a09077e 0x2c5c2fd88531886))) (q (q (w 0xf1442b8859029a 0x8dc421884f0562 0x18bc35c82c4829b 0x2c5e1d4841e846f) (w 0x20ca5bcc5bd0bd9 0x311a419c495023e 0x213c158814d08aa 0x11542744c039086)) (q (w 0x47424a8470982f 0x310e57b8c029873 0x28625a4cb4908dd 0x13c45fb4c4784ea) (w 0xc4c1438b490bbe 0x20fc2fe885309fa 0x210c42383b1136a 0xa1e42b85bf108a))))) (q (q (q (q (w 0x182a5a4c5fd1431 0x2fc424386e10ea2 0x12cc3e18b4910a6 0x21244228c03090e) (w 0x21641e288570b7e 0x30cc5a489ec97e3 0x216442b8845092a 0x2d2662387c293db)) (q (w 0x13ac1b6839913da 0x212460183c517e2 0x2fc6298859a93db 0x300a5fbc5bf1811) (w 0xa1c3e14c1d983a 0x307427584870966 0xa1e1e284251806 0x257a60ec48717ed))) (q (q (w 0x182c30484910b0a 0x277412e825b0a7a 0x2d8c4a48b1d0db2 0x13ac1b6839910aa) (w 0xa1c226879d183a 0x201c420884d0b7e 0x215c42c8c030666 0x21244f68425078a)) (q (w 0x213c60c42879886 0x2aa655483ba93db 0x102c237835509b5 0x261436b89ef1366) (w 0xb1a60cc76516c6 0x62429342c7804e 0x20c52f4c1d8a62 0x31261ba894c9867)))) (q (q (q (w 0x177c2a0c1b50a81 0xec460c4c4b929e 0x313e0a387e6989b 0x27bc4d9847309be) (w 0x31461898b63130a 0x11ca629c1bf0225 0x1adc1634c55980a 0x10e426a866706ba)) (q (w 0x315e1b68acc858f 0x181a62cc53f0b2d 0x12345fb4c5b8af2 0xea420d4c5d90b2) (w 0x31862378c5f8566 0x108420d80ad07a1 0xb3c2a4852498c7 0x319e5cf87e698cb))) (q (q (w 0x214a634c0f3034d 0x1b3c1dd4c6b8bea 0x11cc14e87e70246 0x2d8c62889ef06de) (w 0x210442683131646 0x10e4216843518d6 0x17d442b4c5190ae 0x216462e8c5098db)) (q (w 0x31be5cb877698a3 0x2c7c4f78c4f08e5 0x31b4429831316c6 0x103a627cc5118ba) (w 0x313a628c2bd0046 0x1fc3174c4f891a 0xdc41b78c5d8d66 0x7c11d819498e3))))))))) (q (q (q (q (q (q (q (q (w 0xbcc28d85e50362 0x19bc14e83710a72 0x24dc3848841109a 0xef42df86088363) (w 0x15dc24d81b10d9e 0x2741ec8b6313ba 0x1d9436b840b081e 0xcdc1ae42f38576)) (q (w 0x1d4317466f8676 0xe841ae877700a2 0x201c420859b06da 0x14444278c5680eb) (w 0x144011862e8743 0x1d41d04c5786ba 0x103c205809d18ae 0x201c42382bb148a))) (q (q (w 0x14c429c86b31082 0x1b3c1de85bf0bbe 0x274179866f0362 0x1b2c205840f07b2) (w 0x1d944c286d7126e 0x2164420884d0576 0x1d65228847189e 0x215a0d8c1490fcd)) (q (w 0x24dc62542f3985a 0xe8633387110eca 0xad427081b1081d 0x126c2df83a106e2) (w 0x2164420884d05e6 0x16345228847189e 0x26cc3b286d700ea 0x178a03ac497130a)))) (q (q (q (w 0x199c38885df0a82 0x5ec2c285948363 0x1c0427985a50446 0x31642ef853d0d56) (w 0x24dc39a85bf163a 0xbce3b386370eca 0x15062c886050bbd 0x21342af82f318d9)) (q (w 0x214a337c8071082 0x1d9c31b866f157e 0x125c2a0853310aa 0x18dc3b289370936) (w 0x1d442a83750ece 0xee203ac859148a 0x15062d285a30146 0x4a337c1331455))) (q (q (w 0x2c040fa871184ee 0x17dc42b4b01909e 0x127c58087c29897 0x315e1bb8b9c9603) (w 0x13c41ae8051063d 0x1b3462b85410a26 0x14e435189e30d7e 0x210442685bf0bbe)) (q (w 0x1b2c3b289370e6a 0x215424b849b130a 0x21341b883750742 0x16fc24b849b1082) (w 0x250c55f82f2863f 0x16fc18f8b0110aa 0x126c24b85f710ae 0x21644038841109a))))) (q (q (q (q (w 0x1d41fb8c4f1092 0x1d9c31b8765126e 0x2ed40788b5c85e7 0xe8607b8c30863f) (w 0x1822289c3c91455 0x214c27882c70ac2 0xfdc420884d0bf6 0x21242df849b086a)) (q (w 0x1cd44ee86cb0a82 0x1b343b28b63130a 0x213424d85bf13c6 0x10d421c83f71082) (w 0x313c03a885905e6 0x313c42485f710ae 0xb1e1a7808e80eb 0x216460485bf1895))) (q (q (w 0x1d6627884900ea 0xbce30589ab09b9 0x30521a7c5fb1091 0x168c2d285410146) (w 0x147402485db0326 0xacc515883d0a2e 0x107c20d8b8301e6 0x109440388411792)) (q (w 0x10f43ce8435085a 0x2c0602486228ac3 0x4425aec5bf18b5 0xbe42934111814e) (w 0x25fc0a94bb58a5e 0x2fc428b4c31819e 0x312e16c842097e3 0x54a627c2d10561)))) (q (q (q (w 0x3b451549bb9376 0x2bcc2754c5781e2 0x316e2438c0898b3 0x213c42182ab18b1) (w 0x2fe2636c0751096 0xe742738c738606 0x1d44258c6d029a 0x15e4304414d8bf6)) (q (w 0x16fc0a6885518db 0x2d8c4ee885910ae 0x277450985fb10a6 0x216442b85bf16c6) (w 0xa1c62d8afc829b 0xd4c42b85bf029a 0x53603a884b10b2 0x31cc27642878bea))) (q (q (w 0x213c4218af3054a 0x212c0a683c5054e 0x309262dc28700ea 0x2bf2143cc5b050e) (w 0x5341e28287090e 0xc3203ac0751096 0xaec20540e581ca 0x11bc09180e4829b)) (q (w 0x2dba072c4710822 0x452143c4e7073e 0x13a250ac113142a 0x300a5b7cc590886) (w 0x316e273839d0732 0x31d615382f518c5 0x31de15382cf18c5 0x1526152854917f1)))))) (q (q (q (q (q (w 0x169a63cc0cf162d 0x8641254c7b8752 0x12bc25682b08433 0x31f61ba8bc2895f) (w 0x121263fc6050acd 0x2ea41a385f10826 0x14942a4859b17f2 0x137a640c4fd0a8e)) (q (w 0x69a37cc49f0df2 0x320e2938525006e 0xdb41ba8c2710a9 0x10942f64c27909e) (w 0x321e1f1896e990b 0x32261da80df0821 0x102c1ae83ad18e1 0x31c615d8c511912))) (q (q (w 0x322e22784450561 0x312a646c54d0a49 0xbdc5d44c4b81ee 0x8b427c4ba98a4a) (w 0x39c41e85eb049a 0x1fc6194c8f819e 0xaec6448c71084e 0x17c2619c36f06e2)) (q (w 0xd244914c718a8e 0x15442f8492387d6 0x324e2c4859a9923 0x17b264ac54d0be1) (w 0x144c20d4c9789f2 0x3266291824e8a27 0x31c442a83750f81 0x31c442a857900ea)))) (q (q (q (w 0x4c43374c9b80ea 0x13843e1836d1902 0x252458f86f1093e 0x151c29282d906a6) (w 0x57403a884309fa 0x151c5d484530f3a 0x326c212807506a6 0x19be429884309fa)) (q (w 0x2154640c3751825 0x19be429866f1937 0x2d4404f807f0c45 0x2d441ad8264993b) (w 0x1c643b2873509e2 0x2c044f1426596c6 0x8241998265063e 0x168c2d482b10b8a))) (q (q (w 0x10841d483bf019e 0xafc15b88470836 0x14c428b82b30576 0x17fc648883f0be2) (w 0x2104426884f1086 0x1c242788075100e 0x19bc42887650e6a 0x82642988571096)) (q (w 0x1502132cc9b10a5 0x151415d835518fe 0x1aac4f187130d9a 0x2c7c1b8836f092e) (w 0x252437884f109c2 0x1c643b287350e12 0x8242128b9f16c6 0x19bc42882650b1a))))) (q (q (q (q (w 0x1d42ec8841109a 0x1f9c425884910ae 0xd72104c34f10a6 0xaec36d86cb1866) (w 0x654316867086ab 0x103c18b81b30052 0x145c28e8c890e9e 0x210442682bb06aa)) (q (w 0x65636d84f1100e 0x309c6388c1310a9 0x151218bc85300ea 0x10ac21386ab0e26) (w 0xaec1aa8195061e 0x13c44038841109a 0x10840678c9c832b 0x145c4f182b3057e))) (q (q (w 0x1714298833306e2 0x16a42f882b109be 0xea41f281590b46 0x32442578b8b0f86) (w 0x1c2439a8195108e 0x26143b2858d0de2 0x214427882651292 0x21344278843062e)) (q (w 0x17641a988071082 0x121c429885700ea 0x1d4613894c84cb 0x211a187c425090e) (w 0x5740ca879d08a6 0x1d9458f8c490e12 0x10941878851130a 0x215c03a85d904ca)))) (q (q (q (w 0xd3c104848710a6 0x6563f3884b1092 0x300a104c2ff0be1 0x1f9c2738209169e) (w 0x13b2132c075032a 0x9942548c030412 0x99603a81951092 0xc3e3b287350b45)) (q (w 0xad41d683b518b9 0x3545df840d057a 0x201c420884d0fce 0x117c3ce8333084a) (w 0x213c56a89850db6 0x99422588471086 0x65642b819500ea 0x13e2132c5310a35))) (q (q (w 0xdd43af43178462 0x1d4638835590aa 0x1f9a337c84b032a 0xaec215842701ca) (w 0x201c42683b1189a 0x6544c286e90db6 0x32445c540e590ae 0x11c41ba83a910aa)) (q (w 0x211c3f381290ebe 0x21444c286e901ca 0x12342fe883f0cde 0x65403a83531086) (w 0x2cfc62d40e59096 0x261437485fd107e 0x1d40728c911806 0x19be0ca88570762))))))) (q (q (q (q (q (q (w 0x2c0615382ab1805 0x1d8e24387630b2d 0x2d3e03a8c951885 0x52c3f34b9f81ca) (w 0x2e7c42882bb0822 0x1b6c374876308e2 0x14c44a489850e46 0x1d433785f110aa)) (q (w 0x65442b83b101ca 0xd0c1a28b908cdf 0x17c417c8c428ec7 0x211c580846918c6) (w 0x65407280750cde 0x15640c084f881cb 0x15e42cf8ba68cdf 0xc4c42a8bfb06ea))) (q (q (w 0x215c0ca848d1646 0x15fc52f4b9f90a6 0x159c15f82b700a6 0x214427885170ada) (w 0x1c6459a8b9f0a8e 0xebc1db86e90e12 0x2c8c4c2876516c6 0x1d44038841109a)) (q (w 0x1234429831310ae 0x1d215fc531032a 0x39442582bf0be2 0x211a5a7cb4f057f) (w 0x2e7e15982bb18c6 0x2e7c5dfcae90a2d 0x214427887650e12 0x214c42b8469169e)))) (q (q (q (w 0x2c0403a819501ca 0x59c5ce40e5857e 0x211c229879d0e9a 0x1d46248c4d10aa) (w 0x1234072842510ae 0x326421142bf832a 0xafe15f884a969f 0x324a0a6c3b10299)) (q (w 0x20ac3ce4b9d95e6 0x112c42383b108be 0x215c0728075057e 0x1da40a640e5832a) (w 0xafe39a8764832b 0x54a415c5cf0bd9 0x1aa427a4b9f81a6 0x1e745aa874c8d53))) (q (q (w 0x212c03a8c2788a6 0xdbc5f74c33884a 0x136c6288b3506e2 0x1bc436d86e90626) (w 0x17d44a4898510a6 0x30640728807109a 0x212c2468c33108e 0x17d40724bef884a)) (q (w 0x30ce1ba87e49833 0x2fbe0728bef1859 0x136c303836d154d 0x2a9e24686f10ea2) (w 0x151c5d685bd1292 0x2fbc03a8c4910aa 0x31aa621c84b091a 0x252442a87231866))))) (q (q (q (q (w 0x39403a85310a8e 0xb941ae4c4d9096 0xf5c0508aa906e2 0xc4c591857f166a) (w 0x16f430385f510a6 0x1d4436586e90bd2 0x21044268949130a 0x2fbc03a80e50b3a)) (q (w 0x3134621884b091a 0x2c8c1d48b8a9887 0xd544254c5190a6 0x17d4628435580ea) (w 0xd4c42183550aa2 0x12345f7807501ca 0x17c462188471096 0x297a1aacbef00ea))) (q (q (w 0xdc41b7804d004a 0x1dd459a83ab0766 0x1b2c24683131646 0x146c63589850dd2) (w 0x1d9442887090576 0x21044268531189a 0x310e42580e5100e 0x2fbe5f785e900e9)) (q (w 0x2a9c2cd83fb16d9 0x12343a886070aee 0xc4c591857910aa 0x16f43038c1910a6) (w 0x26143a886cb17de 0x310c425848d1292 0xd560728c2d06aa 0xf1422d82ff09d9)))) (q (q (q (w 0x2db603a80e506aa 0x181c2bc8c1910a5 0x17a42de89490ea2 0x3941e2845b16da) (w 0x21525b6c07506aa 0xf1422d8b6d1922 0x2db603a835501ca 0x116c5b68487050d)) (q (w 0x1d41aa80e5078a 0x396185836480eb 0xa1e37286d71315 0xd9a1aaca510561) (w 0x5143f343658656 0x1b6c374840d08e2 0x5161d8874d130a 0x1b24158498b908e))) (q (q (w 0x2e1a5f7c45916db 0xb4c2924b8780ea 0x262c2128c269833 0x11845f7498b884a) (w 0x213c4218b550f3a 0xdb458f8075108a 0x21244a486f109b6 0x262e21288571316)) (q (w 0x212a556c0571559 0xa6c162498b9316 0x2643178b4b0d72 0x11bc238802b00aa) (w 0x1b4c370840d0816 0x145a04cc4db0de2 0xa6e159885109e2 0x106a5f7c361139a)))))) (q (q (q (q (q (w 0xa6e1d48bdd0536 0x309e5f7830b164a 0x2e1c1858c051669 0x261437485fd107e) (w 0x21146138c2d90a6 0x1d94384853100ea 0x174c2f64c2790ae 0x21542bc8c2c9887)) (q (w 0x1d4430385770b36 0x309c2f485bd1292 0xc2c14d846e984f 0xc2c1b5429b97de) (w 0x309c1b6875e985b 0x11ba3afc84b1316 0x309e20d83a9185a 0x31360678b2b0fcd))) (q (q (w 0x107c1d48c0508e1 0x1b842fe883f189a 0x137c37e86f112fe 0x1af418e4c0586da) (w 0x2de43034c4d93c6 0x157c626833918a3 0xce602a8841109a 0x14c42a387e510a9)) (q (w 0xb0428b47e58be2 0x27c2f486230a62 0x13c42d185a90b7a 0x316c3f2885098b7) (w 0xc444f18b8706da 0x2104426833910a6 0x109c2158075100e 0x1c244a487510e46)))) (q (q (q (w 0xc2c0a287650e6a 0x1ba4237847100aa 0xc4642b83b1130a 0x17c219ccb790b45) (w 0xc444234c5d8b32 0xc464c5884b0ebe 0xd3a3afc42f17a9 0x15e4628434f8622)) (q (w 0x1d442f8854710aa 0x262c1a788531292 0xcb41598512869f 0x294c2788bef0a2e) (w 0x215c4298ae90a27 0x124103862e97ab 0xc7c35c85a9107a 0x108416183a901e6))) (q (q (w 0xacc172802d0836 0x201c42085170a32 0x1e745748c51908e 0x31ae26f84db16aa) (w 0x2f5263fc31f163d 0x1c2439a8c6b06da 0x13c44a487650de2 0x211442385fb10a6)) (q (w 0x2f5642b884900ea 0x17c429889890a2d 0x1c242788075108a 0x262642b88530eca) (w 0x31ae1c2816509bd 0x212442885fb1311 0xce41fd8bbe9313 0x1cd44c4836d09b6))))) (q (q (q (q (w 0x25243b286f10e12 0x2f542fd885309e2 0xc44424834f10a2 0xc464c588571096) (w 0x211219ccb0b0b29 0xb121a7c07513ea 0x2626206840b0056 0x262e4238a450289)) (q (w 0x2114188884b13ea 0x25325dfc85700ea 0xdaa4a6c36d084a 0xb4c63b896b0ae2) (w 0xec404c4bd5909e 0x25345ea8847148a 0x21042888bbf06da 0x212c03a8845100e))) (q (q (w 0x215c424855f0622 0x1e745db89408133 0x2c7c1b6884716aa 0x210c21284db028a) (w 0x26cc03a8845109e 0x31fa0a2c857130a 0x28ac1d4841f1792 0x2e1c185832f08de)) (q (w 0x1ba403a884514a6 0xc7c210494d930a 0x2f261b68596977f 0x262c3b38637129a) (w 0x2644288533028a 0xc4442c884b10aa 0xd3a04cc84910ae 0x309a0a2c42517ae)))) (q (q (q (w 0x1d442289850dd2 0x1d442282d3028a 0x2f6c55341459092 0x16fc3b28949126e) (w 0x253642c842510ae 0x2a9e15382c918c5 0x21144278c351599 0x2e5c6024bd580ea)) (q (w 0x21145ea83970eee 0x2534553894d00ea 0x212403a8845028a 0x212c42480991316) (w 0x2662fd88570622 0x10f42108c570f39 0x16fc2ef4145884a 0x212c26d86f5126e))) (q (q (w 0xdb4298885710b2 0x13f460c834f0622 0x210c03a88450132 0x1e740048c68869f) (w 0x109421e81450842 0x14bc0dc834f028b 0x216442582d31832 0x210c04c84fd0622)) (q (w 0x11ba1a7c075108a 0xd9c1d8830b050e 0xa1e4248075108a 0x1b84205896908dd) (w 0xdb426d86f10da6 0x211442483b1050e 0x1d445ae428780ea 0x1bd642988551292)))))))) (q (q (q (q (q (q (q (w 0x16fc29886350bbd 0x2e1c19086f517f2 0x211c1438075108a 0xd3c5228bd710ae) (w 0x26418888591096 0xb435b82c2850f 0xdec2e085190cce 0x1c2c5e7853306fe)) (q (w 0x1d4420884d10aa 0xb63b2870910a2 0x2b342bb8b430acd 0x213c1b4834f8592) (w 0x211426d802d0c6b 0x252437884f100ea 0x21644288b630e32 0x14cc14d46f587ee))) (q (q (w 0x1ba403a884510aa 0x21443b28709130a 0x18d4212884910ae 0x13c403a88450dea) (w 0x21644288b630e32 0x25045df429b90ae 0x210c1b08321065a 0xd3c5aa879d109e)) (q (w 0x213c58f84db005a 0x1bc42788075108a 0x21445b187191292 0x144a016c3f710b2) (w 0x15841d485a30bb6 0xa6c234802d084a 0x1c242788075108a 0x216442887650e6a)))) (q (q (q (w 0xe5c637402d90ae 0x1e74628853310aa 0x136c26f8425087a 0x21141fb802d06da) (w 0x252437884f100ea 0x21443b287350e12 0x164a016c85710b2 0x1aac0d7817b0afa)) (q (w 0x17042e185e50a32 0x2f3c299837f06f6 0x201c420884d10aa 0x252439f872309e2) (w 0xa6e42887650e12 0x15a419a805714bd 0x14e42cd85770ace 0xeb41da80290a62))) (q (q (w 0x1474205840f0a2e 0xdb414d8bd10566 0xb44238a4509b6 0x21144038841109a) (w 0x252437884f100ea 0x1d9438489850db6 0x21644288b630e32 0x1ada014c85710a6)) (q (w 0xa1c014402d8cce 0xa6188884b0132 0xa202bc2390bc1 0x260a04ccc250bea) (w 0x9c16242398592 0xa6e1a28ac4850f 0x1792188c5310a59 0x4a4614434f9836))))) (q (q (q (q (w 0x14e617c83608a27 0x24d22b0c0f5083d 0xd1c2cd45c18646 0xe242a389cd0c6b) (w 0x1c2e1a383668deb 0x1ba41b3830b18a9 0x1bc426d898506da 0x17dc4a4883f1092)) (q (w 0x24d603a88450bf2 0x29da4a6c32306c1 0x24d442549698712 0x17342f649358052) (w 0xe3c2a88bf89317 0x2f141584a778562 0x2b261c78ac89687 0xc7c51583cb083d))) (q (q (w 0xcc218fc367064a 0xa9c1b386e70bee 0xf5c55443cb94ee 0x2124515846f0122) (w 0xd9c1858321064a 0x210442684df05d2 0x1bc452983f70b3a 0x21144c286e91292)) (q (w 0x294c18f833300ea 0x24603a8845084a 0x24418fc98b14ed 0x109442185f5109e) (w 0x24603a884510b2 0x17d40488389063d 0x1d4422884f1086 0x18ba048c42510b2)))) (q (q (q (w 0x17e441f812d004a 0x14c428d88071082 0x11cc2cd83b307f6 0x2124185834708de) (w 0xccc36483670d66 0x109c2158841109a 0x1c241e58851108e 0x31c44c287650dd2)) (q (w 0x24442788430bea 0x1d44228859084a 0x212c49a842518ba 0x24604c88590052) (w 0x24d218fc34f0485 0xf044b4434f884a 0x213c4218bdd13ea 0x2b342bb860c8797))) (q (q (w 0x176442784df06da 0x1d4463384df0472 0x21141e589490de2 0xd1c3a1423980ea) (w 0x1b9e56683670797 0x17645228c67163d 0x18d631a8bf88e87 0x2fe21e5c3cb1599)) (q (w 0x17d449ac36905f2 0x1d0a515c38f054a 0xa4425834f0472 0x1b9a014c0910132) (w 0xd1456b409186da 0x164458584e08133 0x306429889f506da 0x15a45a68aac8473)))))) (q (q (q (q (q (w 0x1d9c5fd87190c6e 0x210442684f116c6 0x214c42a857900ea 0x1b9e240836a869f) (w 0xb4c11c84250836 0x8e603a88451096 0x1d9436b8287081d 0x73c028856a850f)) (q (w 0x19a45fe82868e87 0x13541bf86b313c6 0x1d0c3e0849b092e 0x8e44238b630e32) (w 0x21542bc834f10a2 0x1d44038841109a 0x17fc41f849b092e 0x123442485fb10a6))) (q (q (w 0x306211cc84b0052 0x14c45fc42878a8e 0xd9c15983210a2e 0x2144278834f86d2) (w 0x13841b68287155b 0x1d944a487090de2 0x17ec27e823910a6 0x212c014848d1092)) (q (w 0x1d442288571086 0x1d0c18d856696ab 0x6c42bb86bd09e2 0xbac1b6859b13c6) (w 0x1bc42ef84e10a62 0x1d944a48719126e 0x21642df858d16c6 0x21044268b550363)))) (q (q (q (w 0x17fc41f849b092e 0x17ec27e823910a6 0x212c014848d1092 0x1af603a88571086) (w 0x29dc1df8ae50909 0x2d4408b834f0712 0x2fba3a1c7650e12 0xb542f889a70a62)) (q (w 0x107c21083bf0902 0x1c242788743019e 0x213c143876510a2 0x210c2fd84fd10a6) (w 0x1d0e03a884510ae 0x3064297854b0289 0xafc2a0414585a6 0x1b340a2885109e2))) (q (q (w 0x21642df843913c6 0x211c35e84250e86 0x125c2438841109a 0x214c03a88450936) (w 0x21242fd84fd0472 0x210c4258029091a 0x323c207414590ae 0x2fe429282ab0566)) (q (w 0x2ab442184fd0a8e 0x1c2437884e106da 0x21143b289490dae 0x6c442b885300ea) (w 0x126c24b8841109a 0x214c2ff883f00ea 0x21242fd84fd0472 0x210c4258029091a))))) (q (q (q (q (w 0x316a0d8c857028a 0xfec2018b51024a 0x1f9442884f10a8a 0x1d9c53387090c6e) (w 0x21044268b630eca 0x29142168425100e 0x1aac389842b07ee 0x6c426a842b13c6)) (q (w 0x13f411c858d028a 0x17fc2fd883f10a6 0x125c420884d1086 0xa424688490936) (w 0x17dc3f388571096 0x212c014848d1092 0x6c60d28baa828b 0x8e61b3830b17f5))) (q (q (w 0x2a0215fc2d706d1 0x2b45ee440385a6 0x25aa26ac2d30842 0x1ce22a2c5250606) (w 0xb2c646454b8db6 0xd2e1a582b08d7b 0x165a389cab70561 0xe1425c87399616)) (q (w 0x51426c87c08e87 0x17ec42988550af2 0x212c014848d1092 0x212c63381448053) (w 0xec420640298052 0x1f061d8840a828b 0x2f3a3f2c9650bc9 0x273c27548078b7e)))) (q (q (q (w 0x1d442280291602 0x2bba426c843109e 0x1d44228b01139e 0x12cc6018843109e) (w 0x1f02426c029109a 0x25961b482b30ed2 0x201a522c9cf06d1 0x112c1698859159a)) (q (w 0x21140148b01139e 0x1094421884f00ea 0x2ab659684ba900f 0xda4403857716d1) (w 0x112c22488590b7e 0x21140148b01139e 0x1254421884f00ea 0x201e42687c31092))) (q (q (w 0x10944038965108d 0x21140148b01139e 0x2124421884f00ea 0x25964e1826a900f) (w 0x273c4038aad09cd 0x2114421884f1602 0x201e426802900ea 0x273c556c6c9159d)) (q (w 0x2bbe23e836095cb 0x273c2548c0305ee 0x1d442280291602 0x2cb64038843109e) (w 0x13aa5aac6c915a9 0xa458089cf165a 0x210c4278075108a 0x2c044e789f6965b))))))) (q (q (q (q (q (q (w 0x210c4278075108a 0x2e1e01484a91806 0x17ec42984f10471 0x213c58089cf10a2) (w 0xa403a88451086 0xb2c5774239900e 0x139c2548c030472 0x213c58089cf165a)) (q (w 0x201c03a88451086 0xd9453b42398052 0x2bbe427884314ef 0x213c58089cf06c9) (w 0xfec2ef4b979086 0x1cd449b85170b46 0x14c427887650e12 0x214c2a48b3310a2))) (q (q (w 0x2bbc42c85bf172e 0x300c11c8b87108e 0x201c59684e70952 0x21140148b01139e) (w 0x8e6421884f00ea 0x273c25d8aed09cd 0x213c03a88451602 0xf14152884d1086)) (q (w 0x17dc014823910ae 0x92a014c23910ae 0x186c425407583f6 0x2cfc139883e8473) (w 0x53436a89ef09d6 0x2b5422588470762 0x21444278843084a 0x15442a380cd10ae)))) (q (q (q (w 0x185c42c855313da 0x13b4014861910aa 0xa411c88451092 0x13f461d8afe819b) (w 0x2e74423885710a6 0x2b5422584550b9e 0x17c42f5842508b6 0x166c2bb81f513da)) (q (w 0x21244278843019a 0x186442a8239108a 0x30dc014861710b2 0xa430c88550472) (w 0x5365c28854819b 0x90a1fdc63b04d5 0xd342cd46d58d22 0x186c01448078562))) (q (q (w 0x210c5018ad4907f 0xe4c30b8859109e 0x334014861910aa 0xe4c276883f1096) (w 0xa4066861910aa 0x1492066c83f1096 0x12a45e948498a8e 0x210c30b885915aa)) (q (w 0x211441f884b109e 0x212a41fc0cd0052 0x213c421861b16aa 0x213641f80cd0052) (w 0x8e4501c38715a9 0xa44278843109a 0x8e60148b27107e 0xa430d84ed1095))))) (q (q (q (q (w 0x534425483f8472 0x2114014861b0c32 0x29dc42a414d907e 0x139c25384a90c32) (w 0x186c425884f1086 0x20fc1c98be8907f 0x534593861b1096 0xa601480cd0472)) (q (w 0x3362f683f1062d 0x27b40a6c2731431 0xc5e01481bd0473 0x18442f585bd0c15) (w 0x17ac1f684f8907f 0xa0c125883c9087 0x12e2422c7e7172a 0x17aa19cc3850672))) (q (q (w 0x277441f44b98462 0x127c0b284dd0de6 0x28643bb82750f86 0x109430889ed03e6) (w 0xbca41fc0290972 0x594179484d893e 0x20fc42542f3893e 0x7cc11c4317862e)) (q (w 0x1f0c17982398eee 0x184442b85bf188e 0x127c5a442f38052 0x10942fa82f2907f) (w 0x213e299893a85e7 0x137249dcc470051 0x18343ad89b30ec2 0x15e449d87c3093e)))) (q (q (q (w 0xa430882f310a6 0x215442c884b084a 0x18442df8c1e85e7 0xbce18b82f28ec3) (w 0xc5e2e585c91815 0x1bcc4ee86110d41 0x14fc12e85e49277 0x211442b4a778c22)) (q (w 0x6dc2f988590b7e 0x286413989ed037a 0x277430585bd0052 0x17ce01486110de6) (w 0x17cc26d83850471 0x216211cc0290c22 0x182c2ed85bd0bda 0x1bcc31b89dd0b2e))) (q (q (w 0x1ddc1c284df0dee 0x27b43e181f302b2 0x1f9c50c827304ea 0xa441f82390c22) (w 0x47c238423990aa 0x212c17982388bb7 0xcc05681728473 0x17ce226842085e7)) (q (w 0xb5421083e312e1 0x14fc605477795a2 0x21443047c38a7a 0x484092862e8fcf) (w 0x12cc25882b0907f 0x2032425c4e7108b 0x3443580170026 0x2bfe03c886095df)))))) (q (q (q (w 0x7a2580c3e30799 0x27ca593cb410356 0x2d2a4f9c7c10762 0xdc0f44b2d80a2) (w 0x2b0e1f58ac2967f 0x2b525a0c1db03d1 0x149a5a4c455173a 0xf8c5fa419b8336)) (q (w 0x2e161a1833096ab 0x102e23a89f10815 0x13aa577c86b15dd 0x9dc5774b87872a) (w 0x6ae0dc81aa972b 0x2bba5cbc9371285 0x1b40a14b9d84e6 0x2efe08f872080db))) (w 0x7a25e7c2cb0561 0x7a45384bd18312 0x2a245608a3097a7 0x17ab))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,125356406538375),(9,125356406538379),(11,125356406538387),(13,657604719695413264),(20,95663820357678),(22,12064621030353373036610),(28,3122240455364105195389349438561857214248787978),(29,102266796662930),(43,930969599633468175430514532391),(54,66498447057536491931697290),(58,12282282035),(72,614091105900292577526325772369),(76,8412710709141305884866),(83,116560246309013),(93,16616688732438838669006218255830958086),(101,7969952806079227412616),(102,136905439813848),(114,114363101438023),(136,65289816484907333759189128),(155,107214867234971),(160,14832279698),(162,103367400751576146292432918),(166,12148129855),(185,873790146729820294),(186,873792345753075846),(187,873796743799586950),(188,124804368777350),(189,14905419600110310195234),(190,873791246241448070),(191,873797843311214726),(195,13087703208),(202,2596433186609757704566984049025086),(203,10847144907794660253702),(205,1044962122311000233),(211,819750800968704134),(212,1035923583082487942),(213,1049465169229701254),(216,1040455772629557383),(226,2170465435547780508135207559380998),(230,113643749955256794804297784),(232,10994520702001000833034),(233,10994736874783114616842),(234,129205167055014),(235,129204361674891),(236,102266259726474),(237,128655344099466),(254,123709555384531),(260,136903694885065),(261,11289668611578937106450),(262,11289920813158069854226),(263,11289920815357093109778),(268,133603213631654),(270,837769598330101906),(271,1089973376486105234),(277,15369764959),(283,2068998919981883390543564107759622),(284,1080987067548942382),(306,1612416766616059942),(323,9187564043226314367183),(324,80273610948675),(333,8412710712439840768194),(334,14794739153262386675778),(342,1013426478284120262),(351,127007553347719),(353,12027664488512367419398),(354,12027736546106405347334),(355,995409880616673416),(365,963883583378350214),(366,1035941177416278150),(367,64685206127272410331078795),(377,950366185211486346),(390,2028466290842674116885172300431366),(391,38689906390261073732845630),(392,127006881923177),(395,2454461274167221145002836253540386),(397,12175256455500821782538),(398,12175328513094859710474),(399,511836192119654995928174046706467483344918),(408,1053962173263995018),(412,316946806196395084416431685649),(421,8744783628215627874498),(423,886437914543026687413114953826),(426,68916594074383651178037387),(434,129207314809039),(464,1040449725516931207),(476,12470404365078758055954),(477,12470512451469814947858),(478,12470512453668838203410),(481,118211795427475),(482,1094498417932353582),(485,614091105900292577526392905928),(486,981902380739747986),(487,1089988771796639890),(488,1089990970819895442),(489,1089990970954113170),(506,73752592532275843088703636),(509,1950092727471652890),(512,299616552599009877521898815513),(513,1058472920455176331),(515,1612380482732572742),(517,232760233695066539720165605402),(526,118761685803158),(594,2028478672963555933725056765018140),(599,8412710713539151020189),(603,123160135155868),(604,16712007861),(618,1040450275608486035),(633,194620672491619),(634,194621209362531),(635,194621209395299),(636,134706416484532),(637,16242229475),(638,133056612294850),(649,316941063208429071974521069599),(655,38689795678274732618809406),(668,1049453076279804105),(672,916177787583101432530488442964),(673,13282196222757367775272),(674,74962256293719262833090758),(676,1085496168560591049),(677,3039575),(683,1117024664621465768),(684,1080992019110232232),(685,1117020816129196200),(686,1117024664621220008),(688,972895731106373779),(709,130307833233629),(736,129206509478033),(746,136355079839911),(747,136355885252788),(749,104575551798932480008347677),(761,1013428126947156118),(778,237503102304318),(785,14351864145614343323654),(786,1035945575932575878),(787,14499438098204019736582),(788,14647012050793696149510),(789,14647165183078376472610),(790,14942159955973048975366),(791,15089733908562725388294),(792,15089887040847405711394),(793,3039591),(794,1085496168627699915),(795,3481969),(796,3514655),(797,3547451),(798,977373487780929670),(803,3449113),(804,3514649),(805,3547417),(808,3514653),(809,3547421),(810,3383583),(812,2547999),(813,136905573982361),(814,316941063023831003756406980633),(817,12507342870528068485154),(818,11548112178695171801122),(819,14499591248083033849922),(820,3187015),(821,15033163863),(823,74055635756519731484065992),(826,3350827),(827,1661862350514634790),(830,3481903),(831,3547439),(832,3186995),(835,3383607),(836,1630414672786972770),(837,3449143),(840,3547447),(841,1026921332099694739),(844,3383611),(845,3416379),(848,1711438235266080860),(849,14647165200672710262850),(850,80273610948638),(851,3285323),(852,282281160255261593010564563010),(853,14942313105852063088706),(854,1035908187906162790),(855,1089951383434608754),(856,1080944184179867760),(857,15052993570294320398402),(858,702641815480746012),(861,1116972981198831736),(862,1121523315976560841),(864,1053922586415644778),(866,3383631),(867,8486466158589753491590),(868,120410483581133),(869,3514703),(870,3187027),(873,3383639),(874,15975159621799385546774),(875,3449175),(876,124524082331787358938792016),(877,3514711),(880,3383643),(881,2842911),(883,120410684907718),(884,3514715),(886,136904768675993),(887,10551929453568162258970),(890,9187564043225576104141),(892,38689611161288901124161565),(893,15705358563),(895,13208413754460270772294),(898,614090803520804272744308195358),(900,3449191),(901,130306088231117),(902,17780534069267299817583672046115242063),(904,125355601141899),(905,69823878752919930499858626),(907,38689795678276380946677802),(908,3416427),(910,3481963),(912,1414189110826229786),(916,1914100217960792144),(917,38689094629935189986885658),(920,871548477747684347247044329497),(921,3039535),(922,3449203),(924,1589841044790116432),(926,27808651491856696322809878),(929,316946806048821131826755272721),(930,3209999204295301636121),(934,436899197540089888),(935,4722762847470307696671),(937,4722888962556008579134),(938,3579078221850369851423),(943,103366736668787293322403865),(944,4464630030378300071992),(945,1121520016703463627),(946,230906032537662),(947,233105055793214),(948,188574834868286),(949,2596381189501071964794424459247647),(954,826976288808761382545797021775),(955,8412683685343914016903),(973,684627416971264024),(992,103367400751576146292432966),(993,2454451369437833468400015279292450),(1010,38690090808160015501213752),(1011,927841582420713503),(1027,596757225045801650684908077250),(1028,71032804631083553853604034),(1030,819735405792378934),(1032,837749804301860922),(1034,977399330800853170),(1035,2842959),(1037,927821796849270862),(1039,117659825143894),(1041,981864992377716826),(1043,1008886590141939807),(1045,136905506881717),(1047,11584965139944509423645),(1049,63145348290971401981518527232611934237),(1051,614091105900292577526392914120),(1053,3121511),(1055,123615100291544634567647238),(1057,1121529363693248692),(1058,8412728729037172129949),(1060,1121528813870399686),(1061,68917073725758914401157277),(1062,38689906309194081013858333),(1063,38690090862213657396969552),(1105,14020102019999655944243),(1168,1094495120471548102),(1169,1026942225639678146),(1170,13893189713),(1171,13893189833),(1172,1035907085977903135),(1173,3383655),(1174,2941231),(1175,9150621011627119288416),(1176,9150621011629736509529),(1177,9150666047626010296409),(1178,8892384600203911069897),(1179,3449209),(1180,3088753),(1181,1589837196633538623),(1182,8264979067335235330075),(1183,9150593986187708997784),(1184,8412692696941886718105),(1185,13872496542763753201752),(1186,8486484160886587252763),(1187,86745150360733360006561824),(1188,227057741840446),(1189,3088695),(1190,1058460275534569670),(1191,38690090862203211029659704),(1192,8412589094907325776018),(1193,194072393007166),(1194,38689205319405182097276960),(1195,36574286196931022469922886),(1196,1589804757282013210),(1197,8855473062466563088465),(1198,1080943081916342302),(1199,2028448957264014187371642338213922),(1200,3481959),(1201,1914086473058533414),(1202,1562783159517790234),(1203,316949224343254281396377288766),(1204,8892357580805304344770),(1205,74962256293719262832951494),(1206,118211393175687),(1207,1026940026280878283),(1208,8412692695292820635842),(1209,113813212455110),(1210,3383667),(1211,104576031423285595509874717),(1212,4722875446808451612734),(1213,8412670175645416308881),(1214,68916594069877852527411339),(1215,3547423),(1216,11142297325370740170794),(1217,13893156945),(1218,235304079048766),(1219,38689094494807957900247062),(1220,6937391252185562137352696987500616),(1221,136905506881749),(1222,12281339927),(1223,106389641527148872540037137),(1224,120410416398475),(1225,15034171487),(1226,123708951281809),(1227,134702658117778),(1228,936862535705477259),(1229,208915330334773),(1230,118211527385238),(1231,7933005284633293947047),(1232,316946806196426614562297086022),(1233,1697927435847041128),(1234,4464621031426389377080),(1235,72846267160992591470190726),(1236,1085497268139466959),(1237,3121505),(1238,132506252411087),(1239,963850593868234838),(1240,35063091961366195722477623),(1241,3514721),(1242,38689906295681632461873181),(1243,136904298651801),(1244,132506252411081),(1245,21269615559050743809752956564605714454),(1246,14631485535),(1247,102258809692190),(1248,2892123),(1249,2842939),(1250,2580767),(1251,3121499),(1252,1008886590141939808),(1253,68917073748282960456048834),(1254,1040449725382910154),(1255,8412728724089973891266),(1256,14362984543),(1257,2810167),(1258,10588710352276196474902),(1259,132506252337354),(1260,9150593984536427307062),(1261,316941969755201819257287737366),(1262,3416445),(1263,16712106153),(1264,117653516009518),(1265,14315123807345938333762),(1266,12215238719),(1267,14430003350),(1268,284754923200821343185946230806),(1269,2176963526167573512214),(1270,98967724818478),(1271,3416411),(1272,2842967),(1273,284754622187009192525403045914),(1274,127008023118031),(1275,118211460325577),(1276,16644833409),(1277,102810176348190),(1278,2941271),(1279,257522661479598424338324570134),(1280,8855486620552901755047),(1281,75264044999737504878420162),(1282,131951596937240),(1283,127008895328431),(1284,117659421892654),(1285,1035945575462789254),(1286,15369683039),(1287,68917073707744516361486534),(1288,12282405030),(1289,208922041385076),(1290,121510531637384),(1291,102266258841646),(1292,12483674175),(1293,113261375381550),(1294,1044962120432017583),(1295,14362894431),(1296,127005875364010),(1297,8929260079443331440723),(1298,15503745190),(1299,136354072559711),(1300,13208413754460270542886),(1301,133606837706953),(1302,136353267253343),(1303,136353804124255),(1304,15034138719),(1305,126458870415455),(1306,1053905541636317214),(1307,1089999759597133854),(1308,8929278097140443013215),(1309,8265123215508995563547),(1310,977398780709625990),(1311,1035930179346415643),(1312,2040037),(1313,8855446076609705607312),(1314,8412728724089839599810),(1315,1008926173768187997),(1316,1080987070167130256),(1317,3383659),(1318,36574249303445074409619530),(1319,2454451368833296749100607679684633),(1320,114363102503051),(1321,118211460325511),(1322,8486484158686758821927),(1323,3121515),(1324,3984978658963837648970),(1325,3039601),(1326,287236849347511855567058911254),(1327,2028448957264014187361744988487686),(1328,2028404384168011861222355525255174),(1329,13872496542762679066649),(1330,136347294523422),(1331,3416435),(1332,3121521),(1333,114363102060679),(1334,1666398390298755122),(1335,2596448042192239092483072089964566),(1336,123156980031534),(1337,9150422825756194070571),(1338,287236849347511857216393502742),(1339,113643491664796120766554137),(1340,1013428677844312214),(1341,1711431636585537565),(1342,3121467),(1343,14020102020550485614621),(1344,129206509420683),(1345,208923115126900),(1346,129207314800838),(1347,13577380161131920498705),(1348,15034073183),(1349,129207650312287),(1350,123155503636504),(1351,123157516902454),(1352,13651108582383788974135),(1353,11744968734),(1354,1008885487811026975),(1355,123154966773807),(1356,128657893703775),(1357,32644945174231755805507610),(1358,11585073226335566356506),(1359,13355929156954310008879),(1360,132505044328646),(1361,1950092727471718442),(1362,1085497268072218825),(1363,8929206035155875651785),(1364,2312442308819152052944432278290450),(1365,2028463815567242959403672777801746),(1366,564568668072138031860461199554),(1367,68917073748282960925810882),(1368,8412728727938734350530),(1369,1085491220020134095),(1370,1711438234729144412),(1371,127007553347785),(1372,68917073721256414755258518),(1373,1013428127551529110),(1374,68917073721254765286482070),(1375,1657395039200698448),(1376,127008023109834),(1377,68917073748282960992862402),(1378,8412710712439907877058),(1379,8412710711340798976150),(1380,1085485721589465289),(1381,118761685573767),(1382,74962293209726508034818248),(1383,8412728726839155589314),(1384,968389382498336903),(1385,190773858123838),(1386,9187505493132019597506),(1387,8412710709141372993730),(1388,8412728729038447247554),(1389,113643749955257344492765209),(1390,66801232180508277658476742),(1391,66801232180508277658476745),(1392,4624946529451491458291955490455746),(1393,986402681496641734),(1394,564568668072138031860729635010),(1395,114363102093451),(1396,16711876713),(1397,16711876777),(1398,119310971953353),(1399,100067639099446),(1400,1085491219147604166),(1401,8892357587952331268290),(1402,32644945174231755805548570),(1403,15101264077),(1404,1117016417008984216),(1405,13208990287230585815078),(1406,15101296841),(1407,927841582420582417),(1408,981904030141407378),(1409,1711438234393468957),(1410,15101198429),(1411,4722789855323438333978),(1412,129206845071506),(1413,3023201),(1414,1058466322915647686),(1415,819750799357165599),(1416,21269615559050744104900861743958540310),(1417,86441406115155582617075737),(1418,100617461874835),(1419,118761685434451),(1420,127005875388591),(1421,123709823754385),(1422,38690090857699611402289208),(1423,38689205319407381657403424),(1424,15101239504),(1425,316944992291134308760995618878),(1426,436899197137535038),(1427,1035927981598785670),(1428,1630365194696540234),(1429,10551947470165694996502),(1430,32039412254177977467813894),(1431,8412728726838417309849),(1432,1013428677374501069),(1433,8892384613399460028624),(1434,1558298803491651610),(1435,708130114515660456140170567702),(1436,86441664356061815668711446),(1437,5756068777307792465944),(1438,1040449725517127830),(1439,109413152407687),(1440,1053944579131490442),(1441,72846193301955953345233090),(1442,316941969902793790644325449754),(1443,72846045714492557671915551),(1444,616566986015765833424005963970),(1445,262466865186225991416331452422),(1446,111225898279994892151955529),(1447,8597223188074167984278),(1448,38689094494794762149904406),(1449,316941063171404956346083418134),(1450,981904030141407383),(1451,871548476862227118711013711904),(1452,871548477747684348347361263641),(1453,126455515504774),(1454,114852675774871425656905820),(1455,4722875448457719152702),(1456,316941063171404971189557518358),(1457,228707009282110),(1458,38689205319405180889071645),(1459,209465555796030),(1460,4722888959806357078078),(1461,20106703344301110340738612848971055138),(1462,68916852346815631846867138),(1463,8892357587952868188354),(1464,173181672079422),(1465,38689094494809606832078874),(1466,2596448045819939095722619451408464),(1467,316949224343254284145760338000),(1468,16711876725),(1469,316949223531480426020239458329),(1470,132506252337350),(1471,13577744960948678787176),(1472,614091105900292577527265362120),(1473,118761685926023),(1474,1053962173599539338),(1475,123709823770769),(1476,15975159621249294188566),(1477,69521204589670402503540930),(1478,118211594469465),(1479,136905574064343),(1480,1121520017039089872),(1481,1035928531555958952),(1482,100066833702966),(1483,15532703509397612847192),(1484,123709555384477),(1485,130307229155533),(1486,102816552386614),(1487,708130114515642441741661061145),(1488,136904701575337),(1489,1121523315976364201),(1490,1661898639029403740),(1491,38689906381259372707414096),(1492,70126220951343373106135234),(1493,1040455772629418119),(1494,1121530463808970968),(1495,129206576603275),(1496,13892198475),(1497,124524082223690521716064288),(1498,127008761258150),(1499,129206576603341),(1500,75264487744119319828168871),(1501,94904034426425421198606367),(1502,15101296721),(1503,11585037213481465929757),(1504,104575551798932479471476767),(1505,38689205319407381120532512),(1506,132505044361418),(1507,616563661100750440629039333570),(1508,1657439570428305512),(1509,113261375782958),(1510,93694961032856553415655455),(1511,69823878752919380542677186),(1512,11745443879),(1513,1008899786160201774),(1514,127008627048543),(1516,1013431425952071860),(1518,1040450275608510671),(1519,173181672259676),(1520,1121528814205984976),(1521,1612380482799722594),(1522,11326598117525976858630),(1523,86441553675596823252877329),(1525,2454456316664039130489589294383129),(1526,15975159621799385645078),(1528,108207753249116707321823302),(1529,1855553422805008464),(1531,4722911481652784627774),(1532,1085496168627699916),(1535,262474119589653374185372729350),(1536,38689611147776452572176413),(1539,8966158070098450620623),(1540,576524530286821438),(1541,2292182186367447838471540521107490),(1542,123708816728209),(1543,132506252443855),(1544,202868486209644),(1545,4722875448457719054398),(1546,12507189738243388162054),(1547,136904298954965),(1548,1044962122311327951),(1550,127008760471591),(1552,972895731106373785),(1553,708129208743646459652649230361),(1556,38689094629935189450014746),(1557,12282380457),(1558,13893156939),(1559,1040455223410811085),(1560,130871791313366320427556890),(1561,111225898279994342463250511),(1564,12765570287405264789533),(1566,569518614729860658275137683650),(1567,127247117292271189629788182),(1568,86441406115155032525709329),(1569,136903694917813),(1570,269902967976462551764787347462),(1572,316946805790553202896428195902),(1573,1040450275608289415),(1574,2150183031385254387290908018622474),(1575,68916704772860842610278535),(1577,1049457471775776918),(1580,8892357587952868163778),(1583,118761684885575),(1584,856719797112265680849350508615),(1585,8929206035155875692742),(1586,1085494518957662409),(1589,871548477452536443168008413201),(1590,1711438234930520171),(1592,136905372786904),(1593,8892384605151780503753),(1594,8929206035155875668169),(1595,8929264583050610270409),(1596,118761684885527),(1597,1666447868389384242),(1598,316946805790553202895824076832),(1600,38689795673767284700733502),(1601,8560329705972183711912),(1602,16712106073),(1603,1026940026213769419),(1605,9187505488733838868674),(1608,136905372664009),(1611,1121529362619465908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577395,get4 s2577395 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577395 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a3a5ebc1650f79 0x2b1c1b34bdb84a2 0x25ac5268a3297d3 0x106c2128c8b100a) (w 0x2004544830b06be 0x28c411582b1077e 0x17dc27e88031532 0x2fbe3f789930bf6)) (q (w 0x29945ea8b771465 0x183c2128c8b100a 0xdb43f78a310456 0x2f562f8880496ef) (w 0x28e44d085310a66 0x106c5ee82b31466 0x200c2bc8bef16ee 0xefc2fd85f71532))) (q (q (w 0xe441cb82b11002 0x8ac307836d0716 0x1fbc4c98a891462 0x1214054882696ef) (w 0x2fd61b38a8897df 0x29944ab84d31341 0x2014299860f09e2 0x2fd65bb8bf489a7)) (q (w 0x72c55a8a570ad1 0x1fac54c8a390af2 0x183c2ff85fb0bee 0x29f455a4bfb9326) (w 0x25845f84bfd8e42 0x1c8457a869d0aee 0x17ec2fb8a991472 0x72c5e94af59326)))) (q (q (q (w 0x3d42b681ab0382 0x1114383841f0e32 0xf2c5fc834f0fd6 0xac42fb8a390bfe) (w 0xda416982c91466 0xc8418587ef0456 0x209c1e48a8b1532 0x2fd41968b7714a6)) (q (w 0x2f4e51889931512 0x28c407a80f7104d 0x17fc0ed8b2697e3 0x1474547819114e2) (w 0x1c6c20f870917e2 0x28e42698b29088a 0xac41e485f71006 0xb541648a33104e))) (q (q (w 0x28c411582b305a6 0xc8418587f70fde 0x15e45448993065a 0x2a2c54c8bd31002) (w 0xda454444d397ea 0x2fba269cb7709a6 0x264c5448a3112da 0x1fac5328a7492db)) (q (w 0x17dc2ff88031472 0x264c5f88a8f04b2 0x322c4028423019e 0x28c420d8941151a) (w 0x2a244c887ef0456 0x248c4b64a759326 0xc841b0899116ef 0x8ac20d842314ea))))) (q (q (q (q (w 0x1fbc4c98a891462 0x1bcc4ee8ab494eb 0xdb41c484e31002 0x18c2bb835097a7) (w 0x194c4ee813f0c1a 0x18e30786fd0de6 0x18aa035c06b06a1 0x145c35180bd0366)) (q (w 0x24ac35f813d0a3a 0x1d743a8831b0ca6 0x2a6c30681cf038e 0xe04035857714b2) (w 0xccc5e9806309c6 0x1fe43f687e306a6 0x1dc43de8165093e 0x24ac20340638c1e))) (q (q (w 0x29ec547875104a2 0x18c6458a651362 0x200c51c87bd093e 0x45c05781310fd6) (w 0x8ac24285ff0bee 0x1fdc3f7899308d2 0x209c1598a9909a6 0x105c2128a8905aa)) (q (w 0x105c5f48a3114ea 0x2a245188a750456 0x16f42f68a6480c7 0x17fc3f589b100d7) (w 0x121c2fb88031472 0x107c5f8896d151e 0x18e518899300c6 0x1c1c4ee806b14f5)))) (q (q (q (w 0xdb43988a8c80d7 0x1d6c59980f31366 0x26c453d8801151e 0x17c44028a650a66) (w 0x105c03585170a62 0x59424382b30c1e 0x2a2416484af0f7a 0x1fbc11589931462)) (q (w 0x200c26987710fee 0x17fc3f58be91472 0x28c45448a750bee 0xfd205ec22b1326) (w 0x29ec05a81b38b7a 0x269c3288751027a 0x1c84400869f0d32 0x6240f48a7117f6))) (q (q (w 0x8ac20b806b0a3a 0x28c416a82b30a22 0x1fac2fb88031512 0x1dc40b289930bfe) (w 0x1ae3fb849f09a6 0x322c4ee8a6514f5 0x10942718bd30de6 0x59424f806b083e)) (q (w 0x200c51c87bd06da 0x45c0998ae700ba 0x18c05e84850bee 0x2a24518822b0c1e) (w 0x1dc43fb87ef1326 0x18e53a8a9909a6 0x277405281b314f5 0xd3c6458707083e)))))) (q (q (q (q (q (w 0x29642bc88010796 0xd7c1858511093e 0x1fbc16483210562 0x29610285a480d7) (w 0x1ac3de80c500d9 0x17dc241847d1472 0xc8419682b1104e 0x29d416a82c900c6)) (q (w 0x264c5448a310456 0x2a6426987f70fde 0x17c433785ec80c7 0x168c52d859080d7) (w 0x183c4028a650a66 0x7ec1028bda816b 0x25d428c85a90312 0x183c2c887231256))) (q (q (w 0x171c2e2895e817b 0x6ce2098970818b 0x1fbc544822b00d6 0x15e405a83bf0a22) (w 0x134c3b883851532 0x200c51c88010fee 0xea45188993078e 0x8241b0435180c6)) (q (w 0x2d41a882c9089e 0x2a2440083850af2 0x2a6426987710fee 0xf1c51c88030752) (w 0x18c4c984811462 0x2d45648b42816b 0x1fbc544822b0902 0x28c44c98063077e)))) (q (q (q (w 0x2d631985a280c7 0x18a104c5fb1325 0x2a22031c9930bf6 0x31942a2435186d6) (w 0xc8427e8c8b0562 0xb4c3f7822b1516 0xf1c54480630ffa 0xfd64c98a31077e)) (q (w 0x2a240318ac10ff9 0x106c1798420880f 0x1d2c12c86d48907 0x33c5f885df151e) (w 0x2cf44028a65151a 0x10941fa8c8b1282 0x14bc29881890906 0x183c40184fd0a4a))) (q (q (w 0xb4c3f7822b0c26 0x2a2c51880630ffa 0x2a244c9832d0642 0x28c420389930bee) (w 0x14c40c48a6e80c7 0x13f21fac5250a5e 0x23e412c83f50bee 0x183c2238445151a)) (q (w 0x109406785fb0c26 0x2f744c88bf1151e 0x18c261889f05a6 0x2a245188b3d1326) (w 0x227c1698bdd12e2 0x28c411580630986 0x2ddc1b044079512 0x28c420d89910846))))) (q (q (q (q (w 0x264c03184c3113e 0x2202269c22b1512 0x184c12082050bfe 0x322c47c8259019e) (w 0x108c4c88bf1151e 0x134c1908941151a 0x227c11589931512 0x28c420d80630986)) (q (w 0x1cfc2df85e289c7 0x138c212860f0d0e 0x2a3c64588f904b2 0x2a34211899117e2) (w 0x106c26983211282 0x18c261889f11ee 0x8ac5188a891326 0x264a269c9930bee))) (q (q (w 0x2d1c57a44e38bee 0x17fc4408a89022e 0x19be03184c31326 0x2c9a343c35f0795) (w 0x19bc53881db0d26 0x255c47a8687090a 0x322c1f588f90b7e 0x227c115841f084a)) (q (w 0xaac47b82c90566 0x101c51984e31472 0x2a2426982d5104e 0x130c4c985ff1462) (w 0x96452e466f80c6 0x18cc2d246878b7e 0x17b429885bd0a2e 0x81434388f90be2)))) (q (q (q (w 0x33c20b8bf1151e 0x2a342ff88810cde 0xacc4c988270786 0x2a2451884d305aa) (w 0x28e403184c311ee 0xf0e2038a3309c6 0x2b9c12585991401 0x8145478a13090a)) (q (w 0x23dc30785a503f6 0x2a2416483c3065a 0x130c11589931462 0x1c1c4ee8a6700c6) (w 0x138c51c85310a2e 0x101c51984d30566 0x28c422285f116f2 0x121425687d28c67))) (q (q (w 0x2afa256c1170236 0x15e430487590c6e 0x1dc538466f8c1e 0x80429d86628d0f) (w 0x9a428b8541038e 0x18ec495897504d6 0x183c509875d0ea2 0x264c234866b0c26)) (q (w 0x18c261882511da 0x1a1a29dc5bf07aa 0x18c28e818903d2 0x1c840f78a708cc7) (w 0x1e1c331870f0c76 0xdb433788f5072e 0x14ec242805d15ce 0x12b431988f90b7e))))))) (q (q (q (q (q (q (w 0xf0c19685ff1102 0x28cc4c98a991472 0x2a2426982b3080e 0x18c26184e311ee) (w 0x2db41e1c9930bf6 0x8ac51884d30592 0x130c5448993113e 0x14d406244ad80c6)) (q (w 0xdb44d0866f0a6e 0x183c54d81c7095a 0xacc41288ed113a 0x28cc51c833311ee) (w 0x2a642bc85ff1102 0xb241e182b10bf6 0x227c1158a3109a6 0x101c27180630986))) (q (q (w 0x209a062ca891326 0x12bc24281330262 0xf0c158832105aa 0x8ac51884d30592) (w 0x2a2403184c3113e 0x31447a44079326 0x220420387d30236 0x18c26189930bfe)) (q (w 0xf0c1588321178a 0x28c411584d30592 0x130c44f89931512 0x18dc2c940c580c6) (w 0x8ac4b843c38c1e 0x18c261889f1512 0x28c42098993077e 0x15e405e4407818a)))) (q (q (q (w 0x17fc0358881125e 0xf1c47b83bf0752 0x23d45188993018a 0x28e451980630986) (w 0x106451982091532 0xdb41c4835105a6 0xac420383c71512 0x264c51880c5077e)) (q (w 0x18c261889f0456 0xdaa031ca8906ce 0x28c454480630592 0x264c24080c480c7) (w 0xf0c3ac406380c6 0x3160558176817b 0x1082104cb8506d1 0xb72115c369190e))) (q (q (w 0xd46211841f05ee 0x67c5a044078792 0x134e0d0824e895b 0x138e0ba817303d1) (w 0x149429781b9034d 0x14ee3858acc834f 0x17ec44081cb11e5 0xb4c29746338bfe)) (q (w 0x19ae16981a68cc7 0x6a40c0821f0499 0x13c42d1466f849e 0x1a8e24f8bfc8d0f) (w 0x1aa36ac2050b4d 0x2904485470b8592 0xa2c01682c28e1f 0x1cc61a483a6805b))))) (q (q (q (q (w 0x7923adca670b4d 0x81411f48278cfe 0x142c60c88fa913f 0x8ac59e48ed8a12) (w 0x6ca115c2d31582 0xb4c29641b387c6 0xc0c17c842092bf 0x264e03d878692db)) (q (w 0x14742b687190e0d 0x269e1c2891a8e0f 0x1d24cec99d13ed 0x18ec0f282670312) (w 0x64447840758cfe 0xb361668aa09363 0x149a1c7c38f1269 0x12c44e749358a8e))) (q (q (w 0x13c42b44a3189da 0x280c2754a338396 0xcc251cc06309d2 0xbe45054a59868a) (w 0x29be17b8a0a94bb 0x2982538c5bb0c01 0x1692032c06500ce 0x1ec3c7406789e2)) (q (w 0x29d6042877094c3 0x1dc3c04a7b80f6 0xa253dca7b0fe2 0x112c4e84a899436) (w 0xde42cb4a8b80c6 0x2a3e04287f6951b 0x10324d8c9b110cd 0x2143fd4a9981ce)))) (q (q (q (w 0x1eac0ae87f49537 0x1fc408d87cc9543 0x46c3ee4ae790f6 0x2a2257ac88b1002) (w 0xbfc2f74b4394f6 0x2a8c30a45ef85fa 0x22044db888e968f 0x19ca5b6c7a110b6)) (q (w 0x1e420e8c1d10c5a 0x34357467383da 0x32357c9070026 0x7ac4a84b7783d6) (w 0x2f163fd8016970b 0x2214009800d1021 0x4c00686a497a7 0xa0c5e2cbc50ff6))) (q (q (w 0x26fc3f44bdb95de 0x2fa61d88b44937f 0x2fbe141827f10b5 0x5c5e94bf1937e) (w 0x2fee1f283d097eb 0x67c0f4447b88f6 0x67c07782509807 0xb6e5da82da980b)) (q (w 0x23124dac3b11369 0x300260dc377070a 0x10f43ca4c018626 0x10f43d54c1f8fc2) (w 0x1ec43d4c2591d6 0x2f4c13d8aee984f 0x220424787c697a7 0x2bbc13d8884986b)))))) (q (q (q (q (q (w 0x35c01c427b802e 0x18c438184f48073 0x30de189835c81af 0x1f4261dc19f04a1) (w 0x231a623c48d093e 0x16fc48b4c518b7e 0x315e2df879098ab 0x1db262dc5bf11d1)) (q (w 0x2bdc25d4c5d80f6 0x13c44364c6789d2 0x31be1f584ba98d3 0x2f1263fc1a303d1) (w 0x7ac0c34c8784e6 0x323621284ec9913 0x1c5a0eac03303a9 0x1c5e308831306f2))) (q (q (w 0x13b463382a70749 0xa9415384ba991f 0x291e6238a469927 0x219264acc9315f9) (w 0x17f43ff4c998bfe 0x32762bc87fe9937 0x327e243842509d1 0x279413981eb17b5)) (q (w 0x107c5c180f893cb 0x17e427e852697b7 0xe7c1584ca18bfa 0x17d427d4ca38736) (w 0xc0c5004ca58aea 0x2ee2653c5eb0bda 0x329c27c83ed054e 0x32a61ba84de9773)))) (q (q (q (w 0x1522655c5330b25 0x32b6153829f15e6 0x139a657c3430561 0x106c3f94cb195e6) (w 0x32d618984729967 0xb7205ac0b50a2d 0xb761e88c630016 0xf4630c85790a3d)) (q (w 0x1fd228bc1cb0ad1 0x121c5de451f891a 0x2f562168bd4977b 0x17ec3ff4cb7884a) (w 0x1d9a65dc7f51973 0x30a24b1c4f112c6 0x1e82614c27d023e 0x1e7a65ec88f0866))) (q (q (w 0x157265fc8750866 0x9845f84cc185fe 0x2f140c48a109987 0x1fec0f78a070e0a) (w 0x10cc3f9841b0566 0xfc41f285ed100a 0x1fbc3fd87970562 0x2bdc661827f0c22)) (q (w 0x1094276836d09d2 0x331e23c841a998b 0x324c21984791965 0x2f142f88277100a) (w 0xbfc17a84250f2e 0x109427684e9198a 0x8c45e24cb384fe 0x10cc3d64cc58bda))))) (q (q (q (q (w 0x10bc47c4cc9885a 0x1ea2664ccc90f76 0x1e5a665c8cd087a 0x331440287f7087a) (w 0x7ac13f84251966 0x16cc059821e9967 0xbfc50045b3845a 0xe92662c4e71962)) (q (w 0x236a666c2a70556 0x1dc2665ccc91996 0x10bc45b4ccf83da 0x8b41254cd18f4e) (w 0x2e0c07a86a499a7 0x3dc1274cd5883e 0x33541e486a5033e 0x12a4193848499ab))) (q (q (w 0x1845108bc6864f 0x129c273848506be 0x106c19382f90562 0x11e466243278be2) (w 0xefc2d9824b0342 0x1fec3f78cd5064e 0x2e2a193c5f10bda 0x14625e3c41b05f2)) (q (w 0x10bc3da483b9076 0x2ac10f4cc591e6 0xd9a66ac24f0496 0x317c23a4cd7939e) (w 0x184c36286e106ba 0x9846598a1886bb 0x32ce180804298bf 0x3bc021830109d9)))) (q (q (q (w 0x2f14117810f022a 0x2f5266cc1eb03da 0x3cc02187f3060e 0x8bc087811501de) (w 0x1fdc0f581ed178a 0x26fc62f842519b2 0x26fe1308a1904fe 0x44a5eac2771789)) (q (w 0x26e262fc03d01e2 0x2f1266dc2a5165e 0xe8c53d4cdd83ea 0x17d44014cdf8726) (w 0x338e137824a99c3 0x152c2d44ce599aa 0xe3a673c3b1028a 0xcc4493438f854a))) (q (q (w 0x5545cf4ce9854a 0x106c17c85f0973f 0x10942f88cca99d7 0xdc17d804299db) (w 0xd9a17dc4210226 0x7d45774cef8536 0x33ce58d8a7a99e3 0x1fa2577c1f315dd)) (q (w 0x110c4e74cf5961e 0x2b3c2764cf789d6 0x33ee017804299f3 0x18ba67ec0c70229) (w 0x1de267fc6b300fa 0xa6427e4aff95fe 0xbce14b82f289fb 0x2fba5aac41516a9)))))))) (q (q (q (q (q (q (q (w 0x2c423d4bef93ca 0x11ee286858a8163 0xa6a2c5c50b1401 0xa5c04c429b852a) (w 0x28062648bc08133 0x254255fc619157d 0x185c3504951802e 0x2ad630c8ab48d43)) (q (w 0x51254cc4cd1531 0x3dc61d4145898a 0x9ee13d8bd29783 0x30e23bac4c70ee9) (w 0x131c4bb4bd38992 0x30e617e8c7492ef 0x8e2611c1551845 0x1884654423980c6))) (q (q (w 0x113e2278cea9877 0x2faa156c2ab0559 0xa3c5544beb898a 0x30ce3108c329553) (w 0x652626c28d1899 0x18645fe4195898e 0x7460b681d097fb 0x6ca351c6210d45)) (q (w 0x290465341b3852e 0x259e30e896698eb 0x2e9a58ec6171639 0x18846244ba78c32) (w 0x302e2828c0a9893 0xce2205c4c50815 0x140c3e143398c42 0xc5e28283168f87)))) (q (q (q (w 0x2daa3bbc00f0eed 0x132c3864b6b8a06 0x1c36267876a8997 0x1d236cc61d0db1) (w 0x61c4a8407584fa 0x1dae3108b4c84fb 0x1f023afc4bf0ebd 0x130461d47c1898a)) (q (w 0x2d3630e8b5c92a3 0x2c8a5aec4c11891 0x186c37c4b23898e 0x27ce26289f28df3) (w 0x30ee314863f010d 0x93a5fac88517e9 0x13c428c4c49833e 0xdc29181aa994f))) (q (q (w 0x1dbc1bb87cc8357 0x297652e83609953 0x146a675cad50bd9 0x8a41264d018576) (w 0x87c00581a89a07 0x341e1148d0599ca 0x17bc12581a10b15 0x17be11882290bd6)) (q (w 0x213630986111099 0x16ea684c1a118e9 0x1892685c3a909de 0x61c0b94d0d80c2) (w 0x34241274d0f8026 0x27fe30989fe9a23 0x344e2938bb50ab9 0x200a68ac29b09d5))))) (q (q (q (q (w 0x125455a4d1794ca 0x33960db8ce49a33 0x17aa68dc1b719a9 0x98450c4d1d8a8e) (w 0x9fc1c28cce9a3f 0xde445d4ccf9a3e 0xec42054d218f0e 0xcac25686a48817)) (q (w 0x250a256c367065a 0x201453285331346 0x268e4df827f0c22 0x18445de8ba50b25) (w 0x1fdc2fd87ff0af2 0x1b1a5d2c27f199e 0x116c126824b0066 0x348e2f585f1045a))) (q (q (w 0xa7c15285bd19d5 0x348c2988559174a 0x163466185111346 0x7ac5e287fb06da) (w 0x1ffc2bc85f71006 0x1fc466787f70bf6 0x347c0f6877106f2 0xd406249a384fe)) (q (w 0x14bc512824f05be 0x1ff40d08b19176a 0x17ec2fb84fd1346 0xde43f88cc306da) (w 0x9fc68f81ed0ee2 0x268e3fd8a0685bf 0xda450582f709d9 0x330c68f89a314d6)))) (q (q (q (w 0x98c3834a0b84fe 0xc2c20587ff146e 0xd9c401832f0566 0x67c10a86a506d2) (w 0x93c12686930312 0x1fd44d187fd1416 0xdb44df83f705be 0x330c0f58bc50ff6)) (q (w 0x7b43b883790fe2 0x9fc66787f71a3e 0xd9c1928abc85bf 0x93c349819f0d4a) (w 0x91c538440b8ff6 0xac40f484e707e2 0xb2416984170df6 0xcbc19280610832))) (q (q (w 0xda41b384ad002a 0x102c07a8a6b0d4a 0xde43f882df0fe6 0x1fec3fb81ed0ee2) (w 0x9fc130836d199e 0x1c1216fcd1f1986 0x15642f8806117a2 0xb2416984170d4a)) (q (w 0x330c13f861101ea 0x347c0f582df0b1a 0xd9c505840b8566 0x1ef2256ca6b06d2) (w 0x276c0b2869397aa 0xacc20587f30e0f 0x12b43fb836906ce 0x26fc30880cf14d6)))))) (q (q (q (q (q (w 0x7ac0f6877105be 0x932205cd1f04fe 0x1c12256c5eb045a 0x9340c4822d18ea) (w 0xb7c2c68611049e 0x9fc0f58bc509a6 0xacc4d1ccc31a3e 0x1a4a205c40b06d2)) (q (w 0x184c30884db091e 0x9fc68f81eb137e 0xaec50e87fc93b7 0x33c4d14a0b8566) (w 0x282e5058a71881e 0x134c3fe82bb1345 0x268e661827f1a3e 0x1dc44df86110e0d))) (q (q (w 0x9fc68f81eb03da 0x281c3fe4707819e 0x268c38382bb174b 0x9fc68f87fb05be) (w 0xca42ba47079986 0x13ec12587ff03ce 0x173c1168c8b0af2 0x14cc40285eb0be2)) (q (w 0x165c2988a1d0ffa 0x1bdc19c86370aee 0x1e5c00a898f02ce 0x3dc07a80f30d4a) (w 0xb7c4df86130c22 0x2f140f687710ff6 0x330c13f8d1f03d6 0x14cc2f588049347)))) (q (q (q (w 0x17ec3fa4bb58a62 0x26cc28c89db146e 0x165c391872d1256 0x8b40c48bb50e5b) (w 0x93412787fd042a 0x2f1416f861109a6 0x330c13f8d1f03d6 0x75c10a84fc93b7)) (q (w 0x1ff40d085270496 0x14c42f888050a66 0x263c37b86370b2e 0x268c3528797082e) (w 0x276c07b80f501e6 0x184c30887070fe6 0x7b43b882df137e 0x9fc68f81eb178a))) (q (q (w 0x75c27e47079986 0x85410986a503af 0x134c50e824b006a 0x7ac5e281a10a4e) (w 0x276e661827f1a3e 0x276c3fe82311769 0x9fc68f81eb178a 0x184c50549db8a62)) (q (w 0x1fc468f8cc3137e 0x1c8c369827f0816 0x184416f89db0b2e 0x345c10a824a9417) (w 0x7ac5e2851b0312 0x2ed6661827f1a3e 0xc4c38b826308e9 0x1fd43ff83170752))))) (q (q (q (q (w 0x13bc2fb85f50b76 0x6243cb851914ee 0x854126824b01e6 0x1dc43f187ed0c26) (w 0x1b846618bc503da 0x1fcc5da82b70b7a 0x7ac2c685571416 0x20144a185111a3e)) (q (w 0x24ac4df8727126e 0x184416f85970e46 0x9fc20587f113b6 0x26fc40289431a2e) (w 0x276c2cb8727126e 0xade16f827f0c22 0xbe463180b1064d 0x20ac2ac85d3089e))) (q (q (w 0x2e4422585f10bda 0x1fcc15d8a708163 0x184c28882b70162 0x163466189bf04c2) (w 0x1fdc68f81eb178a 0x9fc20587f10e0e 0x276c2cb87230da6 0x2d02058c61105be)) (q (w 0x2c45d242b78bf6 0x330c13f8d1f0ff6 0x8540eb80c48163 0x344c50e824b006a) (w 0x2f140d08a2509a6 0x16346608cc304fe 0xbe668f81eb0162 0xc4c38b826306b9)))) (q (q (q (w 0x3ec1e089cf0fe2 0xb7c5aa80ad19b2 0x2c40f687710ff6 0x2f1410a824b033e) (w 0xa5c68f8cc303d6 0x15e4126827f0fea 0x16ec2fb85f50ffe 0x92c0c4851909de)) (q (w 0x16f45328803042a 0x1c9c49589370bbe 0x1ff429985970e46 0xb7c4df861105f2) (w 0x330c68f81eb178a 0x1462131c27f100a 0x1b4c495840d1a16 0x268c2cb87f30e46))) (q (q (w 0x1c143fe82b30a66 0x92c06781890342 0x184c3088215049a 0x2f1416f858d137e) (w 0x20146618d1f03d6 0xbe613f82630fee 0x103428c859f0bbd 0x1c9c369892b126e)) (q (w 0x268c2cb87f30e46 0x1c143fe82b30a66 0x184c30881890342 0x163468f8cc3137e) (w 0x33c13f880505be 0x7ac6618bc51422 0x200c68f82630fee 0x14cc396431784fe))))))) (q (q (q (q (q (q (w 0x134c12787fd0312 0x330c16f8611062e 0x98c13f87f7100a 0x213c3fe42639a3e) (w 0xbe412585bd0342 0x18444028263042a 0x7ac5e282df137e 0x17bc661827f1a3e)) (q (w 0x347c0f58bc50b1a 0x2c60588cc304fe 0x98e4888533123d 0xb7e48685331231) (w 0x2ddc009801709c5 0xc5e0f582f9830e 0x2ddc00980170d59 0x5c35d432783d6))) (q (q (w 0x242c1aec00d0026 0xb6e16d852e8817 0x23322cfc5790671 0x17be47b88dd028a) (w 0x2362382c5f50df5 0xc4c2b647078b7e 0x1cb62e885ba8e2f 0x9fc68f80b11525)) (q (w 0x11618380448163 0x13e213fc47d1565 0x27b2427c3ed0bf2 0x13f24d1ccdd050a) (w 0x7bc0a649bf8bfa 0x276e53d8bca829b 0x268a505c0f30499 0x5360a681ef03ea)))) (q (q (q (w 0x106a4d1c3b10b45 0x20ec304447788ee 0x20ee308857909e2 0x287621982bb13fd) (w 0x165a538c49517d5 0xe0c6054a77977a 0x242c2df8906974b 0x1aec2df86ae976b)) (q (w 0x2ed40068013002e 0x4c00b8178977b 0x344a5e5c509001a 0x84413e4bd18342) (w 0x330e00b817297d7 0x13e2667c1870026 0xde44634cd987ce 0x16fc48d4d0b8f22))) (q (q (w 0x1f8424a88ea9a2f 0x1f7c24a88e89a3f 0x169452d85929a47 0x296e30884f10a66) (w 0x349624685ff0fe9 0x218a693c5bf10e9 0xbfc29c4cbf997e 0x14cc2f045398ab2)) (q (w 0x34ae01b83689a53 0x4f405b80b900c9 0xf1c5c14065827e 0x2e64f28bf0816f) (w 0x34b637989dd1569 0x31ae309861118d5 0x34be13981f31789 0x1fac6968c6b0ee2))))) (q (q (q (q (w 0x17f43f54d318162 0x1fac6988c9a9a67 0x2002698c7f70162 0x2afa698cd31029a) (w 0x34d655a8a6994d2 0x1ef405882750fd5 0x2fac1264d319a62 0x2c2e5858abe9a6f)) (q (w 0x321e0588c870fd5 0x1faa69cc5eb0372 0x10cc0a24d3b8bf2 0xbfc17e85f09a7b) (w 0x152e2a585a69a7f 0x3506225845f01f5 0x1fac3fb8d251a61 0x213c3f54d318162))) (q (q (w 0x213e2f582310162 0x350e0d2814d18e9 0x92c10881bd1789 0x1fac05c85e71a86) (w 0x34c26a1c84f0162 0x350c05c824f1a82 0x34c42f38d389a63 0x213e6438aeb109e)) (q (w 0x9cc5dc819d1789 0x2c43f587fb029a 0x85c12585f90172 0x2e405887eb109e) (w 0x1ff4299883a909f 0x9cc4008bc5033a 0x2e405887eb029a 0x1ffc40185bf0312)))) (q (q (q (w 0x17f42fc826f0496 0x201405c80b10fd6 0xec4265483b909e 0x213e07a824c8997) (w 0x2faa643c06106cd 0x34c6126824f033a 0x2fda69cc43312cd 0x14cc28c4bf78c2e)) (q (w 0x26ac3504d41946e 0x1da40a249ab89ba 0x210e42185f08ed3 0x200c6a1c5f50ffd) (w 0x351e2a788429a8b 0x352627481bb1429 0x302c3e184310bbd 0x2f430444318c2e))) (q (q (w 0x15e430c85bf0a66 0x352e1028240817b 0x35363d484cd0f2d 0x1c4e25384a90e25) (w 0xac46a68acf15bd 0x1e943d884a70952 0x13243cb4d4d80c6 0x35366a68d4f8f56)) (q (w 0x1ec46a689cb1a9d 0x1e5a6a6c0630f4a 0x35346a8c7a7099e 0x4c00b879a9a9b) (w 0x1e6e3d8800d0f62 0x5c009800d0d81 0x340ba4d5391fe 0x3440d4175802e)))))) (q (q (q (q (q (w 0x355645f80170026 0x355e460819110c1 0xa26acc3671185 0x46c3e84a17942e) (w 0x132e27884ca9ab7 0x7926aec5471905 0x1dea399c5a50e66 0x1ec3bd4c27984e)) (q (w 0x356e0948d5a9abf 0x2e0a6b0c3130e79 0x231a56bc00f15ae 0x1ea26b1c79100f6) (w 0x21ba6b2c0e701a6 0x27226b3c85b0396 0x35a60098017001a 0x35ae0b281630ed9))) (q (q (w 0x227a6b6c61f12a9 0x4a43de489f8162 0x13243f84d6f823e 0x4743e34d71898e) (w 0x1fac06a887c9ae7 0x3544314d758f42 0x1e1a6bbcd650f3e 0x6a6bcc15b02ba)) (q (w 0x23bc6b44d7b8026 0x5c00686ac9ad3 0x1aba6bec8fb0026 0x1dc3ff46af802e) (w 0x1dc3fa4d7f8f1a 0x209c30a4d818f0a 0x1e4403b8802904f 0x361603b88049b07)))) (q (q (q (w 0xbf44904d878f26 0x18643b34d8985ea 0x39c1214d8b8162 0x2c1e0588b069b1b) (w 0x5ea6c7c2030489 0x364628381af044e 0x17ba6c9c6e317a5 0x39c3fb45ef8db6)) (q (w 0x1b561d886d49b2b 0x32126cbc2851075 0x142c2f44c858b7a 0x15e428b4d998a1e) (w 0x1f5c3e58b2e9b37 0x18641bc8c128f97 0x25964b284729b3b 0x367e3c180770fe5))) (q (q (w 0x125c3554da1908e 0x369626c8ab49b47 0x369e24d84970d65 0x368a5abc43916ad) (w 0x1c0427a4da38936 0x2eae0d18baa9b53 0x344a354c37f0d51 0x94c3184dab837a)) (q (w 0x1774304463184ae 0xf6455545dd8b26 0x1c742b4446b88d6 0x36b624684de9557) (w 0xd9a179c32d05e5 0x58c4264daf865a 0x36c60928622909b 0x17b26d9c0b11291))))) (q (q (q (q (w 0x46c3e74db588be 0x15e45558d8a9b6f 0xfee1fd86149b73 0x295e2b48a570c11) (w 0x36ee4e8832b1379 0x328a6dec39509d9 0x13b46dfc4e90962 0x370e6068b2f1b83)) (q (w 0x232c4de8129160d 0x15942394dc58fe6 0xe1c36445658c1a 0x372611882789b8f) (w 0x235c3c183851a69 0x34d624681ef03da 0x2c161b68b051569 0x18645b18c1313ba))) (q (q (w 0x233405881ef11ae 0x17dc46588d51a6a 0x21f42fb89bd0bea 0x18640f788d69a6b) (w 0x7ac40f4dcb9b8a 0x8146e54dcd84ee 0x19d40e94dcb90c6 0x126c17785850d66)) (q (w 0x165c2ca826707ba 0x18ec4aa8bc3157e 0x18541c281250c6e 0x18c4668b071b16) (w 0x186405888cf112a 0xbbe13b881e83a7 0x18dc3a88b05157d 0x46c134869d0d32)))) (q (q (q (w 0x74c05882770f9e 0x7b446b8783103e 0x8140ef81ef03d6 0x235443e88d910c6) (w 0x34d446c8dcb0bf6 0x1f3a0e9c7f310fa 0x1e0c40f815704ee 0x74c3f981eb03da)) (q (w 0xe1424f8bc283a7 0x362a33ac063119a 0xe146d6469d8c6e 0x186433a4b058c32) (w 0x34d607186228ceb 0x297a6d6c387165d 0xf84049802305d2 0x137c305833f0096))) (q (q (w 0x4fc09e815309ba 0x194431c89b30ea2 0x127c134869f0d32 0x186c26180b10236) (w 0x4a424689ba8097 0x24e30d84c30162 0x232a09fc5f71379 0x18f219fc1290bee)) (q (w 0x8bc087810d0062 0x18f62de8c7a8987 0x2a72328cc1718b1 0x115c651469f8162) (w 0x2c1a4ddc4e909d6 0x1cc41b34a9d840a 0x18746944731924e 0x31ee1c28bc2982f))))))))) (q (q (q (q (q (q (q (q (w 0xac26e5c085116d 0x1dc3c14dcf869a 0x374e0fb87829ba3 0x72c058833f04d5) (w 0x74c42385f511aa 0x233430d86150c76 0x375643e80b100c6 0x2d1a6ebc14b0489)) (q (w 0x17ec6e24dd98162 0x72c46a4dc5840a 0x23641028dd91b8a 0x74c42388631baa) (w 0x186c03187f310fa 0x4846d84dd5919a 0x72c2fa88d49b63 0xd9c1ca87829bb7))) (q (q (w 0x1fcc4238dbb00ee 0x185c34d8b6313a2 0x2c40e98dd511b6 0xe3c46b4ddd90fa) (w 0x13ac2438ac3156a 0x1dc3c183951b7a 0x27444de8ddd11aa 0x1a6434d875116c6)) (q (w 0x2c444b88d104d6 0x375419f81d3108e 0x236c30b887d0fe6 0x34d606e8d348d33) (w 0x74c4238ddb0d31 0x1dc6e9469990fa 0x1a6c5b1861911ae 0xcfc058826b0fe6)))) (q (q (q (w 0x12a456a433f8fe6 0x374451ccdbd1472 0xcfc6e9c9d1137a 0xcfe3f9889711a2) (w 0x7240c7818b0175 0x2b546de418b8386 0x1dc45b87830b82 0x63e44b88d1010a)) (q (w 0x1a6419f81cb11aa 0x74c6ea87f3108e 0x12a4597433f90fa 0xe546de87a909d6) (w 0x1dc4f4878304b2 0x27444de8151029e 0x225c46886171bb2 0x53e46c82050fe6))) (q (q (w 0xe3c6de8d1506cd 0x63c66f88b70f06 0x234446b808500ee 0x374c6ec41518fe6) (w 0x53c46d81510c32 0x8143f9889711a2 0x23620a7c86311b2 0x236a0a8c6171b8a)) (q (w 0x23544318151031e 0x211c3f9814f0396 0x74c43e8dd5067e 0x54621c84da829f) (w 0x63e05881cb168d 0x26e20e9c29b06cd 0x2b54276433f95aa 0x12c425989cf071f))))) (q (q (q (q (w 0x13b42598ad48d33 0x7ec0c7484789d6 0x13cc2e185a493d3 0x18b22e1c70102f6) (w 0x13aa5a3c08100fa 0x35dc3f94d158746 0x374e21284e69b8b 0x11026eac48d17ed)) (q (w 0x99a220c6670dbe 0x13c46dc46678396 0x26364c68b508dbf 0x376e5fb8c9f12cd) (w 0x2a7a6eec4ab09d5 0x66466a4a9f8626 0x378656a84e89bbf 0x378e2588af3108d))) (q (q (w 0x8a40c084c30491 0x130e0f982ee8493 0x37962a381ef1725 0x83a6f3c5bf0fbd) (w 0x1dc3f44be597ca 0x37ae3a687f49bd3 0x4ba6f6c0551899 0x1f32097c6290c9a)) (q (w 0xa3c208464d810a 0x27c5f24def8516 0x2144614be582de 0x37ce03b878e9be3) (w 0x21c26fac0770edd 0x1e3a6fbc86d0a8e 0x306e60d878106ea 0x37e646380790f21)))) (q (q (q (w 0x1e44216811d17d1 0x2fa63c9876f0f0a 0x2c426fdc3b117a5 0x31ec4004b11823a) (w 0xe14216891c9bfb 0x31aa6ffc4df09ba 0x35a249dc49f1276 0x214464454f8a9e)) (q (w 0x380603b879298d7 0x3022701c61911e9 0x2143cb4c09891a 0x381e3f387e89c0b) (w 0x1e5a704c0851189 0x382e1fb8d7701b6 0x200a706c0850f4d 0x4c0ba4e0f810a))) (q (q (w 0x1dc3c84175830e 0x1ba41fe84709c23 0x25e61c2897887fb 0xf5c19a808119fd) (w 0xba42388473076e 0x2d8c5e18b1f13de 0x20b41dbc11d091e 0x245c3ed88fd1152)) (q (w 0x26141fe8b5099ff 0x123c58843fd963e 0x1abe48386ae9623 0x2552709c0851aa9) (w 0x385e4008e1586ea 0x92a70cc0851001 0x340098e1b82e6 0x387e042881a9c3b)))))) (q (q (q (q (q (w 0x239a710c48d0f09 0x1aca711c7dd023a 0xff224cc49d0932 0x1dc710449d8252) (w 0x389e08d8b509c4b 0x38a643d80850fd5 0x38ae0428ae716a1 0xff2716c0770ef5)) (q (w 0x21ea1fec129091e 0x47c3e64e2f810a 0x67466a4e319172 0x141c28185de9c67) (w 0x38de03c87869c6b 0x149271cc12314bd 0x11ca71dc2990526 0x2d8c5e189ef066a))) (q (q (w 0xedc3e74e3d8916 0x2254467881d1196 0x2fac5c94e3f91b2 0x3400b8d7a9c83) (w 0x390e094885a9af7 0x452020c041011d 0x9f470e408f8086 0x5de0bb8e1a9c3b)) (q (w 0x37b2539ca731231 0xa4c0d34ded866a 0x282a722c299001e 0x1f0c2cb4e47842a) (w 0x14b629687fc9c93 0x542725c189104d 0x644680415186e2 0x5400c86ac9a03)))) (q (q (q (w 0x230c2bc88c49c9b 0x394611885ec9c9f 0x394e3f0842d0f9d 0x4c00680170d69) (w 0x1164064810e9cab 0x3400b86b09caf 0xec42d44e598026 0x12344724e5b840a)) (q (w 0x25664ac84dc9cbb 0x397e095812d0c59 0x17aa332c66504bd 0xeb452f4e618b9e) (w 0x2eee0e58bba9cc7 0xc66093831908e9 0x329a732c1590f8d 0x38644624e678322))) (q (q (w 0x230c04287fe9cd3 0x39b604287f49cd7 0x1e32737c07b0f15 0x39b445c4e7180ee) (w 0x222c694888e9cdb 0x57c3b74e73910e 0x2efc4754e7582b2 0x39de44789190fc2)) (q (w 0x201473cc11b0e41 0x1dea73dc88f0fc2 0x72c48a4e7d82be 0x5c70e4e7f9116) (w 0x4445054e1d830e 0x72c551411181e6 0x6040fc4aa38dfa 0x39d45eb87709d03))))) (q (q (q (q (w 0x3a0e0ac8b3897af 0x21f2742c1570fa5 0x37cc4004db79b6e 0x1dbc1fe877a9be7) (w 0x33c74143fd80ee 0x3a2603b876c9d0f 0x5c009800d1045 0x5740ac87949d17)) (q (w 0x1e5c0b187bc9d1b 0x240c72c4e8f9d1a 0x38ae6cb8e2a9cb3 0x3a463d3843d1191) (w 0x4a44474e93810a 0x23847454e9591d6 0x3a5e21e888e9d17 0xddc3c9843d0ed9))) (q (q (w 0x3a6626e84df1d22 0x1dba74dc7891af5 0x35ae6b5879502ce 0x1e8274eca47163d) (w 0x127c3f04e979d2e 0x3a8624f87cc9d3f 0x3a8e03b8b130ed9 0x3342752c49f0fb9)) (q (w 0x7dc72c4ea7810a 0x3aae04288be9d53 0x33466688ea109b9 0x210a756c1f314f5) (w 0x6040db81bd0432 0x3abe04288b88433 0x3ac60af81670f2d 0x3ac43b8815d0ed9)))) (q (q (q (w 0x3ad63a68e8a9d67 0x182a75bca1119a9 0x2a9275cc8db0e0e 0x181c23185771a7e) (w 0x34742f885bd07da 0x251c5954aa58a8e 0x9dc6aa4947891a 0x9340d280fa9d77)) (q (w 0x334275ecb930496 0x334607f83f71d76 0xdd453a81f71c31 0x254c2708cd106ee) (w 0x1c3c13e4a759b2e 0x3aee13b86ae99a3 0x35461fcc3f0ec9 0x14c4541859a9d7f))) (q (q (w 0x3afc3494ec18bbe 0x29d424f8d9706da 0x2f52349cd9712aa 0x1a4c53ace8f02ba) (w 0x365c4a9469381fe 0x177a349c69309ba 0x1d9449b8b690b1e 0x3fc53a86928b1f)) (q (w 0x25541b68c3e8d27 0x30fe13b8e8a94eb 0x3afe43d89471171 0x174c4b48ab708c5) (w 0x34742a388430be2 0x39742cf88e69d87 0x3afa2cfc48d1c42 0x647614ec5810a))))))) (q (q (q (q (q (q (w 0x151c421822d1d7a 0x1a4a761ca411a3a 0x1d347574693885e 0x3afa757c42f02ba) (w 0x3540ae8085085e 0x5746cb85f714ea 0x346a763c0d5085e 0x1a4c7638ec98302)) (q (w 0x29d42ff8eae8d27 0x354217815d1b2e 0xdc1a846938d26 0x2b9a1a8c24f0846) (w 0x3852757c153010a 0x134445b88d71996 0x26440bc85449d8f 0x2cf41698bdd01ea))) (q (q (w 0x60413c4ecb8742 0x38a45958e6c9d9b 0x3b3e185873c9cdb 0x1a6c3788b591ced) (w 0x134452386570caa 0x2147488ebe96b3 0x934748c0cf1cef 0x16e440a85ec9da3)) (q (w 0x14842dd48158b5a 0x179c2924ed38bd6 0x148c2f84ed58836 0x3b4c2d58ed5082e) (w 0x3b4e40a824d0496 0x2d3c12384170a5d 0x16dc2d785ed0bd6 0x3b4240ac8151da6)))) (q (q (q (w 0x3a425a7c15d01fe 0x9f2748c15d01fe 0xb3c233c467055e 0x16e47488423083e) (w 0x134440a8b4f042a 0x1a4c2fb8dcb01fe 0x57407f8e76969f 0x3b4610a8cd09d23)) (q (w 0x2d3c0ef85d91726 0x3a4406783509da7 0x372c0ef8b930b72 0x3b4c5a786930bee) (w 0x10ec55443519d5a 0x11c426e80a3086e 0x1a6c4f786f11776 0x24c32b8655066a))) (q (q (w 0x12340ae8b2b0e7a 0x85413e43358252 0xcd4067824d169f 0x234443e85f511aa) (w 0x23462ce88cb119e 0x1e322cfc59f09b9 0x1dc3c2877b1776 0x2eee2cf86fd0c76)) (q (w 0x290440a8b4f1725 0x13fc19a4b4f83be 0x9f47458d5317ea 0x3a5c7418c1e866b) (w 0x16645e58c189d07 0x3b3c3bd4e9184ee 0x291c03b836b0f0a 0x2f7274bc15d09a2))))) (q (q (q (q (w 0x292460c893f0b6a 0xda474b8e911982 0x13440ef8b9305a6 0x1a4c2fb88d101fe) (w 0xcd249fc3511b2e 0x167449f8335842a 0x1a4c4688b4f0bea 0x24fe06785f71b2e)) (q (w 0x343a748c39713e9 0x24c4724d0f84ee 0x25ac2778b291112 0xc2c1b683911496) (w 0x13741b583690de2 0x2d640a98e831c46 0x23b47488d0f148e 0x2e4c125851105a6))) (q (q (w 0x57407f84d103be 0xcd407a80f7019e 0x16742fa8b4f127e 0x1a4c2fb835111a2) (w 0xda219ac0cf1b2e 0x2c143c943919982 0x134421e8c251266 0x16e459e493381fe)) (q (w 0x6a42dc8ad0927f 0x24fe126824f127e 0x24fa568c5450841 0x365c0ef88d1066a) (w 0xcd61a885f70d26 0x23b44ce85b512d5 0xd462888b3d05a6 0x17b22cfc9330b3d)))) (q (q (q (w 0x7d45dd84250b5e 0x23462fa8c2b03f6 0x1dc3c281290ef5 0x1bf44bf893382a6) (w 0x33c46881f50b3e 0x17d42fb815d1b2e 0x93a2cfc33503e6 0x17e419a859f036e)) (q (w 0x148c1b088b6866b 0x137446b8ced06ea 0x2774378830b154a 0xdb432b86550e7a) (w 0x232c0498b2b091a 0x3b122cfc4d110fa 0x23462a385f1084a 0xdec1bf84371899))) (q (q (w 0x231439e8ebf0126 0x57443d88b9117a 0x343c2688a47010a 0x5744688e1f0092) (w 0xa64645473d9482 0x151c14386f50be2 0x24c1b689cc850f 0x20440b98823052a)) (q (w 0x213c39e84038806 0x3fc2af85fb0b3e 0x2e4c125869302ba 0x105c2f8459f83be) (w 0x2ff237ac5471092 0x21ec4628ea115ce 0x343c39ece6b010a 0x29046e5884f0dea)))))) (q (q (q (q (q (w 0xcc27e81df1726 0x36dc35148bd8496 0x1dc3c184c30f9e 0x21f446a8ec311ae) (w 0x5ca351c4d103be 0xda41d382a11322 0x46c5fe41738066 0x1b0435a83a7893e)) (q (w 0x2b02468c8110d62 0x1bd468788d1065a 0x180445e86a3109e 0x2e4c019859f09fa) (w 0x1a4c07f81df0496 0x167e52080cf066a 0x2ac351c229043d 0x232a2cfc3350b3e))) (q (q (w 0x21f466585fb128e 0x100c73b46f589a2 0x77c1258b930bf6 0x167c37a80f701ea) (w 0x3fc0ae8693019e 0x15c62b88ac08807 0x3aba37ac0ff1d25 0x39ec48c48bd9b2e)) (q (w 0x251e0fb8a7a927f 0xb4c60c859906d1 0xcd427e86931ba2 0x2a964a381f7133b) (w 0x3d47558d0f1c55 0x33c349815d1b96 0xe4460c4b4f8066 0x2d421c8cdd105a6)))) (q (q (q (w 0x27325acc4c31b6e 0x151420d8cc10902 0x2d641698c1911da 0x2a945a786010722) (w 0x77c1258b930a22 0x33c349815d1b2e 0xcd420184fd0b3e 0x100e09984848723)) (q (w 0x2ac1238a11043d 0x210a1c8c3350722 0x167e1148d070a8e 0x9342ec8d0319a1) (w 0x207c0598b3c954b 0x341c1268d03043e 0x1a4c19a81df14f6 0x2d3e0fb8391049a))) (q (q (w 0x23545acc1cb104d 0xf8c4b44ced90fa 0xb4c47683690842 0x36de4f38511167a) (w 0x254e4a98e2509b9 0x232a711c391049d 0x38962688ccb0e9a 0x108c20f899f08cd)) (q (w 0x340c126821f0166 0x389426881df08cf 0x1a4c19a8391154a 0x17ec6cb80ff02ba) (w 0x119c127499f9c46 0x2d3c0ef8ec709a2 0x1a4c19a8391154a 0x119e6cb80ff02ba))))) (q (q (q (q (w 0x1e0c24f84c30f9d 0x13446658077163e 0xb4c4768ad09c47 0x13f4288846715a3) (w 0x2a945a7899f1c46 0x57434983350722 0x1a8a233cd9701fe 0x93412781a90016)) (q (w 0xcd41c8846703be 0x119e6cb89488723 0x2f7463b82f31399 0x30642a2896b1982) (w 0x344c28882d311da 0x29cc36f891c85e7 0x223c48f89131232 0x1b7e2888ad08d47))) (q (q (w 0x267e1278d2b0cdd 0xe42568c1811c65 0x15e45194b4f83ea 0x1e343c787910ef6) (w 0x2d8c4ad871900ee 0x254c2fd86a31ada 0x5746cb81f31772 0x77c5688b4f0306)) (q (w 0xe4419a818119aa 0x6e42f88e008d47 0x7cc212818119aa 0xcd41c886a3087a) (w 0xe442fe899c8723 0x3902351c94703ee 0x84475a49479482 0x77c35185ff1726)))) (q (q (q (w 0x26761c8815d1b2e 0x2143e6811d1171 0x137437e897f02a6 0x92c68785ff148e) (w 0x372c07b80f517d6 0x29046cb84d1019e 0x2d3e5208d309467 0x232c58882750f9d)) (q (w 0x2f741f385ec9623 0xe2c14a8c8b0562 0xb4c0fc836906d6 0x28cc35e85ff1622) (w 0x17f427e8b4f019e 0x28ce6cb81df1482 0x92c68785ff1d39 0x3d42688eab17d6))) (q (q (w 0x1a4c6cb8dcb01ee 0x240a588c39102ba 0x9345f588bf1c2a 0x5741c88b111b2e) (w 0x142c2924b11933a 0x17fc1798e24969f 0x3892660c5fd09fa 0x17f427e85ff0dbe)) (q (w 0x365c5198b111982 0xcd4349815d01fe 0x325a519c99d0722 0x210c2ac82a70606) (w 0x23ea588cb930422 0x102c5f58bbd1286 0x250a64bc2111cb2 0x1e4c4ad878f18ae)))))))) (q (q (q (q (q (q (q (w 0x2c4464b8b9292b7 0x28cc0ef89490e7e 0xe4419a8d97133a 0x198c2ff8e24933b) (w 0x351c2fe84fd1d5a 0x28ce0c08d97033a 0x255403b81f312b5 0x28cc10c89490e7e)) (q (w 0x26740fa86931b2e 0x3fc0ae83350722 0x2a9c0488754933b 0x1bd42fe85ff184a) (w 0x1a8c4a38ccb1216 0x3fc6cb84d103be 0x10941c8833502ba 0x318a048c99d087a))) (q (q (w 0x4c12585d30a46 0x17b42f88a4117d6 0x3a9c62580f51c3e 0x290469b84250bfe) (w 0xe4419a80ff1d26 0x20431746a3933a 0x1acc0a98123024e 0x2e9c3ae837b12fe)) (q (w 0x235c2bc848d0c0e 0x225446788d51196 0xf9c6314755903a 0xda2519c2d317ba) (w 0x2e9c127836d0a46 0x1d542bc848d019e 0x28cc46a88cb11ae 0x17f429885bd0bfe)))) (q (q (q (w 0x1d566cb85f10bda 0x33045d3c2d30841 0x134435187551996 0xcd40ae80ff1b2e) (w 0x10ec21b84250722 0x1a8e0488693133a 0x14742ca837b0059 0x13c42bc856903c6)) (q (w 0xb42fe8918805b 0x1c8c48e89090102 0x1c245b187191292 0x247c37a83530eca) (w 0x1a8c588802d9262 0x365c26881df0122 0x10dc1c8833501fe 0x1a4c4ce843d0876))) (q (q (w 0x198a351c1f50123 0x332c04288c9137e 0x1094268819d1742 0x1bd410c802c8deb) (w 0x10ec21e80910d46 0xcd41c8899d086e 0x1a4c07f8d9709a2 0x61c0068cc2805b)) (q (w 0x14cc3f240918026 0xe4614a8970866b 0x21fa349c2d31582 0x85466e46a3986a) (w 0x1dc237ac1df1726 0x25541bb875583ee 0x24c601687f11b2e 0x385a4cecabf1001))))) (q (q (q (q (w 0xb43f88d971262 0x2fae0f98bd49263 0x3a3c7588771005a 0x24c601680ff1262) (w 0x151c5c985b31715 0x2f0a612c5530aa2 0x309440083751b2e 0x10f440285f10bda)) (q (w 0x24c4212842f0fe6 0xb43f881df0fde 0x1ef45f58a7a9263 0x24c60168931093e) (w 0x3ac4612cbeb0ee1 0x3fc4988c359d1e 0x28ac7614931805a 0x17c41f6846303ea))) (q (q (w 0xa1e2a38d1d050e 0x2e4a1f6c1f50de9 0xfb40fa84639a0e 0x3fc26881df050e) (w 0xfb6498802d0ff6 0x26743de83851849 0x1bdc31d8637177e 0x1fd428f84dd0dfa)) (q (w 0x20042fa85f70ffe 0x1bde0ef81f88deb 0x267655a88331975 0x1bcc31d86e113ba) (w 0x127c26e86fd0de2 0x2b4437b8beb0f7a 0x1fac6cb86f51006 0x1bd601683ed1002)))) (q (q (q (w 0xce640083390ee1 0x7ec24f8aa309b9 0x7cc5f58b930f7a 0x365c0ef85790672) (w 0xb41f688010fd6 0x17ec6f543398dea 0xb46cb83390ffe 0x16cc2b089968673)) (q (w 0x17c414385531726 0xe2c0b942878bda 0x120412582b1139a 0x2f744cb8421077e) (w 0x153440a82d31466 0xa1c2f685f109aa 0x365c4bc877082e7 0xa1c40085f10a62))) (q (q (w 0xce4212842f0fe6 0x3fc3fd8931186a 0xe2e01681df09a2 0x2e4c2ac85b3089d) (w 0xa1c0b9838b03e6 0x10bc2f885ed0fe6 0x77c61a8339084a 0x1fbc3fd80ff09a2)) (q (w 0x3b020b9c931005a 0x1d442fb880314ca 0x25241b687f50e7e 0x10f46cb8d6d0e9a) (w 0xa1e0168173100a 0x3fc1438eb10ea9 0x34b426e4287805a 0xe2e1e38eca8673)))))) (q (q (q (q (q (w 0x125c6b686a91b71 0x1ffc0e583390936 0x1fb46cb859d0bea 0x144440088050ff2) (w 0x1d4460586088673 0x97412d837f092e 0x2c746b68b1f1292 0x10f43f187ed14ca)) (q (w 0x1c8c65543ed900a 0x259c58f89490c0a 0xfb440183390ffa 0x2004402843d1b2e) (w 0x26cc2c784da8673 0x30d419c43ed930a 0x1fac07f8173050e 0x17fc6f54173805a))) (q (q (w 0xb40b98d97050f 0x16f469286068673 0x1fc42ff8a32889f 0x113c3ac86371866) (w 0x14c42a388010af2 0x1fcc40285f10bda 0xce4212842f087a 0x5cc2fc85fd0ffe)) (q (w 0x9d47474339805a 0x5cc07f8339089f 0x15860fa89468673 0x17c42b081bd1621) (w 0x163e212843d100a 0xce42c7844f050d 0x3fc6cb81df0bf2 0x3962016c02d02e6)))) (q (q (q (w 0x9dc6a9417384ee 0x9344bf8e868673 0x12c26e81fb0dfa 0x23f419c87db093e) (w 0x113e44488a9105a 0x38722c7c0171c35 0x105c51e45b384ee 0x9dc74746a9806a)) (q (w 0x4a44ac46f58f36 0x30fc5fa81cb091a 0x365c2688e9d04ee 0x2fd2227c5f5089e) (w 0x17dc22746f7831e 0x7cc2fb8bba889f 0x67412581fb03ea 0x113e2fa8d97089e))) (q (q (w 0x1db437ac1f30de9 0x1e2413b8d7a8eab 0x2afa40ac15f1cea 0x1d4397875d1b4a) (w 0xce40b98bf50396 0x72c725475d84ee 0x1f6c3e38a111263 0x1d724a3cd9704f2)) (q (w 0x1dea3aec81503ee 0x7cc125878d13d2 0x57c4a3875d033a 0x113e2fa844f02b2) (w 0x247448c83a70fc1 0x365c53a8e2a8ebb 0x34741188842928f 0x30c437e49598a8e))))) (q (q (q (q (w 0x4a43aa84dd154a 0x1e843d5848d00ee 0xdaa3aac02d1b2e 0x148c45e83918722) (w 0x17ac4bf80cf08b2 0x284437e824d0bda 0x9e426e82290462 0x290426885b3148e)) (q (w 0x113c56885fb0eaa 0x33c3b487ce88b3 0x1f44114824d1416 0x5642d987df1caa) (w 0x365c520875508b2 0x11662fd844f15a2 0x1d5603b81f70ed9 0x30fc357848d1355))) (q (q (w 0x1dc5f4476984ee 0x33c53d8db71b3e 0x137437e897f1266 0x13447008769148e) (w 0x17ec22c8ad11b2e 0x2b440fb8815089e 0x12341f64979889e 0x1ee43d585bf07db)) (q (w 0x102a4d5c7bb0f6e 0x3ae23b4c2770ed2 0x282c4ee80cf128e 0x137411486f3049a) (w 0x13443b48a4704f2 0x1bce6cb802d1356 0x30fc5de83ed0815 0x1f7a1f6c27702e6)))) (q (q (q (w 0xfb452387e117ee 0x11644bc86f302b2 0x2b446cb84d10bf6 0x24c46a943ed889e) (w 0x116613b8cd517ea 0x7dc58f849f1be9 0x7dc22c8bd708b2 0xfb42278ad11b2e)) (q (w 0x24c613b879a8de7 0x1edc3da83a70f2a 0x29042d949798f42 0x23444c886009357) (w 0x93429180eb0e7a 0x8c411481a50bd6 0x25e44d582791422 0x2b4401683ed0de6))) (q (q (w 0x1d430a473d889e 0x251a4c8c1cb11a3 0x9345058ced019e 0x9e450882290312) (w 0xb4379897908b2 0x365c2278ad107da 0x2fdc26c8c12928f 0x1f743f087db0fbe)) (q (w 0x1cf422c894702b2 0x2b446cb83ed0de6 0x3ac58a43ed889e 0x13667248594889f) (w 0x1dc3b68e911d25 0x282a379c4d11996 0x1dc177878904fa 0x20545fa848d093a))))))) (q (q (q (q (w 0x107a39ec277187e 0x16e60798a0b0b72 0xff621683fd11d5 0x1cf45eb85b91ba2) (w 0x17dc0fa86f303ee 0x1094638802d1b2e 0x3cc17d45b987da 0x102c21682ef05f7)) (q (w 0x1bce212827719aa 0x38fc0798db714f5 0x1bcc5eb8d9707fa 0x7dc2128c7115a2) (w 0xfb401685fb0eaa 0xb43aa43fd8b72 0x10c1df81108e7b 0x3cc6258c65083e))) (q (q (w 0x365c5b8893e8223 0x24fe34d87208eab 0x4443aa842d1b3d 0x180439e81f708b2) (w 0x16e456883fd09fa 0xfb42128d9718e2 0x17d456889308223 0x263402543fd805a)) (q (w 0xff474687950236 0x1ebc3cc87a30f42 0x102a1fec02d1b2e 0x17ec61f86af1baa) (w 0x17d456889ab04ee 0x10946e485ec8b73 0x1cf66cb83ed0b72 0x2c2402180cb043d)))) (q (w 0x312c20f8c770166 0x10b471f80f31416 0x16e421285fb1c02 0x31ec3c940cb95a2) (w 0x32a3aac91d1d3e 0xfb41fe85b917ae 0x32e39e85f51b2e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(6,125356406538375),(9,125356406538379),(11,125356406538387),(13,657604719695413264),(20,95663820357678),(22,6752084845062621880345),(28,25577393810342749760629556947743772732714110763015),(29,102266796662930),(32,936859233680498828),(34,1049431082355728518),(37,2028481140682241370808809882378269),(43,930969599633468175430514532391),(49,1835103),(50,3166841946425577551089311086220187494791651334),(51,13651113095330943262770),(53,75264561576132710451806408),(54,66498447057536491931697290),(58,1950159247925174314),(71,65289373713508319225839750),(72,125356406538407),(73,29319808793396580555415574),(76,1026942225236975816),(82,13651113095330338922551),(83,116560246309013),(88,516155),(90,35063091988392191936053318),(91,1094495120471548039),(92,1491007),(93,16616688732438838669006218255830958086),(94,4464630041924447559775),(98,873796744135131270),(101,39050758073369355586064903071276064799),(102,136905439813848),(107,282281160255261575416230772770),(114,114363101438023),(136,4888632699000005114783610201038879),(151,1825580289944514897476308764278790),(155,107214867234971),(159,16309207135),(160,14832279698),(162,12618090910408166268950),(166,1974335),(167,117660227911766),(168,871548477747684348347361648713),(185,131952670908528),(186,125356406562984),(187,873798942822842502),(188,124804368777350),(189,14905419600110310195234),(190,873791246241448070),(191,873797843311214726),(195,13087703208),(197,2028404386284037923464322595741730),(199,4722848419710780194863),(202,316947410474810426097557692478),(203,10847144907794660253702),(205,1044962122311000233),(211,8523413684433464967302),(212,1035923583082487942),(213,128106460790951),(216,1040455772629557383),(217,1026940026482221263),(226,2170465435547780508135207559380998),(230,113643749955256794804297784),(232,163425616307353245215308726278),(233,8412710712440176369864),(234,1058448728514551943),(235,1089995916138823819),(236,102266259726474),(237,128655344099466),(254,123709555384531),(260,8634058125027915120778),(261,11289668611578937106450),(262,11289920813158069854226),(263,11289920815357093109778),(268,136901748514985),(270,837769598330101906),(271,1089973376486105234),(277,1040456872678252694),(283,2068998919981883390543564107759622),(284,131956429144110),(292,824258247879999632),(305,9150675058121249792105),(306,1612416766616059942),(317,837769598330011711),(318,125356406628520),(319,8892344073855182692555),(323,6899519181113899876382),(324,80273610948675),(333,1026942225639629000),(334,14794739153262386675778),(342,123708951339206),(347,986390584720933002),(351,127007553347719),(353,12027664488512367419398),(354,12027736546106405347334),(355,995409880616673416),(358,132505044328583),(365,8523413693231168536710),(366,4908912642396202648349303235002568),(367,9150639029324163661929),(375,117659019747414),(377,5030636817228700979763500968902807),(380,125356406595752),(381,65289927183392772535296144),(390,2028466290842674116885172300431366),(391,38689906390261073732845630),(392,127006881923177),(395,15302295727),(396,104576031423285595711201291),(397,12175256455500821782538),(398,12175328513094859710474),(399,511836192119654995928174046706467483344918),(403,1035953270701809766),(408,1053962173263995018),(410,316949224232528776009641082936),(412,128654136025194),(415,75264524628598617919791298),(421,8744783628215627874498),(423,886437914543026687413114953826),(424,74962367014717750265897110),(426,68916594074383651178037387),(430,1117018063994421368),(434,129207314809039),(453,5030639293108779559533449582338231),(455,9187505493131415617730),(456,1026940026280861894),(464,1040449725516931207),(467,34156102444226650631823389),(475,11693295527625204421056222235810333726818198347805),(476,12470404365078758055954),(477,12470512451469814947858),(478,12470512453668838203410),(481,1914091971288039519),(482,1094498417932353582),(485,614091105900292577526392905928),(486,981902380739747986),(487,1089988771796639890),(488,4169446102999400841278),(489,1089990970954113170),(502,4685697187451229080147078716710943),(506,38386042693122816755359914631568482326),(509,4722789855323438268442),(510,39050758073369355881212808250628890655),(512,299616552599009877521898815513),(513,8117553796212875042955),(515,69521315270132641979064454),(517,136351522816120),(526,118761685803158),(536,511804786775567017320404041085301027045410),(544,2434136767347830231678982132613144),(551,100617461899411),(556,40213893416909968815441343060457799727),(561,8929260061856581927080),(563,227057741840431),(565,2028476197083329784508317662986258),(571,8154447287659701821638),(573,15906717917),(577,7969961822627082592394),(588,123314123386407213708361757),(590,21269615559050744215693932671453626399),(594,2028478672963555933725056765018140),(598,1121523862846480534),(599,8412710713539151020189),(603,123160135155868),(604,16712007861),(609,117658281451606),(613,284758551638698843234070356047),(617,127005875363990),(618,1040450275608486035),(620,7464243683368047159212507136426018),(625,873794544776331398),(633,194620672491619),(634,194621209362531),(635,194621209395299),(636,134706416484532),(637,16242229475),(638,16242262243),(649,316941063208429071974521069599),(651,13355929156955920621615),(655,119853277749278),(662,1044943976342011934),(668,8855486620551492485288),(669,614091105752709606742278381768),(672,916177787583101432530488442964),(673,13282196222757367775272),(674,74962256293719262833090758),(676,1085496168560591049),(677,1544798451580682290),(679,9187528014429160898656),(683,1117024664621465768),(684,1080992019110232232),(685,1117020816129196200),(686,1117024664621220008),(688,9187564042673941045422),(690,7708172342584394498539041732255770),(696,1058472921260548303),(709,1080992019110232231),(711,564559297568703791647406768262),(719,616567288468374475640856232104),(729,125356607864989),(732,581901640793224514507362779198),(736,129206509478033),(737,549957784193497929607120731413282958934050),(746,136355079839911),(747,136355885252788),(749,104575551798932480008347677),(750,114861530243555302168166457),(759,1062225701984066208323351543830),(761,1013428126947156118),(778,237503102304318),(785,14351864145614343323654),(786,1035945575932575878),(787,14499438098204019736582),(788,14647012050793696149510),(789,14647165183078376472610),(790,14942159955973048975366),(791,15089733908562725388294),(792,123617129618052973334986786),(793,1008926719497068587),(794,1085496168627699915),(795,3481969),(796,3514655),(797,3547451),(798,1666466566462398514),(803,3449113),(804,3514649),(805,3547417),(806,927827288299659292),(808,9187564041576979857602),(809,3547421),(810,3383583),(812,2547999),(813,136905573982361),(814,316941063023831003756406980633),(817,1040455773166624934),(818,297135834677144667480610062360),(819,11585037197538547351599),(820,3187015),(821,69823804979453883109982342),(823,599232499111764944048062873734),(825,133052651946000),(826,554661819300551250128975142929),(827,1661862350514634790),(830,3481903),(831,3547439),(832,3186995),(835,13651113095330943262802),(836,1630414672786972770),(837,3449143),(840,3547447),(841,8523422702080295076047),(844,75264044999739703767351453),(845,3416379),(846,202867479396411),(847,1414193508872806426),(848,208915330392156),(849,8265123232005697019962),(850,80273610948638),(851,3285323),(852,119310837670039),(853,14942313105852063088706),(854,1035908187906162790),(855,133052987932786),(856,1080944184179867760),(857,15052993570294320398402),(858,702641815480746012),(861,1116972981198831736),(862,1121523315976560841),(864,1053922586415644778),(866,3383631),(867,8486466158589753491590),(868,120410483581133),(869,3514703),(870,3187027),(873,3383639),(874,111829918476942290041921591),(875,3449175),(876,15200662114420969373776),(877,3514711),(879,74962256293718162583183510),(880,3383643),(881,2842911),(883,120410684907718),(884,3514715),(886,136904768675993),(887,10551929453568162258970),(889,41210976673025484933482603680929423449),(890,684626864463159320),(891,460568102474726648924229484591),(892,3984933620767533563933),(893,15705358563),(895,13208413754460270772294),(898,16309338339),(899,1089988765688963158),(900,3449191),(901,5050919226832315711663304863244487),(902,2596373760651725951946609912168479),(903,1876088),(904,125355601141899),(905,571997215223593969963784331458),(907,13355924648408021327914),(908,3416427),(910,3481963),(912,1414189110826229786),(916,1914100217960792144),(917,38689094629935189986885658),(918,8966135550450710519986),(920,8855446083207043825808),(921,287236849347363233480283865126),(922,3449203),(924,1589841044790116432),(926,41376988307046884639223234677919047711),(929,316946806048821131826755272721),(930,3209999204295301636121),(934,436899197540089888),(935,4722762847470307696671),(937,4722888962556008579134),(938,41210936033918086770371506785367867424),(941,1878064824006098994),(942,5030631863652387619762959557189663),(943,12618009843415447429145),(944,4464630030378300071992),(945,1121520016703463627),(946,230906032537662),(947,233105055793214),(948,41210976752249113569964381614583250976),(949,13577312604388663763017),(954,100949254004974105169363023),(955,1026938926433222791),(973,98967322034200),(992,12618090910408166268998),(993,299615645683329272013247643682),(997,8302012226449093894172),(1010,38690090808160015501213752),(1011,927841582420713503),(1027,596757225045801650684908077250),(1028,71032804631083553853604034),(1030,819735405792378934),(1032,837749804301860922),(1034,756683908745273375),(1035,2842959),(1037,927821796849270862),(1039,117659825143894),(1041,981864992377716826),(1043,4722789855322632962086),(1045,136905506881717),(1047,11584965139944509423645),(1049,63145348290971401981518527232611934237),(1051,614091105900292577526392914120),(1053,516126),(1055,123615100291544634567647238),(1057,136905439903924),(1058,8412728729037172129949),(1059,9187505493131415535773),(1060,1121528813870399686),(1061,68917073725758914401157277),(1062,4280081522647210631193),(1063,118209782366355),(1103,11437499272096421175334),(1105,14020102019999655944243),(1118,5801279234161369737517631954739222),(1128,55313079037224608181116970),(1142,125908511481958),(1168,1094495120471548102),(1169,1026942225639678146),(1170,13893189713),(1171,13893189833),(1172,1035907085977903135),(1173,3383655),(1174,2941231),(1175,9150621011627119288416),(1177,47524322875161557932398246693529968662),(1178,1121528813870399654),(1179,3449209),(1180,3088753),(1181,36574249303439574166642705),(1182,8264979067335235330075),(1183,1878059872445390874),(1184,8412692696941886718105),(1185,13872496542763753201752),(1186,8486484160886587252763),(1188,227057741840446),(1189,3088695),(1190,1058460275534569670),(1191,38690090862203211029659704),(1192,12987016787981905813536),(1193,36224383869063853353737032641106149407),(1194,38689205319405182097276960),(1195,36574286196931022469922886),(1196,136905439977703),(1197,62478746438708274690195847138108907536),(1198,1080943081916342302),(1199,1044962121573064870),(1200,3481959),(1201,316947410622438425180156444710),(1202,232760536037143350028437635098),(1203,36574286196931022201487422),(1204,8892357580805304344770),(1205,74962256293719262832951494),(1206,128107534688406),(1207,1026940026280878283),(1208,8412692695292820635842),(1209,113813212455110),(1210,3383667),(1211,12765628834200219279389),(1212,4868357717036035862405488960593944),(1213,8412670175645416308881),(1214,68916594069877852527411339),(1215,3547423),(1216,11142297325370740170794),(1217,13893156945),(1218,235304079048766),(1219,38689094494807957900247062),(1220,6937391252185562137352696987500616),(1221,136905506881749),(1223,106389641527148872540037137),(1224,55313079095788995724402735),(1225,1008885487811289135),(1226,123708951281809),(1227,134702658117778),(1228,936862535705477259),(1229,208915330334773),(1230,4237612590691432243472799865992394230427009053),(1231,4908912639373555927299068930474130),(1232,316946806196426614562297086022),(1233,13651113095330339184727),(1234,4464621031426389377080),(1235,8929305058264664907793),(1236,1085497268139466959),(1237,136901479956637),(1238,132506252411087),(1239,963850593868234838),(1240,8486511180284925698087),(1241,3514721),(1242,316947713149000699972029997085),(1243,136904298651801),(1244,132506252411081),(1245,8412728728487013326993),(1246,14631485535),(1247,16242204859),(1248,2892123),(1249,2842939),(1250,2580767),(1251,3121499),(1252,1008886590141939808),(1253,68917073748282960456048834),(1254,1040449725382910154),(1255,8412728724089973891266),(1256,14362984543),(1257,2810167),(1258,10588710352276196474902),(1259,132506252337354),(1260,9150593984536427307062),(1261,13825851536),(1262,3416445),(1263,16712106153),(1264,117653516009518),(1265,14315123807345938333762),(1266,12550848575),(1267,14430003350),(1269,2176963526167573512214),(1270,98967724818478),(1271,3416411),(1272,2842967),(1273,34760011924706101771681818),(1274,127008023118031),(1275,118211460325577),(1276,16644833409),(1277,102810176348190),(1278,2941271),(1279,257522661258232982507863982102),(1280,12765561280205473407007),(1281,75264044999737504878420162),(1282,131951596937240),(1283,127008895328431),(1284,117659421892654),(1285,118209782366361),(1286,15369683039),(1287,68917073707744516361486534),(1288,12282405030),(1289,208922041385076),(1290,121510531637384),(1291,102266259095598),(1292,12483674175),(1293,113261375381550),(1294,2454429084703073424759330862997526),(1295,14362894431),(1296,127005875364010),(1297,8929260079443331440723),(1298,15503745190),(1299,136354072559711),(1300,13208413754460270542886),(1302,136353267253343),(1303,136353804124255),(1304,68917073748281311054282909),(1305,74055635715979087561023695),(1306,1053905541636317214),(1307,1089999759597133854),(1308,616563056637858646062888263775),(1309,8265123215508995563547),(1311,1035930179346415643),(1312,2040037),(1313,8855446076609705607312),(1314,8412728724089839599810),(1315,123159933321309),(1316,1080987070167130256),(1317,3383659),(1318,36574249303445074409619530),(1319,2454451368833296749100607679684633),(1320,114363102503051),(1321,118211460325511),(1322,8486484158686758821927),(1323,4722888959807229542442),(1324,1053963823470960778),(1325,2454458798891753094050231674724402),(1326,70428415458710739180142726),(1327,2028448957264014187361744988487686),(1328,1080943082922958895),(1329,13872496542762679066649),(1330,136347294523422),(1331,3416435),(1332,209464549269584),(1333,114363102060679),(1334,1666398390298755122),(1335,1035947225669755014),(1336,299616249482075198741457092633),(1337,9150639005139001606187),(1339,13577817018542716682333),(1340,1013428677844312214),(1341,13825605679),(1342,3121467),(1343,14020102020550485614621),(1344,129206509420683),(1345,208923115126900),(1346,129207314800838),(1347,13577380161131920498705),(1348,113261375111214),(1349,136903761969247),(1350,13577380161131920351249),(1351,123151745409071),(1352,13651108582383788974135),(1353,11744968734),(1354,1008885487811026975),(1355,123154966773807),(1356,12617969311018801094687),(1357,15368577071),(1358,4722884448507799199770),(1359,109411771653779054783848495),(1360,981868288160776225),(1363,8929206035155875651785),(1364,282280555275775397087943393298),(1365,1914089222441812010),(1366,564568668072138031860461199554),(1367,68917073748282960925810882),(1368,8412728727938734350530),(1369,1085491220020134095),(1370,208914793455708),(1371,127007553347785),(1372,68917073721256414755258518),(1373,1013428127551529110),(1374,68917073721254765286482070),(1375,202317723689040),(1376,127008023109834),(1377,68917073748282960992862402),(1378,8412710712439907877058),(1379,8412710711340798976150),(1380,1085485721589465289),(1381,118761685573767),(1382,74962293209726508034818248),(1383,8412728726839155589314),(1384,1089998115900416169),(1385,190773858123838),(1386,9187505493132019597506),(1387,68916926151810173283926151),(1388,8412728729038447247554),(1389,113643749955257344492765209),(1390,66801232180508277658476742),(1391,66801232180508277658476745),(1392,4624946529451491458291955490455746),(1393,986402681496641734),(1394,564568668072138031860729635010),(1395,927843788289327131),(1396,16711876713),(1397,16711876777),(1398,119310971953353),(1399,100067638911030),(1400,1085491219147604166),(1401,8892357587952331268290),(1402,1080966175620202523),(1403,15101264077),(1404,1117016417008984216),(1405,13208990287230585815078),(1406,15101296841),(1407,927841588460568607),(1408,981904030141407378),(1409,1711438234393468957),(1410,106389641527148872741421073),(1411,576512433309761562),(1413,194071386480720),(1414,1058466322915647686),(1415,819750799357165599),(1416,616567288431679148076333121704),(1417,86441406115155582617075737),(1419,118761685434451),(1420,127005875388591),(1421,123709823754385),(1422,4464630031477811691576),(1423,38689205319407381657403424),(1424,15101239504),(1425,38689574245281106435366974),(1426,436899197137535038),(1427,1035927981598785670),(1428,1630365194696540234),(1429,10551947470165694996502),(1430,32039412254177977467813894),(1431,8412728726838417309849),(1432,1013428677374501069),(1433,8892384613399460028624),(1434,1558298803491651610),(1435,708130114515660456140170567702),(1436,86441664356061815668711446),(1437,5756068777307792465944),(1438,1040449725517127830),(1439,109413152407687),(1440,1053944579131490442),(1441,113261375782974),(1442,316941969902793790644325449754),(1443,14942159963120948469778),(1444,616566986015765833424005963970),(1445,262466865186225991416331452422),(1446,14020070494803673833564),(1447,127008962789574),(1448,38689094494794762149904406),(1449,316941063171404956346083418134),(1450,119861331779735),(1451,871548477747684348346489184288),(1452,38689574254272361227739174),(1453,126455515504774),(1454,4169401060405654708286),(1455,4722875448457719152702),(1456,316941063171404971189557518358),(1457,228707009282110),(1458,38689205319405180889071645),(1459,209465555796030),(1460,4722888959806357078078),(1461,2454431560583041301546289728946210),(1462,6862729280155688550424),(1463,8892357587952868188354),(1465,38689094494809606832078874),(1466,2596448045819939095722619451408464),(1467,125356406595719),(1468,16711876725),(1469,316949223531480426020239458329),(1470,132506252337350),(1471,13577744960948678787176),(1472,614091105900292577527265362120),(1473,118761685926023),(1474,8412589094907325833362),(1475,123709823770769),(1476,15975159621249294188566),(1477,69521204589670402503540930),(1478,118211594469465),(1479,136905574064343),(1480,1121520017039089872),(1481,1035928531555958952),(1482,100066833702966),(1483,15532703509397612847192),(1484,123709555384477),(1485,130307229155533),(1486,102816552386614),(1487,708130114515642441191771029529),(1488,136904701575337),(1489,1121523315976364201),(1490,2292182181531633852519286414000145),(1491,1040450275608486038),(1492,70126220951343373106135234),(1493,1040455772629491847),(1494,1121530463808970968),(1495,129206576603275),(1496,13892198475),(1497,124524082223690521716064288),(1498,136355684065397),(1499,129206576603341),(1500,75264561576132711256850599),(1502,1117025760575815797),(1504,968374537145409671),(1505,38689205319407381120532512),(1506,12080971806),(1507,70428415467721786926940354),(1508,1657439570428305512),(1509,15235186856),(1510,93694961032856553415655455),(1511,69823878752919380542677186),(1512,74962256293718160435437736),(1513,1558295504352436253),(1514,11275575326),(1515,85771571437601),(1516,1013431425952071860),(1517,7969961829223346929810),(1518,1040450275608510671),(1519,173181672259676),(1520,1121528814205984976),(1521,1612380482799722594),(1522,282270278373146871828672757766),(1523,86441553675596823252877329),(1525,10537279518),(1526,15975159621799385645078),(1527,12214329375),(1528,12483739711),(1529,1855553422805008464),(1530,102266662355002),(1531,544998783139414078),(1532,1085496168627699916),(1533,1089992620489990290),(1534,4169446096399981994010),(1535,262474119589653374185372729350),(1536,316945295002213565533790887965),(1537,100617059385479),(1538,824256600088977543),(1539,8966158070098450620623),(1540,4722888953759043117118),(1541,279807395206457740615961870370),(1542,123708816728209),(1543,132506252443855),(1544,202868486209644),(1545,4722875448457719054398),(1546,12507189738243388162054),(1547,13872496542763753201720),(1548,1044962122311327951),(1549,1080977169931051089),(1550,127008760471591),(1551,9150287705671201398812),(1552,972895731106373785),(1553,86441553801714655652192281),(1554,10536337424),(1555,927843787483856943),(1556,316941063208429071974319644701),(1557,12282380457),(1558,13893156939),(1559,1040455223410811085),(1562,83569393541150),(1563,100949253964441708053258310),(1564,1089990971021205705),(1565,193138595101796551330933850118),(1566,569518614729860658275137683650),(1567,119858043002970),(1568,86441406115155032525709329),(1569,136903694917813),(1570,269902967976462551764787347462),(1571,119857237205085),(1572,100617059221639),(1573,1040450275608289415),(1574,262473514573395310948597170186),(1575,68916704772860842610278535),(1576,1089984367642452046),(1577,1049457471775776918),(1578,1089999760805240938),(1579,1089950282781990928),(1580,8892357587952868163778),(1581,1089990964712218714),(1582,684626313499500568),(1583,972895728354664583),(1584,856719797112265680849350508615),(1585,8929206035155875692742),(1587,1013429777423040668),(1588,8486321992267675230262),(1589,1117005965338992671),(1590,1711438234930520171),(1591,995415378980602012),(1592,136905372786904),(1593,8892384605151780503753),(1594,1121530463741853863),(1596,118761684885527),(1598,316946805790553202895824076832),(1599,127005338452103),(1600,38689795673767284700733502),(1601,8560329705972183711912),(1602,16711065689),(1603,114363102224523),(1604,13087703215),(1605,9187505488733838868674),(1606,15101198425),(1607,594279228978089161762922528912),(1608,136905372664009),(1609,121510666248348),(1610,123709689503900),(1612,102816551747638),(1613,12550225950),(1614,128650444644382),(1615,15100256345),(1616,1044962120163614886),(1617,8412728724089973784721),(1618,1062978720112394410),(1619,13208386729564038815782),(1620,7600761199081552486428),(1621,13577380165530571079783),(1622,8892384612849704247497),(1623,8412670175645147922626),(1624,72846193360509896266252482),(1625,941344690761965702),(1626,104576031423286146071388186),(1627,1044888445837303838),(1628,14697709598),(1630,9150422813659485626426),(1631,9150548930945954291766),(1634,8634085116382599127127),(1635,995415928669397190),(1636,1117015863091470423),(1637,1117015867252736089),(1638,1080981022584717456),(1639,1026919682362630278),(1640,98968060362872),(1641,134702456807590),(1642,1089973376687440038),(1643,8412728724089839632578),(1644,134706416476340),(1645,8892357587951592947865),(1646,16174710814),(1647,132506252353583),(1648,15771516958),(1649,12550856870),(1650,133053189357737),(1651,284755831186615783449415794710),(1652,1053962173465305226),(1653,9187577552375861838018),(1655,68916926156309924821926082),(1656,132503366434870),(1657,1013430876263522351),(1658,100067236249654),(1659,68917073743778261719703746),(1660,8412728725739174199490),(1661,900812294585450633),(1662,972877035851686024),(1663,2698708699240185727235358813085531348503101471),(1664,108202698242195238399959087),(1665,12282405014),(1666,599232499111764947348544143528),(1667,73148498426729119482233000),(1668,9187577558970112794791),(1669,8929151952371149840465),(1670,8486466158037581258886),(1671,8412471994168711987334),(1672,9187577558970112794774),(1674,132506252443793),(1675,1090003059340124272),(1676,1711429987989151773),(1677,1089973376687440041),(1678,136905574195431),(1679,1117012564825276509),(1680,8265069165717538734161),(1681,1089990967061004381),(1683,1116992770998689846),(1684,113643749955257346237980728),(1687,12550545438),(1688,1040456870799007894),(1689,15771058206),(1690,117570471175457090184601610),(1692,299616552525258933874517852185),(1693,16307929118),(1694,103367622207080622914215958),(1695,16711819465),(1696,886438216774040186073144147998),(1697,16308322334),(1698,7651278878),(1700,123709555024025),(1701,93695994050526330485137430),(1702,121506236194840),(1703,119856968753176),(1704,113259898986520),(1705,128654941421674),(1706,113261778632782),(1707,8486430115490425069607),(1708,1053956675570843726),(1709,981870484633411611),(1710,75264524642109965081100456),(1711,837748700830187567),(1712,264946977058585753522872246294),(1713,1089984369185931311),(1714,963853886832238615),(1715,8633913996085943459883),(1716,123157383282784),(1717,702645114417979425),(1719,85768014356507),(1720,13825204315),(1721,6862891406993494630427),(1722,963872585039691799),(1723,963870386016215063),(1724,1008885483583037465),(1726,126455918166118),(1727,128652524994607),(1728,119856431841327),(1729,133050571571247),(1730,136347495292945),(1731,136349106503727),(1732,1094495120404390089),(1733,233104049160251),(1734,93694961032856553415557151),(1735,93694038682141518159069203),(1736,14905496164052754554914),(1737,1292583126337576989),(1738,1008859098928046103),(1739,516143),(1740,16711983320),(1741,13355951674954057474095),(1742,4169446097500835921937),(1743,117657408553007),(1744,117659422294102),(1745,14942313113000029519938),(1747,15052993577442286829634),(1748,222109000056931),(1749,9150666052579115155622),(1750,68917073730263064254103705),(1751,120410483581067),(1752,117570471193471488694116358),(1753,227057741840443),(1754,136905574064281),(1756,4169446099700865785898),(1757,129206979223647),(1758,123709555335313),(1759,68917073725759463754014865),(1760,8412728726287990104209),(1761,8412728714190879137937),(1762,963870386016665623),(1763,123709756661965),(1764,16443195548),(1766,117659489509462),(1767,8744783633163631526082),(1768,963849490866233375),(1769,123709823778905),(1771,93694038664124370870591515),(1772,576512433309761578),(1773,557109591964627067424224297022),(1774,123709756670109),(1775,8929061901823508865193),(1776,9187505493132220924098),(1777,75264524628598619060584605),(1778,9187564044322940010664),(1779,1089956879851757596),(1780,100059182391313),(1782,262473514573408822846990909467),(1783,1540282755446235158),(1784,1053955569616281631),(1785,131951059927087),(1786,702640709861367836),(1787,9187527987483609186358),(1788,1089984369185931295),(1789,12765664862997775114269),(1790,4868095246846377487003582093049873),(1791,58491062446367912084334588903823769617),(1792,1116971880478531615),(1793,131956428775520),(1794,83568185696280),(1795,113261911916591),(1796,1080977167783157791),(1797,819738700904062999),(1798,927825089276403736),(1799,133048558018607),(1800,1089950282311655455),(1801,927840490559496223),(1802,316946805790553200696800821280),(1804,131948912173103),(1806,125356607963304),(1808,981863890114289680),(1811,316941062101480289272047312918),(1812,113262180384815),(1813,4178636939199688023613009341702166),(1814,837748699420811295),(1815,927843781712404511),(1816,8043708243427744768027),(1818,1693423836756484184),(1819,1008885487811289119),(1820,136128068440738034159215693611858126782470),(1821,15571148995),(1822,316941969976580760890507526170),(1823,2698686930806173718552601210969341522830688287),(1825,6863008500583537827867),(1826,127006680727726),(1827,1094492919233421465),(1830,126456924520550),(1831,1080992567254687822),(1832,16711876789),(1833,9150548916648612143132),(1834,1026919682362540060),(1835,1121513415740956822),(1836,131953476305008),(1837,111829881506892948957519927),(1838,1053962166686457949),(1839,122407096840672632358789126),(1840,136905507012789),(1841,156546505898354161178027518096747805097990),(1842,6862891410292029530143),(1843,108203104088588605979025455),(1844,131955220676655),(1845,128656685744175),(1846,708167596529302768272017711126),(1847,1035907085978165295),(1848,1053921484755820575),(1849,7626800101776549144912080545464376),(1852,11585037195888474447901),(1854,6862837367096501084191),(1855,8855491099955487432747),(1856,131953543463056),(1858,8264843959342521901073),(1860,684626311351885848),(1861,119858848399450),(1863,85772108308513),(1866,9150566947541339070491),(1868,58491062362195244701993486051009331232),(1869,98967321968656),(1871,1116978477548707933),(1873,5801145523940860015696976520929306),(1874,1080949679992873053),(1876,98967321976944),(1877,125907906191391),(1881,83572548182049),(1883,133053390708902),(1884,114857103538439097693208662),(1885,133052182536306),(1886,64684283659450041001771154),(1892,133053390708905),(1894,12483633308),(1896,1094475326778835064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577395 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10b44648baf0d75 0x394a498ce3f010a 0x454046893102b2 0x28441178a0b034a) (w 0x17ec13c844f0452 0x29a2dcc5b9084a 0x282c20f810f07d2 0x16e406540a781e6)) (q (w 0x365c1fe85f50e7a 0x26ac6e440cb87da 0xfb42128ba10bda 0x93c0ce82fa87fb) (w 0x10b47448dd101e6 0x25e22dcc4251c02 0x32c1fe85b903e6 0x1cf601683ed0222))) (q (q (w 0x7cc6a9899117e9 0x1d74447493184ee 0x1f3c1d3887c8ebb 0x1d7421688d511ae) (w 0x16e439e8931014e 0xfb4212802d1b2e 0x32e1fe80cb0222 0x2e4a088c02d1d11)) (q (w 0xe9e2fa81f50b3e 0x9dc42181bd1355 0x29045dc8cd487db 0x17d42cfce8107fb) (w 0xe9e06581df074e 0x9e42dcc2291725 0x29041d381f30b66 0x2a1a1d3c0cb03be)))) (q (q (q (w 0x1bcc3b445b38a66 0x19ba379c1f5102a 0x107c12780370166 0xde0798a0b0842) (w 0x2c7c212842d1ba2 0x1bcc5eb8a471c02 0x13440ef85f50bf6 0x32c1d381111b2e)) (q (w 0x19be68d81f88167 0x17ec4a946f384ee 0x2cc6cb86f317ae 0x1d5239ec5f503be) (w 0x365c5eb8d9f085a 0x1cf421280370de6 0x4440ef80b30bea 0x2e4a059c0cb074e))) (q (q (w 0x7cc23141119a0a 0x2cc06581df0bea 0x7ec37b83388167 0xe9e2bc8caa8673) (w 0xce2379c78d0f1e 0x1cf60ef8b93042a 0x1d563bd818f0f19 0x6dc12581fb00ee)) (q (w 0xce45c9473d8e7a 0xce60ef827703e6 0x7ec10a86f71aa5 0xf4237bc1df1726) (w 0xce439e475d8a66 0x1f5a19cc0b30196 0x13fc41488a10096 0x8540fd827d17ea))))) (q (q (q (q (w 0xce45eb81df1726 0xce619c8ecd0196 0x32c19c81f30ded 0xdc26143398166) (w 0x19a01bc425085a 0x13fe48d89151a2e 0x31b239ec57918a9 0x243c488890d0b7e)) (q (w 0x365c76484588ed3 0x118a059c3390166 0xce406581df1d9a 0xe1455f40b38166) (w 0x1d440087710e5e 0x9dc5ea8cdd03e6 0x1fac2fa87ff0396 0x35bc1fd40cb8166))) (q (q (w 0x72c06585f70fea 0x1fac6cb85f50ffe 0x2cc5ea40cb8166 0x267219cc0cb15a2) (w 0x18543a886e90c76 0x25644008949130a 0x201222cc8031b2e 0x1ef424f845917ee)) (q (w 0x365c06588030672 0x337219cc0b30fd6 0xdc3b8445984ee 0x116440085b312ce) (w 0x77c1f6880514ca 0x2524391802d0f2e 0x1ff46cb80cb1006 0x156201bc0b30672)))) (q (q (q (w 0x13745eb81f703e6 0x17b42f5842508c2 0x2fdc30588050b7a 0x1d4401b87bd093e) (w 0x32c40189490de2 0x365c05987970672 0x1dc3cb4037805a 0x2d1c34240b38eda)) (q (w 0x232403c87928197 0xfb60f98e548673 0x1f42230c1f71c01 0x2392231cb391656) (w 0x9d401b468599fe 0x251e55a87b49263 0x254e2b082191621 0x25e62fc895908c1))) (q (q (w 0x246c3ee83b711cd 0xede45688311202 0xedc4c6c57916d1 0x2c7c21285ed0b7a) (w 0x9d42ff8a470d0a 0xdc2fe8d9709a2 0x9d474f8ab4876f 0x247448c89490ea2)) (q (w 0x365c2fe8979076e 0xda1dbc0370bf2 0x77c4a946858bf2 0x9cc1ae4953806e) (w 0x242c03b879303e6 0xedc01b868512a6 0x9cc10c8e5486bb 0x1f821dbc2751482)))))) (q (q (q (q (q (w 0xd740ac83b704ea 0x2fdc3dc435d806e 0x24c43ca849f0bf2 0xd7401680371b2e) (w 0x10b40538e3e876f 0x17e46cb8b1f084a 0x13442ff8a4706ba 0xd7601b83b704ea)) (q (w 0xede0ce81bd0a4d 0x3a92342c7d71ca9 0x2c7c4aa895b070a 0x1f3a498c9490e7e) (w 0x10b43c188d70cea 0x19d62ec84d11262 0xdc1ae827517ad 0x1f5c13983ec9263))) (q (q (w 0x24c40ac83ed84ea 0xa1a1aec03706ba 0x3cc40287f3085a 0x17e43fd8d3112b2) (w 0xea461087f29263 0xa1c1878425085a 0x158451b880514ca 0x77c2fe89310ffa)) (q (w 0x1e5c2fc88031b2e 0x37f41ae8037005a 0x9d45eb87bd093e 0xd743b880371b2e) (w 0xb61ae80371a5e 0xde14a832f02ed 0x2c7c4aa849f1951 0x3a6424f8c1e850f)))) (q (q (q (w 0x25243788d6b050e 0xd762db83b6850f 0x306a1dbcab511cd 0x23522b0c36d06d2) (w 0x16fc4b34931998a 0x1f6c54f87cc92a7 0x2c43f249598fa2 0x1aec40886b10a66)) (q (w 0x20cc47546ad8d5a 0x1aee44787e1123e 0x3642022c1bf0089 0x8d4705495b82d6) (w 0x26760f98ea892f3 0x9aa134c0b104d1 0x2c4136426b8162 0x99e058826684db))) (q (q (w 0x32b2417c0b1105d 0x23ec19349ab8552 0x27a62638c36864f 0x2e7a18cc4c90631) (w 0xa7c66d4a2b8506 0x29d62608b56947b 0x379253fc61b14fd 0x18746554aa38aa6)) (q (w 0x2c1625e8b04954b 0x16ca0a8c61f02a1 0x2c44b245b38c3a 0x11ae147846a92cb) (w 0x2dca0c5c16f0315 0x9bc6834b098162 0x1d0e31087429623 0x18a025c1590095))))) (q (q (q (q (w 0x5bc05d4a399472 0x2c5630d8c088177 0x37fa1fdc0b107f5 0x2c441944bf897e) (w 0x2d5e5208bb89067 0x13625b8c2851bad 0xd941a744d98c2e 0x1960b08064869f)) (q (w 0x36321b2c2a91479 0x2c46a54a3d8506 0x29d630f8a7496e7 0x2f320a8c4c102a1) (w 0x131c65a44c18506 0x199e0588666898f 0x304a262c4c519cd 0x12f458a4b9f8c32))) (q (q (w 0x1a142bc8a7e897b 0x2c566a98e59177a 0x23144608c511285 0x247427f890e9773) (w 0xe142bc878c89ff 0x33925ddc5970b26 0x346a5dfc1f904e6 0x14cc3a14bcd9d02)) (q (w 0xda4521836a8e87 0x1bac31d82689487 0x30262bc88f297d3 0x12842ef87c30c11) (w 0x2fdc12d893713ba 0x2c458e876516c6 0x9745d24c138b7e 0x164c2cb85cb0b92)))) (q (q (q (w 0x5ea5d2c5df0bca 0xed411b4c1f8afa 0x1034207808100fa 0x177c06a80850a7a) (w 0x227466487ad12ce 0x252439f882511f2 0x82a610c7650dae 0x16941da82230196)) (q (w 0x1d9439a8235061e 0xeb41008b6a8197 0xc3c2d2857f0b02 0x1c742df84f10a2e) (w 0x82e3b287350ece 0x15fe532807718ad 0x39c25b5cc6d0ffd 0x15fc6f98b6b18da))) (q (q (w 0x2dae6cb89490ea2 0x1e5c3de8c131a65 0x21fa618c7e30fda 0x30de2fe8c338bf6) (w 0x3a8c6fa811d0236 0x18544bf8df31862 0x367c6c18b6b1b2e 0x10cc0594b6b9b0e)) (q (w 0x361c5b58d9f0167 0xc3c4fd87ea96d7 0x365c3fe8a370416 0x82e3ff87ed0fc6) (w 0x209c06880d90389 0x14940c482b3081e 0x13f43ff820b0a4e 0x14c471a87650dae))))))) (q (q (q (q (q (q (w 0x252439f85df036a 0x365c4a7825b0fda 0x17ec41987f481a3 0x1d4406885fd0fd6) (w 0x27bc30a863b1292 0x1e5c3de8d9716c6 0xa3c0b780ca81a3 0x1d9439a830f0b4a)) (q (w 0xacc0a5840e8197 0x39c427889290a4a 0x3a8c3b286d709fa 0x32c61b861512fe) (w 0x37d4751811d0236 0x253c2ef853101a2 0x18542bf873f12fe 0x1eca065cd971292))) (q (q (w 0x28fc47187d914e2 0x32e0658d8281a3 0x32a06cc9b50f55 0x38b2059cd9f0166) (w 0xb454a40cb8236 0x15fe03c87a68417 0x13c42b481e10a31 0xb410587f683c3)) (q (w 0x26d606a8b388417 0x1faa4fdc0770ff9 0x1faa538c7ff16b2 0x26466cb87ff1322) (w 0x24ac52581e11291 0x7862bc8aa50e46 0x35a2525cad103f1 0x23725acc1f504e6)))) (q (q (q (w 0x2c842324c319066 0x327c58e4c3789da 0x319665e887c98ab 0x1d865fb80b10ec2) (w 0x10cc65e80d90f29 0x20cc47340d98b7e 0x31de24a8bf698db 0x31da63dc0b115a5)) (q (w 0x232c17787cf0162 0x2a9264bc8db10fa 0x12543e34c9f8c6e 0x22a426c4ca990fe) (w 0x2c46c58b9f0c6e 0xec463d85da9957 0x1f844758d1f111e 0x32b61f1848498f7))) (q (q (w 0x26123b0cc550ec1 0x332c3d680d50bde 0x31566cb88cd0fee 0x1eaa65ac0d51a79) (w 0x32ee3fa878502b6 0x23644018c230fbd 0x56c3b74cc18f72 0x12543de87951987)) (q (w 0x2dac65d8cc117ee 0x365c4c286391b0e 0x207c611868496d7 0x7cc5e28e8b0f36) (w 0x18e413a827316d6 0x2fda611cd97130a 0x331647c88f7148e 0xe1c44d84950f95))))) (q (q (q (q (w 0x1a8453d8457139e 0x13ac6cb89490ea2 0x33266cb8bf7090e 0x1f844758dfb1009) (w 0x35246c18cc911b6 0x2d8c4f781f90306 0x308c13a81df198a 0x207a611c02d1b2e)) (q (w 0x34bc74586af1bf6 0x27bc61181f307da 0xfb61398d9716c6 0x19ba611c36d09b1) (w 0xfb45b5827703be 0x1efc18687cc8cdf 0x11d404d802b05ce 0x5143e08495160e))) (q (q (w 0x302a015cd6f0762 0x239c44c88210a7a 0x13a423283d50056 0x121c6548609036a) (w 0x16fc1ca8e350bbe 0x30dc06c876117ee 0x1cfc13c8c950442 0x1d9436b89490ea2)) (q (w 0x1e6a015cb6313de 0x9dc5ea8c3f196a 0xae3b286d70056 0x31ec04dc2770815) (w 0xae6cb8c970056 0xac4748ebb1981 0x261431c866f03e6 0xb462a83ed1b2e)))) (q (q (q (w 0x8040d684308057 0x18242488b071ad2 0x16fc5fb812904ee 0x23d446e8cc51102) (w 0x209446688f70fee 0x1d4439f889d11f2 0x2f340fc40d99292 0x19be1f681ad83be)) (q (w 0x12542748b1b0f95 0x26ea3e5cbf7090e 0x1f2c44d8bf7090e 0x13aa3e5c279030a) (w 0x20a445082011846 0x370c58384870922 0x2fd40c3812917ee 0x5cc13b8bd5187e))) (q (q (w 0x365c4a487230f96 0x22d46e18c7a8403 0x7cc64b82011216 0xfb401580d90cde) (w 0x231a100c02d1b2e 0x2a3422e84571012 0x7e43c882631a92 0x246c45989071496)) (q (w 0xa741b9831c8cdf 0x136410686830d4e 0x11cc1d580a30b06 0x121c1108bd30c1a) (w 0x370c4dd86af0fbe 0x72448b866f03e6 0x4a41fd8b070396 0x200c446891b11d2)))))) (q (q (q (q (q (w 0x20d448288d9123e 0x80445889071166 0xb411a81df01b2 0x1d44391802b07da) (w 0x365c5b189ef1292 0x28e59d87968057 0x36640081550fb9 0x1aba100c2730815)) (q (w 0x17fc015420d84e6 0xdce13b8d68863b 0x1fdc47a85bf1841 0x365c01688f9119a) (w 0x6b618e81ac8757 0x4e429e82890949 0x39640068013002e 0x10c4400428984f2))) (q (q (w 0xfb63f987e30fda 0x37bc45e81550949 0x1e643e1443181aa 0x141429e84310f46) (w 0x235a218ce090682 0x10c440e889509b2 0xa24110827707da 0x177c15783d5036a)) (q (w 0x2e1c1b6842508ca 0xd0427584e915fa 0x2fdc30484870a0a 0x1cfc39185bf0ec2) (w 0x1d9436b89490ea2 0xb46cb89850c72 0xc741d5802b08d2 0x2ce2144c1ad03e6)))) (q (q (q (w 0x26c3f042af82aa 0x223c40280d5055e 0x7cc14488db0f76 0xc744c28639035a) (w 0x2b4435742899b2e 0xdb436c826304ee 0xabc3ef84ab09d6 0x223448d843301aa)) (q (w 0x1ee446c891f1006 0xac016828911ee 0xc744c286391292 0x17ec47942899b2e) (w 0x23d42df86090af2 0x365c4a48751005a 0x7e47408ce48757 0x15e42fd8d5287db))) (q (q (w 0x4dc2424431933a 0x9dc4dd896f052e 0x13a422b8431030a 0x1a84304848709d6) (w 0x13b209bc7510b7e 0x12a46518431965e 0x4da252c9bb094e 0x77c1d583ed03e6)) (q (w 0x365c18e89490056 0x12941f641378512 0x4dc47c890b116a 0xa24015802d03be) (w 0x22cc25281ac826f 0xa2409b890711ee 0x1f4a015c02b005a 0x261431c82af06e6))))) (q (q (q (q (w 0x2d643d6888101aa 0x4de0fa88cd0fee 0x2f543de81610165 0xac0fa87970ee2) (w 0x28c0aa8cc2835b 0x13aa059c0b30513 0xeae255831d99be 0xeac61f8d3d0d5d)) (q (w 0xbbc13b879b01aa 0x7dc0fa81ad0166 0x4dc0fb8d870056 0xac3b286d7005a) (w 0x55c59c40b39b2e 0x1f4c0678639026f 0x220413b8249130a 0x1fdc5ac87871ad2))) (q (q (w 0xc720d6c1f703ea 0x102c18ecbf7090e 0xfb66cb82730d5e 0x1366274845718b1) (w 0x1fbc4018bf7090e 0x365c18e45058ff6 0x1e4409b87de863b 0x924067831d111a)) (q (w 0x261431c81f704f2 0x6b428281f507da 0x365c01580b3005a 0xc2c2ba8d52826f) (w 0xfec23a85630382 0xec40948577061e 0x2ef45e58e8b0c12 0xbbc1d586af17ea)))) (q (q (q (w 0x1d44282813704ee 0xfb45b189ef1292 0x7d4059802d035a 0x7dc6c38d970056) (w 0x2bb461b402b8056 0x9cc10c8d688167 0x20cc2fd88dc826f 0xff20d6c8810fa6)) (q (w 0x6b413b88430a9e 0x27bc03a81cb11e6 0x2d8c30a87510d36 0x4dc44080b11292) (w 0x4de015802d11ee 0x334400680130b1d 0x17641398219030e 0x6f442141ad9482))) (q (q (w 0x5c68742198302 0xc7613c8cd5001a 0x33ac65182c71635 0x1145208ebd0032) (w 0x17b422a89b70bd6 0x8c45088b93034a 0x4dc0fc831d0452 0x8640d68a4103be)) (q (w 0x2a8c2f540458056 0x44209bc2290462 0x11409b88430a8e 0x77c01581ad0432) (w 0x11605984ec8057 0x2642059c5791549 0x92c0fd875500ee 0xac2fc81f3036e)))))))) (q (q (q (q (q (q (q (w 0x2ad42338750858f 0x222413b85f71952 0xeae01585f917ea 0x32ac1b683571ab1) (w 0x11cc305830b0b92 0x17dc4728495023e 0x354c11082770fb6 0x1d40b68a730396)) (q (w 0x2d8c30a875113de 0xb1c1d580b11292 0xb1e01581df0bf2 0x222c73f80b111a1) (w 0xb1e01585f9058e 0xb1a1d5cdef1129 0x2ff2163c02b0bea 0x55c5a943ed823e))) (q (q (w 0x33c43f8d970fd6 0x9dc12687c70bee 0x7dc5fa877b042a 0xac16381f50bf2) (w 0x18341d98c4488cf 0x1ec03985db1852 0x1f6c2fb88e5092a 0x23546a9878d04ee)) (q (w 0x1d40b681cb0392 0x2d8c30a875113de 0x7dc058802b1292 0xac16381f50bea) (w 0x10cc3da402b88ce 0x47c471407391aa 0x24e44a142c78fb2 0x13c452b4467954a)))) (q (q (q (w 0x235c46a88d30af2 0x2c2a282c70711b2 0x24643c984bf070a 0x12fe47c88db123a) (w 0x119e2bc85bf08cd 0x23dc47a88f311e2 0x1dec3a188808a9f 0x158e058888b110e)) (q (w 0x23dc47a895311e1 0x21f421688808b07 0x19be05885630b1f 0x1a0e46b84330f6d) (w 0x1eca353c0b3064d 0x23a23a1c8d30866 0x119a3aac5bf1982 0x223444588870866))) (q (q (w 0x119e44487a110fa 0x1da4552873d12cd 0x2cc3a147618162 0x2002039c76100e6) (w 0x235c3db8af51626 0x1c8c3a8863900e6 0x119c0588949130a 0x1d860588e2680e7)) (q (w 0x1cfc36981451865 0x35d421985bf1286 0x21f4446888b110e 0x1d523d1c88f0f42) (w 0x259c4c286390bf6 0x234c2fd80d08eab 0x3463aa89110ffa 0x27bc4ee85fb18d9))))) (q (q (q (q (w 0x1f7462086570d36 0x1e3c3db8af51002 0x2c4068891b11ae 0x1f2e35087b881a3) (w 0x121c3e584331d71 0x1d442cb836d09ce 0x2c429989490e46 0x1d0c34187cb884a)) (q (w 0x1972068c7a301a2 0x1eec40287e10236 0x213433a465d91b6 0x35a43428bbd0f36) (w 0x1f1a341cccb04e6 0x222c440877b1276 0x220240ec0b1111a 0x23d43d687d31826))) (q (q (w 0x19d444e882511ee 0x1a0e6658683103a 0x236c48f85fb18f5 0x24dc4a18d7c909b) (w 0x15e421986090eae 0x207c5de8e590f36 0x1ce03982731aa6 0x3541008761111d)) (q (w 0x236c3f087bb100a 0x10fc605407380e6 0x2c4068865c887f 0x34603985fd0f46) (w 0x197650b827313d9 0x379a3b0c1ef142d 0x316c3068609092a 0x10b45cb47a38c12)))) (q (q (q (w 0x102c5de83270eae 0x278472c8d69162a 0x8e40f582730bfa 0x36ac65048d184c2) (w 0x17f40d08a2509fa 0x236c13a88d091b7 0x153a468c02b0472 0x153e66586831ad6)) (q (w 0x1f843dd8163097d 0x153e2a788f91d3e 0x20742c18d6b0ce9 0x7b40f5854f109a) (w 0x1424503454f9996 0x2cda2c1c1eb17a2 0x1fdc3e988810c72 0x19be3378675130a))) (q (q (w 0x2f5c3c38e850fed 0x23e474f84be8ceb 0x19ba25fc6750cde 0x33c25f884d0cea) (w 0x160c2a782790492 0x10b44b344bf83da 0x102c5de83270162 0x9dc0b98bf51ad2)) (q (w 0x12fc0f585831b9a 0x12fe015823911a2 0x2efa2a7c9dd0d41 0x19be015865d03e6) (w 0x354c2bc8c111549 0x7ac72c83270bfa 0x2ef446d868384e6 0x9cc33781eb0402)))))) (q (q (q (q (q (w 0x246c24386a08cdf 0x1f2e21287cb09d2 0x28c0ad81610f79 0x1d443b486f300e6) (w 0x119c05889490e46 0x18dc53b86a080e7 0x250c3a0874713ba 0x221c65e85bf0a66)) (q (w 0x2c443e888d1116 0x1f640aa87fc88cf 0x34405180d90eaa 0x119c0f581ed00e6) (w 0x19bc0158a170b06 0x32f475c4073897e 0x109427484870f96 0x119c039874316ce))) (q (q (w 0x19bc50b8583097e 0x58406840738056 0x1cc3f087bb0f26 0x160c0f681eb097e) (w 0x1ce015866f142e 0x102c5de80b11a71 0x2fd4193879b1cb2 0x7ac039827705de)) (q (w 0xac3378a170b06 0xae42518a5e80e7 0x1a841d683b50582 0x1b4c4ee840d081e) (w 0x1244a1873f0e82 0x203c3e388110b7e 0x2234445888310ee 0x117414d40d190fa)))) (q (q (q (w 0x2ee427584ed06ce 0x1cfc36c8a8d06da 0x259c4a48c570e46 0x55c5a842b98a66) (w 0x1e3c4008af50583 0x34405882b90fba 0x13b4659811481a3 0x28fc05882c08573)) (q (w 0x1f643c588870ffa 0x3bc15c842501a2 0x8bc12480cf01d6 0x7b40f58279030a) (w 0x1abc0588dda81a3 0x5cc5fa8327177a 0x7ac25f80d104ee 0xac3378a170b06))) (q (q (w 0x55c71340d180e6 0x9243f080cf100a 0x102c3c980b104ee 0x1cc07f80d116da) (w 0x134411a81eb03da 0xac3378a17097e 0x7d40f7865c80e7 0x1ce015807301a3)) (q (w 0x1c8c39f892f1749 0x209447a87870f5a 0x291c58f8949113a 0x285c0f685630bee) (w 0xac03985f91996 0x3be5f3880081d7 0x18941b485d1195d 0xacc37d85bb19d2))))) (q (q (q (q (w 0x17d400880ad10f6 0x3ec50e89ff0bee 0x92c1268189033e 0x35d465e82150a66) (w 0x21e45fa88870f42 0x2c4442887d1116 0xc245218d208493 0x146c1b683850566)) (q (w 0x239a160c5330b2e 0xbbe47a874d0bee 0x2c444781eb0491 0xac03985f9142e) (w 0x1cc2fc8a170b06 0x3a7c58f42498056 0x332c12480eb11f2 0xc9c2998bba81d7))) (q (q (w 0x7ac0f682771ad2 0x23aa184c9490e46 0xc2447c874d0bee 0x17e450b85f501d6) (w 0x332c12480730056 0x332c124807305de 0x24bc2bc859281d7 0xbbe4a4872311e6)) (q (w 0x263c3c981f30135 0xbbc74783090f76 0x2524378802b142e 0x1cc2fc85f51996) (w 0x1e3a177c0eb0492 0x1edc47a816703da 0x17e450b80eb05de 0x347a075c02b00e6)))) (q (q (q (w 0x354a0b3c60d0bee 0xbbe0f582770d4e 0x2524391802b142e 0x119e0f5809a8613) (w 0x7f20b9c1eb02e5 0x17dc05683cd1602 0x8c410a824d0b76 0x17e42fa86fb04f2)) (q (w 0x1eda075c0eb00e6 0x92418440d981b2 0x285c2fa80eb08ce 0x5cc01580730bf2) (w 0xac2fc8a1701d6 0xa9c04740eb80e6 0x16ec2fb83cd1602 0x854117844f180a))) (q (q (w 0x23e0f681eb0462 0x2fd46c5863705dd 0x23c72c840b04f2 0x160c37d80eb03d6) (w 0xac2fc8a170bea 0x17e43b0408f80e6 0xae039808f0056 0x23e4479892f03c1)) (q (w 0x1ce47b88f511e2 0x7ec4958be30495 0x26746f9408f8e46 0xdb4646896681d7) (w 0x14cc55285970e7a 0x1c8c139876901d6 0x3ae6cb89490ea2 0x3ac10081f31b0d))))))) (q (q (q (q (q (q (w 0x164a039c02d00e6 0x14cc2bc85bf1822 0x2164428885710a6 0x1f4a039c07310aa) (w 0x17f403940eb82aa 0x327c3ac40738bf2 0x8045de868283c3 0x1ce039827303d6)) (q (w 0xc9c6a980b31cb1 0x35043fe41fd83d6 0x17e403942499002 0x33540db811080e7) (w 0x4440c085b88223 0x396434e81fc85df 0x2a920fec1eb17ea 0x14cc2bc8a5b011e))) (q (q (w 0x222444385bf09e2 0x23e058888d1116 0xb9c184c6b90585 0x1e4038883f0a32) (w 0x1e3c44584f112c6 0x246c4568915121e 0x128e5a887650e12 0x393c1b68daf0d81)) (q (w 0x2a9454685970af2 0x36425144bf8a66 0x33c12484bf1062 0x213c0c486f30c02) (w 0x28443b48bc1049a 0x1d44384822904ee 0x23c4a487650e46 0xbbc0f683f703fa)))) (q (q (q (w 0xc6a124c02b00e6 0x18ac30086bf08d2 0xdf40e381cf0a6e 0x1c8c38e85930ace) (w 0x2e7c6ce82211b72 0x36cc0588d8b0af2 0x2464205879309e2 0x242448e8913111e)) (q (w 0x7b4124891f1072 0x92603982ef03d6 0x1da427f84bf0de5 0x2d8c391875114ce) (w 0x7f4047844f1292 0x67c50581fb03da 0x924079824f0c02 0x23e039802b05de))) (q (q (w 0x282c04782290815 0xac17781eb0492 0x7f450c408f80e6 0x30b443d424980e6) (w 0x32a408e897708e6 0xacc13b887f0f8e 0x1c8c370892b0a36 0x6242bc8533154a)) (q (w 0x8542fb824b1076 0x2c4444808f0492 0x2f64567424980e6 0x165c1b684ed09d6) (w 0xb447988ab11fe 0xbbc0c086f685df 0x252439185330166 0x33c5f387fe85df))))) (q (q (q (q (w 0x1bcc12688e50f6a 0x7b410a85f71c8e 0xa4059888903fa 0x25244bf872305de) (w 0x1cc01582490c2a 0x72c03a4249811e 0x33c5f387fc80eb 0x1e2c12688e30f66)) (q (w 0x7b410a85f71c8e 0x2c403a8029064e 0x2434058861512fe 0x1cc0158249110e) (w 0x1d450b4249811e 0x1edc06780ee85df 0x391c3c7824d11ce 0x7f40f682150bee))) (q (q (w 0x25fc48a82ef1116 0x92444580b10c2a 0x3be04780730056 0x2c430a846705dd) (w 0x25243a88167111e 0x24642bc888f0162 0x1cc04780ef123a 0xe1439c8b04811f)) (q (w 0x17ec43f81ed0ef6 0x3be299802d142e 0x2af452980f5006d 0xdb443d83670646) (w 0x59e4428597151a 0x250c1d7825d087d 0x1b8449b8bd31ce6 0x21dc0b387230e4e)))) (q (q (q (w 0x221c29985bf101e 0x59e2fd887f1116 0x8840b381e10c0d 0x221c44581eb17ea) (w 0x17ec4408ca90b7e 0x7b40aa877b01de 0x8a45058b930f42 0x1fac75b81b704f2)) (q (w 0x223444588870f8e 0x3be039808f0056 0x59e47b8c310fa5 0x323a0f0c3a509d9) (w 0xa1c1948167159e 0x15d414a803702fe 0x1d444f787a30aee 0x18544a48b630c76))) (q (q (w 0x79c2fd81850162 0x213c5c98bc103da 0x6dc13c82291416 0x13ec047802b1d6e) (w 0x23c2fa80ef00e6 0x59e0fd882e81df 0xb020bfc1811bbd 0x2584243804709d2)) (q (w 0xaa43c482fb0c6e 0xc5c2128d8b17ee 0x35f42ab80b112ce 0x6245fa86af177a) (w 0x9dc08881ed03d6 0xac03980ef1d6e 0x44613b8110808f 0x3bc023807302e6)))))) (q (q (q (q (q (w 0x1aea023c08f0bea 0x185431d808f0bf6 0x2d8c4f789490ea2 0x11c039888f0162) (w 0x3bc233811081df 0x23c2fa804700e6 0x1b7c0dc82f2808f 0x291a039cc190cc6)) (q (w 0x23cc08d8bfd0bee 0x23e3e988810fee 0xfb2077c11b04d1 0x1ffc3de87f5092a) (w 0x7cc10541118fd6 0x7820b9c02d1ad2 0x14ac167841715ee 0x60c0ce81bd1a62))) (q (q (w 0x2ef43a941e183f2 0x5cc0f081f31aa6 0x13f403982731b2e 0x5ce01580470bfa) (w 0x8e432e81f303c1 0x23d44ce81e083cf 0x79c016817304e6 0x11c2fe84fd00e6)) (q (w 0x1d46f841738056 0x1ee40aa87de80eb 0x38a403a861483c3 0x285c27e807314e2) (w 0xde01b8ac083cf 0x200c3de8c770fe9 0x1f3441988b883fb 0x18ec3a889ef010a)))) (q (q (q (w 0x78430a894916c6 0xdc0fe8e291c56 0x213c06781e70bf6 0x6941148d031416) (w 0x286475b82790312 0x11c0158173142e 0x328c5678a78806f 0x20020b9c39b13ce)) (q (w 0xab463741118222 0x23d20f3cb871b7a 0xb4c0f3408f811e 0x195c49f88c283cf) (w 0x7f608d88bd010a 0x38bc0fe81551c19 0x25642bc87dc83fb 0x1f1c3ed80750e3e))) (q (q (w 0x23c0f3811103fa 0x3a0412685f7019e 0x17d413c82151c8e 0x1d62fc8a17005a) (w 0x160c023802b006e 0x23e13a8037808e 0x2f2c18e80731d55 0x2b445ea8ad104ee)) (q (w 0x285c01b80470056 0xd741254111811e 0x67602381f9033a 0x9dc687827d0495) (w 0x23b41a880f701ea 0x384a0fec1f30a22 0x7cc5ea81fd04ee 0x23c50b8111033a))))) (q (q (q (q (w 0x160c01b80470056 0x21442c4037808e 0x13f403988051192 0x2162088c5fd011f) (w 0x29a0cec0371b0e 0x79c63540a7889a 0x11c01688f9100a 0x67404d80370056)) (q (w 0x444568808f0bf6 0xdc42c80470056 0x26c015804700ea 0x21646c2879303e6) (w 0xde0238583006e 0x245a023c425162d 0x1d63ef888d1cf2 0xdc0fa8b111725))) (q (q (w 0x337c4fa8a7a811f 0x4461698b7c8137 0x2204662863307f5 0x22043fb87d30236) (w 0x1a820ceca17005a 0x5345fb41e7892a 0x1a142ff8e8b092a 0x7f60fa82730d5e)) (q (w 0x26a0cec14d0339 0x7f40ce809b83ee 0x67601b802b011e 0x67413b809b1ad1) (w 0xdc04781f5005a 0x118401b408f8056 0x534014808f100a 0x17dc46e408f806e)))) (q (q (q (w 0x23cc0e583fb023e 0x285c01688810fa6 0x72c6b783fa833b 0x7f63f587ff0fea) (w 0x24cc716814b0e41 0x185431c863b1afe 0x7dc0fe8289130a 0x53450b819d014e)) (q (w 0xdc2fc85f50bee 0xfea015c02b011e 0x3a2a053c1cb0252 0x354c5ea80a70bee) (w 0x7d4015827717ea 0x23c2fa85f9142e 0xae01b81ef006e 0xde149829506d5))) (q (q (w 0x1dc2047cc2b1725 0xa2405187bd02c2 0x29e2c7888e8147 0x1db20cec0790ef5) (w 0x2d020fec79700f2 0x356c3fa420b8312 0x2a1c37942499ade 0x86c427425d8a66)) (q (w 0x21ec5b088b88437 0x2c7c0238470850f 0x2d4406789850dd2 0xa2640b89e8808f) (w 0xaa60b781710b51 0xab63f88b230ffd 0xd82160c96906d1 0x131c3f842ef92d2))))))))) (q (q (q (q (q (q (q (q (w 0xed473142f38ffe 0xc761cb8dae85f7 0xade00485ff056d 0xca6031844b1895) (w 0x18a0cfc19f056d 0x133446a42b79562 0xc8456a43518ffe 0x274451c859e86bb)) (q (w 0x9fc4eb437d941a 0x3c6e38ad506fa 0x18c4e8819f141a 0x17ec27e81b10bee) (w 0x9fe2ff89d10bee 0xac42548cb100d5 0x10846cc83bf05a2 0x112c194841f016e))) (q (q (w 0x18c007827f01ee 0x22e213fc9bd016f 0xb466b887f5099e 0x3dc225842105aa) (w 0x2de03180b704fe 0x275c1c982cd0795 0x2f41a8427f80c6 0x20043fe88030bf6)) (q (w 0x141205ec0b7145e 0x21f40e585fb0c1e 0x283413f80bd099a 0xd4450480b7145e) (w 0x6c42fb89d10bf6 0x27442fd85f709fa 0xffc05a40bd833e 0x17fc05e40b587f2)))) (q (q (q (w 0x15e41e18746817b 0x240c5da85331286 0x2b3c48588fb11fe 0x2b8a0d8c42500c6) (w 0x2dc00781b1070e 0xb5421080630bee 0x22fa05bc0bd01ee 0x313a0d8c7fb099e)) (q (w 0x2b3c5c18421077e 0x230213fc00f00c6 0x18a166c7fd099e 0x312450d832999e6) (w 0x2dc0d8827f0952 0x2de05e80f700c6 0xdf640084cf1189 0x18c05e839314a5))) (q (q (w 0x9fc25483288737 0x2f403181b101ee 0x67c05b839b1436 0xf1c27e852e816f) (w 0x2dc0d283a105b2 0x335c03140b7817a 0x17ec05b40bd801e 0x1ff20cfc9bd016f)) (q (w 0x1dda0d2c8e30992 0x2dc168819f01ee 0x1fec26488e081ef 0x2de05b80f7033f) (w 0x3de35284cf1035 0x9fe35284c91045 0xb6647384c91001 0xf044e7841906d1))))) (q (q (q (q (w 0x2b3a194c01500c6 0x13b400a84171332 0x3d413f819f00c6 0x1cb21cdc2d1016e) (w 0x12c413c43a1842a 0x273c56783a109d2 0x1bec194839b070e 0x540cf85f90bea)) (q (w 0x18c07a82d104fe 0xca62fb89bd016e 0xe1c4e783c11571 0x279c1e083548737) (w 0xd545288ab886ab 0x67c1cd821b04fe 0xca455d89e7016e 0xb442fb89bd00c6))) (q (q (w 0x2934400421b8bee 0x1a92194c7fd1006 0x1ff21aac9af099a 0x20021d0c8d3099a) (w 0x1a1a1d7c8d7099a 0x255c39f840512ea 0x28dc53280b51286 0x28bc26685331006)) (q (w 0xea45c640b586a2 0x1bfc34385df0566 0x1d5c4958975126e 0x14cc278860f0ea2) (w 0xca426488e8876b 0xca616c81a5149a 0xf0e47284c90ffd 0x242c1e3c3b51699)))) (q (q (q (w 0x240c48388ff176a 0x181a1fcc8fb07db 0x183c5da890b076a 0x231a1ffc579120e) (w 0x133c4614405899e 0x1014401443f8ffe 0x113e61e806a880b 0x2a9a1e3c5bf078d)) (q (w 0x132440144618892 0x18dc5bf446791d2 0x250c185874706ce 0x15e43078425149a) (w 0x1c1c46c82b70a66 0xebc1a88a2f016a 0x287c50689d10742 0x18a05ac5fb0436))) (q (q (w 0x3944ab42b7955a 0x2ed42788a4d01cb 0xd821d0c90711fe 0xadc251c293052a) (w 0x10942fd83a1097f 0x2ed42bc8b748743 0x13ee299860f11fe 0x273c4b7829306d5)) (q (w 0x17ec1d0836d09f6 0xe860318443084a 0xe8448588b515c9 0x1ac21d0c0630886) (w 0x12fa282c0150032 0xe844818505139e 0xe860318443016e 0x273c25188fb056d)))))) (q (q (q (q (q (w 0x110c1d088fb1c9a 0x2d410d80b700c6 0xa5c149841a856f 0xb241f682b08743) (w 0x12a425384790836 0xe842fd8063090e 0xadc10d806309d2 0x29a43b443ed816a)) (q (w 0x18c30784e706da 0x12fe48785fb121a 0x23ec25f84a915c1 0xadc1d083ed1226) (w 0xade05a821b00c6 0x16fc2bc83b50c11 0xdf421f8405145a 0x183c05a82b7059a))) (q (q (w 0xff205ac5fb0436 0x273c2f682b78ba6 0x28346e38ad509ce 0x17fc10d8063143e) (w 0xadc5c743b5816a 0x2e446cc83a1139e 0x86c03183b50896 0x17c21dac0b50bfe)) (q (w 0x28344e78ad514ba 0x106a1f6c063143e 0x11f41f6844b0e16 0xed425484a708f2) (w 0x2d410d80b700c6 0xfb61d0844e876b 0x17c42738479178d 0x2a2c1d083ed1a7e)))) (q (q (q (w 0x18c05a83b513a2 0x3d413f40b58436 0x26f405b89990846 0x6413f43b585a2) (w 0x25341e143ed802a 0x26f41d484130d0e 0x2edc1e1444f85a2 0xed4159895709e2)) (q (w 0x177c39f8975089e 0x110c56789cf0b7e 0x26f4031860f084a 0xfb4233819f05a2) (w 0xed60d28533016e 0xb641da84e900c5 0x74a1dac0b50436 0xd9a0e9c06309ca))) (q (q (w 0x74c276444f8132 0x67c0318461076a 0x86c05a89bd05a2 0x165c2a7872483a7) (w 0xed424381d306da 0xb640d2860f0a66 0x74e05a821b08ce 0x11845c782b700d5)) (q (w 0x289c225821b05a2 0x2d44de806303a6 0x26842988842856f 0x17f41e184f10af2) (w 0x106c1b682b3056e 0xfc41f385d31722 0x289c2258b8f00d6 0xb64233846103a6))))) (q (q (q (q (w 0x2d44de81a505a2 0x2d610d80630c1e 0x31ca0e9cd3f0749 0x13ac1b38ac31b76) (w 0x1b245068a1f135a 0x86e4de80630726 0x142c31a42b7816a 0xb2423b43b58796)) (q (w 0x20da1e5c2b11592 0x2e0223bcbf90a16 0xd9a25fc3690592 0x14ae15885058ec6) (w 0x11242a7c3b506cd 0x2d403183930896 0xac22b1c5fb056e 0x11f45fc8ac90a16))) (q (q (w 0x2acc1d084a9094e 0x18c1c985fb0ac6 0x2b3a2b1c2b7016a 0xe4c22584490a76) (w 0x67c15b80b500c6 0x14ee2b180b707da 0x212c25d83f119d5 0xfb45598b330aa2)) (q (w 0x67c0318393016e 0xadc1c984bf0a0a 0x14ec5598563033e 0x9fa282c063016a) (w 0x113c20f80f5175e 0x2acc28285f508c2 0xadc2b1819f0a76 0x2d40318393016e)))) (q (q (q (w 0x142c286859a84ff 0x113e13f89d0856f 0x18a07ac0f5080d 0x2f1c599440789d6) (w 0x12a456785fb08f2 0x3d407b8015080e 0x2d405b81b105a2 0x1416227827f00c6)) (q (w 0x14ee45c8b030f99 0x545798acf1879 0x6c416880f501ee 0xe74227827f016e) (w 0x18c05a85050732 0x18c3898406816b 0x27445068a1f137a 0x2d3c2a240f5816a))) (q (q (w 0xd7614a835c84ff 0x135424181790cc5 0x27d405a417985a6 0x6407b439981ea) (w 0x133c3f540f7802a 0xb3c663444f90f6 0x129c56785058562 0x6c407b84070952)) (q (w 0x3d405a80b700c6 0x393c29d40f58732 0xe6407a82d08a77 0x68466f8a1a81eb) (w 0x3d40318393016a 0xe642cc85268733 0xb4405a85fb09fa 0x17dc07a80630726))))))) (q (q (q (q (q (q (w 0x3d4031839305a2 0x29ec2698a888733 0x110c13f8ca3082e 0x17ec27e84e90896) (w 0x3d405a80630c26 0xb440d889d10732 0xb442fb80b701ee 0x12a425385048a8b)) (q (w 0xb4407b854509ca 0x2dc03189d10362 0x273a282c0f5016a 0x112c5ee83a1077e) (w 0x18c2fd84fd00e6 0x1444476839901ea 0x1ca2a2c505016a 0x15c427e45638bda))) (q (q (w 0xfb45678a330ac6 0x144405b88ed0a8a 0x14141c380b50732 0x2afa2a2c06301ea) (w 0x1e822b1c6130cee 0x25fc43e87eb1626 0x2afc2b1872f0396 0x93c50481890ac7)) (q (w 0x4cc07d8a210146 0x2dc309801100ba 0x14141ca836d016a 0xebc4de80f500c6) (w 0x28222b8c1170732 0x9440c481a10ac6 0x4c405480af0146 0x121408b857106aa)))) (q (q (q (w 0x2cbc13f83e306be 0xdb405b86131406 0x26f41c38395016a 0x287c4e78399075e) (w 0x2834282806301ea 0x21f426687ea8153 0x13f405484e8815f 0x26f42ff85fb06a2)) (q (w 0x2fea054c0630a8a 0x13545ee83a11396 0x139405a851111da 0x272a098c0f500c6) (w 0x4c44de8a1f141a 0x2a428280f500c6 0xe2c22589208153 0x23b4054839900c6))) (q (q (w 0x141405a82d30a22 0x273c5678c068263 0x2dc476813107da 0x14141c380b50a22) (w 0x4fc054806301ea 0x133c43040a98152 0x3da05ac0a90fd2 0x2dbc03140b7801e)) (q (w 0x3d605b81b113a2 0x18dc11f8c1d0b21 0x29b439d87370d22 0x3de309860f04b2) (w 0x274280853d08d5 0x2dcc2d28b4d0b22 0x1a444ba89dd0c6e 0x1d2c39f87410e8e))))) (q (q (q (q (w 0x16fc12c80f70bc6 0x2b3c5168d510666 0x13a4212844b089a 0xfdc0d880630c1e) (w 0x2d410280b713a2 0x3d41be857906da 0x17fc22784fd080e 0x3de2fd843f080a)) (q (w 0x11345168a4f1aa1 0xb3427484250896 0xdb407a837d01ee 0x18c2fd843f080e) (w 0x3e205ac0b513a2 0x273c55c800f0032 0xa5c03183870152 0x242a07ac063139e))) (q (q (w 0x3d447d890309f6 0x112c226844300e6 0xe4c1b6842509fa 0x81420040f580c6) (w 0x200c53288050f2e 0x13345018b2f0fd2 0x53c50f8a0d015e 0x18c203838701ea)) (q (w 0x17ec2ff80b50152 0x218a057c06309d2 0x2d605487e9099a 0x1c1c2df84cd1005) (w 0x3de03b8bc481eb 0x2a43f484c910c9 0x1a4c5418acc8263 0x9642f1874113ba)))) (q (q (q (w 0x113422184491a9e 0x18c3078ab3084a 0x4c40cf82d1137a 0x2bc2338a270b7e) (w 0xb440728328827f 0x69427882d90b7e 0x4fc0398dd308ce 0x289c16889bd00c6)) (q (w 0x39627e80af0786 0x24dc28c805700cd 0x1c8c393892b12ea 0x69429984f10b22) (w 0xe4c16c80730af2 0xf0c27e80e506da 0xb444de80630c1e 0x119c51385bf0262))) (q (q (w 0xc8c5674057815e 0x294c0bc4067852a 0x273414c832f00ce 0xd9a072c06300e6) (w 0x67c4de806300ce 0x13243f5413f85a2 0x4fc273417990fe 0x4fe057805700c6)) (q (w 0x19c56780bd07d9 0xb444de80630886 0x15c1c384e9033e 0x2bc1688063027e) (w 0x15c22584e880af 0x15e05789bd00c6 0x3712033c00f07d9 0x17dc02b40af92f2)))))) (q (q (q (q (q (w 0x110c34982d0817b 0x18c05e89bd033e 0x2e4422482d10a9e 0x4fe05e8063137a) (w 0x33c3488937063d 0x2ca459e871f0e36 0x9fc18584ef0b6a 0x184c30789cd05a6)) (q (w 0x26940d2423f884a 0x4fc16c823f04a3 0x10941e1805705a2 0x289c2268d4f04b2) (w 0x4c44de80631722 0x4fe03184e7017a 0x4fc1c38acf09d1 0x19c0cf82d100c6))) (q (q (w 0x15c2fa80bd137a 0x2b3c276806280af 0x18c25480b70362 0xa4c50740bd80ae) (w 0x129c2548449159e 0xe841e5413f856e 0x129c25482b7027e 0x3e44f3423f80c6)) (q (w 0x2b3c13fc00f0032 0x23fc1ff88fa859b 0xca656f82b0863f 0x112448588b50561) (w 0xcac27e43558896 0xb32195c073139a 0x12a424380a907f2 0x18c226844b00ae)))) (q (q (q (w 0x112c09f832b0bf6 0x2a602b80bd00c6 0xc7a09fc2d315b9 0x17ec19489031b32) (w 0x121c11f83a1027e 0x2f405484a70952 0x2a62fb806300ae 0xac417a84e5198d)) (q (w 0x15c25384a9016e 0x2de05481b100c6 0x23b42fd83ff1aa5 0x6140c189031b32) (w 0x139424383a11396 0x15c05b80630726 0xeba054c5f70152 0x277430385790436))) (q (q (w 0x9641a885e30e82 0x2cbc17b8d4d161a 0x2d4243860f084a 0x283415889d11396) (w 0x18c02b84a70952 0x2aba05ac0a9143e 0x274450f8057141a 0x3d405a80630152)) (q (w 0x11f429c40b58152 0x17c42a68c910aaa 0xac405a8a2f15aa 0x15c50684a70952) (w 0x2a403189d1143e 0x27d425f40a98bee 0x26f402b80630726 0x2d6054819f05a2))))) (q (q (q (q (w 0xb6403983c70349 0x121c1e184fd016a 0x26f41688467144e 0x2b3205bc0a900ae) (w 0x2f61a2834d139a 0xe4c05e8b210561 0x15c0cf8067137a 0x2f605482d100c6)) (q (w 0x9b40698d6f0fe9 0x964348863b0482 0x11344a18d4d0e96 0x15c0318613084a) (w 0x13b40548131137a 0x32940bc81c1040a 0xd141a684b30bfa 0x18c02b85bf0262))) (q (q (w 0x3d605482d9034a 0x3d41588b2100c5 0x289c0cf806701ca 0xb4423080b7017a) (w 0x2a42338063137a 0x35346a482b881cb 0x4c402b806304b2 0x252c5b940f58152)) (q (w 0x14cc0bc80f50bc2 0x2f7406781a50bfa 0x2b5c1f283f3158e 0xe1c2728395139e) (w 0x2dc05e82d901ca 0x18c30784610b7e 0x67c16889bd00ae 0x119c51380670262)))) (q (q (q (w 0x96412840b78152 0x113414d8d4d139a 0x289c09882d1084a 0x2d416c83c3137a) (w 0x2a40318057033e 0x26f44fb806309da 0x2fb205ac0a905a2 0x16440fd872f01ea)) (q (w 0x69437d85330b76 0xfc40678bdd0af2 0x2b5c16c83c107e6 0xe541c689cf0736) (w 0xdb41c384e50726 0x184c30783c3016a 0x67c168805700c6 0x2dc51380670262))) (q (q (w 0x2da05ac0a9137a 0x13b205ac0b50bea 0x26f403180b50896 0xfc42f640b78152) (w 0x112c05b89cf017b 0xb440cf8067016a 0x18c02b80a9137a 0x6000803880af)) (q (w 0x2d0201cc4330f4d 0x216a031c0091596 0x2ea2033c86f0e42 0x6dc29340a98a8e) (w 0x16ea05acd5d0a8e 0x2e3a05bc3e507e2 0xcc41b540e587e2 0x4c617a841a81eb)))))))) (q (q (q (q (q (q (w 0x4fe48188af0561 0x25220bcc29117fd 0xa24263419f80ae 0x21fc43d8889034b) (w 0x17a42d6841a8363 0x131a10dc2ff05ea 0xedc472423f95a6 0x9b60fb8e2c84a3)) (q (w 0xa262bc86191801 0xb3632b869b04d5 0x1ffc3de82891001 0xa2602b87f50fe2) (w 0xb46263861715a5 0xb6630b86191239 0x1d8218fc0570056 0x13b4194c5f919be))) (q (q (w 0x7b450b432b80ae 0xd4602b834d810a 0x14ec1afc6191189 0x195c4ee835106fb) (w 0xe2e02b828908c6 0x1e9c3d585791801 0xa240aa80d90f6a 0x2d9c1be439980ae)) (q (w 0xd441bec05705b2 0x17d414485f917e2 0x13b457b832b074a 0xcae6338c931316) (w 0x21fc3e3811d0361 0x15c19441b18fd6 0x1f440d287da8653 0x18646ad83990f9a)))) (q (q (q (w 0xe941c580d90512 0x6c419580f30652 0x106c20f82b3019e 0x2bdc633836d07ca) (w 0x17d42438c9309da 0x4a416840f38bf2 0x1fec6cc88ff1216 0x13b457988e1117e)) (q (w 0x3cc25885f5090e 0x69602b85f917e2 0x238445f8d6111fd 0x2d8403c87848363) (w 0x34c3d842d180ae 0xab43fa432990d6 0x15c1688286855b 0x15c0948470850f))) (q (q (w 0x23ac3ae88e285a3 0xab416888e511ce 0x16d429289850dd2 0x86c20d82d90752) (w 0x2fc42fa82ff05ea 0xab602b836d0bf2 0x23fc30c8129047d 0x4fc47088bf0ff6)) (q (w 0x121c27682ad108a 0x3cc25984b10bea 0x15c0d285f917e2 0x22144dc8844834b) (w 0x106c1d48b22847f 0x222c30c84ed05ea 0x21ec4448845047e 0x2fc40d2888510fe))))) (q (q (q (q (w 0x3cc2fc85f5090e 0x2cac37182d0834b 0x1fec03c8788847f 0x13b457983a3117e) (w 0x86c18f42ad8962 0x366418f421b874a 0x12c4276821b1946 0x3cc15681a50966)) (q (w 0x1b8463089e881e7 0x69602b83130d8a 0x1fda023c129008d 0x86e75987ad1af2) (w 0xab666e88151ad1 0x2d0a17ac1f504ee 0xcae0fb80b103de 0xd4602b81a51765))) (q (q (w 0xb421c5cc7d11cd 0x1bc420f86e10752 0x186c04984df019e 0x186c023409380ae) (w 0x2c445d87f11172 0xd343c3404780ae 0xebe02b87f700f2 0xdd460d834d1001)) (q (w 0xe2c02b848706a2 0x15c30d80b1090e 0x24541ba8092869b 0xebc1a687ff11ca) (w 0x17e42fa8487008e 0xfe01f8a14808f 0x1e9c3c082771aaa 0x22ec3f8815d02be)))) (q (q (q (w 0xd362bc8bf28127 0x15c05885131001 0xdd40d2834c86a3 0x186c1898351034b) (w 0xe2c64088e68717 0xe2e02b861b0162 0x1e3413b803f1aa5 0x1ffc0ae815f0f6a)) (q (w 0x11c04983af0716 0x12dc2fc85f5090e 0x2fd201fc0f30656 0x3cc25b827703ea) (w 0x222a023c5f9007e 0x222430d8047034a 0xfc440887f10f6 0x17e42fa848701e6))) (q (q (w 0x11e02b8ad2807f 0xc4c02b811f12c9 0xb6405880468127 0x2c45af88e681e7) (w 0x2ad20d2c05705b2 0x2c45af438b8ea2 0x2a221dbc0570c32 0x7d40f7855b0136)) (q (w 0x112c22482b71666 0x2c401f85f509ca 0x1fdc0fb8e368137 0x69204dc09b1176) (w 0xa246ad80f3098e 0x21bc0698b6081e7 0x23943da82d9063e 0x2c41be80f30ffe)))))) (w 0xc7c19441a580ae 0x69442287fb0362 0x121c225844d0892 0x34b))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3122240455364105195389350213347628507411390471),(3,14794586003383372562438),(6,125356406538375),(9,125356406538379),(11,125356406538387),(13,657604719695413264),(20,95663820357678),(21,136351723815006),(22,824229107063308335),(27,1695939),(28,7600743172038122463310),(29,102266796662930),(31,73450397984372782437875906),(32,936859233680498828),(34,9150598488137800474776),(35,23287824446),(37,247617326743437667335059791901),(43,95),(49,8634049122225565851783),(50,386577386038278509654456906192164514570246),(51,94909310753744476157894682),(53,75264561576132710451806408),(54,66498447057536491931697290),(57,74962330121229603585056975),(58,777499493317219479498038566943),(71,126456119574702),(72,125356406538407),(73,32342160285471893740666909),(76,1026942225236975816),(77,4929222287587486748823265309622331),(81,85772108693537),(82,13651113095330338922551),(83,9150593984536695742522),(84,616566985868164853188513087682),(87,963870386016411671),(88,516155),(89,1657391190910001255),(90,9187564043226314096814),(91,1094498969097773234),(92,1491007),(93,2028404386284037923462673126735878),(94,136904030486741),(98,873796744135131270),(101,6862837339606898417691),(102,136905439813848),(104,16174006318),(107,282281160255261575416230772770),(108,1080949682677350433),(114,1121520017106198741),(117,8264843959342521901081),(119,1414162721943052317),(121,41210936227059100904407910892062761019),(122,8634058125027982229642),(123,98967321174033),(136,1085494518890553551),(151,1825580289944514897476308764278790),(152,972895731106586825),(155,136905372393653),(159,1080980472493310064),(160,14832279698),(162,12618090910408166268950),(166,1974335),(167,117660227911766),(168,12987052816778924777545),(179,1414228695392411677),(185,8412728725739240865937),(186,125356406562984),(187,873798942822842502),(188,32040297801453765893636102),(189,14905419600110310195234),(190,873791246241448070),(191,1089973376687399081),(195,13087703208),(197,247607957310063223079140941863),(199,4722848419710780194863),(202,316947410474810426097557692478),(203,10847144907794660253702),(205,1044962122311000233),(206,837748700830187551),(207,27717009470),(210,326709956727067029927576067273110204145696),(211,8523413684433464967302),(212,1035923583082487942),(213,128106460790951),(214,16711639223),(217,1026940026482221263),(226,2170465435547780508135207559380998),(230,113643749955256794804297784),(232,163425616307353245215308726278),(233,9187559527530716823696),(234,1058448728514551943),(235,1089995916138823819),(236,102266259726474),(237,128655344099466),(240,8928926776787827171359),(243,1711434386572533789),(254,83572548034584),(256,136351992578168),(260,8634058125027915120778),(261,1053944579131260967),(262,133053457694834),(263,11289920815357093109778),(268,16712089769),(269,123155504037921),(270,837769598330101906),(271,1089973376486105234),(277,1040456872678252694),(283,2068998919981883390543564107759622),(284,131956429144110),(287,27808651527885493341773846),(292,119857236893723),(296,14020606488587319083098),(302,7464521016090145384820855465107553),(305,9150675058121249792105),(306,1612416766616059942),(307,172627285393450),(308,172627285393434),(309,172627285327898),(310,1085469768670371871),(317,837769598330011711),(318,125356406628520),(319,118210587705496),(323,36225641522074530447049402923450884118),(333,1026942225639629000),(334,14794739153262386675778),(340,203417369329699),(342,8892339548811856838689),(343,86441664356061265778647062),(347,16175112400),(348,68010047103451593574580358),(351,127007553347719),(352,8892357580805170053314),(353,12027664488512367419398),(354,12027736546106405347334),(355,8486484144393913065499),(358,157783878352922),(360,12765561280206010277919),(364,16644964481),(365,8523413693231168536710),(366,4908912642396202648349303235002568),(367,9150639029324163661929),(375,72846193301955953345216706),(377,104580717400684026562592794),(378,1085490666035871777),(380,125356406595752),(381,19109680895795185690677187267669344262),(388,15052930516600733884422),(390,2028466290842674116885172300431366),(391,38689906390261073732845630),(392,127006881923177),(395,15302295727),(396,12765628834200420605963),(397,12175256455500821782538),(398,1085487920612253835),(399,16644964535),(403,126455918223462),(405,16174923835),(408,1053962173263995018),(410,316949224232528776009641082936),(412,1117005966950203423),(415,75264524628598617919791298),(421,8744783628215627874498),(422,1855553422805000272),(423,108207753172555520635887714),(424,72540272047814362035470395),(426,8302012232500166361208),(430,75264044999738604926918859),(431,131955220815950),(434,132506252288153),(441,123156577886304),(446,614090803668783618575452192830),(453,226506979500124),(455,9187505493131415617730),(456,1026940026280861894),(460,39881586497198853242198137237171085341),(461,601707776166416069465973735574),(464,14497276099),(467,13577380165530571071591),(469,1540348726613663766),(471,123157785346127),(474,74962293200719307437859016),(475,62129588371515),(476,12470404365078758055954),(477,12470512451469814947858),(478,12470512453668838203410),(482,1094498417932353582),(486,981902380739747986),(487,1089988771796639890),(488,4169446102999400841278),(489,1089990970954113170),(506,38386042693122816755359914631568482326),(509,576512433309696026),(510,75264561576132708438302900),(513,8117553796212875042955),(517,136351522816120),(526,118761685803158),(536,8412728721890614984857),(544,2434136767347830231678982132613144),(556,16174522398),(561,708167594684214036332414230550),(571,74962293200719307437867208),(573,15906717917),(577,7969961822627082592394),(588,123314123386407213708361757),(590,21269615559050744215693932671453626399),(593,13960339651),(594,8412728727937257513105),(598,1121523862846480534),(599,8412710713539151020189),(603,123160135155868),(604,16712007861),(606,63778184716350),(608,11437373169657520209951),(609,117658281451606),(610,34760233285634986286137366),(611,12765628834750780792858),(613,284758551638698843234070356047),(617,127005875363990),(620,8892357587952868016281),(625,873794544776331398),(633,194620672491619),(634,194621209362531),(635,194621209395299),(636,134706416484532),(638,16242262243),(639,916150591401302634678472015922),(651,13355929156955920621615),(655,119853277749278),(661,5050884559977190477120289860288706),(662,1044943976342011934),(672,916177787583101432530488442964),(673,13282196222757367775272),(676,1085496168560591049),(677,1544798451580682290),(683,1117024664621465768),(684,1080992019110232232),(685,1117020816129196200),(686,1117024664621220008),(688,1080972771884539985),(690,7708172342584394498539041732255770),(703,927825088202604561),(709,1080992019110232231),(729,13577348635934461796369),(736,129206509478033),(737,549957784193497929607120731413282958934050),(746,136355079839911),(747,136355885252788),(749,104575551798932480008347677),(750,114861530243555302168166457),(759,1062225701984066208323351543830),(761,1013428126947156118),(778,237503102304318),(785,14351864145614343323654),(786,1035945575932575878),(787,14499438098204019736582),(788,14647012050793696149510),(790,14942159955973048975366),(791,15089733908562725388294),(792,123617129618052973334986786),(794,1085496168627699915),(795,3481969),(796,3514655),(797,3547451),(798,1666466566462398514),(803,3449113),(804,3514649),(805,3547417),(806,927827288299659292),(808,9187564041576979857602),(809,3547421),(810,3383583),(812,2547999),(813,136905573982361),(814,95668786675758),(817,1040455773166624934),(818,297135834677144667480610062360),(819,1414189110826254383),(820,3187015),(821,69823804979453883109982342),(825,133052651946000),(826,123155772473377),(830,3481903),(831,3547439),(832,3186995),(834,98967322066972),(836,1630414672786972770),(837,3449143),(840,3547447),(841,8523422702080295076047),(844,75264044999739703767351453),(845,3416379),(847,1414193508872806426),(848,208915330392156),(849,8265123232005697019962),(850,80273610948638),(852,119310837670039),(853,14942313105852063088706),(854,337599989490859269897237404605286579896376),(855,133052987932786),(856,1080944184179867760),(857,15052993570294320398402),(858,702641815480746012),(862,1121523315976560841),(864,1053922586415644778),(867,8486466158589753491590),(869,3514703),(870,3187027),(874,111829918476942290041921591),(875,3449175),(876,15200662114420969373776),(877,3514711),(881,2842911),(883,120410684907718),(884,3514715),(886,136904768675993),(887,10551929453568162258970),(890,684626864463159320),(892,3984933620767533563933),(893,15705358563),(898,16309338339),(900,3449191),(902,2596373760651725951946609912168479),(903,1876088),(904,125355601141899),(907,13355924648408021327914),(908,3416427),(910,3481963),(916,1914100217960792144),(917,38689094629935189986885658),(920,8855446083207043825808),(921,287236849347363233480283865126),(922,3449203),(930,3209999204295301636121),(934,436899197540089888),(935,4722762847470307696671),(941,1878064824006098994),(943,12618009843415447429145),(946,230906032537662),(947,233105055793214),(949,13577312604388663763017),(954,100949254004974105169363023),(955,1026938926433222791),(973,98967322034200),(992,12618090910408166268998),(993,299615645683329272013247643682),(1010,38690090808160015501213752),(1011,927841582420713503),(1027,596757225045801650684908077250),(1028,71032804631083553853604034),(1030,819735405792378934),(1032,837749804301860922),(1039,117659825143894),(1041,981864992377716826),(1043,4722789855322632962086),(1045,136905506881717),(1047,1414180314733232157),(1049,7708172398800219968447085843800093),(1053,516126),(1055,123615100291544634567647238),(1057,136905439903924),(1058,8412728729037172129949),(1059,9187505493131415535773),(1060,1121528813870399686),(1061,68917073725758914401157277),(1103,11437499272096421175334),(1105,14020102019999655944243),(1142,125908511481958),(1169,1026942225639678146),(1170,13893189713),(1171,13893189833),(1172,1035907085977903135),(1174,2941231),(1176,8634085150470546735193),(1177,47524322875161557932398246693529968662),(1178,1121528813870399654),(1182,8264979067335235330075),(1184,8412692696941886718105),(1186,8486484160886587252763),(1187,14020579421902531690520),(1191,38690090862203211029659704),(1192,12987016787981905813536),(1194,38689205319405182097276960),(1197,1819518574713471015),(1198,1080943081916342302),(1199,1044962121573064870),(1200,3481959),(1201,316947410622438425180156444710),(1203,36574286196931022201487422),(1204,8892357580805304344770),(1205,74962256293719262832951494),(1206,128107534688406),(1208,8412692695292820635842),(1209,113813212455110),(1211,12765628834200219279389),(1213,8412670175645416308881),(1214,68916594069877852527411339),(1215,3547423),(1216,11142297325370740170794),(1217,13893156945),(1218,235304079048766),(1219,38689094494807957900247062),(1220,6937391252185562137352696987500616),(1222,38689906381258822280511550),(1225,1008885487811289135),(1226,123708951281809),(1227,134702658117778),(1229,208915330334773),(1230,12080783472),(1231,4908912639373555927299068930474130),(1233,13651113095330339184727),(1235,8929305058264664907793),(1236,1085497268139466959),(1237,1085496168560730313),(1238,132506252411087),(1240,8486511180284925698087),(1241,3514721),(1242,708130115437997659825648148505),(1243,136904298651801),(1244,132506252411081),(1245,8412728728487013326993),(1247,16242204859),(1248,2892123),(1249,2842939),(1250,2580767),(1251,3121499),(1252,1008886590141939808),(1253,68917073748282960456048834),(1254,1040449725382910154),(1255,8412728724089973891266),(1257,2810167),(1258,10588710352276196474902),(1259,132506252337354),(1260,9150593984536427307062),(1261,13825851536),(1262,3416445),(1263,16712106153),(1264,117653516009518),(1265,14315123807345938333762),(1266,12550848575),(1267,14430003350),(1268,12322906976431257542726),(1269,2176963526167573512214),(1271,3416411),(1272,2842967),(1273,34760011924706101771681818),(1275,118211460325577),(1276,16644833409),(1277,126450682683409),(1278,2941271),(1280,12765561280205473407007),(1281,75264044999737504878420162),(1282,131951596937240),(1287,68917073707744516361486534),(1288,12282405030),(1289,208922041385076),(1290,121510531637384),(1291,102266259095598),(1292,12483674175),(1297,8929260079443331440723),(1298,15503745190),(1300,13208413754460270542886),(1301,86441664338046867269173273),(1304,68917073748281311054282909),(1306,1053905541636317214),(1307,1089999759597133854),(1309,8265123215508995563547),(1310,11437373169657520111647),(1311,1035930179346415643),(1312,2040037),(1314,8412728724089839599810),(1315,123159933321309),(1316,1080987070167130256),(1321,118211460325511),(1322,8486484158686758821927),(1324,1053963823470960778),(1327,2028448957264014187361744988487686),(1328,1080943082922958895),(1329,13872496542762679066649),(1330,136347294523422),(1331,3416435),(1333,114363102060679),(1334,1666398390298755122),(1335,1035947225669755014),(1337,9150639005139001606187),(1338,12987052816778052313120),(1341,13825605679),(1342,3121467),(1343,1711431637323751453),(1344,129206509420683),(1346,129207314800838),(1350,13577380161131920351249),(1351,123151745409071),(1352,13651108582383788974135),(1353,11744968734),(1354,1008885487811026975),(1355,123154966773807),(1356,12617969311018801094687),(1357,15368577071),(1358,4722884448507799199770),(1359,109411771653779054783848495),(1360,981868288160776225),(1361,1121528814004265138),(1362,1657391190910009447),(1363,8929206035155875651785),(1364,282280555275775397087943393298),(1365,1914089222441812010),(1369,1085491220020134095),(1370,208914793455708),(1371,127007553347785),(1372,68917073721256414755258518),(1373,1013428127551529110),(1375,202317723689040),(1376,127008023109834),(1378,8412710712439907877058),(1382,74962293209726508034818248),(1383,8412728726839155589314),(1386,9187505493132019597506),(1387,68916926151810173283926151),(1388,8412728729038447247554),(1389,113643749955257344492765209),(1395,927843788289327131),(1396,16711876713),(1397,16711876777),(1399,100067638911030),(1400,1085491219147604166),(1401,8892357587952331268290),(1403,15101264077),(1404,1117016417008984216),(1405,13208990287230585815078),(1406,15101296841),(1407,927841588460568607),(1410,12987016787981838319633),(1411,576512433309761562),(1412,4722789853673566847002),(1413,194071386480720),(1415,819750799357165599),(1420,127005875388591),(1421,123709823754385),(1422,4464630031477811691576),(1423,38689205319407381657403424),(1424,15101239504),(1425,38689574245281106435366974),(1426,436899197137535038),(1427,1035927981598785670),(1428,1630365194696540234),(1429,10551947470165694996502),(1430,32039412254177977467813894),(1431,8412728726838417309849),(1432,1013428677374501069),(1433,8892384613399460028624),(1434,1558298803491651610),(1436,86441664356061815668711446),(1439,109413152407687),(1440,1053944579131490442),(1441,113261375782974),(1442,316941969902793790644325449754),(1443,14942159963120948469778),(1444,616566986015765833424005963970),(1445,262466865186225991416331452422),(1448,38689094494794762149904406),(1450,119861331779735),(1451,9187568551774012211367),(1453,126455515504774),(1454,4169401060405654708286),(1456,316941063171404971189557518358),(1457,228707009282110),(1458,38689205319405180889071645),(1460,4722888959806357078078),(1463,8892357587952868188354),(1464,93693780387187691532574747),(1465,11437499272096421175318),(1467,125356406595719),(1468,16711876725),(1469,316949223531480426020239458329),(1473,118761685926023),(1474,8412589094907325833362),(1475,123709823770769),(1476,15975159621249294188566),(1477,69521204589670402503540930),(1480,1121520017039089872),(1482,100066833702966),(1484,123709555384477),(1485,130307229155533),(1486,102816552386614),(1487,508965588073840702),(1488,136904701575337),(1489,1121523315976364201),(1491,1040450275608486038),(1493,1040455772629491847),(1494,1121530463808970968),(1496,13892198475),(1498,136355684065397),(1499,129206576603341),(1502,1117025760575815797),(1505,38689205319407381120532512),(1506,12080971806),(1508,1657439570428305512),(1509,15235186856),(1511,69823878752919380542677186),(1513,1558295504352436253),(1514,11275575326),(1517,7969961829223346929810),(1518,1040450275608510671),(1519,173181672259676),(1520,1121528814205984976),(1522,282270278373146871828672757766),(1524,190769227251738),(1525,10537279518),(1527,12214329375),(1530,102266662355002),(1531,544998783139414078),(1534,4169446096399981994010),(1537,100617059385479),(1540,1053965465691201632),(1542,123708816728209),(1543,132506252443855),(1546,12507189738243388162054),(1547,13872496542763753201720),(1548,1044962122311327951),(1549,1080977169931051089),(1551,1000289707918863523600560095266),(1554,10536337424),(1555,927843787483856943),(1558,13893156939),(1559,1040455223410811085),(1562,83569393541150),(1563,9150598488137800417432),(1564,1089990971021205705),(1565,193138595101796551330933850118),(1567,119858043002970),(1569,136903694917813),(1571,119857237205085),(1574,262473514573395310948597170186),(1576,1089984367642452046),(1577,1049457471775776918),(1579,1089950282781990928),(1580,8892357587952868163778),(1582,684626313499500568),(1583,972895728354664583),(1585,8929206035155875692742),(1586,9150548933144977547322),(1587,1013429777423040668),(1588,8486321992267675230262),(1592,136905372786904),(1594,1121530463741853863),(1596,118761684885527),(1599,127005338452103),(1601,8560329705972183711912),(1602,16711065689),(1603,114363102224523),(1604,13087703215),(1605,9187505488733838868674),(1608,136905372664009),(1609,121510666248348),(1610,123709689503900),(1612,102816551747638),(1613,12550225950),(1614,128650444644382),(1616,1044962120163614886),(1617,8412728724089973784721),(1618,1062978720112394410),(1619,13208386729564038815782),(1622,8117553800061904306330),(1624,72846193360509896266252482),(1627,1044888445837303838),(1628,14697709598),(1629,981868291314892833),(1630,9150422813659485626426),(1631,9150548930945954291766),(1638,1080981022584717456),(1639,1026919682362630278),(1640,98968060362872),(1641,134702456807590),(1643,8412728724089839632578),(1644,134706416476340),(1646,16174710814),(1647,132506252353583),(1648,15771516958),(1649,12550856870),(1653,9187577552375861838018),(1655,68916926156309924821926082),(1656,132503366434870),(1658,100067236249654),(1659,68917073743778261719703746),(1660,8412728725739174199490),(1661,900812294585450633),(1662,972877035851686024),(1664,108202698242195238399959087),(1668,9187577558970112794791),(1669,8929151952371149840465),(1670,8486466158037581258886),(1672,9187577558970112794774),(1674,132506252443793),(1676,1711429987989151773),(1678,136905574195431),(1680,8265069165717538734161),(1681,1089990967061004381),(1683,1116992770998689846),(1684,113643749955257346237980728),(1689,15771058206),(1690,117570471175457090184601610),(1693,16307929118),(1695,16711819465),(1697,16308322334),(1698,7651278878),(1700,123709555024025),(1705,128654941421674),(1706,113261778632782),(1707,8486430115490425069607),(1709,981870484633411611),(1711,837748700830187567),(1713,1089984369185931311),(1714,963853886832238615),(1715,8633913996085943459883),(1716,123157383282784),(1719,85768014356507),(1721,6862891406993494630427),(1723,963870386016215063),(1726,126455918166118),(1727,128652524994607),(1728,119856431841327),(1732,1094495120404390089),(1733,233104049160251),(1735,93694038682141518159069203),(1737,1292583126337576989),(1738,1008859098928046103),(1740,16711983320),(1741,13355951674954057474095),(1742,4169446097500835921937),(1743,117657408553007),(1744,117659422294102),(1745,14942313113000029519938),(1747,15052993577442286829634),(1748,222109000056931),(1750,68917073730263064254103705),(1752,117570471193471488694116358),(1753,227057741840443),(1754,136905574064281),(1756,4169446099700865785898),(1758,123709555335313),(1759,68917073725759463754014865),(1760,8412728726287990104209),(1761,8412728714190879137937),(1763,123709756661965),(1766,117659489509462),(1767,8744783633163631526082),(1772,576512433309761578),(1774,123709756670109),(1776,9187505493132220924098),(1777,75264524628598619060584605),(1780,100059182391313),(1782,262473514573408822846990909467),(1784,1053955569616281631),(1785,131951059927087),(1786,702640709861367836),(1787,9187527987483609186358),(1788,1089984369185931295),(1789,12765664862997775114269),(1793,131956428775520),(1794,83568185696280),(1795,113261911916591),(1799,133048558018607),(1800,1089950282311655455),(1802,316946805790553200696800821280),(1804,131948912173103),(1806,125356607963304),(1808,981863890114289680),(1812,113262180384815),(1813,4178636939199688023613009341702166),(1815,927843781712404511),(1816,8043708243427744768027),(1818,1693423836756484184),(1820,136128068440738034159215693611858126782470),(1821,15571148995),(1822,316941969976580760890507526170),(1825,6863008500583537827867),(1826,127006680727726),(1832,16711876789),(1835,1121513415740956822),(1836,131953476305008),(1837,111829881506892948957519927),(1838,1053962166686457949),(1839,122407096840672632358789126),(1840,136905507012789),(1842,6862891410292029530143),(1843,108203104088588605979025455),(1844,131955220676655),(1845,128656685744175),(1846,708167596529302768272017711126),(1847,1035907085978165295),(1849,7626800101776549144912080545464376),(1854,6862837367096501084191),(1856,131953543463056),(1861,119858848399450),(1863,85772108308513),(1866,9150566947541339070491),(1869,98967321968656),(1871,1116978477548707933),(1874,1080949679992873053),(1883,133053390708902),(1885,133052182536306),(1896,1094475326778835064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577395 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6940d8c3af1175 0xfc2fc85f50136 0x21140fb80a28137 0x13942268449056e) (w 0xa260fb82f4834b 0x1f6a0d2c1a5096e 0xdf416c80f30732 0xedc47f40f38162)) (q (w 0x3cc2598845027e 0x121c225844d0892 0x26c0d281b107d6 0x26e01f85f90bea) (w 0x3ce02b861b163d 0x6960588425090e 0x1e0413b81f31aa9 0x12dc3f881a502be))) (q (q (w 0xc4c1a841a589a2 0x2c2c26d41b191ce 0x6c602b81b106ea 0x121c0d88b5d1229) (w 0x186c0d280b1084a 0xfc2fa809b0656 0x26e0f6877a807f 0x1fac7148079142e)) (q (w 0x15c2fc803f10f6 0x69612c83f4807f 0x1ab2015c0570055 0x203412c81a508ee) (w 0x113430b87a50056 0x33c05884e50896 0x21e425a8355084a 0x6415083a113ce)))) (q (q (q (w 0xa7c14982a3002a 0x17e401f8299001e 0x12d201fc0570bea 0x2eb20d2c2a5054e) (w 0x270c13541b18b9e 0x13b2150c12905a2 0x271c26342a3873e 0x15c6d942f5956a)) (q (w 0xcae64e88008653 0x23d21a8c0571785 0x15e454f43559812 0x9dc0f58bca86fb) (w 0xebe1898b288733 0x14240c1850b1905 0x15c4ea8152876f 0xf1e0ab801a8787))) (q (q (w 0x1e9a1e5cc27142d 0x1de21f6c7cd02aa 0xf2a1fac78b0322 0x10d455443cb80ae) (w 0xf941f58b8a87f3 0x100630d8e0287ff 0x10163d0815d0fd5 0xa2203c0570ec9)) (q (w 0x1caa21fc0571c32 0x2d54126444f80ae 0x2e2c1ff82dc88c3 0x314446442dd807e) (w 0x79c53e882e87ff 0x54e02b815288cf 0x1372235c05709c1 0x15c239447d80ae))))) (q (q (q (q (w 0x11c602b847088e7 0x137a237c05708dd 0x15c26d44a780ae 0x103e02b840e8963) (w 0x1032208c0570821 0x15c23a440d80ae 0x12de02b8b1c88eb 0x261a25fc0571671)) (q (w 0x15c5bd44c980ae 0x133e02b894e899b 0x2d8a26ac0570c29 0x15c4c244db80ae) (w 0x137e02b876689bb 0x2d42270c0571611 0x15c41944fb80ae 0x144e02b86f88a0b))) (q (q (w 0x2622014c0570051 0x15c4aa452580ae 0x14ee02b85da8a73 0x258a1e8c05707a1) (w 0x15c187454580ae 0x153602b8966861f 0x2da22a7c0571455 0x15c50b455580ae)) (q (w 0x15c602b8bf68ac7 0x36722bac057160d 0x15c6c5457780ae 0x163e02b8db88b07) (w 0x63a2b2c0570ac9 0x15c5cf418f80ae 0x167e02b8dd88b23 0x12722d6c057104d)))) (q (q (q (w 0x15c71e449d80ae 0xfee02b83fa8b73 0xb22e8c0571539 0x15c19a402d80ae) (w 0x176e02b898c866b 0x24ca231c05708c5 0x15c15745e180ae 0x178e02b89b4855f)) (q (w 0x1972068c05701a1 0x15c3f2460780ae 0x184e02b8e2a8c1f 0xeaa30ac05716c9) (w 0x15c70a43ab80ae 0x15e02b8b608c57 0x215a023c04712ed 0x1e44319c80300ee))) (q (q (w 0x241c67789ac8cbb 0xe4c27583931166 0x19de22d8c908cdf 0x8c4357466f8cde) (w 0x1a1e56c82dc8d07 0x7dc0f78d6310ad 0x784401466f8cde 0x1a762a985f083c3)) (q (w 0x1fa2353c6db081d 0xd72057cd77015e 0xd761c98367056e 0x3b44230c4610b75) (w 0x17dc2ec85eb0aa6 0x17ac2cc84ea8aa7 0x212414980a88d5b 0x151c31a83668153)))))) (q (q (q (q (q (w 0xf1407b801a8d73 0x7bc00680170026 0x143c22d81f703ea 0x19bc27486ad0b9e) (w 0xd9c0048a5881ef 0x17d459943c58d8e 0x21401445518aa2 0x3dc1ce85508d5b)) (q (w 0x319a1cec66f1b32 0x9f40c380b7108a 0xe7434e8d991796 0x17dc33780f71056) (w 0x18445a1427d8cde 0xa6c1b381f703de 0x9f4272845b056e 0x2143f740f781ee))) (q (q (w 0x27bc238427d9126 0x3404432439d8cae 0x35ca2a8c8e31196 0x20ba32bc1531656) (w 0x1312337c6eb0c76 0x186472c44c5946e 0x1afe6fc88028d77 0x50a362c3211399)) (q (w 0x10ec359406980d2 0x273a363c83f086e 0x334c2f640e581ca 0x2144ca88c68d93) (w 0x129c1a085948da7 0xd061bd86f10e46 0xdee1b7848b094d 0x1b7e1ec80a114bd)))) (q (q (q (w 0x2561ef809514bd 0xf7e13b81f30d5d 0x57c0ac87df0f22 0x1b4c42b46e19006) (w 0x1f0c2ca46d383da 0x133c3078723044a 0x20d4458819f0992 0x21cc48f891b0c3a)) (q (w 0x246c30e802b17de 0xdb465183d5123e 0x30346e08ad5084a 0x241c45986e111ee) (w 0x30dc17b86d28de7 0xac43982590de6 0x247c0fb891b0c3a 0x2b3c46c8ad501aa))) (q (q (w 0x241c60688031b82 0x1ee437088f71166 0x1e440ad88028da7 0x2232369c7b90da6) (w 0x782379c0b113ca 0xd9c6b141e18da6 0xa6c0fb81ef10ae 0xd9448384ed09d6)) (q (w 0x1b4e0f086e111ee 0x21143ef81571005 0x2bcc3c8845709d2 0x241c1b286d30746) (w 0x78437088f71166 0x1bde0cf87508da7 0x1be627583871ac5 0x231c6de85c1165d))))) (q (q (q (q (w 0x135431d8075010a 0x7cc42b820d050a 0x55c3c886730c32 0x78445989070fbe) (w 0x23dc40186d31236 0x12cc37c40758dc2 0x35240f58b2f10ae 0x1d46e182770d5e)) (q (w 0x1b8447b88b3120e 0x1174151407583c2 0x1b4e0e584e083c3 0xdaa370c9b70055) (w 0x68429742098412 0x1bfe2df8ada8df3 0x11d2383c3b1089d 0x1b8c23a470b8762))) (q (q (w 0x76c0048d0c8dc7 0x14644fe840c83b7 0x131a389c19101b6 0x814399471b8dd2) (w 0x38ea38fc6110322 0x81412247218a8e 0x1c9e1d088968e4b 0x1cae00a80190035)) (q (w 0x1042396c3b108e1 0x28ec27d472f8762 0x195c43f473386a2 0x67c391446388c6) (w 0x1b6c20846578b2e 0x1bde37b86088e6f 0x38e239cc75b09b5 0x124c24884750632)))) (q (q (q (w 0x2c8c15e82b513de 0xc66189870d09b6 0x124e2838501061d 0x1cee0b681710ad9) (w 0x1c34249828b0631 0x136c38c873b0762 0xd6c20843198626 0x4742a7435b88ea)) (q (w 0x233437087a88927 0x1f3c0a7815902aa 0x130c3f988d70c32 0x207a261c27303ee) (w 0x3682261c4c303e6 0x1fca2a7c4c31b9a 0x1e0c2a787cf02ae 0x211426c44c38986))) (q (q (w 0x123423e454f86ca 0x1cee139881e8dc3 0x1bda39ec71d09bd 0x1cea37bc5790c32) (w 0x1cee6d0814f03e6 0xd9c1b48321179d 0xe14253474192f6 0x1cec0ef89e08e87)) (q (w 0x13720a7c14f04c2 0x96426746cb8d96 0x1cee2468350899f 0x11d23a3c6171009) (w 0x2b6427447538626 0x2c44f2885a8eab 0x109c21586b28eaf 0x1d6e36587748eb3))))))) (q (q (q (q (q (q (w 0x1d7630d849f06a1 0xaec353c6a709b9 0x1d8e2df85548ec3 0xd9c1b482f70535) (w 0x22bc42382d885ef 0x8445c247659206 0x22bc481824b042e 0x6641398e588423)) (q (w 0x8c468442118422 0xc7c3b3c3fd042f 0xbdc6de42118422 0x1cf639e856c8ed3) (w 0x1f1a3bac2f709d5 0x1e063de87d11402 0x1e0e47381291115 0x13823d1cb8909a9))) (q (q (w 0x9643c944e1840a 0x364c24947a98eda 0x1f2e4e280ee8927 0x15623e7c61909b9) (w 0x8ac46c47e58606 0x205648380cf01ce 0x185c48d80f7123d 0x1dd44d648178c32)) (q (w 0x206e141883a8eeb 0x15a40ec3291119 0x2b1240fc0b101a6 0xc16086810f060a) (w 0x3ea230c5f708c1 0x164207dc44b1b6a 0x152c206482586ea 0x209e0168a968a97)))) (q (q (q (w 0x20ce4228c0d1bc1 0x17b2397c2bb0e5d 0x147c3fb40fb81f6 0x306c69088f4906f) (w 0x15e05880569073 0x21262ec870f1c39 0x1272251c4a31125 0xaac07a449d891a)) (q (w 0x21361858b2881eb 0x103a390c721115d 0x9cc6aa484f81b6 0x6e40d0860690a3) (w 0x9cc015884316ae 0x53414286110bf2 0x6e6137824b1076 0x92c0558a111709))) (q (q (w 0x2864058888510f2 0x53410b426f8372 0x2fd450c86110056 0x2864058826f0332) (w 0x2e210bc0b90372 0x16bc1fe41b98372 0x3444269824d045a 0x2e40dc8a190056)) (q (w 0x536308814d042e 0x3adc01581a10ecd 0x34242e783168373 0x7ac0dc8ed10496) (w 0x6e60158a410bb2 0x333a10bc97306d5 0xcc0158a41036e 0x16be08d84fa84df))))) (q (q (q (q (w 0x148c1b4836d0cad 0x195e01584b90a62 0x1d9e1ca8769170d 0x6a4740865711ea) (w 0xac520826f0302 0x6a60198029005a 0x3ada137c1f3199d 0x92c2ec81f31da2)) (q (w 0x12fa3b4c02b0caf 0xd44b847cb8f96 0x17b407d8455001e 0x2ac5208827132e) (w 0x6a43b4802b0496 0x6dc66840fb8052 0x37d43de41a98bb2 0x93c11481a88ed3))) (q (q (w 0x3ee07d802b049a 0x6a61ca8b21141d 0x17640f9822919a1 0xa407d8a7a904f) (w 0x1c1a421c14d0372 0x121c25488b91c62 0x112c58d88c7116e 0x17b4675852108c2)) (q (w 0x355413b82310972 0x195c0f98827011e 0x224c43d88bb1086 0x6e4014802d01f6) (w 0x3ee0a6802b1482 0x116c25c85230351 0x7b46de826f011e 0x92c12680331482)))) (q (q (q (w 0x209c07d835f0802 0x1d920d4c0fb05b2 0xd7c30c88af139e 0x1004575827908aa) (w 0xb640c1818101f6 0xb6407d41b981f6 0x6842e7821084df 0x33c3e542119a12)) (q (w 0x1d96125824f03f6 0x20043b282111d01 0x1e3c13b87dd02c2 0x100472c89b70f6e) (w 0x6e40d480fb1116 0x85c158416184de 0x92c181858a8353 0x6e610a882b1cc2))) (q (q (w 0x3ee07d861902c1 0x17641258a1119a1 0x84630b840a82c3 0x154a0b0c1611422) (w 0x265c2f6821f0b6e 0x93c508802b0156 0x58607d81610496 0x12b468e8599133d)) (q (w 0x91c1098215045a 0xd9c2b786348427 0x174c4b48be1043f 0x23c55187211a3a) (w 0x23e520858d0426 0x23e0478a410121 0x84e1c982b70ee9 0xda42ea821f0b35)))))) (q (q (q (q (q (w 0x23c01589f90726 0x3ec0fa80fb02c2 0x58630b88c8811f 0x4dc6aa421f8056) (w 0x23c07d821f03ea 0xc7a047c0fb03de 0x23a07dc08f035a 0x185c100421f835a)) (q (w 0x23c015820183ea 0x1ffa047c21f01f6 0x11f207dc801157e 0xe3455b421f885a) (w 0x9be0aa85e2848f 0x1d0a18fc2811301 0x186c370440b8c42 0x120e1d08482895b))) (q (q (w 0x1bfa049c4950125 0x18841a045538c2e 0x15be0d686568683 0x2b322c5c2b71665) (w 0xe845c54599856e 0xa1614285e08b6f 0x176a1e1c2830785 0x186c30a45d38c32)) (q (w 0xb761d082dc8bab 0xbea2edc28f0dbd 0x85423042fb851e 0xd3630c834c842b) (w 0x2230c3a10d0d 0x187c12e40018006 0x97630e83348007 0x18aa19ac6170ec5)))) (q (q (q (w 0x173c10a45e18c42 0x60028000842b 0xb4c00486930905 0xd9a002c66b0cc6) (w 0x1e4a1a5c9270696 0x7dc16c44838c2e 0x178e03d84828b9f 0xb642e7808f01a2)) (q (w 0x3a6c03c8bc48b9f 0xae2e7802a8c2b 0x1f422e7c617111d 0x2124015461f82ae) (w 0x8c4684843e8c57 0x18640d682791422 0x1844015808f0272 0x10fe30c87dc84f3))) (q (q (w 0x9e40db862b04ee 0x1a1e30c8a608caf 0x184404781eb0052 0x18ac01586570ade) (w 0x9e613c843f04ee 0x1ca217dc2fb0819 0x1fcc35384df06b2 0x23c2988279010a)) (q (w 0x1094114824d019e 0x284468486070896 0x18ac11885ed0972 0x6b450c46578056) (w 0x72417d46df8056 0x16b415e82b50db6 0x235c19986a709ba 0x20c4445891b027e))))) (q (q (q (q (w 0x85436f86571202 0x112c22a85210c0e 0x342418180cf084a 0x62412685ed18ea) (w 0x284411482310972 0x6b413c808f0c56 0x1d8473742158056 0x7cc6cf808f084a)) (q (w 0x16c45d181eb0ac6 0x86412581bd0bd6 0x112c0db824f019e 0xac0d6821515d6) (w 0x158c6af80b104f2 0x6b410a81f303d6 0x2d020d6c02b011e 0x856601852f0ae6))) (q (q (w 0x2a3a10cca7b0ac5 0x2a3c0474229805a 0x6b413c8239005a 0x31401a8214849b) (w 0x2c642698ce3144a 0x1f942f540c58342 0xff40bf822d0d92 0x338c125824d018a)) (q (w 0x1c3c5bb417f8056 0x3140bf81b90bb2 0x5da10ac02b049a 0x5fc0dc82151912) (w 0xac125824f0156 0x144a055c24d018a 0x6e431541778af2 0x31405581990056)))) (q (q (q (w 0x8c45ab417f849a 0xac0628c7502fe 0xc5a055c24d0156 0x15bc01540c58462) (w 0x31d40628b5a82ff 0x31600485d90e1e 0x2e1411c802d1325 0x314125856f1422)) (q (w 0xac2ec870f011e 0x4400a81ad04f2 0x264c04740c58156 0x9e411c802d02fe) (w 0x75c297402d835a 0x2e1476886c90d52 0x92c127802d03d6 0x1764387808f06a6))) (q (q (w 0x2ac00880150056 0x8a411c402d818a 0x6b4062802d0342 0x18aa016c08f04f2) (w 0xb401581f5026e 0x3a3c07587ac8057 0x1eac0698864805b 0x2ae0de819a811f)) (q (w 0x1fc445c812910f5 0x3ae0948752818b 0x220209bc25911d5 0x237443387ad103e) (w 0x207c3d3417f8fee 0x2e441b83508333 0x68630d87f68337 0x21ea0d6cd6f07f5)))))))) (q (q (q (q (q (q (q (w 0x1fc445c88610332 0x66e0cd87f68333 0x321a0dcc2770ce9 0x274c20841d78726) (w 0x248c4034215848a 0xac0a7422987d6 0x11ac1b88da6845b 0xb24160423988fa)) (q (w 0x2bc21987608497 0xe7c419424d8fe6 0x2b64275424f908e 0x20ec126427983c2) (w 0x2b3c6df424d8f2e 0x13aa15acc0d19f2 0x17fc57b844b078a 0xb063f482050fd6))) (q (q (w 0x18d41d485e70b75 0x2bc3f98367081a 0x1bec212845f0896 0x159413542fb8bea) (w 0x139c42584871ade 0x1ef21f5c7ef0ff6 0xbec0fd882f108e 0x1a6c4f786db07d6)) (q (w 0x1ffc3f587f50ea2 0x17dc0cf84db09ba 0x200c07b85f50bf2 0xbee3f787fb1076) (w 0x1fcc5db84c50fe9 0x117c225835d015e 0xd762ce87fd084a 0x2cc41ae8bb70581)))) (q (q (q (w 0xb0615282fb054a 0x1fec1608ad51359 0xb0635c802b0fde 0x2a427e85ab0bd5) (w 0x2f8423d84e71722 0x131a054c2c10a8e 0x13743f586e91ade 0x132c40180f70bf2)) (q (w 0x12a43f985310fea 0x116c22582290966 0x1fbc3fd883b15aa 0x121c3fe87f10ffe) (w 0xb0405484eb09da 0x2f741f28a448153 0x3dc3a342c185a6 0x151c1148c7085f7))) (q (q (w 0xfae41d857086bb 0x6b43a889ef0ac9 0xff66b7819f09b6 0x20ec17d85f90fd6) (w 0x211456c87f5090e 0x350c2ce87fb0fde 0x67c3a8860c898b 0x1314400832b0c32)) (q (w 0x1316243883b0bea 0x1ffc1c5c19f0715 0x200430c84871076 0x14ec4e1869e898f) (w 0x119a269cd6f0997 0x14146994467840a 0x1d4440184db13de 0x18ec56c87f5033e))))) (q (q (q (q (w 0x200430c883b09aa 0x1fbc42287bd098a 0x200a263c4c70ff6 0xfae402848707d6) (w 0x1fbc26384c506ba 0x9cc66e44c78ff6 0x1d4455a8c9a8a27 0x20ec4008619033e)) (q (w 0x1d4431d85050fd6 0x1f3c0cf84d50dd2 0x121c41d88010c32 0x21143de8ad90fea) (w 0x148640187fb0fde 0x158e22589ad08c1 0xec426985130fd5 0x1fd424385630fe6))) (q (q (w 0x1fbc42287bd15b2 0xfac40184c70ff6 0xfae290802b0fd2 0x2a605484d38bea) (w 0xe4c3f8875b1a85 0x158c3f980a906da 0x1ff456c87f51076 0x1fec3f782fb098e)) (q (w 0x34ea054c3eb0b3a 0x27bc26982f31ade 0x1fd4243883b09b6 0x1fbc17d884515b2) (w 0xbee1f5859d0ff6 0xe4c5908dcf0b31 0x131c3f787fb05f6 0x13141f540a98152)))) (q (q (q (w 0x1fbc1e386b485f7 0xf1e00780150032 0xec429d89f10821 0x131e30a8d54898b) (w 0x144e08e8d6f0f8d 0x61a290cd5b10fe 0x55c3ed418783e6 0xe740a9456f8f1a)) (q (w 0x15ce22f8c70873b 0xc3a2d5c1cb07f5 0x390c432430f89e6 0x201421987968b63) (w 0x11e02387708bcf 0x1e3c0fa82731d35 0x11e0a680470c32 0xbd401481ef0f1d))) (q (q (w 0x2c4049811f0396 0x11e24a80470ef6 0x1462049c0e11b1d 0x221a070c1b5035e) (w 0x21ba17ac88909e2 0x10b429c45eb98d2 0x18ae0e5831e8c0f 0x9aa31ac2ed0129)) (q (w 0x4a423a465797be 0x26b235ac3b10d53 0x155e2ab855b0606 0x237c48289a3119d) (w 0x13a2280c5070a02 0x245a283c6991406 0x2ce488891f0166 0x156e26e85390bdd)))))) (q (q (q (q (q (w 0x26fa2f7c97b06d1 0x1b6c20646b98bf2 0x11cc1ec83ba8d93 0x13745a586e908ea) (w 0xeee0a686210b72 0x15721ecc1e10ea9 0x170a0dfc307037e 0x15e42c287c30446)) (q (w 0x6d429e8da30c12 0x1efc3ea854d0bbe 0x1cfc24b85bf0f92 0x101c39a819f0ea2) (w 0x18c43e241b58c3a 0x369c30485850056 0x67c3a881b50872 0x18743e487bf0faa))) (q (q (w 0x12dc3f041b58b7e 0x150437b84f2860f 0x1cfc69484070e6a 0x278c38086cd033e) (w 0xc1c21684391b46 0x123424b849b036a 0x16fc30e87c90faa 0x1f820dac7d30fc2)) (q (w 0x6d60da83078ae2 0x1f6c24885fb0fa1 0x1f243df85790f86 0x12dc2ef82530c12) (w 0x1cfc24384e9084a 0x16fc30e819f0ea2 0xc1c0da802b0f8a 0x36b427443078fc2)))) (q (q (q (w 0x2d1c6d4449189d6 0x14f66cd81cb063e 0x24d21e8c3d11001 0x1dda2a0c0911796) (w 0x1576331866b0066 0x6a2098c1310b6d 0x11ba0d4c2d311da 0x11c3b745859382)) (q (w 0x9dc00b40478f0a 0x1c042e2830e8b87 0xc54189862d061a 0x4f40808410861f) (w 0x1bac37286530dae 0x4061d889f308e2 0x13a463383f10bd1 0xc5630d873a827b))) (q (q (w 0x1c46d845e9829a 0x1dd2310c0b102a6 0xf7c68546318726 0xd4c26f86370b2a) (w 0x246c01586f30af2 0x2adc05943df902e 0xdb42758847108a 0x241c1ef88c70b2a)) (q (w 0x18dc2bc855f1166 0x205c01586f309be 0xdb42c840b39236 0x194e25583df89d6) (w 0x1354331c02b0de5 0x1e440f9820c8d9b 0x1b7e401885700ee 0x1b862748b1b15a9))))) (q (q (q (q (w 0x215a17bc2f709d9 0x205c47b46e59c1e 0x1d9c46346f38c36 0x215c483865d1c1e) (w 0x18ac1dd891a8dff 0x1b3c015887303ee 0x24444588835000e 0x1f407380dd102a)) (q (w 0x135427d867f0046 0xac439866300ea 0x1bcc42b8129118e 0x223440186ff11ee) (w 0x200c70888e90dbe 0x200c42b808510ae 0xd9456c84d88777 0x12a419f8ad88dff))) (q (q (w 0x48429e433f8ca2 0x137c27d867d0e3a 0x246c40180d30c32 0x21cc33188b1106a) (w 0x7dc48b80750056 0x215c31987910bf6 0x18ce1dd86df111a 0x17b233ec74f1005)) (q (w 0x10b448f8aeb0d06 0xacc46c867d084a 0xafc47b81a70cd6 0x17ec27e88b304f2) (w 0x18cc3dc86f3120e 0x231c1dd802b10e6 0x2afc48d46338dca 0x18dc319836d072e)))) (q (q (q (w 0x1bcc331891709be 0xeec37288c70bf6 0x18cc18f89108c67 0x245c36681cb0cfe) (w 0x21cc42b86f30bf6 0xeec36f888d0056 0x27423a43bb8cba 0x1374374812309f6)) (q (w 0x18ce1858b34813b 0xeec0f481b70419 0x15c401427184e2 0x2afc48b465d91d2) (w 0x12fc05987de8cd7 0x19ac1ba88f71006 0x16340678075118e 0x137431c85830c6e))) (q (q (w 0x245c3318271111a 0x2a9429f80d68167 0x15ac59481c70b26 0x241441a83670616) (w 0x266c2c1871d0c6e 0x198c0cf87510af2 0x35c1b68abe81af 0x18dc48f89170166)) (q (w 0x2ce138888d0b06 0x197206bc2590485 0x223403a80cf0bf6 0x213a059c0b304e2) (w 0x98c2cb43758866 0xecc06f835a84c7 0x19cc0f789a686b7 0x18410443b38776))))))) (q (q (q (q (q (q (w 0x8843e1465d86d6 0x246c35785970b2a 0x22c441a81ef03d6 0xf740cf87230776) (w 0x186c331853906a2 0x165a335c91f00ea 0xeec0f7891b15d2 0x14e4212819f0e46)) (q (w 0x19ac03a861b0cc6 0x7bc1dd43b38766 0xeec0f58eba8cd7 0x13a416083a48cfb) (w 0x192160cacf19f2 0x191c327853f0002 0x342c203819f0db2 0x198c48288b1106a))) (q (q (w 0x30bc015887304b2 0x113422587b9123e 0xb041998af7084a 0x22cc48381ed0ce6) (w 0x23641dd83b311ee 0x47c64a866b1236 0x23a433e87df1a46 0x1bcc1d988f70bf6)) (q (w 0x30646854001911a 0x1c8c2c9853103da 0x245c40e85910af2 0xeec331800109fa) (w 0x1bcc335891b11b2 0xac439400184e2 0x14fe06684e880cb 0x9dc3ef86f30b5d)))) (q (q (q (w 0x407380750cc6 0x7ac357802b10e6 0x200c138888d0776 0x7bc2c8891a8003) (w 0xdb448b83bb0cc6 0x121c379838a80eb 0x19ac48d89170cc6 0xecc47b807509d6)) (q (w 0xe7c1c686be80eb 0x972138c3b311ee 0x13b43dc842504b2 0x246c1c7891f0862) (w 0x241c15282710cd6 0xecc47b86631166 0x13b2138c0011222 0x1c8c1d988f71792))) (q (q (w 0x14cc12e819f084a 0x448886630c3a 0xa94335891a854b 0x98c4048d0a854b) (w 0x160c087863708ae 0x8bc446861d0166 0x7bc357820d1236 0x9643dc81ed03d6)) (q (w 0x23dc1dd88b3120e 0x9c403a80010766 0x1aba03ac2a50bb2 0x7bc0f585590972) (w 0x247c13880010776 0x12ac274400180ea 0x6000806480eb 0x32640a68425099d))))) (q (q (q (q (w 0x4ec35040658056 0x1e945db8ace8167 0xe9a09dc7a70f62 0x1ed430b819f0e46) (w 0x83622587bb029a 0xd1c10685990f6d 0x273c56784490896 0x110c3d887a50f4e)) (q (w 0x335c3d3420d8f66 0x83422187b10f4a 0x1ec43d384430d26 0x1e943d389cf0276) (w 0x153209dc4430f62 0x1e5a106c5bf029a 0x7b40fe426380f2 0x53409d8e050052))) (q (q (w 0x9c62fb80008277 0x1bda152c0850f39 0x17e400043478b7e 0xe3e0fb8c5c8717) (w 0x1664125c2a70495 0x1e9c559839308f6 0x1e943d8879d071e 0xe3e2fe81ef0276)) (q (w 0x13a21cfc5f50001 0x4ec0cf87511426 0x1e8405887bb0c2e 0xf04098438f871e) (w 0xe9e55984e71962 0x16645cd85f508ed 0xe9c2fb803f0726 0x1eec1c785bf0002)))) (q (q (q (w 0x92c3d887a50276 0x41d385f7007e 0x1e943d8838f0b7e 0xa921c7c7bb0276) (w 0x1e9c2bf876d03e2 0x1ec412542a58f2e 0x1e941c9852b0f4a 0xe9e1c787b1054a)) (q (w 0xe9a05bc705016d 0x4ec1528ab3017a 0x4ec27640bd871e 0x44413187a6854b) (w 0xa941d1876d017a 0x44636589e8817b 0xeba131cd8915b1 0x4ec27442a589e2))) (q (q (w 0x15e419a838a871f 0x17f43da838f090e 0x1eec0a680bd0f6e 0x98e131803e874f) (w 0x1ec427680e5019a 0x13a41d3813b0f4a 0x98c27443a78276 0x4ec3d287b10767)) (q (w 0x74e1a481d28777 0x1eac30c811f0ba1 0xa8c15a8ad90f2a 0xeec000838f03a6) (w 0x1e7c09d87a50f62 0x1edc1d387a10056 0xd2609d84ed017a 0x410286190ae9)))))) (q (q (q (q (q (w 0xac3cf80bd0f6e 0x211c3ca87970236 0xe9c3d087b10f4a 0x1d442fa8946871f) (w 0x121c1c78619033e 0x2f43db813b09ce 0x394274438f829a 0x1e943d88349071e)) (q (w 0xe5416043498276 0x1e943d8838d070e 0x119c3d542c1817a 0x2e643ca84e915b2) (w 0x4ec3d287b1054e 0xe9c3d0802b0f3e 0x7f2153c3490f76 0x1ec400082a71946))) (q (q (w 0xecc16087a70f4a 0x4ec3d287b10582 0x2dc0b3879483fb 0xe344e787ab108a) (w 0x18ec27482631396 0x4ec3d287b109aa 0x18741d387a1029a 0x1edc0fe83490f76)) (q (w 0x119c3ca4167817a 0xe344e588450f56 0xac3cf87a50f62 0xd243dd83a70f42) (w 0x4ec27481670002 0xb061d48a6c854f 0x1e8400082050262 0xe9c0b384070e6a)))) (q (q (q (w 0x1eec30e802b0f3e 0x1edc0fe814d0692 0x13b4153813b017a 0x7bc01440bd8276) (w 0x174423687388263 0x59e2df82050ae2 0x7f6244848b13c5 0x1c7410282030a79)) (q (w 0x135426f818f0cfe 0x1edc06d88708407 0x1eac21988ea854f 0xd2620784110762) (w 0x13ea1c7c00905b5 0x39aa065cdf50196 0x186c479845f135a 0x27ac06d814e874f))) (q (q (w 0x1f6c64a811f0ac6 0x24340c886511bc6 0xe9c47280b50f6a 0x1674102833f09fa) (w 0xac43781df01ee 0x186c47988ff1156 0x185c53943a7922a 0xece0ef8889074e)) (q (w 0xecc0fa82731aa5 0x22021d9c619122a 0xeee1d981cb0c36 0x115e0c281830421) (w 0x112c100c20105b1 0xc0e181858a88db 0x1c4a23bc1f50421 0x162c74585310762))))) (q (q (q (q (w 0x1e6c6be84f10bfe 0x3dc0fa8cf117c2 0x1ec1af44898056 0x32841e244e78f1e) (w 0x18644578ad909ce 0x11b4100845b09ca 0x60c0db81bd03e6 0xecc23d84890d76)) (q (w 0x1394015814f084a 0x9cc236820108be 0xe1c30c813e8403 0x115422d835f09d6) (w 0x4fe35d81f30d0e 0x3a6c03d8c0f1aa9 0x9cc09f81f503ee 0x11dc16c413f8402))) (q (q (w 0x3a6a09fc273027e 0x21440fb827300f6 0x80609f89ad03ea 0x1c9c6cc835d08c1) (w 0x33606682d886bb 0x21c21e2c6190f1d 0x13a2236c02b0c32 0x4fc10085f9019a)) (q (w 0x4fe2ce8600819b 0x1864445833f01ee 0x33443c88850b9e 0x35a2066c3b30396) (w 0x10040fa82730c36 0x22ba066c0cd0776 0x186440042018c32 0xeee2fc84fc8767)))) (q (q (q (w 0x399a23bc61b0f0d 0x2f218fc31f125a 0x7dc23b447b81a6 0x27ea0d0c1a100ee) (w 0x3dc2ce84fd016a 0x11de0ef802b0342 0x167427e80b507ea 0x77c01581a101ee)) (q (w 0x6446f4448983ee 0x2d40fb83f50912 0x68407b859d09fa 0x2182244c1df0056) (w 0xc2c18982b315e2 0xcfc2b6851d10ca 0x217c437886d0bd6 0x139607b802b10d6))) (q (q (w 0x354c1d382731111 0x355438b8e8a874f 0x1c7a273c5ff04e6 0x139c25c8bf50c06) (w 0x14c418582b315e2 0xc7c2b685690a3a 0x19e438c80f709e2 0x18440f2867b0e12)) (q (w 0xc7c23b878a863f 0x1c6438484e5074e 0x12240f286790cf6 0x3dc2ce84fd016a) (w 0x16340ef802b0c22 0x3340fb81a103ea 0x3340fb85e2819b 0x586318816083cb))))))))) (q (q (q (q (q (q (q (q (w 0x684066845703ca 0xa545788892819b 0x35bc17941e58526 0x186447342f38fea) (w 0xac30c82a6863f 0x2143b3835e854f 0x3342008077078a 0xecc06686191206)) (q (w 0x60c35d40cd819a 0x186444543a7830a 0xaec1d8821488ef 0x16da10ac61101b6) (w 0x122614b829f0896 0x6442448215029d 0x229c0f28af1040a 0x21e444d82010002))) (q (q (w 0x17f42fd85f5034e 0xa4c14a885f0f4a 0x77c0158299001e 0x109409e4295819a) (w 0x378c2a8840f0a62 0x1a3c32889610db6 0x85412288e10d1a 0x17ec30881910576)) (q (w 0x36c06685f50002 0x11c209ec02b029e 0x121c3ec82c70cde 0x288c33b8651108a) (w 0x1f3210ac8fb11c6 0x1ba42438de30a76 0x22fc34783b10ca2 0x64409e82451172)))) (q (q (q (w 0x184406d8205042a 0x3342fa80010bf6 0x40209ec02b029e 0x47c26289f3020a) (w 0xaec2438de30f8a 0x2184432886d0ca2 0x42fd813d10d6 0xac0a780cd0bea)) (q (w 0x1f1c24987ea8203 0x21fc32883b11bc6 0xa54080888510b6 0x17d400085fb0bfa) (w 0x406015814f019a 0x151c1db8b4918e1 0x41606681df0056 0x26b45db82b715a9))) (q (q (w 0x41406681010726 0xb742744101852a 0x40422589ad1372 0x3342fd8295020a) (w 0x416225853e8203 0x93c134811f087d 0x51436e81f90c76 0x4f62368205074e)) (q (w 0x4f40c084f913bd 0xc7c29f842508aa 0x11dc082814f054e 0x17ec2fa80010202) (w 0x3340ef802b0bfa 0x47c2654101852a 0x121c6f187a10f2a 0xec43cf86510bfa))))) (q (q (q (q (w 0x53c3d8833f0f56 0x33407b802b017a 0x4045028101052a 0x120c03d8160819b) (w 0xb640c2807b83ee 0x7d40668211019a 0xb62066c0cd05b2 0x43a03dc45700f6)) (q (w 0x10c005802f0282 0x13b450a808d0602 0x1ec22f8d4909d2 0x10040d0800b819a) (w 0x11ec6b2400b8016 0x112c0a2814e805f 0x7bc16c407b884a 0x336308800b0052))) (q (q (w 0x2c01481ef0765 0x2c09840f78c22 0x1e41af41018c22 0x1aec25c80cc820b) (w 0x2c01481eb0202 0x85c08241318c22 0x80420080f715aa 0x4040f683c5074e)) (q (w 0x6ac308800b0052 0x394406681310056 0xa40f581010d76 0x7a406686110016) (w 0x3de308800b0052 0xa40f58e5102e9 0xe9c06686110016 0xeca080c10101ee)))) (q (q (q (w 0x9cc21f84770e8a 0x53c07b81c104ee 0x100422f8a050056 0x7ac0ba80cd0202) (w 0x100422583a701ee 0xa40f780cd0202 0x1354005c6110016 0x3de1228691019b)) (q (w 0x26ea080c1ed0f25 0x11346de83d9007e 0x113c3a888a2820b 0x4c6005819f0aea) (w 0x41209ec1b10a81 0x452082c3f70e4e 0x20944454141837e 0xd6a0b0c88910f6))) (q (q (w 0x5640bb41818246 0xcb425784028343 0x8140f187a28363 0x6fe005828109c2) (w 0x20fcc2650be1 0x167427e42018b76 0x8562da80008423 0x11f2132c00b08d5)) (q (w 0x2c2f242958016 0xade00585de854f 0xf3a163c3c10001 0x16741e942d98b3a) (w 0xc7e005859485bb 0x164a1adc00b0c19 0x2c304435f8016 0xece00584a6874f)))))) (q (q (q (q (q (w 0x182a1dbc00b0961 0x173400043c18016 0xf3e0058596878b 0x13220e6c00b0399) (w 0x2c26643d38016 0x100e0058b448803 0x318a21fc00b0e9d 0x2c38644558b3a)) (q (w 0x67e005819e88af 0x136a203c00b080d 0x2c26e446b8016 0x11c600584de88db) (w 0x13ea23bc00b1645 0x2c282447b8016 0x120e2ce8c3888fb 0x652244c59d154d))) (q (q (w 0x2c19441958016 0x124e00585388653 0x1512035c59d00d5 0x2c54644a78016) (w 0x12c62ce8c56895f 0x2ed21a8c00b06a1 0x16745de44b98b3a 0x13260058554898b)) (q (w 0x1592265c00b0ae9 0x2c0c744cd8016 0x1356005859e831f 0x38d226dc00b0b59) (w 0x2c2dc44dd8016 0xfee00583fa89bf 0x1742270c00b1ce5 0x167403944e58016)))) (q (q (q (w 0x139e2ce84fe80e7 0x184a27cc00b0c1d 0x2c02b44fb8016 0xe6e1cd800080af) (w 0x113a01fc03f0001 0x2c143444f8016 0xffe2ce83fe850f 0x1c1a1bdc00b06f5)) (q (w 0x20ac00044fd8016 0x1416005873289ff 0x207a295c59d19b1 0x2c3b045398016) (w 0xc6600583188a77 0x1cf229ece610001 0x2c10f453f8016 0x150600586a6843f))) (q (q (w 0x1ce224ec00b0939 0x2c12645458016 0xff600583fc849b 0x133a2a3c00b0da5) (w 0x2c11c44cf8016 0x66600581988473 0x66a1f5c59d07d5 0x2c0bf419b8016)) (q (w 0x6b600581ac82ff 0x195a2a6c00b0b55 0x167428045518016 0xc3e005830e8a03) (w 0x1556005859d0ab5 0x181a04ec00b0139 0x2c03245598016 0x2de05b800080cb))))) (q (q (q (q (w 0x1772088c00b0221 0x98c000455b8016 0x59e005816684c7 0x32a101c00b0405) (w 0x4f4000400b8016 0x608280008197 0x11b2082c19f0ea1 0x4f60a684950e36)) (q (w 0x47c24a84cd04d5 0x11c42788aaa823f 0x237421688ea899b 0x159622980f88ac7) (w 0x221a2b6c14d0051 0xc7a2bac889094e 0xc7e40087f712ba 0x8b22bfc533194d))) (q (q (w 0xea415984090846 0x8142f54409819e 0x221c733885a8b17 0x5643ff45919112) (w 0x8142a345938fb6 0x165e0ac87e88b2b 0x121c2cec57110e9 0x58c079459f8eae)) (q (w 0x114c225879f10ce 0x1094243859f0b57 0x16aa2cfc7c50eae 0x16ae3e28425090e) (w 0x16720b1c1630ba9 0x21c22cec4870b56 0x17f4437834703de 0x32622d5c8750172)))) (q (q (q (w 0x1f1421280f3091e 0x114c01685ad8172 0x16ac22588670fd2 0x1f142cb85ac8b57) (w 0x2b3c58d8cf48b5b 0x217c43585ad10ce 0x16762d580b90b3a 0xadc250825b0f85)) (q (w 0x349c2b884b7074e 0x1f14212885d1016 0x1d4439f88750172 0x3164438885b0652) (w 0x112c22680bd0886 0x217c435859f0b3a 0x2e4212816284b7 0x58e3e2825b10ce))) (q (q (w 0x21d415bc49f0ae1 0x219c0b1879f08a6 0x58e05c87c504b6 0x1fa212dc45f015d) (w 0x1e7c2ff885b055e 0x219431c87c508be 0x109423686db028a 0xabe0b1814f0172)) (q (w 0x219c250c5970ba9 0x1f1421282af0b3b 0x10942ce42af8172 0x58c157825b0f8a) (w 0xd1c438425b8172 0x21942fd86ff10de 0x217c43586a1092a 0x1d443e280af055f))))))) (q (q (q (q (q (q (w 0x96c43a8163033e 0x1094250459d8172 0x216a250c0b90f8a 0x1f143cf826f00ca) (w 0x96c43a8d270c72 0x1284433859d028a 0x109405c846d0db6 0xabc3f48163029e)) (q (w 0x96c43a84a110ce 0x1f1405c819f0ea2 0x2bbc0f58b0e80cb 0x1fa40328277172a) (w 0x51436b840680cb 0x58e028870a8173 0x1de212dc59710cd 0x55c3cf88671376))) (q (q (w 0x21ac3f4815502b2 0x1f12137c7c510be 0x23408a425b84b6 0x11342768ca307e6) (w 0x21ba046c85f10d6 0x47409e84fd073e 0xe541ec886110ca 0x1d5c42f886b1246)) (q (w 0x1de4046814f090e 0x2360aa879f02ae 0x1f1412d826f09da 0xe7c03342af8fd2) (w 0xf640f98b9c87b3 0x47403281ed107a 0x219415780cd0c76 0x21ac137808d04f2)))) (q (q (q (w 0x5543cf81570ef2 0x96c42f87c50fd2 0xfcc182408d8eae 0x9dc577425b8556) (w 0x381c41e426f811a 0x2e540f58cf484f3 0x13fa046c26f011a 0x359c2c7426f88be)) (q (w 0x2cac13a885a855f 0xc163f4808d01aa 0x17fc432846d0c72 0x370c0a7879f0eae) (w 0xf66435885f056a 0x21d443685330db1 0x25aa250c757033e 0x4441d782b309de))) (q (q (w 0x44413888648223 0x1c74250839f10de 0x1943ab886b0b06 0xf6442d886110e2) (w 0xdb417e83a3072a 0xad41278dc3197e 0x446435885f1b82 0x11b431c83050f3d)) (q (w 0x15a17ec14f0eae 0xc1604687e9015e 0x13ac25582fd10c9 0x21ac6e182b50222) (w 0x2e41c5411190be 0x2bc182885b029a 0x9c217eccbf029e 0x219425584e900ca))))) (q (q (q (q (w 0x33dc27442fd85fa 0x12cc1c68cf8860b 0xbf4182c305108a 0x2ba17ec85f10d6) (w 0x2bfa1d7c0cf174e 0x1a6457f43d98222 0x217c435811109d2 0x21c2250c0650fd2)) (q (w 0x28c427444af895e 0x21ac25788610967 0x67c299872310be 0x1de2257c8710eae) (w 0x128443a84af0222 0x2bfa250c86d00ca 0x1fa42508111135a 0xf643f444a180ca))) (q (q (w 0x211403284e887b3 0x21ac42f83d9071a 0x21ac123884a895f 0x12bc250806510be) (w 0x141c42344a187b2 0x2bfc42f886b095f 0xfa088c1110fd2 0x117442245078956)) (q (w 0x21ac17e84910966 0xf6408882fd90be 0xf664b084708223 0x14622c1c11b09c9) (w 0x227c3f5451987b2 0x39c23d4597947a 0x167e1f9810e8b3b 0x6a2c3c58706b5)))) (q (q (q (w 0x2f1200dc9c902be 0x3a3c3fb45ab83d6 0x3a6c0b286848b5b 0x1f440ac88dc82cb) (w 0x16d60a381be8b5f 0xec429245b78292 0x16e60a6874c8a4b 0x101a2ddc74d10cd)) (q (w 0xf408645cd8e6a 0x50c0d28042807b 0x16400980c719fa 0x1661ac84928087) (w 0xf020d2c73708d9 0x125439643598ea2 0x4160828ab48b9f 0x13322e8c81b10d5))) (q (q (w 0x142c4d445dd8af2 0x2a6c45f45df8a1a 0x238424681048bc7 0x9ec1cf88ff04e2) (w 0x17960c281830056 0xa4641862b1af9 0x19fc2f2890303de 0x21ac2858509019a)) (q (w 0x614015827b110a 0x17961cf88ff0306 0xe1424b87c3079d 0x7b43c48571074e) (w 0x20a438785bf04a6 0x1d44391886b1142 0x9ec2f288850652 0x94e0c181850056)))))) (q (q (q (q (q (w 0x290448584b9182d 0x227c0c485271afa 0x21ac285850904a6 0x179444283290e7e) (w 0xac13d80cd0d22 0x29b2129c183030a 0x9143878a290812 0xa46418d7d0322)) (q (w 0x814285850904a6 0x1a44442886b0bca 0x101c39a8709019a 0x60c0c2802b04f6) (w 0x1e2403b87fa84a7 0x240c0f781f70052 0x60c015827b04a6 0xa240b24253830a))) (q (q (w 0x166c1b681f7062a 0x534268850d0a16 0x60c12985ff11c2 0x29042624165830a) (w 0x12340b289030ba6 0x17f447088ff029a 0x60c12985ff0716 0x194c3eb4165830a)) (q (w 0x814066863b01de 0x23fc2ff8271110a 0xac2e8886b0bf6 0x59447785df1206) (w 0xb4424383de81df 0x14240fd82010752 0x27bc07788e10a1e 0x17442ef890308d6)))) (q (q (q (w 0x132c0b288ef0056 0x23841308129027e 0x1f5a0fdc55f01de 0x1c3c19a849504ea) (w 0x1ea129c02b0ba2 0x94c1c5407b815e 0x3bc47081fb110a 0x15e40c28183178a)) (q (w 0x59447785df1206 0x21ac272839e82cb 0x4a401585fd110a 0x59447f85fd110a) (w 0x60c5e280ef11c2 0xa42f180ef830a 0x18520b2c02b0ba2 0x5940c1818503da))) (q (q (w 0x28a077c0ef117e 0xeca0b2c0ef0862 0x25f417741838b0a 0xd8a0c2c0ef0496) (w 0x4a437141fb92f6 0x17c0a1424b9656 0x92c440405f80b6 0x3bc0fd414391ba)) (q (w 0x3f401a86e683f7 0xcc2125c02b015a 0xd4004836b073e 0xaac16e802b01fa) (w 0x92e056824b079a 0xdac1b6830b0305 0x17ba01ac03514d6 0x92c1638419052e))))) (q (q (q (q (w 0x57c3c2418381de 0x15c1c5881084a7 0xcbc35288230036 0x2b406780f106d6) (w 0x9ee0c1824b0832 0x3604144c48d0069 0xa410d819b152a 0xdb40c183a9029a)) (q (w 0xac13d80f914a6 0x278a155c24b015a 0x208446f887f0c42 0x18e4246849b1132) (w 0x11b424983dd1c42 0x5340bf819b06a2 0xdb40c1821b019e 0x106410b82b105c2))) (q (q (w 0x92c5298297058e 0x9ec07c82ab03aa 0x5fe07780ad0056 0x1fdc3fa851f0069) (w 0x60e00d86a4806b 0x123411f85fd1021 0x3c435289c91046 0x92c05683a9019e)) (q (w 0x1eac363887e83ab 0x126c44c882111be 0x11ec1a884930512 0x50c00e80cf029a) (w 0x294c1b685fd019e 0xd420c836b0616 0x2b401581d501f2 0xb4200ec3a90496)))) (q (q (q (w 0x2044094820517d2 0x2724411848d0bfa 0x2341d480f10d4a 0xac125817f003a) (w 0xc2c5924035815a 0xd41b5814d1542 0xea41258419003a 0x1a7c4e184748287)) (q (w 0xb413a88810252 0xc2c0a187f711ba 0x74046803506d6 0x10640bf802b0752) (w 0x92c20c8a810496 0x761258419150a 0x1204125841906d5 0x50e20c8208806b))) (q (q (w 0x147c0bfcc2d08dd 0x1fd43fb84190752 0x53401a846d0dd2 0x197459341d58496) (w 0xa2602f836a84f7 0x105420c80f508a9 0x3d600e80350496 0xa242d78a4702fd)) (q (w 0x5fe0a6846d0dd2 0x53452389830a09 0xf9407a817f0512 0xea4067845507d2) (w 0x92c01a8419082a 0x5fe1c580f583aa 0x18e4142827b0051 0x9ee004814d08da)))))))) (q (q (q (q (q (q (q (w 0x6a417f82151831 0xa5c4bd827b0a22 0x5fc1b480ef058e 0x75400e8035019e) (w 0xac125841901ea 0x1dcc101878c82ff 0x1dc10ac77b0efa 0x31c18b427b9be6)) (q (w 0x17e077836b00be 0x19d402f827b0051 0x740a6897b00bf 0x3d4163818503aa) (w 0x3e414b824b0832 0x5fc04680ad0012 0x17a13dc0ef0056 0x104158405f829a))) (q (q (w 0x17c0fd832500b6 0x6140ea801d04f6 0x92c20c80f5058e 0x2b400480f9052e) (w 0x3bc015817f011a 0xdac19284b48083 0x3d416380350082 0x3d41c5824b0832)) (q (w 0xd400e81428083 0x13a200ec24b0082 0xda41b5838d0132 0x741258419082a) (w 0xb64138401d81de 0x7ac0214035879a 0x2f74593805d03da 0xc1400e80090056)))) (q (q (q (w 0xe42020c0ef002a 0x10e0778417088e 0x18449381b10081 0xac0218bdd164e) (w 0x3bc00e80150012 0xb24228841a8083 0x16e07780150362 0x220202fc01d0835)) (q (w 0x64412282051cfa 0x18e44948285011a 0x186203868b08da 0x1fa43f581910e49) (w 0x101c34580610ffa 0x221c09481be80c3 0x2663fe886d11c6 0x17c44458a29111d))) (q (q (w 0x146c1228531040a 0x15c3f440ad8322 0x2b4046886510b6 0x101c384868b0132) (w 0x1bec10040998056 0xec04c80ad873e 0x3242eb82750056 0x2bac0fa81bb022a)) (q (w 0x17c15982770026 0x5340208029019e 0x745ee80f900b6 0x3bc015800901fa) (w 0x2407c80fd0086 0x7ac10c40298056 0x3bc13b801304ea 0xa413b801303e6))))) (q (q (q (q (w 0x3bc388402981de 0x3bc15a40418376 0x16e07782b08087 0x283a04cc0ef1281) (w 0x3bc55c40f581de 0x45607789ce81fb 0x25aa0a1c0ef159d 0x3bc579417f81de)) (q (w 0x7560778390830b 0x5a0fdc0ef165d 0x3bc009401781de 0x36077800c8027) (w 0x2dba125c0ef1915 0x3bc491427b81de 0xa5e0778a028513 0x2dda115c0ef0455))) (q (q (w 0x3bc0d942ab81de 0xac60778ca28367 0x25a215ac0ef1395 0x3bc14d42d981de) (w 0xb7607783168537 0x211a170c0ef15ad 0x3bc6e142ef81de 0x5d6077817485ff)) (q (w 0xe6a0b9c0ef02e5 0x3bc56c431581de 0xc960778844862f 0x118217cc0ef05f1) (w 0x3bc2a7432f81de 0xcd60778cf88663 0x20ca1c6c0ef12f5 0x3bc048439181de)))) (q (q (q (w 0x1607780048123 0x8a21a5c0ef0695 0x3bc127422981de 0xe6e0778740849f) (w 0x157217bc0ef05ed 0x3bc2e143a781de 0xf760778490879b 0x1bfa1efc0ef1b59)) (q (w 0x3bc19f440981de 0x105607786e0867f 0x136220bc0ef0ca1 0x3bc252441981de) (w 0x6077800088ab 0x98a072c0ef01c9 0x3bc065426381de 0x11860778de28197))) (q (q (w 0x10c20d8c0ef0361 0x3bc12d443181de 0x11be0778dc084b7 0x12ca182c0ef0609) (w 0x3bc257448181de 0x35e06d80d681df 0x1c8a248c1eb06e5 0xac433881b033e)) (q (w 0x14f42c18880892f 0xd7c6b4853104e6 0x125c24881eb0fa6 0x1fdc015886706aa) (w 0x291c1fe449791ea 0x206c138849111ba 0x23cc440802b10ce 0x125c47c83470716)))))) (q (q (q (q (q (w 0x219c40d88f311ea 0xef2248c1ef0056 0x6941eb80a1182a 0x13404182bb0a76) (w 0x18d408540a188f6 0x14b21dec33b0212 0x62415985150a62 0x96406b837509f2)) (q (w 0x1b6c06686910f2e 0x1fcc2f3883b08da 0x9dc2d543758bb2 0x104e2098a6e892f) (w 0xeaa1d3c3bb074d 0x22441d3889501ce 0x1fb40ef8235010a 0x14fc36d81cb10ee))) (q (q (w 0xa04148828d08da 0x7bc42042358abe 0x745d34235846a 0xeae12583a797ba) (w 0xeee14782911521 0x129611a85fd1151 0x8d611a839f1151 0xa3e147828d0d51)) (q (w 0x8d41dd82830b99 0x8d42528876846b 0x17341dd42358fda 0xa3e14787ec8507) (w 0xa040c883d90a39 0x8d445281ef1082 0x2ca211ac2910516 0x92a140c4710e3a)))) (q (q (q (w 0xa2e1d382d3042e 0x11b2058c0b10505 0xa0445442839036 0xa4414685fd0503) (w 0xeee40d8235115a 0x2c61dd80b110ed 0x1ba414782711131 0x2c42fe88770506)) (q (w 0x22b4148828d0502 0x752058c81b046a 0x8d616983a70886 0x2c6058802b10b9) (w 0xa062a28c850171 0x1032141c2cd02a5 0x10fc0a7428d8bb6 0x8aa147c2b305a6))) (q (q (w 0x9c11b4291819e 0x694215804d0246 0x2c41d880b908f6 0xb360c98afa846f) (w 0x14621ddc533054d 0x53423643d9829a 0x332236c6390887 0x5340cf40cd829a)) (q (w 0x10be2178264833f 0x7f2238c14d0925 0x3cc1b8807f1a6a 0xdc60a680b10926) (w 0x534120865902a5 0x12960a68b248927 0x12be1d3845300e5 0x1e3a259c11709c9))))) (q (q (q (q (w 0x5640ab88f508aa 0x12d63ee880101b2 0x15021e9c14d07a5 0x18b202cc14d00b2) (w 0x1304122895b0326 0x64e0a680b101ce 0xf7225cc1eb0799 0x53435644c18956)) (q (w 0x13662fd8210898b 0x3ca282c45d0649 0x53427e40f3829a 0x120428283dc89fb) (w 0xac408a83a48a0b 0x13b457b8d3f078a 0x16721e2c45f1b6a 0x53423d4509829a))) (q (q (w 0x195437884ac88f7 0x54a285c14d02a6 0x5341204153829a 0x90e0a682428483) (w 0x712122c14d0489 0x53425b41c58162 0x10060a68400896f 0x101a22bc14d08ad)) (q (w 0x5342354407829a 0x11de0a6847688d7 0x1a286c0b10c51 0x2c431640078162) (w 0x1456058862e8a1f 0x1aaa14ec0b10539 0x2c44f145198162 0x147605886b28a37)))) (q (q (q (w 0x189a293c0b10c45 0x5340ca452d8162 0x14f6058883e832b 0x129a0e8c0b103a1) (w 0x5341a844a7829a 0x13260a684c886a3 0x369a2a7c14d0ae1 0x5342bb455d8162)) (q (w 0x12e058804a8ae3 0x2ea2bbc0b11a69 0x2c46d840bb8162 0x62e058818a8b0b) (w 0x12f226dc14d09b5 0x2c424c44bd829a 0x4be058812e8933 0x2f9226fc14d09bd))) (q (q (w 0x2c472f459b8162 0x9760a6825c8b3b 0x13e22d5c14d0ba5 0x5342ea44f9829a) (w 0x17360a685e08b87 0xa1a227c14d089d 0x5342314287829a 0x256058809488c7)) (q (w 0x110229dc14d0a75 0x53418c44418162 0x174605887588633 0x1f3a29fc14d0a7d) (w 0x5343ae45d3829a 0x15060a685408bab 0x30ea24ec14d0939 0x5342a245df8162))))))) (q (q (q (q (q (w 0xff60a683fc8a8b 0xe72267c14d099d 0x534049439d829a 0x8e605882388127) (w 0xc1a1e8c14d07a1 0x5340da4307829a 0x2c40a6830e836b 0x15560a68554861f)) (q (w 0x2722f0c0b10c41 0x534098409d829a 0x2c40a682028263 0x178e0a688248407) (w 0x2a0b3c14d02cd 0x5340b0400b829a 0x7f605881fc82c3 0xd1a2acc14d0ab1))) (q (q (w 0x5340304347829a 0xade0a682b680c3 0x6922eec14d0bb9 0x53405c41a5829a) (w 0x4160a681048173 0x15d2266c14d0999 0x53407b4575829a 0x8560a6821481ef)) (q (w 0x28206bc14d01ad 0xef2050c0b1029a 0x53414040b18162 0xa0e0a682828503) (w 0x8da1dec14d0b75 0x67c3a8414d829a 0x16ee0158b94846f 0x16b2014c0110051)))) (q (q (q (w 0xac01d402d805a 0x118623084168b5b 0xa1a001c58d0005 0x37c28a428784c2) (w 0xea40d2458d8046 0xcb400486248bcb 0x2402e8b268bcf 0x17be015832d1582)) (q (w 0x17d619681ed0e61 0xc16f81770fb1 0xd447528e9f079e 0x67c39186750922) (w 0x5de13b82dc8007 0x104c1c6806b0006 0x7bc2fa8485077e 0xdb4493836b0012))) (q (q (w 0x2b0413885fb06ce 0xe00a832d0bde 0xc5c08a83bf0909 0xcb41b38927002a) (w 0x43a001c5ef0006 0x219a16fc3e307d2 0x68643787c50342 0x11ec07dc72301f5)) (q (w 0x1bbc0d043e3833e 0x11c431c8ea5196e 0xf74248844306a2 0x53c00a83e3015e) (w 0x6e41ee80a287c7 0x7bc0f682dd07c6 0x17ec23f81e90356 0x5408b805d0266))))) (q (q (q (q (w 0xd9c1b6836b0056 0x121202ec003065a 0x445248731006a 0x174001832d06ce) (w 0x2bc2f241ab83da 0x6ac18b83dd090a 0x1741b582b3124e 0xc0a78015065a)) (q (w 0x32b2001c1ef0056 0x8543b8405d8512 0x1dc53241ab8f1e 0x8542588792842b) (w 0x1ff42d98804842b 0x53a144c8010ee2 0xefc1d480af034a 0xc5c08a848507ba))) (q (q (w 0xd9c49380150056 0xf8e196836b0566 0x168c2a2858b05e9 0x101c0358735042a) (w 0x2b041df81b305b2 0x17fc2fd80030ada 0x9c4196892706ce 0x8561d480150056)) (q (w 0xea40d282df015d 0x7410a8035029e 0xcb41b582b30022 0xd4454b40358056) (w 0x12140d884870cea 0xc2b683e3006a 0xcb4493836706da 0xd541ad4035802a)))) (q (q (q (w 0x12d41a68592842b 0x67c3a8821506a2 0x121c18b836706da 0xc7419684850362) (w 0x6c600a85fb006a 0x53c20880e701f5 0xacc1b6838d077e 0x67c36d836b06ce)) (q (w 0xac196808d0886 0x542fd8035063a 0x3a7a07dc1b10752 0x8561a885590bda) (w 0x1a410a8d9510cd 0xefc36d814f0822 0x110c02e83e707d2 0xd9c159836d071a))) (w 0xd4015832d06d6 0x11e40d883a9002a 0x249c1f181b101f6 0x35865a)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8302007728896579084402),(1,120410416210059),(2,69823804979456633566838958),(3,1805962143481282566),(5,56220806644775441016283158),(6,12080971911),(9,12080971915),(11,12080971923),(13,67705232996282978609143839),(14,14161666199),(20,10537328779),(21,183),(22,123155772538913),(23,1013393482733314071),(26,120410416038027),(27,1695939),(28,7600743172038122463310),(29,102266796662930),(30,761192459732680839),(31,995415378846400626),(32,10537230473),(33,1013428126678753425),(34,9150598488137800474776),(35,8043483056851252797456),(37,30226724424455897108176925),(43,409860003831472150),(44,3579064714900919287830),(45,116561924391106),(47,972895730905170071),(48,4665508871870804225398037314658326),(49,8634049122225565851783),(50,119309226369078),(51,94909310753744476157894682),(53,75264487744112722489966707),(54,66498447057536491931697290),(57,74962256293718162583183475),(58,123709756735645),(61,6937200646598519608488126743208027),(70,12214255649),(71,8043600154838469697559),(72,12080971943),(73,11437373171306787553299),(74,2028471240184721180087657007497222),(76,977399330331181209),(77,102266325909520),(78,409868250168680467),(80,2312449737668424247267662166745110),(81,85772108693537),(82,13651113095330338922551),(83,9150593984536695742522),(84,1085491220087111710),(85,127008761045161),(86,1099004767009914994),(87,117659959230487),(88,25577393817150391245278141298661327990851740188678),(89,14020070494798304485403),(90,9187564043226314096814),(91,1035949424625729650),(92,517963990832963606),(93,247605841542286926641138581510),(94,123709487775768),(98,981897980947316763),(101,9187564043225642893426),(102,432),(104,1974318),(107,11437526309087280939033),(108,1080949682677350433),(112,1612345298024603689),(114,75263934301257564600000706),(117,104576031409769848825667615),(119,1121520016166502557),(121,53332488683552),(122,8301989710653403234502),(123,30239925518358),(126,8302003222551797006486),(128,136351186878480),(130,7584178268),(136,123707273224246),(138,1013426478418354370),(143,114860719424477891580616733),(151,222846737750257574251306500102),(152,517964540789874714),(155,9150566894760553275417),(157,1013429227599626264),(158,481935193209544730),(159,128657491705971),(160,9150666052578107924628),(161,1013429227600052418),(162,12618090910408166268950),(166,19109721485375612037220243545558081558),(167,14362787926),(168,12987052816778924777545),(169,1288047087694594070),(176,8855491110955570176058),(177,12765664862997775073291),(178,68009752117698541332332577),(179,544998782937817143),(185,1013428127685329041),(186,12080996520),(187,1433757),(188,32040297801453765893636102),(189,14905419600110310195234),(190,873791246241448070),(191,9150666051479267770566),(192,104584701379487241093767187),(193,8264798949741574537249),(194,1085491219483205826),(195,13087703185),(197,30225322453892447301099559),(199,58827831918639),(201,421969577030705656456758333513648002187274),(202,4243215057748501389391),(203,10847144907794660253702),(204,65894058065325254806978592),(205,8265123229801572991006),(206,837748700830187551),(207,413),(208,579423644946773854386496389151),(210,47834259308566),(211,8523413684433464967302),(212,69823399137573463825858662),(213,72544183090852945772011536),(214,85768014356522),(217,119311441748175),(218,9150593952646094004252),(220,123157450194977),(223,4243016879570935824406),(226,264949393471234821048244518918),(230,13872496542212319518776),(232,17531121683048928624328710),(233,9187559534127987933328),(234,119311240388806),(235,1085491219147350155),(236,102266259726474),(237,8634112172072002601131),(240,123708548259985),(242,132506252238926),(243,1711434386572533789),(252,13208990271837422796838),(253,1013429226861772953),(254,14315123814493904920648),(256,1099002567986659442),(257,34156102273087665768513567),(260,1053962173465280650),(261,1053944579131260967),(262,544998784414572632),(263,11289920815357093109778),(264,15705333875),(265,16175079631),(267,13893214406),(268,113262181335184),(269,123155504037921),(270,837769598330101906),(271,12987052816778924843040),(276,8892375600152152965314),(277,127008023109782),(278,1753174),(282,127008694264015),(283,381),(284,123323420558933362301591584),(287,27808651527885493341773846),(288,1396146674501828630),(289,1396146674501730326),(290,1396146124410372118),(291,127008694198473),(292,119857236893723),(293,1121515618656944322),(294,64684246648839161850224670),(295,1121520015293784209),(296,14020606488587319083098),(297,8043428987816059871263),(301,995412628657610902),(302,544997684231733304),(305,68010231782592303374811250),(306,1585320401054597152),(307,172627285393450),(308,172627285393434),(309,172627285327898),(310,1085469768670371871),(311,1121520014421336178),(312,1794162),(316,113261912899638),(317,1085491220020125890),(318,13826023471),(319,118210587705496),(320,75259875432023019672190998),(321,2176904969476343283734),(322,708167595791243854139286085654),(323,65894057876106442438860822),(324,111230326070596808081154078),(325,1121523315238363330),(326,3813563557349565451057300626683036591835922438),(327,69823103931107737904537631),(328,127008023109655),(330,1585320401323098144),(331,9187491977934554128578),(333,121510599155912),(334,1805998431794724936),(336,3394610782212584718367),(337,123709555286161),(338,109412029935226482185691215),(339,1693419987324829752),(340,203417369329699),(341,12081029255),(342,8892339548811856838689),(343,4746544415959399279231245241204783),(344,1013426478418247825),(346,8302030249097497796802),(347,66528171794461),(348,68010047103451593574580358),(351,127007553347719),(352,1666447868724928562),(353,12027664488512367419398),(354,12027736546106405347334),(355,118211795902578),(358,108208048432992958997258247),(360,12765561280206010277919),(365,8523413693231168536710),(366,1474735),(368,8154433776310325674119),(375,1121520016233611421),(377,856725237389638849465598566430),(378,8634112156672665083962),(379,123709890887887),(380,12081029288),(381,123709890822174),(382,9150598484287764537398),(383,1013416579323601041),(385,8892384607351407771849),(386,1013428127551471773),(387,1116978477213294620),(388,15052930516600733884422),(390,2028466290842674116885172300431366),(391,156546838469044241108743050036489664741382),(392,127006881923177),(394,68010010394640720778674290),(395,1013431426891710658),(396,4243233072146943696927),(397,12175256455500821782538),(398,1085487920612253835),(399,13577884625315765780510),(402,1013431425616593053),(403,126455918223462),(404,3383355),(405,131957099700254),(407,69521536658088626178605256),(408,1085491218274820249),(410,1013428127618662594),(412,1117005966950203423),(415,1121528813467689154),(416,1855545175393804320),(419,66528171925611),(420,846825948315481241548315213846),(421,1067469673812541634),(423,108207753172555520635887714),(424,53332488618016),(428,27649802332),(429,25502253148),(430,5050916746418433275954568485208150),(431,202317723697256),(434,132506252288153),(440,16617317566374689056132723329823137815),(441,123156577886304),(442,963853891261620254),(445,12986944727088460570656),(446,109411956121219791879364655),(453,1532018),(454,954878033860771985),(455,8523413693231168536715),(456,9187491968587698249873),(460,15235145885),(461,8523382166934332653713),(462,27808651527870649867649046),(463,1925234),(464,14497276099),(467,127008090284239),(469,9187518998432672481474),(471,8523368653384993406999),(473,1585320401323032608),(474,74962293200719307437859016),(475,1585320401323098192),(476,12470404365078758055954),(477,13872496541113814548536),(478,8264961050187745640480),(480,25502318684),(481,16926990787607296603275286),(482,9187559536326004121714),(483,107212853870625),(485,927843789497827386),(486,11275575443),(487,202317723664464),(488,1080922741420982302),(489,30790016974870),(492,57181517660198),(494,1013430876330541209),(495,8302012229201295851673),(501,1013431425615945758),(502,7600761203478323535903),(506,8486322008206566809616),(508,20106885878558996460207921833785753618),(509,3959767066),(510,702620371916644411),(511,1117005965138223182),(512,544983387359035417),(513,29319845736440270149648410),(514,837753100084658209),(515,420),(516,1085491219952844953),(517,12987016787981905428497),(518,1540279456911474710),(519,1540279456911376406),(522,1121520017038917777),(523,1121528813467697346),(524,1085491220019953817),(526,118761685803158),(535,12986944724889504055321),(536,1013424279059447961),(543,396364600662482975),(544,297135835857889432578000748568),(545,428),(551,50583642456090),(554,1013430325701976209),(555,27506272499040244306853919),(556,16174522398),(560,1121528813467484317),(561,86446239720617418101612566),(563,4464630029826598035485),(565,416),(566,287),(567,1013428676434567313),(568,53332220182560),(569,1558296054712582170),(570,1558295504352788506),(571,481935743771099215),(573,17594266632214),(574,114860719424482289627127837),(576,1013428677307285661),(577,981902930294153331),(580,8043753311868269699187),(584,128657894269024),(585,16926990841650492131721238),(587,11745337374),(588,15052993577442286829597),(590,3579078225698459222047),(592,1013409982253522998),(593,13960241230),(594,53332421525578),(595,517972787932479526),(598,1585320401255989280),(599,72544072590571531473723507),(600,648584874647511056),(601,85219869155383),(603,66528171720760),(604,11745337491),(606,7785422939),(607,10551803340134145040406),(608,8302021235300166246553),(609,14362001441),(610,11677589535),(611,113261778632848),(612,7785513052),(613,3959832602),(614,517973337956999210),(615,544999332492271641),(617,1058469622322888734),(618,3959832618),(620,15235506291),(621,3154460710),(622,206716307021912),(623,436899196801646618),(624,931005871798895159290219675704),(625,873794544776331398),(626,63225878470682),(627,916150591327488634579128811570),(633,194620672491619),(634,194621209362531),(635,194621209395299),(636,66527433523256),(637,62266542601536204991356950),(638,517964540790104090),(639,136903694655602),(640,1666451723256750181),(642,1013423728632242329),(643,8302030246898272804978),(644,391843406298734618),(645,29319808829410534100254742),(646,1787947744971800582),(647,1823976541990764550),(649,837755298705039387),(650,1841990940500246534),(651,13355929156955920621615),(652,1824012830304206920),(653,1747451636638908488),(654,1837523629186318408),(655,119853277749278),(656,981886983817388059),(658,6937391256114866212516770131591240),(659,1751918947952836614),(661,134704335847539),(662,1769933346462318598),(668,3357573164031870754841),(669,463919145969901590),(670,15089702383366206349318),(671,58830449360938),(672,48384350666774),(673,13282196222757367775272),(674,63779392602162),(675,481917599077490714),(676,1085496168560591049),(677,35063091916325800731099158),(678,58827831894042),(679,8121114716),(680,522468138269622298),(681,13872496542212252172313),(682,554663031952743786333545431062),(683,9150634525732053311656),(684,544988887064903712),(685,14021182887210169237561),(686,1837523630058872904),(688,1080972771884539985),(689,9150593986729276547159),(690,75263639126312641648279686),(694,1425454),(695,8633778867209890963487),(696,62129588264977),(697,1121528813870391449),(698,70730646787462470421659686),(699,14351814606019314769930),(703,108203325485551235583762470),(705,517946396431867933),(706,14351832620417824284678),(707,208913383923757),(710,15089828484155772690442),(711,508965588342104106),(712,7261682063565781206096727329161263),(713,1053928081825996833),(714,4243233054552609906714),(715,93698613726890970654892070),(716,9150670557827942711496),(717,34456525915544701768908806),(718,14942272559708702466054),(719,995414279200120982),(725,63779258589276),(726,12483715218),(727,8265123215508592926751),(728,8043618185727237677083),(730,34758794277445106743369750),(731,4243016879570935881759),(732,53332421574688),(733,11275575350),(736,129206509478033),(737,53332219789341),(742,508960090113040416),(743,12765664862997775097882),(744,15052993577442018517068),(745,3506289),(746,53331682918429),(747,136355885252788),(749,2028471242300489109506482273075206),(750,517976086736068650),(751,23575750736072334194589702),(752,963203790936997240536834424849),(753,62129588412495),(755,1035948325181448331),(756,53332421509152),(757,8634112154473641828406),(761,1013428126947156118),(783,8043483027159472398353),(789,11142315362309506523183),(793,1558357078010716186),(796,3514655),(797,3547451),(798,1666466566462398514),(804,3514649),(805,3547417),(806,927827288299659292),(810,3383583),(813,136905573982361),(814,1053962173465280683),(818,297135834677144667480610062360),(819,1414189110826254383),(820,3187015),(826,123155772473377),(831,3547439),(832,3186995),(834,98967322066972),(836,1630414672786972770),(837,3449143),(840,3547447),(845,3416379),(846,136905372663977),(847,1414193508872806426),(848,208915330392156),(849,8265123232005697019962),(856,1080944184179867760),(858,104576326557677776622018591),(860,1859771),(862,1121523315976560841),(864,1053922586415644778),(866,8523382168583667310797),(868,1932092624492707862),(874,111829918476942290041921591),(875,3449175),(877,3514711),(884,3514715),(886,136904768675993),(887,10551929453568162258970),(890,684626864463159320),(892,1040455772025577647),(900,3449191),(901,12765664862997775466522),(907,13355924648408021327914),(908,3416427),(915,14497112150),(917,107212048482320),(919,103367400792108542871592982),(922,3449203),(943,12618009843415447429145),(948,85771571027996),(949,13577312604388663763017),(960,104580127014836859749089308),(961,8855419042361449373723),(973,98967322034200),(980,9150269686871960772624),(992,12618090910408166268998),(997,2176940998273362272278),(1011,927841582420713503),(1030,819735405792378934),(1032,837749804301860922),(1051,123159932805150),(1052,1080987069696835665),(1062,1630414673122517090),(1103,11437499272096421175334),(1170,13893189713),(1176,8634085150470546735193),(1182,8264979067335235330075),(1186,8486484160886587252763),(1192,12987016787981905813536),(1197,1819518574713471015),(1198,1080943081916342302),(1199,1044962121573064870),(1206,128107534688406),(1215,3547423),(1217,13893156945),(1226,123708951281809),(1230,12080783472),(1237,1085496168560730313),(1238,132506252411087),(1240,8486511180284925698087),(1241,3514721),(1244,132506252411081),(1254,1040449725382910154),(1259,132506252337354),(1260,9150593984536427307062),(1261,13825851536),(1262,3416445),(1267,14430003350),(1271,3416411),(1275,118211460325577),(1290,121510531637384),(1298,15503745190),(1300,13208413754460270542886),(1306,1053905541636317214),(1311,1035930179346415643),(1315,123159933321309),(1322,8486484158686758821927),(1329,13872496542762679066649),(1330,136347294523422),(1331,3416435),(1334,1666398390298755122),(1338,12987052816778052313120),(1341,13825605679),(1343,1711431637323751453),(1346,129207314800838),(1351,123151745409071),(1353,11744968734),(1355,123154966773807),(1356,12617969311018801094687),(1370,208914793455708),(1373,1013428127551529110),(1375,202317723689040),(1376,127008023109834),(1395,927843788289327131),(1403,15101264077),(1404,1117016417008984216),(1406,15101296841),(1407,927841588460568607),(1410,12987016787981838319633),(1415,819750799357165599),(1421,123709823754385),(1424,15101239504),(1427,1035927981598785670),(1428,1630365194696540234),(1429,10551947470165694996502),(1430,32039412254177977467813894),(1434,1558298803491651610),(1439,109413152407687),(1440,1053944579131490442),(1464,93693780387187691532574747),(1465,11437499272096421175318),(1468,16711876725),(1473,118761685926023),(1475,123709823770769),(1488,136904701575337),(1493,1040455772629491847),(1496,13892198475),(1506,12080971806),(1509,15235186856),(1513,1558295504352436253),(1514,11275575326),(1517,7969961829223346929810),(1525,10537279518),(1530,102266662355002),(1534,4169446096399981994010),(1551,1000289707918863523600560095266),(1554,10536337424),(1562,83569393541150),(1563,9150598488137800417432),(1567,119858043002970),(1569,136903694917813),(1571,119857237205085),(1574,262473514573395310948597170186),(1577,1049457471775776918),(1583,972895728354664583),(1586,9150548933144977547322),(1587,1013429777423040668),(1592,136905372786904),(1596,118761684885527),(1599,127005338452103),(1601,8560329705972183711912),(1604,13087703215),(1609,121510666248348),(1610,123709689503900),(1618,1062978720112394410),(1619,13208386729564038815782),(1628,14697709598),(1629,981868291314892833),(1630,9150422813659485626426),(1638,1080981022584717456),(1646,16174710814),(1647,132506252353583),(1648,15771516958),(1661,900812294585450633),(1674,132506252443793),(1676,1711429987989151773),(1695,16711819465),(1698,7651278878),(1700,123709555024025),(1705,128654941421674),(1707,8486430115490425069607),(1715,8633913996085943459883),(1716,123157383282784),(1727,128652524994607),(1728,119856431841327),(1754,136905574064281),(1758,123709555335313),(1763,123709756661965),(1774,123709756670109),(1782,262473514573408822846990909467),(1784,1053955569616281631),(1785,131951059927087),(1787,9187527987483609186358),(1789,12765664862997775114269),(1812,113262180384815),(1815,927843781712404511),(1826,127006680727726),(1835,1121513415740956822),(1837,111829881506892948957519927),(1838,1053962166686457949),(1842,6862891410292029530143),(1844,131955220676655),(1845,128656685744175),(1846,708167596529302768272017711126),(1861,119858848399450),(1866,9150566947541339070491),(1869,98967321968656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577395 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ac15a84a902c9 0x1fdc2ea87bc80bb 0xfd4253878a80d3 0x9c403480770f1a) (w 0x19d41b382b306da 0xcb418e836b13ae 0x17ec01a81330056 0xc6a034c0030ada)) (q (w 0x145c29f86c30af6 0x21c46b3885b0a2a 0x37c40585eb10de 0x3ee235871901ce) (w 0x33431d811700cd 0x17ec0158035026a 0x129a033c0030ada 0x64428a85350612))) (q (q (w 0x222c443880f0b22 0x139444441658b2a 0x3ec03380dd02ca 0x101c23d87090046) (w 0x124234835304e2 0x1a4001856d022e 0xac01a81350bf6 0x1fac2ca827080cf)) (q (w 0x6c63f487ff01f7 0x6440b282070489 0x6fc44388890102 0x101c38480cd0d22) (w 0x9c42f383f70292 0x1a40d88067011a 0xac02483530bf6 0x4d408b80030ada)))) (q (q (q (w 0xe544404067806a 0x1dc3e3877b02b2 0xd9c09a8117037e 0x39c001856d0266) (w 0x19c560814f011a 0x1a60158035065a 0x1fac099c5951971 0x15b4046827100d2)) (q (w 0xd409a81170006 0x4cc2b640698056 0xac3f481170006 0x9c401a81350fd6) (w 0x359c1fd885a8267 0xc28481658ada 0x4cc0348135022e 0xcb40338ac1029e))) (q (q (w 0xe2fd802b006a 0x146a01ac07f0a29 0x9040e682070a4e 0x1a6119852a80cf) (w 0x1c5c2b381dd03a1 0xad427641338626 0x1684364413589d2 0x36c26783d30886)) (q (w 0xcec2ed41b184b2 0x3cc026802705c6 0x1bc40ae86ef085e 0x36c2068639033e) (w 0x110a06dc4430db6 0x15c47541cd8db6 0x776115822c83a3 0xbb400f848b0129))))) (q (q (q (q (w 0x42c084829504ca 0x13434786491366 0x34c0ae82410926 0x7c09380b0812b) (w 0x42c0a9829504ca 0x57432486391366 0x1684201401f81a6 0xa7410781270916)) (q (w 0x190432186810a4e 0x8404b83e1017e 0x574085810905e2 0x19c2cd4021844a) (w 0x49c012848b05d6 0x1bf40a9829504ca 0x84322864b0caa 0x298c1538243044a))) (q (q (w 0x25400f87490d1e 0x7e21e815d01a6 0x8646482590f4d 0x19e13b81eb1d35) (w 0x51c0a284d709f9 0x109c18640958292 0xec40c084570856 0x1ba436d82bb032a)) (q (w 0x96425b40978886 0x146c21a80f28163 0xdc421a851a8217 0x1faa093c07f0aee) (w 0x57461a41459cca 0x65621e84ce82bb 0x81444f81030489 0x83e0f6856c8207)))) (q (q (q (w 0x85601585b70119 0x13440ae86f50435 0x2f605e87ac82bb 0x155a119c0b1111d) (w 0x8a414d81f5139a 0x26b413d84490896 0x96412e42298726 0x70c0e480ba8483)) (q (w 0x33431d826907f6 0x8a41c984a28387 0xd740e9422986a6 0x1dfa0e9c3f71a7e) (w 0x19a12ec7ef02b6 0x28c0ae80bd02b6 0x7b4051849703da 0xa564d880f684d3))) (q (q (w 0xdcc015827f0085 0xe7a13fc15d03e6 0x17f43e3429b842a 0x57405e81550536) (w 0xa6e134856d04fe 0x11240a182fb1635 0xa8c26942a78fde 0xb414d82a709d2)) (q (w 0xa8c17d429b84fe 0x1f1a153c2a709d2 0x23418382030716 0xac134856d0f7e) (w 0xb415381550fb6 0x9fc14d815d017a 0x112c6de864c8537 0x554134856d0536)))))) (q (q (q (q (q (w 0x2f413f802d054e 0x7dc06c402d82ba 0x29ea016c27f005a 0x57405e825d060a) (w 0x15b4016821b0146 0x14b435b402d84d2 0xc942418506817b 0x12ac276830501b3)) (q (w 0x11341d0844d09d2 0x86e18387dc82bb 0x1dec2d585fd0add 0x1e4c3c284b108ce) (w 0x39410d81570f1e 0x2bdc64982fb074a 0x13a41e3848709da 0x234016815d089a))) (q (q (w 0x153c3c940e58056 0x153c402425d82ae 0x1740e9821b04ba 0xf1c24384ed01ca) (w 0xb40ae844d09d2 0x2bdc17082b880bb 0xf1c276818507e6 0x13a402e836502ba)) (q (w 0x176016844d1a92 0x3b405b838b0b59 0x98c18a8115074e 0x17422684ed09d2) (w 0x176016815d078e 0xac35c81ed1905 0x3960df8e28816f 0x352405b8521041e)))) (q (q (q (w 0xcbc22a8001054e 0x5040b980cf1b7a 0xac41f983f11b6a 0x113427683a309d2) (w 0x1741d0800183c2 0xac046802d089a 0xbfc13b8186816f 0x176016805d016e)) (q (w 0x2de078802902f9 0x7b46a981cb0ad9 0x1bac31d869f073e 0x2fd409482d10542) (w 0x2342db82708283 0x15420b9cbf50056 0xe7c2de8d530396 0x8540a083a90402))) (q (q (w 0x5cc7458129091a 0xec5fa8bcb1ad2 0x9d413b8bd5079a 0x2340f981ed0ada) (w 0x35a201dc05d0056 0x5063428bc502b2 0x5020b9c59311e5 0x9c4523414183e6)) (q (w 0x5ce47a817317fa 0x50602e803b0281 0x23d440081590fb9 0x80c1cf859282fb) (w 0x234118865b036a 0x5f401681410056 0x7b42b6805d03ee 0xec0ac87bf028a))))) (q (q (q (q (w 0x13941cf817282b3 0x5643e988810236 0xec0fb802b011a 0x5660f6856d00ba) (w 0x201408282b71a89 0xca41ac4173893e 0x127c0b9865b0b7a 0x1fac02e87f7005a)) (q (w 0x7dc0be81590f7a 0x504139805d0076 0x50602e81b90077 0x5400c801b0fdd) (w 0xf4006401b801e 0xa40c1403d81e2 0xec33a802d01da 0x6ec1e6415980ba))) (q (q (w 0x5ce02e803b0cea 0x5cc020c0410305 0x17401d8675007a 0x564086802d0282) (w 0xf60a0802d007a 0x60a086c1f50559 0x432006c00d0026 0x4360a0805d0076)) (q (w 0x114c2f880b718a5 0x3040a0801b001a 0xec33a802d007a 0x3c40ac401b80ba) (w 0x30402040b7805a 0x17401d8675007a 0x10601680b70226 0x5040208c5f0019)))) (q (q (q (w 0x19d4016803d0182 0x32020c05d0076 0x19d40a0803d0182 0x2de016805d0076) (w 0x51c05681bf0ef5 0xa240d9815f0292 0x1c8c54b8a7b12be 0x15b40de81b7033e)) (q (w 0x23413a81eb043a 0x175c08680c10056 0x50433a80c90036 0xb4020805d0076) (w 0xe9a00dc0b7007a 0x364274402d884a 0x15b201dc1430902 0x924272403d83e2))) (q (q (w 0x2aec164805e8083 0xee01d833480bb 0x17e21081b30845 0x2b613b81f31aa5) (w 0x2b43c6815f0ffd 0x9d444440ad8b26 0xf5c5e982d10fb6 0xba419e86e90882)) (q (w 0x16e42f484430992 0x1ffc07f80ad11fa 0xfdc13888e51cba 0x2de32d85bd0bb2) (w 0x81402b8c790a89 0x16f4015886f1112 0x31e422740c191ca 0x47424780c988f6))))))) (q (q (q (q (q (q (w 0x239406082750fb6 0x114c32d87ff015a 0x1f6a060c5ff016e 0x3b425f86c10052) (w 0xea420f8b83019e 0x30444482050a8a 0x16f405b84430c72 0x21bc05684530cb6)) (q (w 0x1b0205bc7ff0056 0x107c5c180ed0052 0x8142358a670582 0x1f6c015886f1112) (w 0xac43788890b06 0xa605b89190ffe 0x17fc47285bf0979 0xa601480b71232))) (q (q (w 0x7bc2b680051be1 0x111c10887ff0056 0x173446140058052 0x8440568915095e) (w 0x160148425000a 0x11c41bb81f70f19 0xd2a060c0ad1186 0x2dc1c48599076a)) (q (w 0x111c22888ab0132 0x109406080050052 0x83448a40c18052 0x2464002890d0182) (w 0x160148425016e 0x2b407982711cb9 0x141c54029800a 0x397409480c8816f)))) (q (q (q (w 0x2dc444827111ca 0x1ffc0568029084a 0x15c4444005800a 0x235407380ad0716) (w 0x1ffc015886f000a 0x9d43ed402991ca 0x2b472e839d023a 0x1ffc015886f01ce)) (q (w 0x235447280290762 0x397411f40b7800a 0xa41d880b71112 0x235407380ad11ca) (w 0x1ffc015886f000a 0x1a542c3829c8053 0xf0205bc25f0cca 0x152a05bc0b7044e))) (q (q (w 0x3061d685c5084e 0x2354056842b01e5 0x6bc07b40d9800a 0x3fc11b80d9016e) (w 0x39c44482050182 0x21bc3ff800511aa 0x1a8441688fd0056 0x222410283d3046e)) (q (w 0x1ffc015886f01ce 0x1e3205bc00511aa 0x14f42f08081041e 0x20b421585d10a36) (w 0x235407380ad11fa 0x1ffc015886f000a 0xb8c01385da81b3 0x36437740ed84ca))))) (q (q (q (q (w 0x1ffc015886f015a 0x304236800511aa 0x21bc0738889040a 0x1446a87ff0056) (w 0x103a060c0b70936 0x1b6c4d98a9901da 0x11b437781250886 0x235407380ad0182)) (q (w 0x23f441687ff000a 0x126c015886f1112 0x9c401485ff016e 0x19a416240058052) (w 0x14542e840298a36 0x306041853c816f 0x230c199847b0a3a 0x1b044b6800300b6))) (q (q (w 0x2f6c1df85f101f2 0x222445588fd105a 0x21bc3ff80d30bfe 0x82c12240d98f6a) (w 0x44076c0cd0d22 0x2b43ff80d301b2 0x2224102843b086e 0x18c015886f04e2)) (q (w 0x1ed421e89190bfe 0x109426880051262 0x18e05882708023 0x11c41c281ed0f19) (w 0x7bc0088915015a 0x1ffc06d843e8023 0x1e32058c8d51262 0x67c37881ed160a)))) (q (q (q (w 0x239405681ef122a 0x85c1d540118022 0x36e455828a81b3 0x7420d82b303f1) (w 0x113c6f684a4803b 0x10ec00e841f0752 0x16e42f48425086e 0x239420387091cba)) (q (w 0x143da80ad11fa 0x36c486819106a6 0xac43780110ada 0xf2416a86c081e3) (w 0x3de001841f0842 0x3dc20387090039 0xc844928470803b 0x22ac00e84250496))) (q (q (w 0x36c4868191015a 0xac43780110ada 0x23f441680b101e2 0x1ed4015886f09a2) (w 0x442b68e6b000a 0x7c094850a803b 0x23f441687ff01a6 0xac4378259015a)) (q (w 0x1ed400e8919087a 0x62c141401f800a 0x34c12c84930786 0x740ca89188163) (w 0x143da802b10de 0x4240cf864481b7 0x2042c28641017e 0x442b680ad105a)))))) (q (q (q (q (q (w 0x7448c843d04b2 0x1ed4015886f01a6 0x172c2e48121000a 0x442b680b101b6) (w 0x1ffc47e801d1232 0x143da802b10de 0x17fc4444011815a 0x4600f88e50022)) (q (w 0x246421e80ad0b85 0x143da8011003a 0x46091847a800b 0x7e0128027094d) (w 0x14e02980550a7d 0x74202ac2050489 0x154a058c43301aa 0xcec14640bf8e96))) (q (q (w 0x1b6c1718027009a 0x110c2a0847b01e6 0x208446f855511ba 0x19a40fe40d58172) (w 0x1b6c3e082e30a4a 0x36e22180f308e2 0x11c200ec01d11e5 0x143c33840f186da)) (q (w 0x6241c740f7832e 0x24f446e40f981da 0x137c596870a81ff 0x137a084c4430dd2) (w 0x13cc38085190b3a 0x4362358a671cb6 0x65c336807f0a59 0x8145b9824504ae)))) (q (q (q (w 0x15208ec0cd0d22 0x16342e8405581ce 0x36e06d814d09be 0x1f120a0c37f08e1) (w 0x52608888651bf6 0x1efc290830f0e15 0xec45e986db0302 0x2e20acc4430dd2)) (q (w 0x2cc2e74173884a 0x16c40b180da8167 0xaa422186e910ce 0x36e1d8846b14ce) (w 0x39c377814d01fd 0x299c28082a901b6 0xec4221846b0c72 0x24416d40db829e))) (q (q (w 0x3600b800c8123 0x1c0a0a6c95d06a1 0x58e27b814f8a2a 0x11ca0bec4dd1211) (w 0x49a0c1c35106ae 0x220c447885b14ea 0x49e22189b306f6 0x22020c1c48d0305)) (q (w 0xfe423b4127824e 0x223c444821f02a2 0xdec24684ad1106 0x48e07f81290246) (w 0x5463bd80430459 0x60a016c02d0459 0x60e09484430dd2 0x61621283a7014d))))) (q (q (q (q (w 0xb9401384290051 0xcdc04281a50172 0xec422186e908ea 0x39c0ee402989fa) (w 0x126c1d94187819e 0x1be42b6418b86de 0x147421a8238832b 0x15b20c5c18b14ea)) (q (w 0x30423d41b3831e 0x38c06e85148183 0x10c53d41b58182 0x1d427d41b789f6) (w 0x22241a3888a8377 0x13bc42641d1911e 0x1484351847283a7 0xcdc59641dd90fe))) (q (q (w 0x8c27e86b501be 0x71c2c0856883c3 0x7e60178b7283e3 0x16a100c44d0459) (w 0x322105c38d13ee 0x83624685b9084a 0x8b2065c69d0195 0x15941d04217841a)) (q (w 0x876007801913ce 0x5b40b8858f1059 0x7e429c813682db 0x101c345844d0276) (w 0xec1f284ba826f 0x33c20f84e915ee 0xea113c3f70e4e 0x1c9c113846315ee)))) (q (q (q (w 0x8cc09d403b87ee 0xec212844d026e 0xa1a09bc4430c72 0x5cc237423183da) (w 0x8c443c887f0ef6 0x118c062856d00f2 0x8b407386ef1cda 0x4de2218639026e)) (q (w 0x128443281e70f89 0x67c3a8813710ea 0x226c02141378056 0x15b404d8539050e) (w 0xbc042807908c6 0x13a4226813b0332 0xfc01584430c72 0xa1c3bd413b826e))) (q (q (w 0x39b403c856d03da 0x110c23d8639018a 0x4ee09d822d01ce 0x21bc09ec13d0f89) (w 0x219443085b10222 0x4dc1cf813b02e7 0xb3c18b41378056 0x33c01785f309d2)) (q (w 0x3da09dc3f70e4e 0x48407bc1af02d6 0x11ec5b9824500fe 0x1444393813b036e) (w 0x101c345820507ee 0x7b43d441998106 0x7e404280790ada 0x1a2c09b8199089a)))))))) (q (q (q (q (q (q (q (w 0x1d457341e7880e 0x7e203ac13b08f6 0x79c03a844d0042 0x79e09b84070d16) (w 0x15b40fcc0790135 0x21ec43c81b70467 0x79c09b813b046f 0x113401782368473)) (q (w 0x820f3c1e70472 0x9f40428a7b08aa 0x6bc296866d032e 0x48402a816b004a) (w 0x101c23d868b009a 0x6be073820507a6 0x11543d08cbd0361 0x223c43c80790ef6))) (q (q (w 0x79c11681af10f6 0xc5a0d7c1370a22 0x2bfc0f3c4e90546 0x6bc11cc06510be) (w 0x4dc13881370056 0xee225803a826f 0x8c43bd8879049d 0x39b4062856d00f2)) (q (w 0x8b407386ef08c6 0x4dc22186390076 0x1ba431d847c8077 0x67c22180cd0ea2) (w 0x6be25087c510ca 0xec015885b0056 0x230c08f87cc847f 0xe7c01d817284bb)))) (q (q (q (w 0x9c401dc02b047e 0x1d40cc823682e7 0xec09b844b0276 0x116c1c8407582e6) (w 0x9f40dd84fb14f6 0x81407c80548277 0x8b407384070d16 0x7e443d40f98422)) (q (w 0x15b42fd80f90333 0x1d411680e70276 0x8e40b9803b026e 0xee015803b02e6) (w 0x118c3c281f3187d 0x2e845fa40759656 0x39b410740f989fe 0x109425686fd12fe))) (q (q (w 0x21ec03c877b01f2 0x4de01d888110fe 0x34c3d0845301f1 0x22403a40f9826e) (w 0x4de2218639050e 0x107c1d480eb1d15 0x110c37484ff1742 0x16e43d640eb819e)) (q (w 0x23e2128453011e 0x22e445d848d05a1 0x23c20f80eb0752 0x33c1cf80d3003a) (w 0x3e422186e9026e 0x2da075c03b0056 0x164041801106f6 0x1bc4441880f10fe))))) (q (q (q (q (w 0x4dc07f80c5009a 0x8b4073847b033e 0x62a05bc03b01d6 0x20840cf80c10de2) (w 0x237445c805711be 0x2dc01d805711d6 0x11ec37881228183 0x21fc43d839f033e)) (q (w 0x30605b803b0182 0x3ae54784910ad9 0x237c0c5807f0369 0x1bc40c188eb1042) (w 0xe7c07580f9833e 0x22ec062820c81d7 0x2dc01d80eb1172 0x21fc093887a81d7))) (q (q (w 0xac06080eb101e 0x22e2060c0b70076 0x15c46e856300b2 0x220402c887a81d7) (w 0x8b407380eb014e 0x16601d80b70182 0x2194430818310b5 0xac02c80b790ce)) (q (w 0x2de42d340598076 0xac047841f0752 0x8b406784070e6a 0x81409b80e701a6) (w 0x8ca047c0590076 0x3ae43d80c1810a 0x4a4272408f811e 0x237407c88b88247)))) (q (q (q (w 0x23c02c803b0246 0x149c0fe810a80b3 0x20c03f81270022 0x21fc43d8a7506f6) (w 0x220c407888f1102 0x67c378808f00b2 0x2da02cc03b0056 0x16601d80590056)) (q (w 0x17ec24881b311e5 0x16401d8881040a 0x2de0a584e4811f 0x203c44180350315) (w 0x38c06e819f0de2 0xd604780b7111e 0x9140b5811d0201 0x1e404181210ada))) (q (q (w 0x101c23d80850d16 0xd40608511040a 0x11c40f68838806b 0x7bc1d4841f084a) (w 0x81445d88c914da 0x23e203873510f6 0x169427981c9029d 0x20641ff818f09aa)) (q (w 0x2de2038735040a 0x38c116808f0ada 0x144406780e701ba 0x23e01a887b0076) (w 0x14b433680b7032d 0x1340908257004a 0x23c23d83d3048a 0x206410284070d16)))))) (q (q (q (q (q (w 0x144401a88c910f6 0x107a01ac05904e2 0x23e229865b0c7a 0x2de44087ad040a) (w 0x1e52060c1ed00cd 0x12e3d787990096 0x196c20f8069021d 0x1314060804b08a6)) (q (w 0x12e1168079040a 0x12c3bd81ed0989 0x34c11680b700f2 0x1cd401d80cf01ce) (w 0x91201dc035080e 0x8145b9812101ee 0x1fc2b6809b0097 0xec23d808500f2))) (q (q (w 0x101c34585110106 0x8b404787a68077 0x81406780e701a6 0x78c133406990f6) (w 0x91402680250096 0x21ec102806908f6 0x1a2c39a863b0076 0xd42888407019a)) (q (w 0x9e201ac05904e2 0x218403c877903da 0x61c01ac0350056 0xda407880fe8077) (w 0xe9c1698235084a 0x6c402587a080b3 0x12041a48425004e 0x1a2c22186db0a0a)))) (q (q (q (w 0x3a54290804d080e 0x3fc21680d480d3 0x2652047c22d08f6 0x141414283490566) (w 0x164116808f00d2 0x1b6c2908e95006e 0x1444221847b0c72 0x1242034c03b006a)) (q (w 0x2a1411a836901e2 0x23e1d3842505a6 0x1e1c108839700e5 0x1dc542823506d2) (w 0x260c238407385a6 0x23c2b6807301ef 0xd41d382d3084a 0xf7415a82f680e7))) (q (q (w 0x62444780d70f42 0x12440768b41040a 0x101c34580370bf6 0x3da047c22d0006) (w 0x8140c280f9851e 0x134400185fb01da 0x1cc01a802b011e 0x63a01dc03b00d2)) (q (w 0x2204479808f840a 0x109409a41018bf6 0x26541c981aa8217 0x42c08ec28f06d2) (w 0x1dc01b85fb0202 0x15b403480350056 0x23c05341018076 0x17ec00280f909a2))))) (q (q (q (q (w 0x1a403980350056 0xee080803b0ada 0x14f447383410ba1 0x109402a802518e2) (w 0x35407f887f1042 0x8b428080ef01b6 0x11ec231803700b2 0xd4c288802b030e)) (q (w 0x110c31c819f006a 0xec20387350d16 0x2dc07886c480d3 0x874212844b0496) (w 0x39c069822d074e 0x1cd401a802b019e 0x1ce034803b080e 0x14441d384450351))) (q (q (w 0x23c2b640a7806e 0x2de00e84911102 0x2afc1af83830a85 0x95403885150e2a) (w 0x1e843bd85970af2 0x81c0c4888b1112 0x2d040f7816f040a 0xf74005856d01da)) (q (w 0x14440778317170e 0x1a2c0cf87230bb2 0x8b40268003080e 0x17ec10886bd014e) (w 0x1cc034803708f6 0x1f1a053c0350076 0x17b425c85bd14fe 0x8144458579084a)))) (q (q (q (w 0x2eac07684e303de 0x844001819f0ea2 0x29c05b80f9003a 0x1cc03480370bf6) (w 0x1ce01580350076 0x1dec1cd8c4317e9 0x1cc2b68077011e 0x2dc07c84251742)) (q (w 0xdc2fd80a7003a 0xd4015803b00d2 0x21940a480da8077 0xac11684430dd2) (w 0x16c061810e80d3 0xda440683210596 0x19442f82bf06ce 0x15641b680030056))) (q (q (w 0xebc034813510ce 0x217c1a98511019e 0xd403283a7045a 0x1ce01d802b10ea) (w 0x27642a082b301ed 0x12fc3e2811110ce 0x110c31c885b00e6 0xd403283a7045a)) (q (w 0x592039c02b0076 0x29e42d87c50236 0x2d040d085230ac1 0x14446fb80a703da) (w 0x17ec01588670006 0x1a409a8c710b76 0x217c1a985110be2 0x1cc5d08035074e))))))) (q (q (q (q (q (q (w 0xee015803b00ca 0x2192034c45d062d 0x1ce015885b093a 0xe7c3e2811f10dd) (w 0x2194039886705fa 0x1d44374863b04e2 0xd40cf8443019a 0x8b4015885b0076)) (q (w 0x29e01a80cf0456 0x2de23d82710b61 0x2da061c05710c9 0x29e015803b014e) (w 0xf1205bc03b04e1 0x1cc43340d58ae6 0x8b405780b701aa 0x29c015885f0076))) (q (q (w 0x1ce01a80cf0456 0xac42d80b70185 0x10b407c407380e6 0x1cc053c0350056) (w 0x62418884f88187 0x10cc06b8259051e 0x1a2c29085050f56 0x30c46e840708f6)) (q (w 0xd402b889b11d6 0x8b4073802b016e 0x29c11640c380e6 0x29e061888f00e6) (w 0x35c11280250b35 0x1e8465e8401099e 0x1a2c02685130a0a 0x29c440840708f6)))) (q (q (q (w 0x30c43c888f10fe 0xec01a822d01ce 0x11ea026c0b700e6 0x2dc026829100b2) (w 0x4a45fa404d806a 0x109427f8ba11d16 0xdc07780ff01f2 0x8b4073847b0a42)) (q (w 0x1cc01d80350056 0x36201dc0b7009a 0x13401d82d3043a 0x232201ac02b006a) (w 0x1a4405f40398072 0x14143d5825916e6 0x39c10287cb0fa2 0x23ac46e803b9136))) (q (q (w 0xa7c149817e809b 0x113401740598532 0x1a6c12e4073844e 0x2d2053c9dd13de) (w 0x2d6015821103de 0x23405bc14709c9 0x74405fc02b006a 0x4d4212828e8187)) (q (w 0x62401580590a5e 0x61405c40d580aa 0x109424040d790fe 0x21fc01480b90a42) (w 0x30a014c879111e 0x4a461f40c38bf6 0x14a427281bd0a42 0x101c34580550312))))) (q (q (q (q (w 0xd4046801b0986 0x85401a40d98056 0x23407380d701b7 0xd400d84c30056) (w 0x121c2a788ea81af 0xd240d283dd0762 0x110c36d82b30526 0x35c06d802881e3)) (q (w 0x144420387350a02 0x130c015808d01ce 0x15b406180350036 0x234047801c8053) (w 0x15b401a85fb0056 0x10945d083cc803b 0x23416b828f1022 0x44a061c02b006a))) (q (q (w 0xcc0188e5703aa 0xac061852f034e 0x10140a284d90006 0x7601a801d1102) (w 0x4d418b829709d5 0x7600e80288063 0x391400e82470061 0x15b200ec02b0052)) (q (w 0x254440403381b6 0x110c36d803310fe 0x7401a801b0986 0x21fc2e787c68067) (w 0x39c22186e9037e 0x7401980ef0a42 0x130c2b680291c8a 0xac01a808d0036)))) (q (q (q (w 0x7b40dc800c803b 0x7401a800d83d6 0x101c34580d48053 0x6c261802b011a) (w 0x15e42ad84b68067 0x10940cf87230ea2 0x222c2fd81351112 0x13640198879111e)) (q (w 0x152019c0350052 0x1a2c43c8a250312 0xcc35e84070062 0xac046801b0986) (w 0xce01a802909b2 0xa640f685051975 0x139406c85210252 0xa400e80e701e2))) (q (q (w 0x23400d84c30066 0x86a00ec02b006a 0x2e421284810166 0x7443c888f10fe) (w 0x67c22187510dd2 0x130c015808d01ce 0xa401980350036 0x2e1c1ca82f6803b)) (q (w 0x14140ab821a80ab 0x25644d8cbb0f0a 0x2ce28282771911 0x55c3d085050f8d) (w 0x30e43c877b02b6 0x1484094889b01dd 0x30c00e84e501ab 0x234019802900aa)))))) (q (q (q (q (q (w 0x39200ec0350056 0xac04680e7028e 0x7401a801b0986 0x105422d8316803b) (w 0x2bf41d2402983ce 0x9dc5fa403389d6 0x35e0ab87c703d6 0x15b405f80d98136)) (q (w 0x15b200ec035003a 0x130c073800d0b6a 0xd4015808d0036 0x57c0fb877a81b7) (w 0xd400e80db1102 0x39610a80d081b7 0x1dec3e383a31bb9 0x10243d0815b02aa))) (q (q (w 0xaf40ac40f190f2 0x26e4274887b064a 0x69421282e5135a 0x23407385110172) (w 0xec444188790056 0x7406d80f110fe 0xd400d84c3017e 0x2fe0fb80c2803b)) (q (w 0x3fa056c0ad11e5 0xff206dc12904a6 0x2b406085af188e 0x30601a849102be) (w 0x3c6734816d0405 0x2b407bc1470a99 0x741cf856d006a 0xe7c13880c0815b)))) (q (q (q (w 0x2fd2056c01d015a 0x1dec060c27703e6 0x220407cc14502be 0x36f2056c035015a) (w 0x4740d580ff884a 0xd42b6808d00ee 0xfb2080c0ad0056 0x3c46f8410b810a)) (q (w 0x2342b6810101e3 0x96a080c02b006a 0x4541ef8a1519f6 0x32541e383dd05ee) (w 0x7413880b303d6 0x2ce01a80ad00aa 0x15405981770145 0x2ce01a8101015a))) (q (q (w 0x9dc033815b0f35 0xe64155809080cf 0x2ea048c1eb04ee 0x109421f817d004e) (w 0x68c12182b904ae 0x73c0e381e90312 0x8bc13584cb0382 0x7b4137856f0672)) (q (w 0x7ac048852105f2 0x1cfc00e827101ce 0x18ec203868b033e 0x23400d84c3019a) (w 0x9e056802b006a 0xd40f581ed00cd 0x2440f680a28123 0xd408080b3004e))))) (q (q (q (q (w 0x3d2013c01d073e 0x2c842a48425051e 0xac0468393135a 0x29e05388b88123) (w 0x15b42358331010a 0xac722809104e2 0xd400e80ad004e 0x6c66f8c368167)) (q (w 0x2cc08589ab08c2 0xd42b68e450122 0x7bc056802b004e 0x9e00e839f004e) (w 0xa3c0d381d306c1 0x36f41ca82bf084a 0x1c6401388890186 0xac01a808d08d6))) (q (q (w 0x9c2b68e29015a 0x9c445803501b2 0x34200ec01d073e 0x9c00e80bf1c5e) (w 0x21c200ec035015a 0x9e2f5886f055e 0x9a002c00511e5 0x29545b84027811e)) (q (w 0x740158026806b 0x9e2b68271000a 0x1401585b10a99 0x80a048c0270ada) (w 0x2b609487831042 0x239a059c1cb09b5 0x8f405940bb841a 0x244056847b0a8e)))) (q (q (q (w 0x3dc013856d000a 0x2c9a013c0050ada 0x2bfa048c36b167e 0xc2c04880ad83da) (w 0x17ac2ee8b290382 0x21c44368027000a 0x7423587190056 0x32411640b384e2)) (q (w 0xef424e848d084a 0x21942d880270922 0xc9a059c02b0166 0x2fe00e8a3f04ee) (w 0x16a42d283db0771 0x14f436880bf09e2 0x101c39a80e701c6 0x5b410281210252))) (q (q (w 0x15f40e384cc817f 0x12c27885a512b6 0x2dcc12280250a1e 0x1a2c0ef816d017e) (w 0x48409284070e6a 0xb340034025840a 0x16f41ed83b90d9e 0x7c42d485a50326)) (q (w 0x243c41884e709e2 0x1c243458205004a 0x11ac38c84070e6a 0x4840928129003a) (w 0x2cc013800504e2 0x1d442ae8250800f 0x1d2012c8df033e 0x9429e80e300e2))))))))) (q (q (q (q (q (q (q (q (w 0x1e0c41085790ed6 0x140948007128a 0x67c39180270922 0x7405984430c72) (w 0x962728270800f 0x21a025c20d11c5 0x18fc2ae89510816 0x15aa03ac50d0a2a)) (q (w 0x237c03a8051009e 0x1bc42bc820d0ed6 0x11ac38c819f0e46 0x77c002816d009f) (w 0x11ec07180dd0922 0x8b4012804b0176 0x9c24880070dde 0x7405984430c72))) (q (q (w 0x17ec003c027001a 0x9dc0f58e8a804f 0x12e09480270a42 0x219203ac5fb0b61) (w 0xac2728867042e 0x37c04b8108810f 0x202c4338865010e 0x8c272886d10d2)) (q (w 0x157c00e802b08f6 0xe7c013804b000e 0x355c1224023800e 0x4a401a404b810a) (w 0x101c345856d0056 0x139401ac205003a 0x58a043c023004e 0x21c1cf409782e2)))) (q (q (q (w 0x14ac2f64087800e 0x502059cc43083e 0x27428a40bb8872 0x21d405d851d189a) (w 0x8b410583d50166 0x17ec43284df03c2 0x33c040807d0b82 0x1dc23d88610ef2)) (q (w 0x110c3748075010a 0x217c2b6855f00ca 0xac438880b10d2 0x1c0118867073e) (w 0x36a011c02b010e 0x8542b684e503da 0xac0118027011a 0x7bc003c007073e))) (q (q (w 0x52c13882848047 0x15b404784430c72 0x11ec11e84da804f 0x15b40e580270a8e) (w 0x17e159805e804f 0x2c3a013c1f7004d 0x8c013802b03ee 0x2952013c007000a)) (q (w 0x52c2b682450bf6 0x81409484070d16 0x74013802309ca 0x9c1cf80878056) (w 0x21943198366813b 0x21843bc85fb072e 0x1ba403a808500ee 0x8c04e856d0886))))) (q (q (q (q (w 0x8e013802b000e 0x8c015808710cd 0x8c1cf80268047 0x9e00380e50047) (w 0x7bc03ac0f70ad9 0x21e0118007000a 0x1e2a04ec1470045 0x140c0e140bf83ee)) (q (w 0x90c04b80e107b2 0x1f405f81910126 0x101c34587090102 0x23400d84c301ce) (w 0x15b404e80978056 0x9c043855f03de 0x8c003801d02be 0x142488074804f))) (q (q (w 0x81403b809680eb 0x2740f7856d052a 0x39c01380750abe 0x8c00d84c3011a) (w 0x1e003801d0056 0x8e00381611101 0x329c20582e70931 0x177c28a812f0aea)) (q (w 0x3b45a082070312 0x203c44184690006 0x101c384819f0de2 0x7c17a805303be) (w 0x9e1a988871112 0x21fc0088b050bbd 0x7c0118353004e 0x203c17a80530296)))) (q (q (q (w 0x2224440885b110e 0x74015819f0de2 0x460ef80071116 0x1d442bc848d06b5) (w 0x44138887f033e 0x1c44588891102 0x7e00381988023 0x307a011c05f0ae9)) (q (w 0x12411084cd0a1e 0x7a45a082dd0382 0x7c0118189031a 0x2224443880f1106) (w 0x37407180cf1116 0x216c377822d08f6 0x1c22186390022 0x13a00fc01d0056))) (q (q (w 0x374116801f04e2 0x4423d86ef01c6 0x216c443880f03be 0x110c31c88891102) (w 0x1c445801d0056 0x37405e82c28023 0x71200fc0e701c6 0x914040820703fe)) (q (w 0x1e82011c4070d16 0x39c069822d0dda 0x14dc44785dd0046 0x220c2c8857f0a62) (w 0x64420387091112 0x74443802b10b6 0x21fc0a5820c8047 0x2204073822d04e2)))))) (q (q (q (q (q (w 0x15b4011802b10b6 0x9e003888b0022 0x20403e82230b35 0x9c23d82450486) (w 0x442b681910046 0x101c345885b110e 0x1c445801d0056 0x46003888101f2)) (q (w 0x44068800704da 0x146a011c39f0023 0x2cc26f888f0176 0x264105887f07aa) (w 0x38a42e085770bf6 0x1dc3bd814b00fa 0x2204407888310f2 0x33c44580230022))) (q (q (w 0x34c3d080e7045a 0x9e003802b10b6 0x1c2405d801f1451 0x1224035401f880e) (w 0x12622980b30bf6 0x2a143bd80c103b9 0x7c159806f00a2 0xd4c024888f1452)) (q (w 0x8c4408887101e 0x101c38486e91116 0x1e84073822d019e 0x110c008885b01a6) (w 0x66400e802b000e 0x7e013856d000e 0x12444785bf09c1 0x740cf873f0046)))) (q (q (q (w 0x1e84073822d019e 0x7c11d801101a6 0x664015800710b6 0x7e00380270ada) (w 0x1bc44408b050135 0x67c00885fb10fe 0x182013c0071116 0x118c013856d0182)) (q (w 0x18e401180110bf6 0xac003801f0886 0x1c44080f9003a 0x15b200fc1ef0023) (w 0x44003801f04da 0x4d42cf8c66800f 0x8b428283dd089a 0x1c06780e7005e))) (q (q (w 0x46015885b10f2 0x223c63282410f41 0x118c07783050a0a 0x21e400380110bf6) (w 0x110c31c885b110e 0x222c075801d0056 0x10742cf8114803f 0x8b422684ed09d2)) (q (w 0x33c00380e7005e 0x7c00381af0047 0xc12013c5fb0056 0x1c09485211136) (w 0x17ec013847b0093 0x15c026404f803e 0x11ea026c00709a2 0x13c116804d01aa))))) (q (q (q (q (w 0x9c2fd801f000e 0x1342d8847a809b 0x9e01585fb004e 0xac0328dbd161d) (w 0x1eac0588240809b 0x15c3c189451d2a 0x9c1cf404f88f6 0x8b42268134804f)) (q (w 0x14600380e7005e 0x2bdc1d283010225 0x8b422a844d09da 0x33c00380e7005e) (w 0x39c039822c80a7 0x1f1202fc5fb000e 0x17c250886508fa 0x1d44374863b0bf6))) (q (q (w 0xac1948443019a 0x17e1cf801f000e 0x6240f481c104cd 0x101c3458205048a) (w 0xd2035c0cd0c76 0xac23d85b10462 0x7c013805f0bf6 0x10c050822c806b)) (q (w 0x2514062889b1042 0x11ec02b82870a42 0x17ec01a8007003a 0x7e00f802700be) (w 0x232401080390775 0x3452010c8c51182 0x110c31c828505ee 0x17ec00881ef0ada)))) (q (q (q (w 0x9e00f80070726 0x10c401781ef0099 0x7c1a981e50726 0xec1164035800e) (w 0x16c406a804911d6 0xe6003802b0252 0x9c01c803508f5 0x75c0ec40278bf6)) (q (w 0x162419181ef194a 0x7c003801d004e 0x3f4163805a804f 0x33c057814300ba) (w 0x9e013839e806b 0x1254098403981d6 0x128443285b10f8a 0x1ac0db856c8077))) (q (q (w 0x1260038073000e 0x8b407381f7050d 0x1c01c803b0092 0x7c01385fb0056) (w 0x226c091885e803f 0x17ec015801f10f2 0x3fc05c401f873e 0x6c261887f0186)) (q (w 0x35402a8094804f 0x130c07380270252 0x7c015808d0036 0x17ec01384e5000e) (w 0x6c26180e7000e 0x9e015801f011a 0x1e421281e70ef5 0x1c443887b0a76))))))) (q (q (q (q (q (q (w 0x6c04684c301ce 0x21ea01cc01d0056 0xee443887f0e5e 0x110c36d85fb016e) (w 0x130c073801d004e 0xac00f808d0036 0x1261098006804f 0x17ec07281cd0075)) (q (w 0x39c00e80270092 0x7c046801b0986 0x141430f401f8056 0x19a013ccbb0f0a) (w 0x7c1cf403b83d6 0xc0450a80a2803f 0x13a457b83a50956 0x214010404989da))) (q (q (w 0x13606b877a8043 0x67c39f82ff0041 0x45c0364021849e 0xe1c02bc3ef08f6) (w 0x45400180550046 0x1c25584eb09d2 0x1e429d815080b7 0x109402d887b00a6)) (q (w 0x221c00384ab09d2 0x176015885b003a 0x5ec1b5857d0d11 0xbd42ba80e10566) (w 0x1dec038850f0b36 0x624121822303da 0x11ec04f81191682 0x1a44001802301da)))) (q (q (q (w 0x1c642038709019a 0x221c407888308d6 0x2224015885b003a 0x1743e38199003e) (w 0x1ac138405d9116 0x44402d805f80a6 0x16e02e802b000e 0x3b4033c20504e1)) (q (w 0x1ae001801f0046 0x371c25f81fb0069 0x4d403580650f8a 0x1c01584430c72) (w 0x17201ac05b00ba 0xd4056803500be 0xec05140358056 0x15409a8dc703f6))) (q (q (w 0x121425982708077 0xea40f680330686 0x13a427584251532 0x122019c4430db6) (w 0x12ac0f680a303f6 0xec01c80330952 0xd400d84c3011a 0x1192019c02b000e)) (q (w 0x2bf45c38af900ae 0x3bc240830500a2 0x1c08884ab0982 0x2a001c0030056) (w 0x1532005c00700aa 0x14443787c50236 0xac00f800b0022 0xe019856d0006))))) (q (q (q (q (w 0x3dc0d5815b0f69 0x23400f80070186 0x10fc15989950056 0x4d46e3842503f6) (w 0xc00d84c3011a 0xcc2b6802b000e 0x12c0338e288007 0xac066869100a6)) (q (w 0xc019856d003a 0xcc2b6802b0fce 0xc0c61b40038006 0x8a409a833f09d6) (w 0xc00f83930812 0x7bc4ed400b800e 0x2c001803383ee 0x1e84120888e8007))) (q (q (w 0x112005c8871116 0x245934035872a 0x2601582090cba 0x1dc1fa87a90485) (w 0xacc01a80090ada 0x8b4066843f0d22 0x1204182802f084a 0xac08880ef0a0a)) (q (w 0x7c00e8003000e 0xbc07382008013 0x8e011847a806b 0x21bc432811f0f89) (w 0x18ec3a880110046 0x3340cf847b0dd2 0x1484015801f0886 0x1eaa008c0090006)))) (q (q (q (w 0x11cc3c081fb02aa 0xacc1b1830b068a 0x2e1c2128487087e 0xc29083951b7a) (w 0x110c37484c3011a 0x8e003802b0036 0x11cc18581db0121 0xf7407b84870ada)) (q (w 0x9c051856f0186 0x6c22186e90046 0xac00485210022 0x7c00e8003000e) (w 0x1094027800a8013 0x93c237822d015e 0x444001804305fe 0x2e00e80070056))) (q (q (w 0xbc073815d0459 0x46003802b0222 0x54c143819d0189 0x24001800b0022) (w 0x83a005c4430c72 0x130c00e80090042 0xac088800b0036 0x1341e5400b800e)) (q (w 0x7ac13b84c68023 0x2e004800b0432 0xbc07380010459 0x2c290800708f6) (w 0x4f443040018006 0xac000886f10ca 0x2c2908009003e 0x333425d40018006)))))) (q (q (q (q (q (w 0xd427484ed15ee 0x1484004800708f6 0x2bfc00080030016 0x6004802b0002) (w 0x7b42b680f11c51 0x2400f802b011a 0x1e4023401d8002 0x742b78011014e)) (q (w 0x24005800108d6 0xca000c003003e 0x600080070426 0x7b43bf4003806e) (w 0x1e04280790ada 0x400380031125 0x1faa001cbeb0003 0xc12440078002))) (q (q (w 0x396a001c0070bf6 0x922004c0e902f2 0x18ec333400b97d6 0x1c2b680cd00ce) (w 0x2c00087ff03da 0xe00080070006 0xac0cd8bb11669 0x1fd43fb84430dd2)) (q (w 0x1e00080030bf6 0x2e59a8bb10bd1 0x14001800101f5 0x1e00381ed0ada) (w 0x43fb800b0fe9 0xc00384430dd2 0xdb41a7895c8007 0x1ff4203870906a2)))) (q (q (q (w 0x1a2424240078002 0xea400384870c0a 0x1ff427885a50b52 0x11ac38c84070e6a) (w 0x125c3de40078002 0x4640282b70017 0x4405a832b063d 0x67c391856d000e)) (q (w 0x1fac10280050fee 0x18ec10286670002 0x1400087eb019a 0x87c0164007822e) (w 0x4622189b301e6 0xc2fd800704e1 0x1e00087eb004a 0x26cc2b68b051525))) (q (q (w 0x43b887f50886 0x43c0638cdc803b 0x33c44f81070f2e 0xac3fe80610322) (w 0x7e21280010fd6 0xa0421380e90219 0xe9c402822d0762 0x1ef400f85110022)) (q (w 0x11f440084250702 0x20dc58284ad0bd2 0x26cc3748205003a 0x33431d86910886) (w 0x1f8c3fc819f0ea2 0x1c3fa87f70fd6 0x157c00180010ee2 0x7bc0a6401d873e))))) (q (q (q (q (w 0x43fb856d106e 0x4406588048043 0x534212862b0ffa 0x4fc0108837095a) (w 0x1fdc3fa801d000a 0x110c4d980010fd6 0x1c00180cd0cfe 0x1e00087e88007)) (q (w 0x401580030fd1 0x11f45f587bc8007 0x1ba431d87510ee2 0x110c066819f06ee) (w 0x1fac3fa87f10336 0x17ec3fb80010056 0x15b2008c0030002 0x178c002401d8cce))) (q (q (w 0xc00087f11002 0x8600087f70022 0x1fac10281ef0039 0x14066863b0002) (w 0xe7c008c0210022 0x8600087f6803b 0x17a417983771849 0x1ba413887f50a3e)) (q (w 0x43f587f10886 0x44001801d0042 0x292001c02b000e 0x1fac3fe8a3514ca) (w 0x101c39a8001000f 0x1a41ee401184e2 0x1e5c2128240803b 0x47c3de85050902)))) (q (q (q (w 0x1ff440287ff0fea 0x1ba400087eb1002 0x1d44066863b0886 0x932008c011033e) (w 0x1dc417d82a708ba 0xdb41bc84eb09da 0x1ffc3f8853307a2 0xac40087fd100a)) (q (w 0x2852008c0010022 0x13b427482fb0602 0x1041cf402188be 0x9607785fb0047) (w 0x29ec013c4970ad9 0x1fd423e87bd049e 0x1fac012839f0bf6 0x33431d85d30dd2))) (q (q (w 0x4400819f0ea2 0xc2012c0010fde 0xd6c3fa848715fa 0xb607787bd023e) (w 0x1fc440085710ee1 0xa424382f2805f 0xb4017824f082a 0x43f5832b0ffe)) (q (w 0x33431d84430dd2 0x96012819f0ea2 0xcc4126803f04f5 0x9c43fa811f0f7a) (w 0x1cd400382130fe2 0x101c374863b0ea2 0x1ffc22180cd033e 0x43f587fd100a)))))))) (q (q (q (q (q (w 0x325417d40078056 0x42308417067e 0x17ec0b387f48053 0x467088050fd6) (w 0x740318796805b 0x760008135084a 0x1e5c21281b104e1 0xa9c22a81e7045a)) (q (w 0x743f885710ee2 0x43ff88051002 0x14141828374803b 0x15b2017c11f0f7a) (w 0x1fc41be811f0016 0x1fac00e87f5005e 0x1ba43ff88051002 0x1d44066863b0886))) (q (q (w 0x42358719033e 0x76593856c8017 0x15b2017c4e30ad9 0x31fc2b640318556) (w 0xd6055856c8067 0x15b201bc1eb0ad9 0x6c261400d801a 0xe7c53286d48037)) (q (w 0x17ec3fa84070e6a 0x43f580030036 0x14dc1c283ce8073 0x1a5c330825f02d2) (w 0x914074859d0a1a 0x171c0138191113e 0x1b543af812d0256 0x6c10283b109ca)))) (q (q (q (w 0x8c1cf81390fc6 0x1fac40085fb0fea 0x67c39185d90ffa 0x1cd436b80cd0d22) (w 0xc00087f7080e 0x7c1db40278072 0x197c0b480890116 0x91409680e90a4e)) (q (w 0x1f8c10284e50206 0x644049819f0de2 0x33434887fd01a2 0x8c09c88370fea) (w 0x9c3fb87eb0bf6 0xe7c00080030036 0x1ff4315800c803f 0xc066867f0ffe))) (q (q (w 0x7e00087eb003e 0xa013c3b10501 0x1cd4004400d801a 0x101c013812d0256) (w 0x1fd441b83b1089e 0xc00d80390bf6 0x8142af87e30a22 0x400f8ce10fd6)) (q (w 0x9c404780048007 0x400687eb0006 0x140e581ac8013 0x1164400401b8fea) (w 0x2400d8837156a 0x67c3a880050fd6 0x1fa40008003001a 0x1ea001c0010056))))) (q (w 0x34fc1f584e90896 0x17ec3fa802305de 0x1b6c3f5802b0042 0xc0008ce10886) (w 0x1600087ef005a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1523743),(1,1835194),(2,15772106807),(3,614091105900292575876185800759),(5,74962256307228410300022839),(8,614090803668837672218892124215),(9,12080971915),(11,12080971923),(14,1035927981262946350),(18,9187559536326004391991),(20,1121528813467484346),(21,183),(23,873778601320824878),(24,12080701486),(25,127005002620974),(26,127008760995886),(27,1384494),(30,16174424110),(44,136355549864131),(84,1085491220087111710),(130,7584178268),(153,60149737269758787654810196241998233606),(186,12080996520),(192,104584701379487241093767187),(202,1040455772025577518),(207,413),(260,1053962173465280650),(264,15705333875),(270,136903627661494),(317,1085491220020125890),(318,13826023471),(338,109412029935226482185691215),(381,123709890822174),(396,4243233072146943696927),(442,963853891261620254),(453,1532018),(524,1085491220019953817),(545,428),(565,416),(634,194621209362531),(650,1841990940500246534),(834,98967322066972),(856,1080944184179867760),(860,1859771),(877,3514711),(884,3514715),(908,3416427),(917,107212048482320),(948,85771571027996),(1230,12080783472),(1237,1085496168560730313),(1646,16174710814),(1676,1711429987989151773),(1705,128654941421674),(1727,128652524994607),(1728,119856431841327),(1785,131951059927087),(1861,119858848399450),(1869,98967321968656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2577395 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0xc00280070021 0xa003c0010fde 0x1062004c0050016 0x244d5800105f6) (w 0x2e00380050006 0x2014054827b06e9 0x400489ab0016 0x1fbc0038003000a)) (q (w 0x9400140058002 0x140018029000a 0x43f480010fde 0xe13080018056) (w 0x2002c5fd0001 0x9cc00040078bfe 0x2e13a80008013 0x2006c38b0001))) (q (q (w 0xc09940018d72 0x7400480308007 0x2401b81748023 0x4601580110037) (w 0xd400b8013005d 0x2400280110422 0x34008801b0066 0x4e24a8d808023)) (q (w 0x354c7458d190d09 0x1d444ce800b03e6 0x5e0038005033e 0x1da46bf80130209) (w 0x1c00b8df30016 0x3a6a005c011000a 0x4403b81f703ea 0x240058cdd0016)))) (q (q (q (w 0x1400382088013 0x3e00780088017 0x22008c2930011 0x640044013802a) (w 0x5e4098008802b 0x16200cc27d0011 0x40048195043a 0xc6427a40018022)) (q (w 0x20c00185150e06 0x1ba438c818100fe 0x225c221846b0db6 0x6400280011156) (w 0x224c3f780071136 0x600b80090a22 0x1c44d82a50019 0x14455846b0e32))) (q (w 0x445386b11126 0x3c00980150012 0x9f401e872a8003 0x444987ef00f2) (w 0x44005800f0012 0x26 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h7 h55 h59 h61 h62 h79 h80 h92 h95 h96 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u94 := (R (R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1657 u80 80) u92 92) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u86 := (R u94 (R u88 (R u82 Z1113 82) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have good : Claims4 f s2577395 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3977 u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1242,Z2177,(R (R u125 Z3175 125) u126 126)⟩,⟨⟨(R u7 Z317 7),Z4056,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u63 Z1571 63),(R u125 Z2319 125),Z3553⟩,⟨⟨Z569,Z4145,Z569,Z569⟩,(R u98 Z1838 98),(R u34 (R u18 Z2551 18) 34),Z3773⟩,⟨(R u82 Z907 82),Z2029,(R u62 Z2762 62),Z3906⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3997,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1288,(R (R Z2221 u111 111) u123 123),(R u63 Z3272 63)⟩,⟨⟨(R u1 Z424 1),Z4088,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u98 Z1731 98),(R u62 Z2348 62),Z3596⟩,⟨Z630,Z1880,Z2624,Z3823⟩,⟨Z961,Z2056,Z2922,Z3924⟩⟩,⟨⟨⟨Z185,Z4020,Z185,Z185⟩,(R Z1364 u59 59),Z2247,Z3412⟩,⟨⟨Z486,Z4108,Z486,Z486⟩,Z1766,(R u63 Z2390 63),Z3666⟩,⟨(R u94 Z716 94),(R u34 Z1922 34),Z2670,Z3859⟩,⟨Z1023,Z2093,Z2968,Z3942⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4038,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1447,Z2269,Z3471⟩,⟨⟨Z528,Z4126,Z528,Z528⟩,Z1799,Z2460,Z3733⟩,⟨Z788,(R (R Z2005 u111 111) u119 119),Z2706,Z3881⟩,⟨Z1140,(R u34 Z2137 34),(R Z3093 u59 59),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3982,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1254,Z2185,(R u62 (R (R Z3199 u30 30) u61 61) 62)⟩,⟨⟨Z353,Z4060,Z353,Z353⟩,Z1659,Z2330,Z3574⟩,⟨⟨Z588,Z4149,Z588,Z588⟩,Z1850,(R u98 (R u82 Z2577 82) 98),Z3787⟩,⟨Z917,Z2040,Z2782,Z3911⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4002,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u94 (R u82 Z1319 82) 94),Z2226,Z3321⟩,⟨⟨(R u65 Z443 65),Z4093,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u98 Z1737 98),Z2357,Z3632⟩,⟨Z634,Z1888,(R Z2643 u119 119),Z3829⟩,⟨Z966,Z2064,(R (R Z2938 u59 59) u61 61),Z3929⟩⟩,⟨⟨⟨Z194,Z4024,Z194,Z194⟩,(R (R Z1388 u92 92) u95 95),Z2254,Z3437⟩,⟨⟨Z498,Z4112,Z498,Z498⟩,Z1777,(R u63 Z2398 63),Z3684⟩,⟨(R u7 Z729 7),(R u98 Z1942 98),Z2679,Z3863⟩,⟨Z1037,Z2103,(R u62 Z2977 62),Z3947⟩⟩,⟨⟨⟨Z275,Z4042,Z275,Z275⟩,(R (R Z1470 u30 30) u61 61),Z2276,Z3495⟩,⟨⟨Z532,Z4130,Z532,Z532⟩,(R u34 Z1810 34),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3739⟩,⟨(R Z798 u32 32),(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z2722 u55 55) u61 61),Z3885⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R u98 Z2152 98),(R (R Z3118 u123 123) u128 128),(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3986,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1262,(R Z2196 u59 59),(R u63 Z3236 63)⟩,⟨⟨Z406,Z4079,Z406,Z406⟩,(R u34 (R u1 Z1669 1) 34),(R u62 Z2335 62),Z3579⟩,⟨⟨(R Z615 u92 92),Z4155,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1860,Z2594,Z3794⟩,⟨Z935,Z2044,(R Z2880 u55 55),Z3915⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4009,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u94 (R u82 Z1332 82) 94),Z2231,Z3328⟩,⟨⟨(R u65 Z450 65),Z4097,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u98 (R Z1745 u66 66) 98),Z2368,Z3639⟩,⟨Z651,Z1903,Z2647,Z3833⟩,⟨(R u18 Z973 18),Z2076,Z2947,Z3933⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4028,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z1393 u95 95) u123 123),Z2258,Z3456⟩,⟨⟨Z516,Z4117,Z516,Z516⟩,Z1781,Z2435,Z3706⟩,⟨(R u7 Z742 7),Z1955,Z2690,Z3873⟩,⟨Z1044,Z2115,Z3001,Z3951⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4046,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u125 (R u94 Z1482 94) 125),(R Z2299 u61 61),Z3505⟩,⟨⟨Z547,Z4135,Z547,Z547⟩,(R u34 Z1815 34),Z2499,Z3758⟩,⟨(R u18 (R u1 Z840 1) 18),Z2016,(R u125 Z2743 125),(R Z3897 u79 79)⟩,⟨(R u88 Z1218 88),(R u98 Z2160 98),(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z3969 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3993,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1274,Z2211,(R u63 (R u62 Z3266 62) 63)⟩,⟨⟨(R u1 Z417 1),Z4083,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u98 (R u65 Z1695 65) 98),Z2342,Z3589⟩,⟨⟨Z620,Z4160,Z620,Z620⟩,Z1872,(R (R Z2616 u55 55) u59 59),Z3803⟩,⟨Z948,Z2051,(R u88 Z2904 88),Z3920⟩⟩,⟨⟨⟨Z146,Z4013,Z146,Z146⟩,Z1343,Z2240,Z3337⟩,⟨⟨Z471,Z4104,Z471,Z471⟩,Z1754,(R Z2379 u126 126),Z3651⟩,⟨Z671,(R u34 Z1911 34),Z2655,Z3840⟩,⟨(R u82 Z1000 82),Z2086,(R u125 Z2957 125),Z3937⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4032,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1404,Z2265,Z3463⟩,⟨⟨Z521,Z4121,Z521,Z521⟩,Z1792,Z2450,Z3721⟩,⟨Z781,(R u7 Z1965 7),Z2696,Z3877⟩,⟨(R Z1070 u86 86),(R u34 Z2122 34),Z3071,Z3955⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4052,(R u7 Z309 7),(R u7 Z309 7)⟩,(R (R u94 (R Z1551 u86 86) 94) u126 126),(R u125 Z2308 125),Z3538⟩,⟨⟨(R Z559 u79 79),Z4139,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u98 Z1828 98),Z2537,Z3762⟩,⟨(R u82 (R u65 Z866 65) 82),Z2021,(R u62 Z2755 62),Z3901⟩,⟨(R u88 (R Z1231 u86 86) 88),Z2171,(R u127 (R u125 Z3163 125) 127),(R Z3973 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3978 u79 79),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1247,Z2179,(R u62 Z3188 62)⟩,⟨⟨(R u7 Z318 7),Z4057,(R u7 Z318 7),(R u7 Z318 7)⟩,(R u63 Z1572 63),(R u125 Z2322 125),Z3559⟩,⟨⟨Z571,Z4146,Z571,Z571⟩,(R u98 Z1839 98),(R u34 (R u18 Z2557 18) 34),Z3774⟩,⟨(R u82 Z909 82),Z2030,(R u62 Z2767 62),Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3998,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u18 Z1290 18),(R (R Z2222 u111 111) u123 123),Z3317⟩,⟨⟨(R u1 Z426 1),Z4090,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u98 Z1732 98),(R u62 Z2349 62),Z3611⟩,⟨Z631,Z1881,Z2630,Z3826⟩,⟨Z962,Z2057,(R (R Z2933 u59 59) u61 61),Z3926⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4021,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1366 u59 59),Z2250,Z3417⟩,⟨⟨Z489,Z4109,Z489,Z489⟩,Z1768,(R u63 Z2392 63),Z3670⟩,⟨(R Z719 u80 80),(R u98 Z1932 98),Z2671,Z3860⟩,⟨Z1025,Z2094,Z2969,Z3943⟩⟩,⟨⟨⟨Z247,Z4039,Z247,Z247⟩,Z1461,Z2271,Z3488⟩,⟨⟨Z529,Z4127,Z529,Z529⟩,(R u34 Z1800 34),Z2461,Z3735⟩,⟨Z790,(R (R Z2006 u71 71) u111 111),Z2707,Z3882⟩,⟨(R u7 Z1141 7),(R u98 Z2145 98),(R Z3094 u59 59),(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3983,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1256,(R Z2191 u59 59),(R u62 (R (R Z3200 u30 30) u61 61) 62)⟩,⟨⟨(R u7 Z362 7),Z4061,(R u7 Z362 7),(R u7 Z362 7)⟩,(R u34 (R u1 Z1663 1) 34),Z2331,Z3575⟩,⟨⟨Z590,Z4150,Z590,Z590⟩,Z1852,(R u98 (R u82 Z2583 82) 98),Z3789⟩,⟨Z922,Z2041,(R (R Z2804 u86 86) u126 126),Z3912⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4006,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1322 82),Z2228,Z3323⟩,⟨⟨(R u65 Z446 65),Z4094,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u98 Z1739 98),Z2359,Z3633⟩,⟨Z637,Z1892,(R Z2644 u123 123),Z3830⟩,⟨Z967,Z2065,(R u125 Z2943 125),Z3930⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4025,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2255,Z3439⟩,⟨⟨Z501,Z4114,Z501,Z501⟩,Z1778,(R u63 Z2399 63),Z3686⟩,⟨(R u7 Z735 7),(R u98 Z1943 98),Z2680,Z3864⟩,⟨Z1038,Z2106,(R u62 Z2978 62),Z3948⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u86 86),Z4043,(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,(R (R Z1471 u30 30) u61 61),Z2277,Z3496⟩,⟨⟨Z541,Z4131,Z541,Z541⟩,(R u34 Z1811 34),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3741⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z2724 u55 55) u61 61),Z3886⟩,⟨(R u96 (R u88 Z1213 88) 96),(R u98 Z2154 98),(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z3965 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3990,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1264,Z2198,(R u63 Z3246 63)⟩,⟨⟨(R u1 Z408 1),Z4080,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u98 (R u65 Z1689 65) 98),(R u62 Z2337 62),Z3582⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4156,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,Z1866,Z2597,Z3799⟩,⟨Z937,Z2045,(R (R Z2881 u24 24) u55 55),Z3916⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4010,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1334 82),Z2233,Z3331⟩,⟨⟨(R u65 Z452 65),Z4098,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1746,Z2370,Z3641⟩,⟨Z653,Z1905,Z2652,Z3835⟩,⟨(R u18 Z974 18),Z2077,Z2948,Z3934⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4029,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1398,Z2259,Z3458⟩,⟨⟨Z518,Z4118,Z518,Z518⟩,Z1789,Z2440,Z3716⟩,⟨Z747,Z1958,Z2691,Z3874⟩,⟨Z1046,Z2116,Z3007,Z3952⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4047,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u96 (R u94 Z1527 94) 96),(R Z2300 u61 61),Z3524⟩,⟨⟨Z548,Z4136,Z548,Z548⟩,Z1824,Z2511,Z3759⟩,⟨(R u82 (R u65 Z859 65) 82),Z2017,(R u125 Z2744 125),Z3898⟩,⟨(R u96 (R u88 Z1225 88) 96),(R u98 Z2161 98),(R (R Z3123 u92 92) u128 128),(R Z3970 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3994,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1277,(R (R Z2217 u111 111) u123 123),(R u63 (R u62 Z3267 62) 63)⟩,⟨⟨(R u1 Z420 1),Z4084,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u34 Z1719 34),(R u62 Z2343 62),Z3591⟩,⟨⟨Z621,Z4162,Z621,Z621⟩,Z1874,(R (R Z2619 u55 55) u59 59),Z3805⟩,⟨Z950,Z2052,(R (R Z2906 u119 119) u128 128),Z3921⟩⟩,⟨⟨⟨Z159,Z4014,Z159,Z159⟩,Z1349,Z2241,Z3339⟩,⟨⟨Z472,Z4105,Z472,Z472⟩,Z1763,(R Z2380 u126 126),Z3654⟩,⟨Z675,(R u34 Z1916 34),Z2656,Z3841⟩,⟨(R u88 (R u82 Z1008 82) 88),Z2088,(R Z2962 u123 123),Z3938⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4034,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1410,Z2266,Z3465⟩,⟨⟨Z522,Z4122,Z522,Z522⟩,Z1794,Z2456,Z3722⟩,⟨Z782,(R u7 Z1971 7),Z2697,Z3878⟩,⟨(R Z1074 u86 86),(R u34 Z2125 34),Z3085,Z3956⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4053,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u63 Z1566 63),Z2309,Z3539⟩,⟨⟨(R Z560 u79 79),Z4142,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u98 Z1829 98),Z2538,Z3763⟩,⟨(R u18 (R Z900 u2 2) 18),Z2025,Z2756,Z3902⟩,⟨Z1235,Z2172,(R u127 (R u125 Z3164 125) 127),(R Z3974 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3979 u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1248,Z2181,(R u62 Z3194 62)⟩,⟨⟨(R u7 Z320 7),Z4058,(R u7 Z320 7),(R u7 Z320 7)⟩,(R u63 Z1573 63),(R Z2324 u111 111),Z3560⟩,⟨⟨Z572,Z4147,Z572,Z572⟩,(R u98 Z1840 98),(R u34 (R u18 Z2560 18) 34),Z3784⟩,⟨(R u82 Z914 82),Z2031,(R u62 Z2768 62),Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3999,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u18 Z1297 18),Z2223,Z3318⟩,⟨⟨(R u65 Z434 65),Z4091,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u98 Z1735 98),Z2351,Z3613⟩,⟨Z632,Z1882,(R (R Z2641 u119 119) u123 123),Z3827⟩,⟨Z963,Z2060,(R (R Z2934 u59 59) u61 61),Z3927⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4022,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1367 u59 59),Z2252,Z3432⟩,⟨⟨Z492,Z4110,Z492,Z492⟩,Z1769,(R u63 Z2394 63),Z3680⟩,⟨Z725,(R u98 Z1936 98),Z2673,Z3861⟩,⟨Z1027,Z2096,(R u62 Z2971 62),Z3944⟩⟩,⟨⟨⟨Z249,Z4040,Z249,Z249⟩,Z1464,Z2273,Z3489⟩,⟨⟨Z530,Z4128,Z530,Z530⟩,(R u34 Z1801 34),Z2472,Z3737⟩,⟨Z792,(R (R Z2007 u71 71) u119 119),Z2710,Z3883⟩,⟨(R (R Z1151 u24 24) u55 55),(R u98 Z2148 98),(R Z3096 u59 59),(R Z3962 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3984,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1259,(R Z2193 u59 59),(R u62 (R (R Z3201 u30 30) u61 61) 62)⟩,⟨⟨(R u88 Z398 88),Z4062,(R u88 Z398 88),(R u88 Z398 88)⟩,(R u34 (R u1 Z1666 1) 34),(R u62 Z2332 62),Z3577⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4153,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z1854,(R u98 (R u82 Z2586 82) 98),Z3791⟩,⟨Z926,Z2042,Z2859,Z3913⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4007,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1323 82),Z2229,Z3325⟩,⟨⟨(R u65 Z447 65),Z4095,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u98 Z1740 98),Z2362,Z3635⟩,⟨Z638,Z1893,(R (R Z2645 u119 119) u123 123),Z3831⟩,⟨Z970,Z2067,(R u125 Z2944 125),Z3931⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4026,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2256,Z3445⟩,⟨⟨(R Z510 u66 66),Z4115,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1779,(R u63 Z2401 63),Z3697⟩,⟨(R u7 Z738 7),(R u98 Z1948 98),Z2681,Z3866⟩,⟨Z1039,Z2112,Z2994,Z3949⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4044,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R Z1473 u61 61),Z2283,Z3500⟩,⟨⟨Z542,Z4133,Z542,Z542⟩,(R u34 Z1812 34),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3745⟩,⟨(R u18 (R u1 Z836 1) 18),Z2011,(R (R Z2726 u55 55) u61 61),Z3895⟩,⟨(R u96 (R u88 Z1216 88) 96),(R u98 Z2157 98),(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z3967 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3991,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1265,Z2200,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u1 Z411 1),Z4081,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u98 (R u65 Z1692 65) 98),(R u62 Z2339 62),Z3585⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4158,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z1867,Z2604,Z3800⟩,⟨Z938,Z2046,(R (R Z2883 u24 24) u55 55),Z3918⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4011,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1341,Z2235,Z3333⟩,⟨⟨Z459,Z4100,Z459,Z459⟩,Z1751,(R Z2376 u126 126),Z3642⟩,⟨Z664,(R u34 Z1906 34),Z2653,Z3837⟩,⟨(R u18 Z985 18),Z2080,(R u125 Z2955 125),Z3935⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4030,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1402,Z2261,Z3460⟩,⟨⟨Z519,Z4119,Z519,Z519⟩,Z1790,Z2446,Z3718⟩,⟨Z778,Z1959,Z2693,Z3875⟩,⟨Z1064,Z2117,(R Z3016 u126 126),Z3953⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4048,(R u7 Z307 7),(R u7 Z307 7)⟩,(R u96 (R u94 Z1529 94) 96),(R Z2302 u61 61),Z3525⟩,⟨⟨Z554,Z4137,Z554,Z554⟩,(R u98 Z1826 98),Z2512,Z3760⟩,⟨(R u82 (R u65 Z862 65) 82),Z2019,(R Z2749 u119 119),Z3899⟩,⟨(R u96 (R u88 Z1226 88) 96),Z2166,(R u127 (R u125 Z3161 125) 127),(R Z3971 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3995,Z88,Z88⟩,Z1282,(R Z2218 u111 111),(R u63 Z3269 63)⟩,⟨⟨(R u1 Z421 1),Z4085,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u34 (R Z1729 u2 2) 34),Z2344,Z3594⟩,⟨⟨Z622,Z4163,Z622,Z622⟩,Z1875,(R (R Z2620 u55 55) u59 59),Z3806⟩,⟨Z952,Z2054,Z2912,Z3922⟩⟩,⟨⟨⟨Z175,Z4017,Z175,Z175⟩,Z1355,Z2242,Z3341⟩,⟨⟨Z478,Z4106,Z478,Z478⟩,Z1764,(R u63 Z2385 63),Z3661⟩,⟨(R Z694 u30 30),(R u34 Z1917 34),Z2664,Z3854⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2089,Z2965,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4036,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1414,Z2267,Z3467⟩,⟨⟨Z524,Z4124,Z524,Z524⟩,Z1795,Z2458,Z3724⟩,⟨Z784,(R Z1979 u55 55),Z2699,Z3879⟩,⟨(R u18 Z1083 18),(R u34 Z2128 34),Z3086,Z3957⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4054,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u63 Z1568 63),(R u125 Z2310 125),Z3540⟩,⟨⟨(R Z564 u79 79),Z4143,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u98 Z1836 98),Z2539,Z3764⟩,⟨(R u82 Z901 82),Z2027,Z2757,Z3904⟩,⟨Z1236,Z2174,(R u127 (R u125 Z3165 125) 127),(R Z3975 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3981,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1251,Z2183,(R u62 (R Z3198 u61 61) 62)⟩,⟨⟨(R u7 Z323 7),Z4059,(R u7 Z323 7),(R u7 Z323 7)⟩,(R Z1574 u32 32),Z2329,Z3572⟩,⟨⟨Z575,Z4148,Z575,Z575⟩,(R u98 Z1841 98),(R u34 (R u18 Z2561 18) 34),Z3786⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),Z2039,(R u62 Z2773 62),Z3909⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4000,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u18 Z1303 18),Z2224,Z3319⟩,⟨⟨(R u65 Z440 65),Z4092,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u98 Z1736 98),Z2356,Z3620⟩,⟨Z633,Z1887,(R (R Z2642 u119 119) u123 123),Z3828⟩,⟨Z964,Z2063,(R (R Z2935 u59 59) u61 61),Z3928⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4023,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1381,Z2253,Z3434⟩,⟨⟨Z497,Z4111,Z497,Z497⟩,Z1770,(R u63 Z2396 63),Z3682⟩,⟨(R u7 Z726 7),(R u98 Z1937 98),Z2678,Z3862⟩,⟨Z1032,Z2102,(R u62 Z2972 62),Z3945⟩⟩,⟨⟨⟨Z261,Z4041,Z261,Z261⟩,(R (R Z1469 u30 30) u61 61),Z2275,Z3491⟩,⟨⟨Z531,Z4129,Z531,Z531⟩,(R u34 Z1802 34),(R (R Z2482 u111 111) u128 128),Z3738⟩,⟨Z795,(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z2721 u55 55) u61 61),Z3884⟩,⟨(R u88 Z1156 88),(R u98 Z2151 98),Z3111,(R Z3963 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3985,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1260,(R Z2195 u59 59),(R u63 Z3235 63)⟩,⟨⟨(R (R Z401 u71 71) u80 80),Z4063,(R (R Z401 u71 71) u80 80),(R (R Z401 u71 71) u80 80)⟩,(R u34 (R u1 Z1668 1) 34),Z2333,Z3578⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4154,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,Z1855,(R u98 (R u82 Z2587 82) 98),Z3792⟩,⟨Z934,Z2043,Z2871,Z3914⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4008,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u94 (R u82 Z1331 82) 94),Z2230,Z3327⟩,⟨⟨(R u65 Z449 65),Z4096,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u98 Z1742 98),Z2364,Z3637⟩,⟨Z643,Z1894,(R (R Z2646 u119 119) u123 123),Z3832⟩,⟨(R u18 Z972 18),Z2070,(R u125 Z2945 125),Z3932⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4027,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2257,Z3451⟩,⟨⟨Z512,Z4116,Z512,Z512⟩,Z1780,(R u63 Z2402 63),Z3703⟩,⟨(R u7 Z739 7),(R u98 Z1949 98),Z2682,Z3868⟩,⟨Z1043,Z2114,Z2995,Z3950⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4045,(R u7 Z302 7),(R u7 Z302 7)⟩,(R u125 (R u94 Z1480 94) 125),(R Z2297 u61 61),Z3503⟩,⟨⟨Z546,Z4134,Z546,Z546⟩,(R u34 Z1813 34),Z2488,Z3756⟩,⟨(R u18 (R u1 Z838 1) 18),Z2013,(R u125 Z2734 125),Z3896⟩,⟨(R u96 (R u88 Z1217 88) 96),(R u98 Z2158 98),(R (R Z3121 u92 92) u123 123),(R Z3968 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3992,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1273,Z2205,(R u63 (R u62 Z3265 62) 63)⟩,⟨⟨(R u1 Z414 1),Z4082,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u98 (R u65 Z1694 65) 98),(R u62 Z2341 62),Z3586⟩,⟨⟨Z618,Z4159,Z618,Z618⟩,Z1868,(R (R Z2615 u55 55) u59 59),Z3801⟩,⟨Z940,Z2047,(R (R Z2884 u24 24) u55 55),(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4012,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1342,Z2236,Z3335⟩,⟨⟨Z460,Z4103,Z460,Z460⟩,Z1752,(R Z2378 u126 126),Z3644⟩,⟨(R Z665 u79 79),(R u34 Z1910 34),Z2654,Z3839⟩,⟨(R u88 (R u82 Z997 82) 88),Z2083,(R u125 Z2956 125),Z3936⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4031,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1403,Z2262,Z3462⟩,⟨⟨Z520,Z4120,Z520,Z520⟩,Z1791,Z2448,Z3719⟩,⟨Z779,(R u7 Z1962 7),Z2695,Z3876⟩,⟨Z1065,(R u34 Z2119 34),(R Z3017 u126 126),Z3954⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4051,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u96 (R u94 Z1538 94) 96),Z2307,Z3536⟩,⟨⟨Z558,Z4138,Z558,Z558⟩,(R u98 Z1827 98),Z2513,Z3761⟩,⟨(R u82 (R u65 Z864 65) 82),Z2020,Z2753,Z3900⟩,⟨(R u96 (R u88 Z1228 88) 96),Z2170,(R u127 (R u125 Z3162 125) 127),(R Z3972 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3996,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1286,(R (R Z2219 u111 111) u123 123),(R u63 Z3270 63)⟩,⟨⟨(R u1 Z423 1),Z4086,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u98 Z1730 98),(R u62 Z2345 62),Z3595⟩,⟨⟨Z628,Z4165,Z628,Z628⟩,Z1877,Z2623,Z3809⟩,⟨Z960,Z2055,Z2920,Z3923⟩⟩,⟨⟨⟨Z184,Z4018,Z184,Z184⟩,(R Z1363 u59 59),Z2243,Z3385⟩,⟨⟨(R Z484 u2 2),Z4107,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1765,(R u63 Z2388 63),Z3665⟩,⟨(R Z695 u30 30),(R u34 Z1918 34),Z2665,Z3858⟩,⟨(R u82 Z1012 82),Z2091,(R u62 Z2966 62),Z3941⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4037,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1420 u32 32),Z2268,Z3469⟩,⟨⟨Z525,Z4125,Z525,Z525⟩,Z1796,Z2459,Z3726⟩,⟨Z786,Z1985,Z2700,Z3880⟩,⟨Z1129,(R u34 Z2135 34),(R Z3092 u59 59),Z3958⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4055,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u63 Z1569 63),(R u125 Z2312 125),Z3543⟩,⟨⟨Z565,Z4144,Z565,Z565⟩,(R u98 Z1837 98),Z2541,Z3765⟩,⟨(R u82 Z903 82),Z2028,(R u62 Z2761 62),Z3905⟩,⟨Z1239,Z2175,(R u127 (R u125 Z3166 125) 127),(R Z3976 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
