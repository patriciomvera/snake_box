import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s1872408 : Store4 := (node (node (node (node (node (lf 548871) (lf 1876169) (lf 3342661) (lf 548871)) (node (lf 118209782161559) (lf 16443482325) (lf 3383707) (lf 118209782161559)) (node (lf 10773348927599370633250) (lf 8929278099347788546210) (lf 1491118) (lf 10773348927599370633250)) (node (lf 133602945179827) (lf 68727597867123) (lf 138552827412566) (lf 133602945179827))) (node (node (lf 10134610055) (lf 14564335817) (lf 3473755) (lf 10134610055)) (node (lf 972878684850667656) (lf 48934106505241) (lf 85772107743256) (lf 972878684850667656)) (node (lf 127005875298439) (lf 127558852591782) (lf 1491011) (lf 127005875298439)) (node (lf 101717107957927) (lf 136905574121688) (lf 16913309820) (lf 101717107957927))) (node (node (lf 918828891648401546) (lf 183623408467982) (lf 3342697) (lf 918828891648401546)) (node (lf 85837127663781805736280084) (lf 990912328639266970) (lf 11678220316) (lf 85837127663781805736280084)) (node (lf 102816082649227) (lf 1925227) (lf 1523813) (lf 102816082649227)) (node (lf 136901614297241) (lf 1711436585662906428) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 12013756563) (lf 63227623530515) (lf 3424627) (lf 12013756563)) (node (lf 2214830097) (lf 1843297) (lf 1597475) (lf 2214830097)) (node (lf 96768768688294) (lf 1657386792527921232) (lf 15704342595) (lf 96768768688294)) (node (lf 499769) (lf 3522845) (lf 499769) (lf 499769)))) (node (node (node (lf 1138823) (lf 1630279) (lf 3457359) (lf 1138823)) (node (lf 12282159239) (lf 48934106587159) (lf 11678122000) (lf 12282159239)) (node (lf 1417385) (lf 958565) (lf 14362722390) (lf 1417385)) (node (lf 8929061900174174208146) (lf 112434528969722038816768052) (lf 128657491050586) (lf 8929061900174174208146))) (node (node (lf 13355901063) (lf 7181393995) (lf 3375457) (lf 13355901063)) (node (lf 1270030489893355530) (lf 136904298930391) (lf 12483493912) (lf 1270030489893355530)) (node (lf 7046897705) (lf 66527500755017) (lf 15033876576) (lf 7046897705)) (node (lf 101167352135846) (lf 2072819) (lf 136354877866086) (lf 101167352135846))) (node (node (lf 9731956875) (lf 7583965257) (lf 3506539) (lf 9731956875)) (node (lf 990895282651873428) (lf 68725718605909) (lf 117658213859356) (lf 990895282651873428)) (node (lf 8633913990596238000266) (lf 1941613) (lf 16107651184) (lf 8633913990596238000266)) (node (lf 102816351084699) (lf 3162371) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 15944596496403) (lf 120410953375891) (lf 3309941) (lf 15944596496403)) (node (lf 53328528744465) (lf 12986944727638820388896) (lf 14362632278) (lf 53328528744465)) (node (lf 1450033) (lf 132506789224625) (lf 16643981379) (lf 1450033)) (node (lf 614467) (lf 3326247) (lf 614467) (lf 614467)))) (node (node (node (lf 1204363) (lf 6912794631) (lf 3408215) (lf 1204363)) (node (lf 1253401) (lf 1540278906820018198) (lf 117657408552976) (lf 1253401)) (node (lf 1026919682631073954) (lf 2007269) (lf 1876142) (lf 1026919682631073954)) (node (lf 12416622771) (lf 2039929) (lf 138553095848026) (lf 12416622771))) (node (node (lf 900812294115631238) (lf 15906480331) (lf 3514795) (lf 900812294115631238)) (node (lf 102814874558603) (lf 8265118743802991411352) (lf 119856968712216) (lf 102814874558603)) (node (lf 12416589993) (lf 108807751488355205353373736) (lf 16107618416) (lf 12416589993)) (node (lf 1515577) (lf 1990891) (lf 136355146301546) (lf 1515577))) (node (node (lf 11745222795) (lf 7583965201) (lf 3375473) (lf 11745222795)) (node (lf 10335993998) (lf 123709890978005) (lf 131951865233436) (lf 10335993998)) (node (lf 11879686315) (lf 68727060930637) (lf 14362001475) (lf 11879686315)) (node (lf 846779546229620890) (lf 3350935) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 954862087519273109) (lf 8929206032956583854226) (lf 3449251) (lf 954862087519273109)) (node (lf 319523) (lf 15101296848) (lf 15436374118) (lf 319523)) (node (lf 132503030849709) (lf 132506722107568) (lf 123159664394326) (lf 132503030849709)) (node (lf 1728707) (lf 3277107) (lf 1728707) (lf 1728707)))) (node (node (node (lf 1597587) (lf 7047094345) (lf 3539287) (lf 1597587)) (node (lf 119309428007061) (lf 118211594469526) (lf 131951059927056) (lf 119309428007061)) (node (lf 127005875314855) (lf 1612345848116068390) (lf 16241770610) (lf 127005875314855)) (node (lf 12416622741) (lf 136905641238745) (lf 15704342629) (lf 12416622741))) (node (node (lf 10403045515) (lf 15906611405) (lf 3424615) (lf 10403045515)) (node (lf 14698111115) (lf 1558296054712647754) (lf 133051108442136) (lf 14698111115)) (node (lf 1342096881098178570) (lf 136905372803273) (lf 1597626) (lf 1342096881098178570)) (node (lf 101717107974297) (lf 1925307) (lf 136355683172466) (lf 101717107974297))) (node (node (lf 10403094675) (lf 1008921229187940496) (lf 3482023) (lf 10403094675)) (node (lf 10335993998) (lf 123709890928797) (lf 1425571) (lf 10335993998)) (node (lf 12684992653) (lf 139104396091565) (lf 827459) (lf 12684992653)) (node (lf 103916399665309) (lf 3383707) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 10268893331) (lf 14832804051) (lf 3391869) (lf 10268893331)) (node (lf 1368227) (lf 106993846205060452603936802) (lf 16241279011) (lf 1368227)) (node (lf 1466419) (lf 1666395090623021106) (lf 128657222615126) (lf 1466419)) (node (lf 1646787) (lf 3522881) (lf 1646787) (lf 1646787))))) (node (node (node (node (lf 548875) (lf 1745101) (lf 3359055) (lf 548875)) (node (lf 12282159251) (lf 14832803989) (lf 83572547584016) (lf 12282159251)) (node (lf 1384611) (lf 827491) (lf 1523886) (lf 1384611)) (node (lf 102816619585683) (lf 66528306159669) (lf 123159932829786) (lf 102816619585683))) (node (node (lf 11208351879) (lf 15638077641) (lf 3490139) (lf 11208351879)) (node (lf 1269787) (lf 66526426882073) (lf 10939990040) (lf 1269787)) (node (lf 8486285992611741450374) (lf 127008761233574) (lf 1597622) (lf 8486285992611741450374)) (node (lf 101717107957911) (lf 136905574121656) (lf 128658296356966) (lf 101717107957911))) (node (node (lf 1171471) (lf 1712209) (lf 3359083) (lf 1171471)) (node (lf 85837127663781805736280076) (lf 1810525) (lf 12215091228) (lf 85837127663781805736280076)) (node (lf 129205167055019) (lf 1630362445917470794) (lf 1876154) (lf 129205167055019)) (node (lf 1116994424494424216) (lf 1711436585126035516) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 14161240211) (lf 63228026216531) (lf 3473779) (lf 14161240211)) (node (lf 53328528777233) (lf 1585320401323098144) (lf 1335363) (lf 53328528777233)) (node (lf 96768768688270) (lf 1657386792527724592) (lf 15705071722) (lf 96768768688270)) (node (lf 1441184869865881632) (lf 3178789) (lf 1441184869865881632) (lf 1441184869865881632)))) (node (node (node (lf 1204359) (lf 5839069255) (lf 3490127) (lf 1204359)) (node (lf 14429642887) (lf 1540279456911474758) (lf 12214992912) (lf 14429642887)) (node (lf 1482921) (lf 1876195) (lf 14631157850) (lf 1482921)) (node (lf 1482805) (lf 139104933028021) (lf 131956025983066) (lf 1482805))) (node (node (lf 13356032135) (lf 6107521035) (lf 3408225) (lf 13356032135)) (node (lf 10537361555) (lf 136904298930389) (lf 10201096216) (lf 10537361555)) (node (lf 11879653543) (lf 66527500754985) (lf 1876150) (lf 11879653543)) (node (lf 101167352135830) (lf 2072811) (lf 138553901154406) (lf 101167352135830))) (node (node (lf 96216999387275) (lf 5436416017) (lf 3539307) (lf 96216999387275)) (node (lf 990895282651873420) (lf 68725718605901) (lf 119857237147676) (lf 990895282651873420)) (node (lf 1417261) (lf 68727060930667) (lf 16241868914) (lf 1417261)) (node (lf 12550824107) (lf 3187075) (lf 12550824107) (lf 12550824107))) (node (node (lf 46731190542357) (lf 133605092909203) (lf 3252619) (lf 46731190542357)) (node (lf 6509830169) (lf 123709890961617) (lf 14631067738) (lf 6509830169)) (node (lf 3288702993) (lf 132506990739664) (lf 16644595832) (lf 3288702993)) (node (lf 680003) (lf 3162411) (lf 680003) (lf 680003)))) (node (node (node (lf 1335435) (lf 127008023044231) (lf 3424599) (lf 1335435)) (node (lf 48929945346069) (lf 118761685926086) (lf 119856431841296) (lf 48929945346069)) (node (lf 1368103) (lf 1892455) (lf 15436464230) (lf 1368103)) (node (lf 12685058227) (lf 1693419988130267224) (lf 136354475212896) (lf 12685058227))) (node (node (lf 1138699) (lf 14832771277) (lf 3342691) (lf 1138699)) (node (lf 12550627475) (lf 9150562459341049888920) (lf 123155503644696) (lf 12550627475)) (node (lf 15637815465) (lf 136905372803303) (lf 16241836146) (lf 15637815465)) (node (lf 3825639449) (lf 1990875) (lf 138554169589866) (lf 3825639449))) (node (node (lf 11745222791) (lf 62128917192721) (lf 3408241) (lf 11745222791)) (node (lf 1261718) (lf 123709890977997) (lf 136349911810076) (lf 1261718)) (node (lf 12684992683) (lf 68727060930605) (lf 14362894422) (lf 12684992683)) (node (lf 8389107741) (lf 3449251) (lf 8389107741) (lf 8389107741))) (node (node (lf 1237015) (lf 1744981) (lf 3187075) (lf 1237015)) (node (lf 352291) (lf 15101264080) (lf 15704342563) (lf 352291)) (node (lf 132503030849705) (lf 1990771) (lf 14362124374) (lf 132503030849705)) (node (lf 1859779) (lf 3350935) (lf 1859779) (lf 1859779)))) (node (node (node (lf 873787397950750854) (lf 14564270279) (lf 3359067) (lf 873787397950750854)) (node (lf 972861642219094152) (lf 1777753) (lf 133050571571216) (lf 972861642219094152)) (node (lf 100617059360903) (lf 1612345298024710182) (lf 16644423800) (lf 100617059360903)) (node (lf 16443187381) (lf 136905641238713) (lf 15705350250) (lf 16443187381))) (node (node (lf 11476787339) (lf 183623811153990) (lf 3457383) (lf 11476787339)) (node (lf 14698373275) (lf 1558296054712647706) (lf 136349643374616) (lf 14698373275)) (node (lf 102816082665643) (lf 136905372803241) (lf 14362820694) (lf 102816082665643)) (node (lf 136901614297269) (lf 1794235) (lf 138554706460786) (lf 136901614297269))) (node (node (lf 12013707411) (lf 1080978823225868432) (lf 3506545) (lf 12013707411)) (node (lf 18143888220177) (lf 139103322218701) (lf 1491107) (lf 18143888220177)) (node (lf 97318524477583) (lf 8855504637150434525356) (lf 1876163) (lf 97318524477583)) (node (lf 103916399599773) (lf 3522841) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 100615582834835) (lf 16443416787) (lf 3416479) (lf 100615582834835)) (node (lf 1400995) (lf 133606435250403) (lf 16241680498) (lf 1400995)) (node (lf 1378130076700524562) (lf 16309313715) (lf 131955757547606) (lf 1378130076700524562)) (node (lf 1745091) (lf 3547567) (lf 1745091) (lf 1745091))))) (node (node (node (node (lf 548883) (lf 1876173) (lf 3408207) (lf 548883)) (node (lf 14429642899) (lf 16443416725) (lf 85771570872336) (lf 14429642899)) (node (lf 1417379) (lf 860261) (lf 1425475) (lf 1417379)) (node (lf 133603213631667) (lf 68727329415253) (lf 15369715802) (lf 133603213631667))) (node (node (lf 13355835527) (lf 15638143177) (lf 3539291) (lf 13355835527)) (node (lf 50029725442067) (lf 66526963769369) (lf 11678187544) (lf 50029725442067)) (node (lf 3825541159) (lf 1908841) (lf 14362787926) (lf 3825541159)) (node (lf 101717107859607) (lf 136905573990584) (lf 131956831289446) (lf 101717107859607))) (node (node (lf 1140973579) (lf 7583965261) (lf 3391851) (lf 1140973579)) (node (lf 846763051944411276) (lf 68725987057755) (lf 12483526684) (lf 846763051944411276)) (node (lf 129204361715851) (lf 1630361895557480490) (lf 15436562534) (lf 129204361715851)) (node (lf 12685107379) (lf 16980549853) (lf 12685107379) (lf 12685107379))) (node (node (lf 14161436819) (lf 50033618214931) (lf 3506547) (lf 14161436819)) (node (lf 6509830173) (lf 1585320401323032608) (lf 1597603) (lf 6509830173)) (node (lf 96768768655502) (lf 1657386792259289136) (lf 16107724912) (lf 96768768655502)) (node (lf 1597507) (lf 3326245) (lf 1597507) (lf 1597507)))) (node (node (node (lf 1335431) (lf 6912925767) (lf 3539279) (lf 1335431)) (node (lf 14429905047) (lf 1540279456911474710) (lf 12483428368) (lf 14429905047)) (node (lf 1482925) (lf 1908965) (lf 15033811040) (lf 1482925)) (node (lf 7852171315) (lf 9298262528114529304756) (lf 133055537627226) (lf 7852171315))) (node (node (lf 13745036271623) (lf 120410282221707) (lf 3440993) (lf 13745036271623)) (node (lf 10537361547) (lf 123709622493337) (lf 13087473688) (lf 10537361547)) (node (lf 12416524455) (lf 66528037642313) (lf 15436529766) (lf 12416524455)) (node (lf 101167352037526) (lf 2072795) (lf 131957099724906) (lf 101167352037526))) (node (node (lf 9731956871) (lf 7584096337) (lf 3309933) (lf 9731956871)) (node (lf 8117414155484147122316) (lf 68725718605853) (lf 123155772080156) (lf 8117414155484147122316)) (node (lf 7315234859) (lf 68726792478797) (lf 16644522104) (lf 7315234859)) (node (lf 12550824091) (lf 3227907) (lf 12550824091) (lf 12550824091))) (node (node (lf 954862087250813074) (lf 8929206034056162730178) (lf 3375481) (lf 954862087250813074)) (node (lf 6509830161) (lf 123709823844560) (lf 15033720928) (lf 6509830161)) (node (lf 3288670225) (lf 132506990739632) (lf 16913031292) (lf 3288670225)) (node (lf 811075) (lf 3162419) (lf 811075) (lf 811075)))) (node (node (node (lf 1597579) (lf 963880284776317062) (lf 3473751) (lf 1597579)) (node (lf 84628054252200188107210772) (lf 118761685926038) (lf 126453501706256) (lf 84628054252200188107210772)) (node (lf 1324080283297005574) (lf 1612345848116297798) (lf 15704899690) (lf 1324080283297005574)) (node (lf 12148170901) (lf 1693419988130136120) (lf 138553498501216) (lf 12148170901))) (node (node (lf 2885804043) (lf 15906513101) (lf 3359079) (lf 2885804043)) (node (lf 14698111123) (lf 9150593986187708924056) (lf 126454038577176) (lf 14698111123)) (node (lf 15637881001) (lf 132506789404873) (lf 16912924796) (lf 15637881001)) (node (lf 3825541145) (lf 1990843) (lf 133057014022256) (lf 3825541145))) (node (node (lf 1204243) (lf 132506252353741) (lf 3441009) (lf 1204243)) (node (lf 1261710) (lf 139103322218715) (lf 138548935098396) (lf 1261710)) (node (lf 12685025453) (lf 110016382146554406048989228) (lf 14631329882) (lf 12685025453)) (node (lf 68723570810909) (lf 3482023) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 47830433718291) (lf 7852433429) (lf 3219847) (lf 47830433718291)) (node (lf 417827) (lf 1859683) (lf 15704809578) (lf 417827)) (node (lf 132503030849681) (lf 1666395641519816786) (lf 15369683030) (lf 132503030849681)) (node (lf 598083) (lf 3408193) (lf 598083) (lf 598083)))) (node (node (node (lf 1543626759) (lf 15638012103) (lf 3391835) (lf 1543626759)) (node (lf 972878684850667668) (lf 66526963769431) (lf 136349106503696) (lf 972878684850667668)) (node (lf 127005875364007) (lf 127558852821190) (lf 16912859260) (lf 127005875364007)) (node (lf 12685058197) (lf 136905641107641) (lf 16108003440) (lf 12685058197))) (node (node (lf 11476885643) (lf 183623811153934) (lf 3506535) (lf 11476885643)) (node (lf 8043618171440365453450) (lf 1558296054712582170) (lf 138548666662936) (lf 8043618171440365453450)) (node (lf 129204361732267) (lf 8855486620552901755048) (lf 14631256154) (lf 129204361732267)) (node (lf 101717107875993) (lf 2072701) (lf 138555109113976) (lf 101717107875993))) (node (node (lf 10403111059) (lf 1728595) (lf 3359091) (lf 10403111059)) (node (lf 2214830105) (lf 139103053717661) (lf 1523747) (lf 2214830105)) (node (lf 96218744414351) (lf 9298226494919463764140) (lf 15435874371) (lf 96218744414351)) (node (lf 139100905906333) (lf 3244315) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 10268893319) (lf 14832836821) (lf 3441021) (lf 10268893319)) (node (lf 1466531) (lf 8634112179769926238370) (lf 16644333688) (lf 1466531)) (node (lf 102816619602099) (lf 1099011914909499570) (lf 133055269191766) (lf 102816619602099)) (node (lf 1679561) (lf 3178821) (lf 1679561) (lf 1679561))))) (node (node (node (node (lf 9518817198302440800262) (lf 1026937276964864194) (lf 3440975) (lf 9518817198302440800262)) (node (lf 118209782145171) (lf 1761367) (lf 10939924496) (lf 118209782145171)) (node (lf 1482915) (lf 893029) (lf 1597614) (lf 1482915)) (node (lf 133602945163411) (lf 68727329415221) (lf 126458467762266) (lf 133602945163411))) (node (node (lf 11208417415) (lf 6107537483) (lf 3318163) (lf 11208417415)) (node (lf 50029725442059) (lf 123709622509781) (lf 12215058456) (lf 50029725442059)) (node (lf 7046766631) (lf 66528037642343) (lf 14631223386) (lf 7046766631)) (node (lf 100617327796375) (lf 136904768684216) (lf 133056342933606) (lf 100617327796375))) (node (node (lf 1140973575) (lf 5436448785) (lf 3457387) (lf 1140973575)) (node (lf 990878240020267148) (lf 53332555816989) (lf 13087506460) (lf 990878240020267148)) (node (lf 129205167022219) (lf 15772442795) (lf 15704997994) (lf 129205167022219)) (node (lf 12685107355) (lf 1139544861982818492) (lf 12685107355) (lf 12685107355))) (node (node (lf 7748434236364146507923) (lf 63228026183699) (lf 3539315) (lf 7748434236364146507923)) (node (lf 2214797329) (lf 1585320401054597152) (lf 14362001443) (lf 2214797329)) (node (lf 96218677297294) (lf 132507057660081) (lf 16241942642) (lf 96218677297294)) (node (lf 581699) (lf 3211559) (lf 581699) (lf 581699)))) (node (node (node (lf 1597575) (lf 5839052807) (lf 3359063) (lf 1597575)) (node (lf 118209782145159) (lf 1540279456911376406) (lf 13087408144) (lf 118209782145159)) (node (lf 1876141) (lf 1941733) (lf 1425509) (lf 1876141)) (node (lf 7852171285) (lf 9298276040562678857908) (lf 136354072559706) (lf 7852171285))) (node (node (lf 40133852274697) (lf 7315496973) (lf 3490145) (lf 40133852274697)) (node (lf 12550643867) (lf 136904298930377) (lf 117657945423896) (lf 12550643867)) (node (lf 11342766217) (lf 66528037642281) (lf 15704965226) (lf 11342766217)) (node (lf 100617260679318) (lf 2072763) (lf 133056611369066) (lf 100617260679318))) (node (node (lf 11745239183) (lf 6510223377) (lf 3285391) (lf 11745239183)) (node (lf 10403111055) (lf 68725987057693) (lf 126454307012636) (lf 10403111055)) (node (lf 7315234829) (lf 68726792478765) (lf 16912957564) (lf 7315234829)) (node (lf 12550758555) (lf 3260675) (lf 12550758555) (lf 12550758555))) (node (node (lf 954862087519248530) (lf 8929188018558074372242) (lf 3424633) (lf 954862087519248530)) (node (lf 1335331) (lf 15101296856) (lf 15435874339) (lf 1335331)) (node (lf 7583703057) (lf 132506990543024) (lf 119861129461846) (lf 7583703057)) (node (lf 1630403) (lf 3195187) (lf 1630403) (lf 1630403)))) (node (node (node (lf 1335443) (lf 1035937878814244998) (lf 3490135) (lf 1335443)) (node (lf 84628054252200188107210760) (lf 118761685827734) (lf 128652524994576) (lf 84628054252200188107210760)) (node (lf 100617059377319) (lf 1612345848116297766) (lf 16107552880) (lf 100617059377319)) (node (lf 12685090997) (lf 1693419987324829752) (lf 15435874405) (lf 12685090997))) (node (node (lf 9597722763) (lf 14027432077) (lf 3408231) (lf 9597722763)) (node (lf 12550627467) (lf 1794139) (lf 128653061865496) (lf 12550627467)) (node (lf 1400875) (lf 136904835915977) (lf 1523779) (lf 1400875)) (node (lf 8120639513) (lf 1925339) (lf 138554572243056) (lf 8120639513))) (node (node (lf 10134659219) (lf 132506252353737) (lf 3457393) (lf 10134659219)) (node (lf 1228942) (lf 139103322218709) (lf 1425443) (lf 1228942)) (node (lf 15906250925) (lf 132507057873069) (lf 15033983072) (lf 15906250925)) (node (lf 68723570745373) (lf 3547567) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 47830433718279) (lf 14564368595) (lf 3375485) (lf 47830433718279)) (node (lf 811043) (lf 63229100089443) (lf 16107462768) (lf 811043)) (node (lf 1080961228892078224) (lf 1666395641519816754) (lf 126458199326806) (lf 1080961228892078224)) (node (lf 11953940565911115726914) (lf 3473729) (lf 11953940565911115726914) (lf 11953940565911115726914)))) (node (node (node (lf 9597689991) (lf 13490512009) (lf 3440987) (lf 9597689991)) (node (lf 7969822186296669536392) (lf 53332287348761) (lf 138548129792016) (lf 7969822186296669536392)) (node (lf 127005338427527) (lf 127558852821158) (lf 1523894) (lf 127005338427527)) (node (lf 16443220149) (lf 136904835801273) (lf 16241279077) (lf 16443220149))) (node (node (lf 95118293049483) (lf 183623811121166) (lf 3309929) (lf 95118293049483)) (node (lf 1286173) (lf 1558295504352788506) (lf 10940022812) (lf 1286173)) (node (lf 102815948431499) (lf 9150634525732254580904) (lf 15033909344) (lf 102815948431499)) (node (lf 136901614297257) (lf 1711436585663037532) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 12013723795) (lf 50033618231379) (lf 3391859) (lf 12013723795)) (node (lf 53328528777241) (lf 139103053652125) (lf 1523875) (lf 53328528777241)) (node (lf 792729753094504590) (lf 62129722695761) (lf 15436636262) (lf 792729753094504590)) (node (lf 1135011022027194524) (lf 3326235) (lf 1135011022027194524) (lf 1135011022027194524))) (node (node (lf 12282175639) (lf 16443449557) (lf 3473789) (lf 12282175639)) (node (lf 1859747) (lf 8929260084949279064226) (lf 16912769148) (lf 1859747)) (node (lf 100617462112403) (lf 2007157) (lf 136353804124246) (lf 100617462112403)) (node (lf 1745097) (lf 3293509) (lf 1745097) (lf 1745097))))))
set_option maxRecDepth 65536 in
private def p1872408 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16fe0f381ed0629 0xfe22e0c4810869 0x11c423743d787ae 0x11bc238845487f3) (w 0x11c4216445586ca 0xb9c2e2c46f0b87 0xe4a2e4c3950b8f 0xf5421d45cb864e)) (q (w 0x11422e6c31b0877 0x50c0b345cf8902 0x94c22a85ca8ba3 0xfb222ac32702de) (w 0x23406c43ed88e6 0xe3e0cd838e8ba7 0xd8421ac5cf0869 0x17561a583270632))) (q (q (w 0x10aa2ebc11d063d 0x6a2ecc47908f6 0x6a2edc55309d2 0x148c26d85dd80a2) (w 0x177428e45df8a02 0x10222eec4ff0ada 0x95c179440988b2 0x102e218840a8bc3)) (q (w 0x10a42f1c4810835 0x1554275801a8bcb 0x13fc2b6801a89d7 0x13b42ab801a89ff) (w 0x14e426f801a89db 0x10022abc0ad09bf 0x179e1f281f707a2 0x17a616d82d7040d)))) (q (q (q (w 0x103a2f5c4710825 0x136c00d440f8902 0x17ac20345ed8a46 0x17c608e81ae8bdf) (w 0x11e22f9c40f0851 0x13a4088447988f6 0xff40fb44e98aea 0x4041e883e48aeb)) (q (w 0xf9602880d487a3 0x17d6059807901a5 0x147c29184db0036 0x148e05d80d889b7) (w 0x6ba134c2690529 0x13aa2fbc0f901fa 0x17e605d80b70166 0x17ee05b805101b1))) (q (q (w 0x17f60f781f10531 0x17b605b80b30bd9 0x10a42ffc4810805 0x1072301c23f0c03) (w 0x1816208841d88f6 0x10ec20a46078576 0x182e08e81668c13 0x18362d382630b0d)) (q (w 0x183e26081d30a39 0x18460f781f30645 0x136626c85070035 0x17f42fbc5f70035) (w 0x18560ca806e8c27 0xcfa091c0f90245 0x185e1b7836d0446 0x186618683110745))))) (q (q (q (q (w 0x1ec30dc1830355 0xf561ea84568c3b 0x115e284829d0a35 0x13342ca82cd0b05) (w 0x110e2408442899b 0x1172230c47108c1 0xd241b6445d8902 0xf041e9847c8903)) (q (w 0xc3c1ae43d388de 0x11f623983c888df 0x10da2c1c47b08bd 0xc6c22fc45f08f6) (w 0xf24003459586f2 0x11e422943c98796 0x5260a881488797 0xbfa229c07301b1))) (q (q (w 0xe5a17fc0ff0616 0x100a174c2e90b8a 0x116422344038b9e 0x54c0aa81628b9f) (w 0x4ae095816282a7 0xd6a222c47b0889 0xc9c174435b86ce 0x2d426f42e984a6)) (q (w 0x11ee1a583c286cf 0xd8a30fc40f08a1 0x11c421c43638696 0x9c01582988873) (w 0xdbc099833e88e3 0x66c1c6462186d6 0xe520cdc3a1074e 0x10d418c46238546)))) (q (q (q (w 0x5140b3443586ca 0x18960968122828b 0x18a60d786278356 0x128e25684a30035) (w 0xf661ec84770785 0x7dc003847d07f9 0x1a4017802d07fb 0x36c04a809700d6)) (q (w 0xbe081801a805b 0x352035c257040d 0x6140d740498092 0xbcc11982ee812b) (w 0x36e19283a2812f 0xbf2081c5e70201 0x94c17342338616 0xbf6218845a84af))) (q (q (w 0xff20bfc17f0355 0xd7223ec2270456 0xf6420d42398472 0xd2c1a1435d8572) (w 0xa3c2f982e687b3 0x99412f83fc8837 0x1ae12a806a87fb 0xdc41b581570471)) (q (w 0x111c22c84208473 0x8a412ac3450572 0xa942e38396888f 0x4ac0b34459864e) (w 0xaec2f282e28257 0xbf617e842e895b 0x10be17386010475 0x104e20985c305c5)))))) (q (q (q (q (q (w 0x105a200c40103ed 0x85c14944178862 0xa4c01482948b87 0xa40d645c38b86) (w 0x179417245c78056 0x18ae106828a8bcf 0x85208cc119063d 0x18b618e831f0056)) (q (w 0x170a317c3330741 0x90c17845c38552 0xa6404082b48c63 0xffc0fb42b58526) (w 0xffe2e2839283ef 0xc5418d81270661 0x8f430082e48c67 0x180e30182e68c03))) (q (q (w 0x1402211c4310845 0x2ec2814431811a 0x18de106823a8c6b 0x34a31cc33306d5) (w 0x44c18b463b8146 0x18fe01c80d68c7b 0xbfa320c41d0571 0x16c30a42ff83e6)) (q (w 0x8ce07f82328c2b 0xe320c4c0fd0311 0x3fc180438d8622 0x8560f782148603) (w 0x9b2138c1f104e1 0x7c4137426d83e2 0x85e0f7821684df 0xcf21c7c311071d)))) (q (q (q (w 0xc3419f433d861a 0x52607d8148867f 0xe22198c3050661 0x3d40bd43898612) (w 0x3c6078811481eb 0x4e208ac30706a9 0x3dc17c413981e6 0x5ee187835a81ef)) (q (w 0x11f20a2c0510289 0x7ac1fe42f983d2 0xd6e1e6800686ab 0x402003c3cf000d) (w 0xfec1ed410187c6 0xf3e1fd83e0879b 0xfba1edc47307d5 0x11ac1ad43e188ea))) (q (q (w 0x1e227800686b7 0xf7a0fbc42703ed 0xfcc1f443df87e6 0x3e607c801a87c7) (w 0x6a083c1070035 0x3bc00d40ff81fe 0x3ee07d801a81df 0x6a07ec0fd0035)) (q (w 0x138c00d4105820a 0xfae278801a87d3 0x6a1f7c4fb0035 0x12fc00d43f389ee) (w 0xff627e801a87f7 0x6a213c4f50035 0x34088401b890e 0x4e0098110801b))))) (q (q (q (q (w 0x44200bc0170221 0x7b407b411189ca 0x7cc11940f78606 0xc0618583008467) (w 0x3ba07fc1f301fd 0x7941f440ef89c2 0x4462ad811083cb 0xfaa0bdc23502f5)) (q (w 0x159c1f742358abe 0xfa62b283f28607 0xff21f5c4c707f5 0x158c21343ef8ad6) (w 0x6e247801a87e7 0x10121fdc2290c6d 0xcfc1b843fd883a 0x188423781570212))) (q (q (w 0x109e1da8502867f 0x113e009800d01f9 0xca6194832b0205 0xafa195c5ef0481) (w 0x55c237446b8c0a 0xbca1b8c36b06e2 0x20c07f446f8486 0x67403644738112)) (q (w 0x34c06380cb00ae 0x5c00684d8833b 0x20c0d544758026 0xccc11c447d830e) (w 0x121e10982988473 0x116a247c3fd0571 0x8a41b082b90846 0xd2c114835c88b7)))) (q (q (q (w 0xae4211843c897f 0x131e114820d062a 0xf02270c51505ee 0xae42f1847703a6) (w 0xe0428482630452 0x145421385190586 0xb6426085030772 0x147428d82d10a16)) (q (w 0x141c288820705ae 0x138e204824085b3 0x9f416c84310529 0x141c288820704f2) (w 0xb0c121845a85b3 0xee428a82f30696 0x98c28e85170a06 0x140c1dc84e088b7))) (q (q (w 0x98c22d862f0a26 0x142c16b82c30a12 0xc94213851905a2 0x9f414082d90742) (w 0x116e2838511040e 0x11bc1b084030475 0xee428a834b0452 0xe8419285170a06)) (q (w 0x170a149c2930412 0x9e422d82930c5e 0xb4428582d70a3a 0x81c13e828105b2) (w 0x136213cc5070a22 0x3e2149c0890106 0xf4c1ca42d18046 0xb661c082cd03a6))))))) (q (q (q (q (q (q (w 0x45608a81f70899 0x14721e9c08901ad 0x9e41774403875e 0x10c03980d6889b) (w 0x10242f5823d051a 0x147222dc421083e 0x116c15f446f8702 0x1d417c80d30146)) (q (w 0xa34107820b00e6 0x98c26b850f0516 0xebc237445b8a12 0x6dc281839508df) (w 0x9cc22d840f08da 0xab4252829b0a36 0xa9c13c82f10486 0x141c2888207089a))) (q (q (w 0x40a153c4270a32 0x140a081c35306a2 0xa9e153850b0776 0xbba156c3bb0a15) (w 0x141c28882070556 0xc5213cc2a704f2 0x9414c42a7841a 0xd4e288847486a3)) (q (w 0xb7616e82df040d 0x346051804301a1 0xdb216fc34b077d 0x121a226c36f0446) (w 0x1764171408f811e 0xf2223ac3c108b7 0xe0416f44878066 0xc8c10e831e85bf)))) (q (q (q (w 0x84e1098296843b 0x145218fc0610355 0xcd41b844d78772 0x6140d441fd83fa) (w 0x6b40c88188866b 0x22409084e1835e 0x139614d83a48243 0x13c618e821b0c59)) (q (w 0x13d60ff83390335 0x66a243c4870ae9 0x4e20cdc1ff0446 0x6ba09cc10107b6) (w 0x80c13c43db8306 0x17a4177427983fe 0x13ee131862a89ef 0xb9227ec22103f9))) (q (q (w 0xe041e042e585fa 0x14462e282e28a0f 0xe260fb84690711 0xa52190c3250641) (w 0xdaa234c26b010e 0x6aa118c3710462 0xfc407a437180fe 0xd8417e82e687e3)) (q (w 0x156e13b827086c3 0x11921ffc3ff05cd 0xbf41b2456b882e 0xa3217ec25304ae) (w 0x98c145457584c6 0x171604180d28b87 0x181615c86050521 0x81a1c5c38b0749))))) (q (q (q (q (w 0xabc2f446218502 0xfea157c2f305e2 0x11222f4c229091e 0x9fc1c6462b8816) (w 0x18de0cf83a28c5f 0x6a40d680830311 0x11d616784748c87 0x3d2322c07f01ad)) (q (w 0x3dc1ba837704c2 0xf44080843307da 0x754197832d0206 0xefc1c985cb03ae) (w 0x11741c083c105be 0xfe421584790852 0xa7c28440f7885a 0x75611482bc8207))) (q (q (w 0x58a0ebc2c70959 0x98c303426182ea 0x5240b342df8b86 0x5d40b2414982ca) (w 0xcb605780d482eb 0x173c197c2290689 0xefe127842e8727 0xf4617185e50571)) (q (w 0xcae106832b09f5 0x10be131846b09f5 0x31c06481590081 0x13f411c82b28083) (w 0x94424540c984fa 0xbc4064804f0a62 0x834121852d05e6 0x1e4120823d0a4a)))) (q (q (q (w 0x842ef8229010a 0x14bc280852b0086 0x56622f83748193 0x8e608481710c2d) (w 0x3f213ec55b052d 0xf40a4405f80be 0x86c10b42b382ce 0x117e14c82950867)) (q (w 0x59a235c11d0359 0x34a27ec0fb01f2 0xc9418b4085810a 0xd1422284368a57) (w 0x94219452d8636 0xe8a219c299052a 0x94191452b8a56 0x20c2ed45318046))) (q (q (w 0x170e06c855b8112 0x6b40d4808900bd 0x29403480c08b97 0x296106823e80d3) (w 0xd822f2c25106c9 0x2bc0694361849a 0xb1c2f382bc8c0f 0x4c00684de8bcf)) (q (w 0x14c06b46478a86 0x8f2325c07d0c93 0x1440b143fd87fa 0xa74256464d8282) (w 0x58401c82d08c9f 0x98c256416382c6 0x1946114854685a3 0x58a329c0170c8d)))))) (q (q (q (q (q (w 0x93c2f3416382e2 0x73c0b345e78452 0x195e03f80d28cab 0x1802288c5110729) (w 0x852300c24f0452 0x1842e24215843a 0x4b40b0421d835e 0xb1c17246598262)) (q (w 0x193e131864e8cb7 0x18022e6c5cd0841 0x98c320465d8086 0x4f40a44641880a) (w 0xd6411c465f82ce 0x198602980d88473 0x10b41fc8321072d 0x146c109845705ce))) (q (q (w 0x115c10686028427 0x84c28982970a12 0x84e0218023004a 0x1f403c85df01a9) (w 0x12b203cc0d300fe 0x192c2f6407d84ba 0xc8603c85010a3e 0x12b616282c709a9)) (q (w 0x14f226ac11b02cd 0x151c24684c50bce 0x28c05b80b90cc7 0x2cc05a86628ccb) (w 0x179c2fc46638146 0x6c1f983eb09be 0x179e05186650cc6 0x3b416382e506c9)))) (q (q (q (w 0x131429e832704a6 0x15342a48545091a 0xb9605980ab016a 0xd94262865b0a79) (w 0x94c07680ad0172 0x151424684df064e 0xb96172854d0a92 0x185a1b2c6450641)) (q (w 0x10d21abc10f06ae 0x1524193816f04a2 0x10cc29d820d06ae 0x44c08e815b0a8a) (w 0x15221abc54d035e 0xb34193854f0472 0x107421c82bd0632 0x8341208405080e))) (q (q (w 0x4742a284330a76 0x43c03f80a30226 0x7042a680790086 0x151c11481af0642) (w 0x1234262853d06ae 0x2ac03080b500c6 0x13c0de81c10166 0x1e41b2832100fe)) (q (w 0xb641d7856c816b 0xfac04d85670536 0x2bc01883b500de 0x137c0fc81fb0bf2) (w 0x13c05a810507de 0x6c41b2805300a2 0x6f40e081b900f2 0x100a018c32100fe))))) (q (q (q (q (w 0x1bc04d829b05b2 0x130428d81b104f2 0x23c219406f8a32 0x142414d807d011f) (w 0xb1c127864f0426 0x38428c806f0a1a 0x1340118489012a 0x6e405181b1003e)) (q (w 0xc840e0851b00fe 0x2dc26c86350a16 0x140c05784c10166 0x7e1b2803100f2) (w 0xc60598543002d 0x1922026c0530c25 0x2dc2fb835300fe 0x7c08880310c8e))) (q (q (w 0x1fc0de81b900f2 0x14c0b2401f8642 0x1be0ae81ae8063 0x140a03cc08d01ad) (w 0x6bc03c8433023a 0x234309806100c6 0x116203cc08d0c7e 0x93c301407d84a2)) (q (w 0x23403c80d28137 0x46c0c881ae80f3 0x2d600f85030386 0x4c409680310a05) (w 0x145c074807c8063 0x129424485130a1a 0xc405a407d8a36 0x191a05ac08d00f2)))) (q (q (q (w 0x140c08d80530cbe 0x2c01880b50376 0xc628f80790012 0x6a03cc0b30109) (w 0x6e029804f00a2 0x216238802b04f9 0x108205ac08b0cc1 0x184c2f640e189c6)) (q (w 0x46c0d741058166 0x6e602985de825b 0x35c06a808b0bd9 0x35a045c0790372) (w 0x34a026c08d009a 0x23402681bd816e 0x13601880790116 0x184a045c1c701a5))) (q (q (w 0x22c0e880b7010a 0x14040d0808d00f2 0xc41da83bb009a 0x9413e808e810b) (w 0x34c05b80bb0c26 0x23404283db012a 0x22e018804d0a02 0xc404581cd0ba5)) (q (w 0x134280808d035e 0x1e40184085810a 0x23e0e581ae8117 0x36401d86130046) (w 0x1342808085011a 0x2140e7808b0062 0x123c12040318062 0x2161da8532809b)))))))) (q (q (q (q (q (q (q (w 0x12b426582cf0b21 0x127c1c0849a8117 0x73e106841a8383 0xaf2109c4130ae9) (w 0x192c25340e181c2 0x14426d42398a02 0xaf42f680d4857b 0x8e611c84a70a02)) (q (w 0x180215ec0b701a9 0x2cc06a40e381c6 0xd4e106809a8643 0xd5e28081b901a9) (w 0x17b406b80270ca9 0xa6c17943658a02 0x14040dc83648807 0x14c0b341b986ae))) (q (q (w 0xc8619081b886af 0x3a6074865d0a4d 0x14cc11486410191 0x32629485250a4e) (w 0x122c03c823901d2 0xef42808321009e 0xee41da852f0776 0x3a60dc80b301a6)) (q (w 0xbc429482c50a4d 0xb0c0638041046e 0xeec069805701d2 0x13c0dc80b30022) (w 0x14d2020c5010642 0x322020c041075e 0x14bc29382cd01c6 0xee41dd83b501a6)))) (q (q (q (w 0x10426183af0a6a 0x10c0dc80790166 0x1404190804f0916 0x15e04584cc8083) (w 0x59203cc2430805 0x7f2013c021004e 0x1ae0ff81f900d6 0x402063c1590629)) (q (w 0x7741e340c987da 0x98c30240e385ba 0x56622b850c81d3 0x12a204ec01f0139) (w 0xfba0dcc54d0546 0x172a0eec4a30546 0xa8c25941fd81f2 0xa7c2c94237853a))) (q (q (w 0x12ba11bc2370976 0x87211cc571054a 0x88c310421d8106 0x25e179809705de) (w 0xbb40ff820304b5 0x8dc11c857e84b7 0x8e630985da846f 0x8b6169822d0581)) (q (w 0x6ac02880650c25 0x2342e980b5052a 0xee01d8160816b 0x59210bc217052d) (w 0x15ac1bc403b8076 0x8e2169c2630aea 0x2342e980b70166 0xbb6041861a85bb))))) (q (q (q (q (w 0x8a417b85cd057d 0xbc41dc856285e3 0x159c11a8263041a 0x176c2f683b5023a) (w 0x17e4059810501f2 0x41608980a3016e 0x5ea180c1f30601 0x2342ad415782ae)) (q (w 0xc8600b844e82f7 0x170a1b2c20109e9 0x2c09043ed8ba6 0xc2618483888243) (w 0x38a04bc30d012d 0xc1419440e3821e 0xc860888320860b 0xd42194c5430ca5))) (q (q (w 0x98c0eb43518042 0xe26021845283af 0xcaa0bfc08302fd 0xb1432744038452) (w 0x184c032845e8827 0x16aa032c0310356 0x840d6441b841a 0x10d605585c4883b)) (q (w 0x113e0418187035d 0xc02229c26305e1 0x20c07d4347868e 0xd4e1a9849c88af) (w 0x73a238c03d02bd 0xb0c31841cf849a 0x5fe0bf8016891f 0x129e2d583270b79)))) (q (q (q (w 0xc7e041831f0b89 0xe8a256c04f01ad 0x46c07c44b38666 0x22427e44bb8b96) (w 0xc9c2dc44c38106 0x5c27e44cb8b4e 0x85610a8322899b 0x17f226dc08301b1)) (q (w 0x138e00785db02f6 0x160227ac05101ad 0x169a27ec57d0702 0x90c19f4525841a) (w 0x14a601881aa867f 0x104e181841309fd 0x34009801701fd 0x5f4190430b8616))) (q (q (w 0x14ce00b80f88a5f 0x16d213dc27b0719 0xd8a2adc5b70702 0x7421b1c47b0796) (w 0xb8a0ecc1d902fa 0xee418040f781ee 0x8e011841c8797 0xe360c2817d0719)) (q (w 0x6aa058c0b103b1 0x7660c181d100ba 0x6aa20ec263098d 0x176428344c7810e) (w 0x18bc1d3456785c6 0x23423543a38746 0x6ec0df830a8ad7 0x5c00680fa8617)))))) (q (q (q (q (q (w 0x107617b841c81f7 0x151429e84030a75 0x10ba201c5470a96 0xb1c275456d8452) (w 0xe3a163c3eb09da 0x8a42d1427f84fe 0x15c611f823d041a 0x164632682ed0975)) (q (w 0x190a2c9c04f04c1 0x32407a45b986e6 0x4f609e830a8193 0x122185c04f01a9) (w 0x7c1b845bd815a 0x1be03783ec86e3 0x13a206fc0df08e9 0x12021f6c17302e2))) (q (q (w 0x5bc2f24475864a 0x116612684588903 0xbba274c2c50781 0x9c02f439d873a) (w 0x47423581a90076 0x170e17b8378804f 0x46203dc07b0bb5 0x65c0d44119826a)) (q (w 0xc9431e41358326 0x173608b86428327 0x17660f381eb0521 0x936127824d0931) (w 0x3ea140c2810719 0x144a07dc1110026 0x177e285851909f6 0x17962db82c50b15)))) (q (q (q (w 0x127e24f82c50925 0xc721d3c333074d 0x6b22f6c1f303de 0xe341d2412f825e) (w 0xd6c1ee80a88bef 0x394076848486b7 0x3400b83e887bb 0xbdc2ca45fd8026)) (q (w 0x4bc0504595841a 0x4be0a880fa8143 0x5c009800d09d5 0x17f62ce85fc802f) (w 0x153200bc585002d 0x6ec1c54601854a 0x180630084a88717 0x16042bf84fd0781))) (q (q (w 0x32c141806c8c07 0xac22f406d818a 0x14ca015c1ad0532 0x3160098111001a) (w 0x32e254829f0a75 0xa0e21a85bd09bd 0xc0c0bd821309d5 0x14a214cc08300e6)) (q (w 0x8040354529811a 0x138e00a84e280d7 0x66a16ec28705b9 0x234032419b8402) (w 0x3ce079813880cb 0x138a08ac3070229 0x8840cd40198032 0x66e04484568273))))) (q (q (q (q (w 0x8861a8802504f9 0xb1c2ed82d10605 0x2dc05182e10bf2 0xb1e19382fc84fb) (w 0xe418f80230c25 0xb4604680d301ae 0x14ea17ec2f705a5 0xb3426241b98372)) (q (w 0x8342c343078a7a 0x15421a8c28f0aea 0xe042d344578bb2 0x7042ad82e90b56) (w 0xe0426542e98a22 0x17241fc8397094e 0x95e12b8253085a 0xba6174849f0bca))) (q (q (w 0x151424682c70a7d 0xa7429f42c78a92 0xfe616383978a76 0x37a003c00707e1) (w 0x143425284c10702 0xb7206fc5190a3a 0x6b425d811b00a2 0x23429480310306)) (q (w 0xad200cc2870032 0x14a20f7c1ef03f6 0x94c1ff42b58302 0x12341c08327054a) (w 0x152c2a284a90a7e 0xb7608585cc84a7 0xfbc276832706c1 0x1232193c3e9046a)))) (q (q (q (w 0xe5c2a643618136 0x3de16780f6872f 0xc9a167c03105a1 0x4ec07d42d18696) (w 0x7e40f881ee864f 0x153c129854883df 0x45c01d41f18a9a 0x94e0c384c683f3)) (q (w 0x128a134c08704d1 0x6dc03e434b836e 0x37a03ec4a505c2 0xb8403e85bd0c1e) (w 0xb8411b807d89b2 0x2cc2e240df85da 0xffe04183da87e3 0x140c06f862500fa))) (q (q (w 0xaf206fc2e1046e 0x8dc174834b00a2 0xaf61dd80df05c2 0x78425e85070971) (w 0x2bc13e42e9836e 0xb8411b80d504fb 0x37c15e804f0776 0x70412b855a857b)) (q (w 0x364027824d0b92 0xbb404180b30362 0x37c1708237057a 0x6e076801a84af) (w 0x2dc15ec0eb0945 0x95c1f8801b01aa 0xa0c26240df81be 0x13742a581f101ee))))))) (q (q (q (q (q (q (w 0x153c2a485410a6e 0x3de06f82e1046e 0x3dc0f8c0eb0951 0x189c04a40df81be) (w 0xed406f4095830a 0x12a40db845881ef 0xa0e2a482578a8a 0xed40f840f781ee)) (q (w 0x1f206fc0df01ee 0x129415285290306 0x1f606f801901be 0x37e0c180870c51) (w 0xa0a03ec3b500f9 0x136203ec07d03e2 0x1fc00f81bd05da 0x6f603f84f481ef))) (q (q (w 0x6f427f82d107e5 0xb841dc801f0c3a 0xa0c0de83e88507 0xfa2141c01f0c3a) (w 0x3da168c2ed0bf6 0x35a141c07d0506 0x187400dc07f0036 0x1f407b8283003e)) (q (w 0x6b4050812281ef 0x28603f829b003e 0x187400c81bd0bb5 0x3dc14e80a1003e) (w 0x20411c40a180fa 0x48e050850281ef 0xfe4172829b0169 0x1234076816f08aa)))) (q (q (q (w 0x152c1c0807f095a 0x7c2a785490a8a 0x116c274423985c2 0x8e40914283858a) (w 0xb1a091c0a100fa 0x6c11cc48d02de 0x152403f847d095a 0x1f41708503003e)) (q (w 0x932163c1230142 0x151c08985d5095a 0x15242a283b1035a 0x824281801f0a9e) (w 0xa7429d8081052e 0x28409182c70536 0x189c1ed407d80fa 0x17ec2ed40a18306))) (q (q (w 0x8dc00f807f05da 0x48e00c82e1053a 0x8e2104c3af00f9 0xb8412b807f095a) (w 0xb9211cc2090a06 0x2d4256848d02de 0x18041cb801f00fe 0x131205ac2e10536)) (q (w 0x39432b801b0156 0x140c05a823903e2 0xebc2a440b58412 0x1ea03ec07d016a) (w 0x2bc1f5407b8102 0x2d605b80818166 0x82605b80b307d1 0x14ea11cc6570945))))) (q (q (q (q (w 0x93614d829d052a 0x1ee02e807b0945 0x35c056807f0941 0x128a12bc0eb01ca) (w 0x2440e140f781ee 0x3dc0fe802f020e 0x8e2017c28703de 0x6c15e41fd81d6)) (q (w 0x8e603e851a8037 0x13c1a9428787ca 0x7c06c82370086 0x6417680830afe) (w 0x16a414383ef05c2 0x174a11cc23900fa 0x2640e1428780a2 0x6bc03381170332))) (q (q (w 0x61c135825308d2 0x8e42a64087810e 0x153405b809980fa 0x2cc1f7418780fa) (w 0x26604c807d030e 0x61e1be83a904fd 0x26603e80990a99 0x127421a85bd07dd)) (q (w 0x26407280ed09a6 0x17cc2ef407d80fa 0xb840ac850905c6 0x2641d7808a8133) (w 0xefa045c3e5076a 0x1424244820d0452 0xb8428981590a2a 0x33614280cc8133)))) (q (q (q (w 0xc34187825906d5 0x5c40098201040a 0x14432680b10256 0x22c2de80990282) (w 0x2661dc82e100fa 0x4ac0588171002d 0x142c0a080510c9a 0x5e03e808b0132)) (q (w 0x9c40ff8277042d 0x23404a84330117 0x5c00885d3050e 0x2560258260802f) (w 0x26626c80830141 0x262058c2630b85 0x93c2b84099802e 0xba428884fd0382))) (q (q (w 0x17fc23c8043009e 0xa64214842b01b2 0x171427f412b85c6 0x48c32b812b058a) (w 0x6404c8017075e 0x2661da83b90132 0x10c027809b0925 0x20c2b780d9041a)) (q (w 0x161c28580190246 0x5e04c801709d6 0xa3a04cc3e50a05 0x26204dc5750a4a) (w 0x22c22f4099802e 0x140a091c08d0117 0x5cc0fc412b802e 0x6660f0851082b3)))))) (q (q (q (q (q (w 0x153c1c082c50506 0x10c20141c18a96 0xa7426f808301b2 0x70e00b80990a76) (w 0x70c14e83ab0381 0x26403280170a76 0x13c106836080cb 0x14ec04180d90086)) (q (w 0x1942a284df010e 0x70e00b80990256 0x70a043c087005d 0x194043853b053a) (w 0x5c17080990256 0x21e19282a680cb 0x2660b9811702c1 0x5e00b80650a79))) (q (q (w 0x1961348287005d 0x140c095c3bb002d 0xe040cc856682e7 0x8c4043853a8333) (w 0x9740bc82c10a52 0x170422e837506ee 0xe542e4846d0486 0xb0c32b84a9036e)) (q (w 0x151c1c0819905ee 0xedc2a2854b0a9e 0x21e03e80170256 0x4ac14e80650a75) (w 0x5cc17080870536 0xeb400b4065802e 0x87c04f406580ca 0xecc03240878436)))) (q (q (q (w 0x2cc26c4017802e 0x140c00b80b7002e 0x27e05b801680cb 0x2cc27584130bb5) (w 0x2cc017412b8146 0x5c170809f0256 0x27c0e0853c813f 0xa74091853a8257)) (q (w 0x4604f80110256 0x3dc03d80630499 0x4ac14e82a50a76 0x4600b809f0022) (w 0x2ec03dc0b906cd 0x9f2008c0170022 0x5c17080b7005e 0x176a04fc0170166))) (q (q (w 0x5c17080b7005e 0x5c059809f053a 0x179a04fc0170176 0xf42818095812a) (w 0x27c03e8017017a 0x2f604f80170aae 0x152c29e81d70989 0x17422f40f78a76)) (q (w 0x28c05580f700c6 0x2f402e8063049a 0x441d5809f002e 0xed4008c011075a) (w 0x2b401e8094813f 0x80c19f409589be 0x6c41c785c903fe 0xdf40d5837f0622))))) (q (q (q (q (w 0x254030805d00c6 0x14ec14e85030752 0x8cc008801700fa 0xad43234095813e) (w 0xbc01e815902c6 0xb8404a81ef002e 0x27c03e801100ca 0x11a40c384c6805f)) (q (w 0x254017806100c6 0xec41198011002e 0x3ac24140118022 0x7f403f804901da) (w 0x5e00885c501a6 0xbe05b80e50101 0x140a031c03904ad 0xbe00b8011005e))) (q (q (w 0x2ac06b804f07b9 0x5c031801b00ba 0xc9a008c02f0022 0x5e0b281670262) (w 0xe8200dc00b0441 0x6dc16c402f878a 0x3740738484809f 0x18e0b7836280bb)) (q (w 0x150a032c1d308f5 0x74c031407d8776 0x12a406e84c480c7 0x25611483d88103) (w 0xae2031c25100c5 0x135204fc22907fa 0x11c1aa40bd8042 0xfec1208247008a)))) (q (q (q (w 0x6a022c20d0452 0xf2c10a401b8042 0x9c3218151017a 0x152a013c11d08d6) (w 0x16c0c440e58772 0x17ec25d405b832a 0x39e00f807f0c3a 0x6ac08d818301f1)) (q (w 0x63406440ed835a 0x13ea064c37906ea 0xc8a052c0a50bde 0x195406c40f7823a) (w 0x9b4038806681f3 0x1c6114804c80cf 0x112091c3810c45 0x3ca022c3fb0496))) (q (q (w 0x102095c14d031a 0x98c15f4151859e 0x4c00684cc82b3 0xcac068842e801b) (w 0x58e2f084f681a3 0xccc0b7c5ed0c59 0x98c1484173892a 0x2c04484e0830f)) (q (w 0x6560cb86368313 0x666259862f074d 0x10020e0c0410a3d 0x15d20e1c249048a) (w 0x75e14f82e70be6 0x14bc2fe81970355 0x8220f0c1170b3a 0x98c03841ef8236))))))))) (q (q (q (q (q (q (q (q (w 0xeec2c5820d059a 0x6406c857b0086 0xed42da83b90b5a 0x7840ed84d103de) (w 0xebc2db811d0b4a 0x7440d082d080e3 0x686038811b0276 0x14bc0e8815d01b1)) (q (w 0x1c408b859d0342 0x6b4038c11b0412 0x19640aa85fc8343 0x3420f0c19702c2) (w 0x14c00b40d18452 0x16740d0817d00e2 0x6862fd818307d2 0x6ba0f7c5310c15))) (q (q (w 0xfa2038c0710342 0x1c404180890c9a 0x4c62fe81310343 0xec0b3804b02ed) (w 0x20c038404b8282 0x50401c81d083f3 0x159401081f9020e 0x860cb80710346)) (q (w 0x59a01cc10b0095 0x4c401080390336 0x8603881a50aca 0x5c0f080cf03a1) (w 0x1c40d181a50b3a 0x5e010813b021a 0x59c0d3820903a1 0xfa40288071017a)))) (q (q (q (w 0x1c405e801703b2 0x5dc02484c28043 0x45c0d0815b02aa 0x840e281c70352) (w 0x5e00b80710aca 0x159400b81410335 0xd0c2b0401780e2 0x17da010c1e903da)) (q (w 0xe8c19e81ff044a 0xc8201cc17d030a 0x5f404c816102e2 0xa0412d838c8097) (w 0xe401382a9074a 0x540be81850642 0x5040d186190096 0x13941694027834e))) (q (q (w 0xeec1d784eb071a 0xc0c0d1807302f2 0x60c07e81fb030a 0x69c308823505ee) (w 0x6140c1830301fa 0xee41f9403982f6 0xe9201cc1830072 0x1c613d826f04ee)) (q (w 0xe204cc20d030d 0x50402540398112 0xa04066838c8097 0x76c01f806c817b) (w 0xe405b807f0306 0x6141d1833b0642 0x1b60be81a30c32 0x146428482130a15))))) (q (q (q (q (w 0x124252850d00ba 0x12c03983bb00ae 0x23405b807f034e 0xe41558057830a) (w 0x1b414d81a30c32 0x144c17e850a80bb 0x1b628c85090a2a 0x5410382b1045a)) (q (w 0x1cc0bc805d0536 0x60c03880b700fe 0x2340d3804b0672 0x18641d180390772) (w 0x6140d1817d0332 0x1294081850c80bb 0x12c03f805700e3 0x186401c808d034e))) (q (q (w 0xfc05e40578346 0x9e402b403f83b6 0x1741d2838d007e 0x6141d1833b0642) (w 0x68c30c804b02fa 0xebc01c80b7034e 0x854038806c807f 0x23400480730602)) (q (w 0x6140d3803900fe 0x1440b3404b82f2 0x69c02580578282 0x187c240404b8072) (w 0x161c24a857500bb 0xbdc24b406d8b4e 0xf5421d8481062a 0x2f61a8820d082a)))) (q (q (q (w 0x163424d805d0135 0xe8a02ec06d017a 0xebc013406d875e 0x69c0a0815f0266) (w 0x9e01c80b70092 0x1b400a8399012d 0x5f40d180390096 0xa6c02e4015830a)) (q (w 0x1b41928015074a 0xe405b804902fa 0x560c280730346 0xfc00a80170a2d) (w 0x2341808009042a 0x560c281a70072 0x8f402180270a11 0x120412884510bfe))) (q (q (w 0x15ec2b784910452 0x1b419280150af2 0x5f40c2804b0092 0x2dc046803f0346) (w 0x561dd83b90072 0x197a013c251047d 0x47410a80090a62 0x6a400a81ac8013)) (q (w 0xe604480d8802b 0x28201fc00b01bd 0x17b4278404b8016 0x36088800c80bb) (w 0xc8a008c3910021 0x7c429f406d868e 0x12a40db854c812f 0xcbc31582408137)))))) (q (q (q (q (q (w 0x13140e9854e8143 0xde40bc85f0817b 0x3361b982f505fe 0xf1a06fc37f0965) (w 0xda419e40fd873a 0xebc29c41038446 0xb5c0878337040e 0xbca083c2ef05b6)) (q (w 0xbc08481070206 0xed424d402f85de 0x107424a410384c6 0x41e1b58639064a) (w 0x90c09c85e902e5 0x11dc283849d020e 0xae41ae85e30692 0xed424d830104c6))) (q (q (w 0x12441148341077a 0x126408184be820f 0x122400c8491020e 0x74c166848b091a) (w 0x4a409283168207 0x4262208330820f 0x2cc085c0530469 0x144c2fd80d301ae)) (q (w 0x74c267410f8a8a 0xed405e41118b56 0x20c04483ea824b 0xa404784e08253) (w 0xd1c03682150016 0x1294027851a8017 0x141c28d404f8982 0x145c2f1833308ee)))) (q (q (q (w 0x8a416684bf0572 0xef428a84c10c1e 0xa407c812080db 0x47407b8215004a) (w 0x216042851e811f 0x6c404d80df0a91 0x11dc0f180650782 0xcbc225844307ae)) (q (w 0x151c26283070102 0x5a430581370282 0x3fc01d8051024a 0xbd415b808900fe) (w 0xef408e8301089e 0xec1bd85f08077 0xbec072403b8602 0x146201dc0850076))) (q (q (w 0xee01d8065884e 0x46407d81810be1 0x242e381ef0052 0xc3407b811d042a) (w 0xc42b540098bae 0x17c40c8812e8137 0x94014811902ca 0x26c10a85c703de)) (q (w 0x47407b85d7061a 0x96042803b00ca 0x13a014c09b011d 0x145c1b2806b046e) (w 0x1b425f805d02de 0x142413183730a2a 0xef430784c1059a 0x140c00f83b90077))))) (q (q (q (q (w 0x13e01283730052 0xdc40ff8615010d 0xec0b7831d00fe 0x98c02783b900da) (w 0xdcc01485030a12 0x544281403b804a 0x941b980290076 0xec1e585028077)) (q (w 0x582027c02506e6 0x48c0b4854d027a 0x11741eb846d03c6 0x12a413180cd08ce) (w 0x6c405e853b0102 0xc040a28473003e 0x3fa02ec3bd06e6 0x1742e883db00a6))) (q (q (w 0x26c0a285cb08e6 0x7cc180804f023a 0x70401283730076 0xee1808028804b) (w 0x522027c3b9076a 0x123202ec0ff00a6 0x70c023854902ea 0xf7c107823b0482)) (q (w 0x108c0ea80a906b6 0x97c13284490816 0x182c09b8447065e 0xbd402e803300a2) (w 0xec114844f0012 0x150426e811d0a8e 0x11e04d853b0a6e 0xa42004c2fb0011)))) (q (q (q (w 0x8ac1ad820f00ee 0x105c21182b90576 0x3fc066805508ca 0xa4090826308e6) (w 0x7c25480090a96 0x14ec02381450b96 0x184402784dd0a6e 0x2605f811d0136)) (q (w 0xf42014c3b90a05 0xa32023c50d00e2 0x10c039809f00f2 0x176057832d01a6) (w 0x17428680eb008d 0x98c15c841f0bd6 0x8a425285030a12 0x1454213851902a2))) (q (q (w 0x140c05786570052 0x181c28140098012 0x70400480248053 0x67401b82928013) (w 0x9e4196865701a6 0xde281850d015e 0x3541f2805309bd 0x17602983d2808f)) (q (w 0x11c035c0ad09be 0xdc08e804f043a 0x70400482c3058a 0x2ac0354009804a) (w 0x136c01c84de804b 0x10d426f4039804a 0xf9428f803900a6 0xf92012c51f004a))))))) (q (q (q (q (q (q (w 0x18c41fd4039815e 0xb0c162840909da 0x8a41488605082a 0xc0c1f9820d04c6) (w 0x1cc041808902f6 0x2bc1da83b901a6 0x92027c0250072 0x10d4085406b8082)) (q (w 0x1ac01c804f065a 0x121a012c009004a 0x3a411a820b041e 0x43c03980830112) (w 0x11dc03483c1070a 0xd3421285e3079e 0x12d41ae82b901ba 0x183407382cd0452))) (q (q (w 0x44426785a70b46 0x15742cb84ef0abe 0x9400482b70aee 0xee41da83bd0032) (w 0x1341c486048073 0xf0c23a8318809b 0x11e421c811302b6 0x101420383db002e)) (q (w 0x126c120830300c6 0x364256804300a6 0xc22027c1d30bf6 0xa3c0db834d0542) (w 0x17ac0f183c30782 0x101420383d708f2 0x77c0c58045081a 0x126c0d381d102a6)))) (q (q (q (w 0x1934024816702d2 0x22418180510282 0x13e402780730106 0x7ac131825f0b3e) (w 0x941de8229009a 0x3740e982cd076a 0xc62022c039041a 0x6941bf85b101b6)) (q (w 0x59c1e085070226 0x1440a0843b08f2 0xa441f984150822 0x83403980830112) (w 0xf0c15081148093 0x102423c802d004e 0x106420a8411079a 0x92c05240278522))) (q (q (w 0x9c03b82f90542 0x19c06282730296 0x45c0ae81d1032e 0xfcc02a818307b6) (w 0x10c02984970362 0x17ec06c84ad01da 0x134113822b0092 0x16642cd85af04c6)) (q (w 0x1142b184f30ac2 0x6401282b7041a 0xb3401c83b9076a 0x78a013c09103a6) (w 0x1a4064810702da 0xf3c21d84610206 0x108420f859307ae 0x5c09b814d084a))))) (q (q (q (q (w 0x12fc12a82b906ba 0xbdc06e81d3059a 0x64c1b6402d8452 0x44c295404582c2) (w 0x4d40cb819f0c06 0x5f41fa81d108f2 0x1140b483ed03c6 0x10ec2e783430692)) (q (w 0x11600c857d05ee 0x44c1e482110a59 0xe1c0b0810101e6 0xf040b4816d014e) (w 0x108423f81e303aa 0x15cc0e9804507ee 0x15f417b84e70aa2 0x5c1148039076a))) (q (q (w 0x642bc82cd00c6 0x1ba024c3b9077a 0x13e0a081cb0336 0x1241fb816b03c5) (w 0x74c01c83b5008a 0x5c2a9804f0452 0x642bc82cd00c6 0x3ca022c3b9077a)) (q (w 0x11141978343069e 0x6541928317086e 0xcc0be811303a2 0x15fc25d83ed002a) (w 0x6cc0da82ed0b22 0x5c02281b1036e 0xbdc06e82cd00c6 0x15e401682670452)))) (q (q (q (w 0xe42b984e70772 0x154c02783b50afa 0x124407384af0032 0x13200bc0190aa6) (w 0x12e425b82630452 0xb416684a0805b 0x34c1f28128805b 0x10e404a86328067)) (q (w 0x1014203843f088a 0xa84151824103ee 0xbdc06c80d10086 0x98c02682c90596) (w 0xca022c229041a 0x94106802d004e 0x195c01c83b9076a 0x9c00b84c8804f))) (q (q (w 0x5e00c80250616 0x2dc05a81290259 0x6bc08d8104804f 0xce10680e8805b) (w 0xfcc181822902f6 0xb3401680730112 0x2cc05b81cd004e 0xed41dc8039002e)) (q (w 0xc2200bc041004a 0x53c10c82f7060a 0xf0413a818f045e 0xfec18d83190786) (w 0x10ec23b80c10186 0x10842f183cf0812 0x9e10681d5084a 0xa4201cc5c5008d)))))) (q (q (q (q (q (w 0xf3c2f580c10126 0xb7c15d8425083e 0x10c159404784c6 0x8a401380e10226) (w 0x11c2a583b10a8e 0x20425480390146 0xc1c262853709ba 0x83401280bd056e)) (q (w 0x147c1de82cf0a76 0x9e00480170a8a 0x14e423e81bd0975 0xdc2024c51f003e) (w 0xb7c14d809d00b6 0x152c03f82cf0a76 0x9c03f80490c76 0xc1c167853b041a))) (q (q (w 0x9400b85450a3e 0x136200bc009056e 0x195c32280b70046 0x140c00f85010bea) (w 0xac2844025802e 0x135a013c25d04c6 0x44c04585090b2a 0x6b4025802302f2)) (q (w 0xadc06c80270356 0xdcc28185130a02 0x9e11484d68047 0x14241068263009a) (w 0xb3428185130862 0xae00480170982 0xc4284804509ad 0x24289802b0046)))) (q (q (q (w 0x1294282850f0a06 0x5c0328017004a 0xae00b80648047 0x1422022c20d008d) (w 0x28c0158045059e 0x9425280dd0046 0xef4260860f059a 0x5c00485130a02)) (q (w 0x22c00d85d28047 0x1404284808d007e 0x6e03283730a06 0x140416182c5006d) (w 0xca012c023002e 0x6c2898073004e 0x140c01180af00ca 0x9415b8009002e))) (q (q (w 0x2600b80230052 0x16ea00bc11f06ad 0xeec1d7858d0012 0x8e1d9801b8a96) (w 0x163a012c3b50035 0xa4413184b10546 0xea400d4027851e 0xae17580fc8053)) (q (w 0xc0201bc0090a9d 0x61400d403f86e6 0x11e1b984e0808b 0x100a00dc3350035) (w 0xdcc2ef404986e6 0x1361b982dc8097 0xea027c3730311 0xdcc047403b86e6))))) (q (q (q (q (w 0x2e1b9800a80ab 0x16e29380090a69 0x18e2c480090b65 0x17e400483af09fd) (w 0x1474004850a80cb 0xde01b853c80cf 0x1a02dc3bb00b5 0x7243054007831a)) (q (w 0x174401f40698be2 0x5c07f821480d7 0x8a41f940178286 0x28c05985f902b2) (w 0x8541dc803e80db 0x47402d403f80a6 0x15201fc3af007e 0xfc020811d00d6))) (q (q (w 0x1ae1dd806680b7 0x168202dc3af00b6 0x1f42c28009075e 0x4e009806f8a86) (w 0x5fa038c06f055d 0x1bc006407780de 0x1be0378162801b 0x14da03cc3b90a6d)) (q (w 0x17ec0f2407d804a 0x141403f85f50c96 0x3d2042c5210a6e 0x3c41c183e707c2) (w 0x16fc1ba8379024e 0x104421d85830636 0x12ac151828b082a 0x14dc00c8551010a)))) (q (q (q (w 0x40f681e70aba 0x141429081eb000a 0xea002c07d0ad2 0x1484282807d00f2) (w 0x3c2002c00500f3 0x79c18d85bf024e 0x422000c00103da 0x8409383e306be)) (q (w 0x173c11d831b0002 0xdd423184090876 0x7b40f481e7018e 0x603e81f503d6) (w 0xd141bc81270255 0x160c18d85bf0042 0x1054208843b0b9e 0x15640f681e903ce))) (q (q (w 0x158403e81eb0006 0x10c01680d88007 0x102c1bc824102f2 0xc5421d843d08c6) (w 0x1cc14d83a1064a 0xdfc00184570516 0x15742a883b90002 0x7a40f380790032)) (q (w 0x141403e81eb03da 0x1429b85210722 0x137c06784708003 0x44c10e804f008e) (w 0x151c01482f70636 0x83428180390756 0xe28f82cf0a76 0x1629f8097039d)))))))) (q (q (q (q (q (q (w 0x55c0aa802b005d 0x1403883ab0006 0x14e414784150876 0xb3c29d820d003e) (w 0x8a401940038a3e 0xb542a380290a7a 0x14fc17783ab0586 0x14ec001829b0196)) (q (w 0xe00f851f059e 0x874144811305e1 0x1ec26f80490a7a 0x10c02980510052) (w 0xeac06b80a30a8e 0x83418985030072 0x1cc28f82cf0a76 0x14fa001c003000b))) (q (q (w 0x14037853d03ae 0x38c0408029075a 0xdb4121839f0736 0x5c41ac844d06de) (w 0x14e428180030a92 0x12a428f82cf0a76 0xeac01d4003803e 0x16281851f0052)) (q (w 0x16e429e811308a5 0x151c25d80290172 0xe41d5831f0146 0x142a2820d0006) (w 0x14ec29c85030652 0xa2001c51f059e 0x151c2a2853d0ada 0xeac00280a30172)))) (q (q (q (w 0xb3c29d85030072 0x1dc14d84bb0a3e 0xc086838b0376 0xe28f85390a06) (w 0x147c01c805d00f5 0x194421740058a06 0x182c2a280290756 0x20c04484df007a)) (q (w 0x14ec32280d70372 0x1401b853d059e 0x140c28f80390146 0xa6c04e81b88033) (w 0x137c02c80cf059e 0xe400c805300a2 0x292010c5030a3e 0xa410682df091e))) (q (q (w 0x1514008853f0042 0x33c26f80610be2 0x64021805300a2 0x14ec28180390146) (w 0xdc29e851f059e 0xc008c54d000a 0xda001c005006e 0x6fc02680290046)) (q (w 0x44281851f0006 0x1aa002c0250007 0x5a008c003075e 0xbb408e803b028a) (w 0xc01280030022 0x661dd8002802f 0x5e0018151002d 0xa010c3af0005))))) (q (q (q (q (w 0xebc03340238a46 0x10541c9850a8053 0x165413185548057 0x5e402283f30776) (w 0x154c2af83b90226 0x3b40d681ab001e 0xbb416780170bf6 0x262007c0030022)) (q (w 0x1554017c31b0c12 0x941dd820d05ee 0x5ec11a84bb07e6 0x44c044807305da) (w 0x3c00180110772 0xbdc0174033802e 0x242c0841b0b56 0xa3c2728026805f))) (q (q (w 0x83418d843d082e 0xbc2c3856f05ee 0x18c0a9800d033e 0xebc1dd802503a2) (w 0xee4019814100a2 0x1cc16780170006 0x4408b811300fe 0x158a006c00f034e)) (q (w 0x94106826305e2 0x5ec11a84bb0772 0x3405180b70bf2 0x4417680170226) (w 0x3600780890006 0xeec17b82d30aa9 0x8d41dc81dd0ac6 0x1cc176805f02f6)))) (q (q (q (w 0x54007807f0112 0x5e400b80030036 0x3402b800d0352 0x192006c0110006) (w 0xc05980b70112 0xd403a8006801f 0xa440588375003a 0x17ac2308241065e)) (q (w 0x108420f84090b9e 0x1b4131822905ee 0x17e407784a307e6 0x83400180b3016e) (w 0x14c07c40018002 0xee400080030236 0x3c001800d003e 0x4022802c8003))) (q (q (w 0xa000c003001e 0xc05d80010052 0xc05d80288003 0x14c034810e800f) (w 0x8d2007c0030112 0x3401880ff00aa 0x3c00180b3016e 0xc0128001000e)) (q (w 0x2401085808003 0xc05d80010ade 0x1602000c00d0062 0xeec2b783af0012) (w 0x1e00680310006 0x13ac007c2290141 0x8d417b820d0776 0x4dc003800307e6)))))) (q (q (q (w 0xc4021803f07fe 0x50c0a0805d001a 0x13aa002c0050006 0x20c27f80098012) (w 0xc06c83af0776 0x1740a080050002 0x16c01240058006 0x56001800d0062)) (q (w 0x8c02582f70055 0x144c0038003004a 0x188c2378024802f 0x1cc147840f08da) (w 0x54289820d002e 0x4dc00381b10546 0x1454006801f094a 0x560028003028e))) (q (q (w 0x146c0df81bb0025 0x34001813f002a 0xa4c06c4013800a 0x4e00280010026) (w 0x145417b800f0559 0x4c0128043026e 0x1c1068003000a 0x34018800a800f)) (q (w 0x1a005c003004a 0x1400585130772 0x242ee40058006 0xebc0b3805107fe) (w 0x14008805d0032 0x69406940058006 0x104000800d000a 0x6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872408 : (runProg 5 (evenMask 217) (s1872408,get4 s1872408 0) p1872408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h39 h55 h59 h61 h79 h80 h95 h96 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1872408 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u98 Z1737 98),Z3641,(R u1 Z11 1)⟩,⟨Z548,(R u98 Z2160 98),Z3881,Z548⟩,⟨(R u18 (R Z900 u2 2) 18),Z2539,(R (R Z4017 u23 23) u27 27),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1265,Z2966,Z4123,Z1265⟩⟩,⟨⟨(R u65 Z125 65),(R u98 Z1836 98),Z3738,(R u65 Z125 65)⟩,⟨(R Z616 u80 80),Z2232,Z3918,(R Z616 u80 80)⟩,⟨Z963,(R (R Z2645 u119 119) u123 123),(R Z4036 u27 27),Z963⟩,⟨Z1369,(R (R Z3118 u123 123) u128 128),Z4152,Z1369⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3800,(R Z296 u66 66)⟩,⟨Z694,(R Z2324 u111 111),(R Z3943 u23 23),Z694⟩,⟨Z1063,Z2700,(R Z4057 u29 29),Z1063⟩,⟨Z1430,(R (R Z3200 u61 61) u64 64),Z1430,Z1430⟩⟩,⟨⟨(R u65 Z449 65),Z2074,Z3837,(R u65 Z449 65)⟩,⟨(R u32 Z791 32),Z2435,Z3990,(R u32 Z791 32)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2880 u55 55) u64 64),Z4093,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u32 (R u31 Z1607 31) 32),Z3458,(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1746,Z3684,(R u65 Z24 65)⟩,⟨(R u79 Z555 79),Z2174,(R Z3900 u23 23),(R u79 Z555 79)⟩,⟨(R u82 Z906 82),(R u34 (R u18 Z2561 18) 34),(R Z4023 u23 23),(R u82 Z906 82)⟩,⟨Z1286,Z2989,Z4128,Z1286⟩⟩,⟨⟨(R u65 Z129 65),(R u39 Z1866 39),Z3758,(R u65 Z129 65)⟩,⟨(R (R Z639 u15 15) u29 29),Z2255,(R Z3924 u29 29),(R (R Z639 u15 15) u29 29)⟩,⟨(R u18 Z985 18),Z2655,(R Z4041 u27 27),(R u18 Z985 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u127 (R u125 Z3151 125) 127),Z4156,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z328 79),(R u39 Z2017 39),Z3808,(R u79 Z328 79)⟩,⟨(R Z720 u80 80),Z2335,Z3950,(R Z720 u80 80)⟩,⟨Z1074,Z2753,(R Z4061 u29 29),Z1074⟩,⟨Z1490,Z3317,Z1490,Z1490⟩⟩,⟨⟨Z460,Z2103,Z3848,Z460⟩,⟨Z795,(R Z2461 u64 64),Z3996,Z795⟩,⟨Z1182,Z2904,Z4099,Z1182⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3506,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u39 Z1765 39),Z3718,(R u65 Z28 65)⟩,⟨Z565,(R (R Z2196 u47 47) u59 59),Z3907,Z565⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 (R u82 Z2587 82) 98),(R Z4027 u23 23),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1316 82),Z3071,Z4132,(R u82 Z1316 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1937 98),Z3763,(R Z190 u66 66)⟩,⟨Z652,Z2271,Z3930,Z652⟩,⟨(R u82 Z1007 82),Z2673,(R Z4046 u27 27),(R u82 Z1007 82)⟩,⟨Z1394,(R u127 (R u125 Z3161 125) 127),Z4160,Z1394⟩⟩,⟨⟨(R u79 Z340 79),(R u39 Z2021 39),Z3826,(R u79 Z340 79)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z2356,Z3957,(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u82 Z1103 82),Z2767,Z4081,(R u82 Z1103 82)⟩,⟨(R Z1494 u95 95),Z3328,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R Z511 u66 66),Z2115,Z3861,(R Z511 u66 66)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z2485 u80 80) u111 111) u128 128),Z4006,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1212,(R (R Z2910 u119 119) u128 128),Z4115,Z1212⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3559,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u34 Z1811 34),Z3724,(R u65 Z32 65)⟩,⟨Z607,(R (R Z2222 u111 111) u123 123),Z3914,Z607⟩,⟨Z952,(R (R Z2619 u55 55) u59 59),(R Z4031 u23 23),Z952⟩,⟨(R u82 Z1328 82),Z3111,Z4143,(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1948 98),Z3787,(R u65 Z231 65)⟩,⟨(R u79 Z659 79),(R (R Z2297 u47 47) u61 61),Z3937,(R u79 Z659 79)⟩,⟨(R (R Z1044 u23 23) u29 29),Z2690,(R Z4052 u29 29),(R (R Z1044 u23 23) u29 29)⟩,⟨Z1423,(R u127 (R u125 Z3165 125) 127),Z4165,Z1423⟩⟩,⟨⟨(R u65 Z437 65),(R Z2059 u103 103),Z3830,(R u65 Z437 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2368,(R Z3982 u23 23),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1119 82),Z2794,Z4087,(R u82 Z1119 82)⟩,⟨Z1532,Z3341,Z1532,Z1532⟩⟩,⟨⟨(R u79 Z539 79),(R u98 Z2148 98),Z3874,(R u79 Z539 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2511,Z4011,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1235,(R (R Z2938 u59 59) u61 61),Z4119,Z1235⟩,⟨(R u98 Z1730 98),Z3619,(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u98 Z1739 98),Z3680,(R u1 Z14 1)⟩,⟨(R u79 Z550 79),(R u98 Z2161 98),Z3895,(R u79 Z550 79)⟩,⟨(R u82 Z901 82),(R u34 (R u18 Z2551 18) 34),(R (R Z4018 u23 23) u29 29),(R u82 Z901 82)⟩,⟨Z1273,Z2969,Z4124,Z1273⟩⟩,⟨⟨(R u65 Z126 65),(R u98 Z1837 98),Z3739,(R u65 Z126 65)⟩,⟨Z618,Z2233,Z3921,Z618⟩,⟨Z966,(R (R Z2646 u119 119) u123 123),(R Z4037 u27 27),Z966⟩,⟨Z1370,(R (R Z3119 u123 123) u128 128),Z4153,Z1370⟩⟩,⟨⟨Z300,Z2011,Z3801,Z300⟩,⟨Z695,Z2329,(R Z3944 u27 27),Z695⟩,⟨Z1064,(R (R Z2721 u55 55) u61 61),(R Z4058 u29 29),Z1064⟩,⟨(R Z1446 u96 96),(R (R Z3201 u61 61) u64 64),(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩,⟨⟨(R u65 Z450 65),Z2076,Z3839,(R u65 Z450 65)⟩,⟨Z792,(R (R Z2458 u47 47) u64 64),Z3991,Z792⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2883 u55 55) u64 64),Z4094,(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R u32 Z1632 32) u64 64),Z3488,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u39 Z1751 39),Z3686,(R u65 Z25 65)⟩,⟨(R u79 Z556 79),(R (R Z2191 u47 47) u59 59),(R Z3901 u27 27),(R u79 Z556 79)⟩,⟨(R u82 Z907 82),(R u98 (R u82 Z2577 82) 98),(R Z4024 u23 23),(R u82 Z907 82)⟩,⟨Z1288,Z3004,Z4129,Z1288⟩⟩,⟨⟨(R u65 Z130 65),(R u39 Z1867 39),Z3759,(R u65 Z130 65)⟩,⟨(R u79 Z645 79),Z2261,Z3926,(R u79 Z645 79)⟩,⟨(R u82 Z997 82),Z2656,(R Z4043 u27 27),(R u82 Z997 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u127 (R u125 Z3152 125) 127),Z4157,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z329,(R u39 Z2018 39),Z3809,Z329⟩,⟨(R Z721 u80 80),Z2337,Z3951,(R Z721 u80 80)⟩,⟨Z1076,Z2755,(R Z4062 u29 29),Z1076⟩,⟨(R u125 Z1491 125),Z3318,(R u125 Z1491 125),(R u125 Z1491 125)⟩⟩,⟨⟨Z472,Z2106,Z3854,Z472⟩,⟨(R u32 Z796 32),Z2472,Z3998,(R u32 Z796 32)⟩,⟨(R u32 Z1196 32),(R (R Z2906 u119 119) u128 128),Z4100,(R u32 Z1196 32)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3517,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1792,Z3719,(R u65 Z29 65)⟩,⟨Z569,(R (R Z2217 u111 111) u123 123),Z3908,Z569⟩,⟨Z917,Z2594,(R Z4028 u23 23),Z917⟩,⟨(R u82 Z1319 82),(R (R Z3092 u59 59) u64 64),Z4139,(R u82 Z1319 82)⟩⟩,⟨⟨Z194,(R u98 Z1942 98),Z3774,Z194⟩,⟨(R u79 Z656 79),Z2273,Z3931,(R u79 Z656 79)⟩,⟨(R u82 Z1009 82),Z2678,(R Z4047 u27 27),(R u82 Z1009 82)⟩,⟨(R u32 Z1406 32),(R u127 (R u125 Z3162 125) 127),Z4161,(R u32 Z1406 32)⟩⟩,⟨⟨(R u79 Z343 79),Z2031,Z3827,(R u79 Z343 79)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2357,Z3959,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1107 82),Z2768,Z4082,(R u82 Z1107 82)⟩,⟨(R u32 Z1516 32),Z3333,(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨Z512,Z2117,Z3866,Z512⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z2486 u80 80) u111 111) u128 128),Z4007,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1215,Z2912,Z4116,Z1215⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3613,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 Z1827 98),Z3733,(R (R u65 Z34 65) u66 66)⟩,⟨(R Z613 u80 80),Z2223,Z3915,(R Z613 u80 80)⟩,⟨Z960,(R (R Z2620 u55 55) u59 59),(R Z4032 u23 23),Z960⟩,⟨(R u82 Z1329 82),Z3112,Z4144,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3789,(R u65 Z232 65)⟩,⟨(R u79 Z660 79),(R (R Z2299 u47 47) u61 61),Z3938,(R u79 Z660 79)⟩,⟨Z1051,Z2691,(R Z4054 u29 29),Z1051⟩,⟨Z1424,(R u127 (R u125 Z3166 125) 127),Z4166,Z1424⟩⟩,⟨⟨(R u65 Z440 65),(R Z2060 u103 103),Z3831,(R u65 Z440 65)⟩,⟨Z788,Z2369,(R Z3984 u27 27),Z788⟩,⟨Z1161,Z2802,Z4090,Z1161⟩,⟨Z1534,Z3439,Z1534,Z1534⟩⟩,⟨⟨Z541,(R u98 Z2151 98),Z3875,Z541⟩,⟨(R u82 (R u65 Z862 65) 82),Z2525,Z4012,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1256 u27 27) u29 29),(R u125 Z2956 125),Z4120,(R (R Z1256 u27 27) u29 29)⟩,⟨(R u98 Z1732 98),Z3620,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u98 Z1740 98),Z3682,(R u1 Z16 1)⟩,⟨(R u79 Z551 79),(R u98 Z2163 98),Z3896,(R u79 Z551 79)⟩,⟨(R u82 Z902 82),(R u34 (R u18 Z2557 18) 34),(R Z4020 u23 23),(R u82 Z902 82)⟩,⟨Z1274,Z2971,Z4126,Z1274⟩⟩,⟨⟨(R u65 Z127 65),(R u98 Z1839 98),Z3741,(R u65 Z127 65)⟩,⟨Z625,Z2242,(R Z3922 u23 23),Z625⟩,⟨(R u18 Z972 18),Z2647,(R Z4039 u27 27),(R u18 Z972 18)⟩,⟨Z1375,(R (R Z3120 u123 123) u128 128),Z4154,Z1375⟩⟩,⟨⟨(R u39 Z304 39),(R u39 Z2014 39),Z3803,(R u39 Z304 39)⟩,⟨(R Z718 u80 80),Z2332,(R Z3945 u29 29),(R Z718 u80 80)⟩,⟨Z1065,(R (R Z2726 u55 55) u61 61),(R Z4059 u29 29),Z1065⟩,⟨(R u125 Z1480 125),(R u125 Z3209 125),(R u125 Z1480 125),(R u125 Z1480 125)⟩⟩,⟨⟨(R u65 Z452 65),Z2077,Z3840,(R u65 Z452 65)⟩,⟨(R u32 Z793 32),(R (R Z2459 u47 47) u64 64),Z3992,(R u32 Z793 32)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2884 u55 55) u64 64),Z4096,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1659,Z3496,Z1659,Z1659⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u39 Z1763 39),Z3688,(R u65 Z26 65)⟩,⟨(R u79 Z557 79),(R (R Z2193 u47 47) u59 59),(R Z3902 u29 29),(R u79 Z557 79)⟩,⟨(R u82 Z910 82),(R u98 (R u82 Z2583 82) 98),(R Z4025 u23 23),(R u82 Z910 82)⟩,⟨(R u18 Z1297 18),Z3016,Z4130,(R u18 Z1297 18)⟩⟩,⟨⟨Z146,Z1887,Z3760,Z146⟩,⟨(R u79 Z646 79),Z2262,Z3927,(R u79 Z646 79)⟩,⟨(R u82 Z998 82),Z2664,(R Z4044 u27 27),(R u82 Z998 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u127 (R u125 Z3153 125) 127),Z4158,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z331 79),(R u39 Z2019 39),Z3816,(R u79 Z331 79)⟩,⟨Z722,Z2339,Z3952,Z722⟩,⟨(R u18 Z1083 18),Z2761,(R Z4063 u29 29),(R u18 Z1083 18)⟩,⟨(R u125 Z1492 125),Z3321,(R u125 Z1492 125),(R u125 Z1492 125)⟩⟩,⟨⟨(R Z509 u66 66),Z2111,Z3858,(R Z509 u66 66)⟩,⟨(R u32 Z797 32),(R (R Z2482 u111 111) u128 128),Z4000,(R u32 Z797 32)⟩,⟨(R u32 Z1199 32),(R (R Z2907 u119 119) u128 128),Z4102,(R u32 Z1199 32)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3553,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1794 u103 103),Z3721,(R u65 Z30 65)⟩,⟨Z588,(R (R Z2219 u111 111) u123 123),Z3912,Z588⟩,⟨(R (R Z938 u23 23) u27 27),(R (R Z2615 u55 55) u59 59),(R Z4029 u23 23),(R (R Z938 u23 23) u27 27)⟩,⟨(R u82 Z1322 82),(R (R Z3094 u59 59) u64 64),Z4140,(R u82 Z1322 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u98 Z1943 98),Z3784,(R u1 Z206 1)⟩,⟨(R u79 Z657 79),Z2275,Z3934,(R u79 Z657 79)⟩,⟨(R u82 Z1011 82),Z2679,(R Z4049 u27 27),(R u82 Z1011 82)⟩,⟨(R u32 Z1411 32),(R u127 (R u125 Z3163 125) 127),Z4162,(R u32 Z1411 32)⟩⟩,⟨⟨Z406,Z2051,Z3828,Z406⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2358,Z3960,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1113 82),Z2776,Z4084,(R u82 Z1113 82)⟩,⟨Z1519,Z3335,Z1519,Z1519⟩⟩,⟨⟨Z516,(R u34 Z2137 34),Z3868,Z516⟩,⟨(R u18 (R u1 Z838 1) 18),Z2488,Z4008,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1218,(R (R Z2933 u59 59) u61 61),Z4117,Z1218⟩,⟨(R u34 Z1714 34),Z3615,(R u34 Z1714 34),(R u34 Z1714 34)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1828 98),Z3735,(R u1 Z99 1)⟩,⟨(R Z614 u80 80),Z2229,Z3916,(R Z614 u80 80)⟩,⟨Z961,(R (R Z2641 u119 119) u123 123),(R Z4033 u23 23),Z961⟩,⟨(R u82 Z1331 82),Z3113,Z4146,(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3791,(R u65 Z237 65)⟩,⟨Z669,(R (R Z2300 u47 47) u61 61),Z3939,Z669⟩,⟨Z1053,Z2696,(R Z4055 u29 29),Z1053⟩,⟨Z1428,Z3177,Z4167,Z1428⟩⟩,⟨⟨(R u65 Z443 65),Z2064,Z3833,(R u65 Z443 65)⟩,⟨(R u32 Z789 32),Z2374,(R Z3985 u29 29),(R u32 Z789 32)⟩,⟨Z1167,Z2804,Z4091,Z1167⟩,⟨Z1546,Z3445,Z1546,Z1546⟩⟩,⟨⟨(R u79 Z543 79),(R u98 Z2154 98),Z3876,(R u79 Z543 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2537,Z4014,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1262,(R Z2962 u123 123),Z4121,Z1262⟩,⟨(R u98 Z1735 98),Z3632,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 (R Z1745 u66 66) 98),Z3683,(R (R u1 Z18 1) u2 2)⟩,⟨Z554,Z2170,Z3899,Z554⟩,⟨(R u82 Z903 82),(R u34 (R u18 Z2560 18) 34),(R Z4021 u23 23),(R u82 Z903 82)⟩,⟨Z1277,Z2972,Z4127,Z1277⟩⟩,⟨⟨(R u65 Z128 65),(R u39 Z1854 39),Z3756,(R u65 Z128 65)⟩,⟨Z627,Z2250,(R Z3923 u27 27),Z627⟩,⟨(R u18 Z974 18),Z2652,(R Z4040 u27 27),(R u18 Z974 18)⟩,⟨Z1381,(R (R Z3122 u123 123) u128 128),Z4155,Z1381⟩⟩,⟨⟨(R u39 Z307 39),(R u39 Z2015 39),Z3806,(R u39 Z307 39)⟩,⟨(R Z719 u80 80),Z2333,Z3948,(R Z719 u80 80)⟩,⟨Z1069,(R u125 Z2744 125),(R Z4060 u29 29),Z1069⟩,⟨(R u125 Z1483 125),(R Z3229 u128 128),(R u125 Z1483 125),(R u125 Z1483 125)⟩⟩,⟨⟨Z455,Z2083,Z3841,Z455⟩,⟨(R u32 Z794 32),(R (R Z2460 u47 47) u64 64),Z3995,(R u32 Z794 32)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2901,Z4098,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3500,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u39 Z1764 39),Z3716,(R u65 Z27 65)⟩,⟨Z558,(R (R Z2195 u47 47) u59 59),Z3905,Z558⟩,⟨(R u82 Z912 82),(R u98 (R u82 Z2586 82) 98),(R Z4026 u23 23),(R u82 Z912 82)⟩,⟨(R u18 Z1308 18),Z3017,Z4131,(R u18 Z1308 18)⟩⟩,⟨⟨Z159,(R u34 Z1924 34),Z3762,Z159⟩,⟨(R u79 Z647 79),Z2266,Z3929,(R u79 Z647 79)⟩,⟨(R u82 Z999 82),Z2665,(R Z4045 u27 27),(R u82 Z999 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u127 (R u125 Z3154 125) 127),Z4159,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z334 79),(R u39 Z2020 39),Z3823,(R u79 Z334 79)⟩,⟨(R u79 Z761 79),Z2345,Z3955,(R u79 Z761 79)⟩,⟨(R u18 Z1095 18),Z2762,(R Z4064 u29 29),(R u18 Z1095 18)⟩,⟨(R u125 Z1493 125),Z3323,(R u125 Z1493 125),(R u125 Z1493 125)⟩⟩,⟨⟨(R Z510 u66 66),Z2114,Z3860,(R Z510 u66 66)⟩,⟨Z830,(R (R (R Z2484 u80 80) u111 111) u128 128),Z4005,Z830⟩,⟨(R u32 Z1202 32),(R (R Z2909 u119 119) u128 128),Z4114,(R u32 Z1202 32)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3555,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1795 u103 103),Z3722,(R u65 Z31 65)⟩,⟨Z590,(R (R Z2221 u111 111) u123 123),Z3913,Z590⟩,⟨Z948,(R (R Z2616 u55 55) u59 59),(R Z4030 u23 23),Z948⟩,⟨(R u82 Z1325 82),(R (R Z3096 u59 59) u64 64),Z4141,(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1944 98),Z3786,(R u65 Z221 65)⟩,⟨(R u79 Z658 79),Z2276,Z3935,(R u79 Z658 79)⟩,⟨Z1023,Z2681,(R Z4051 u29 29),Z1023⟩,⟨(R u32 Z1413 32),(R u127 (R u125 Z3164 125) 127),Z4164,(R u32 Z1413 32)⟩⟩,⟨⟨(R u65 Z434 65),Z2054,Z3829,(R u65 Z434 65)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2367,(R Z3981 u23 23),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),Z2783,Z4086,(R u82 Z1115 82)⟩,⟨Z1520,Z3339,Z1520,Z1520⟩⟩,⟨⟨Z521,(R u98 Z2145 98),Z3873,Z521⟩,⟨(R u18 (R u1 Z840 1) 18),Z2499,Z4010,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1234 u96 96),(R (R Z2934 u59 59) u61 61),Z4118,(R Z1234 u96 96)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3617,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z1829 98),Z3737,(R u65 Z115 65)⟩,⟨Z615,Z2230,Z3917,Z615⟩,⟨Z962,(R (R Z2642 u119 119) u123 123),(R (R Z4034 u27 27) u29 29),Z962⟩,⟨(R u82 Z1332 82),Z3117,Z4147,(R u82 Z1332 82)⟩⟩,⟨⟨Z281,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3799,Z281⟩,⟨Z671,(R (R Z2302 u47 47) u61 61),Z3942,Z671⟩,⟨Z1057,Z2697,(R Z4056 u29 29),Z1057⟩,⟨Z1429,(R (R Z3198 u61 61) u64 64),Z1429,Z1429⟩⟩,⟨⟨(R u65 Z446 65),Z2065,Z3835,(R u65 Z446 65)⟩,⟨Z790,Z2375,(R Z3986 u29 29),Z790⟩,⟨(R Z1176 u95 95),Z2871,Z4092,(R Z1176 u95 95)⟩,⟨(R Z1552 u96 96),Z3449,(R Z1552 u96 96),(R Z1552 u96 96)⟩⟩,⟨⟨(R u79 Z544 79),(R u98 Z2157 98),Z3877,(R u79 Z544 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2538,Z4016,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1264,Z2965,Z4122,Z1264⟩,⟨(R u98 Z1736 98),Z3639,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872408 ok1872408)
