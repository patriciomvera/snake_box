import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12483526684) (lf 90119) (lf 90119)) (lf 1417261) (lf 63228026200147) (lf 2007157)) (node (node (lf 25839664226311) (lf 15369420854) (lf 25839664226311) (lf 25839664226311)) (lf 3825639475) (lf 53332287234073) (lf 210015311609918)) (node (node (lf 47832446984199) (lf 128657491050586) (lf 47832446984199) (lf 47832446984199)) (lf 68723570745373) (lf 9298167940976811278492) (lf 3490127)) (node (lf 10335993998) (lf 860233) (lf 1080992019110461640) (lf 3424633))) (node (node (node (lf 1543626759) (lf 11678277678) (lf 1543626759) (lf 1543626759)) (lf 34637770743847) (lf 8929206032956583854226) (lf 9298276040563618513076)) (node (node (lf 13892706439) (lf 15704997994) (lf 13892706439) (lf 13892706439)) (lf 34638441930803) (lf 136903762026649) (lf 3514795)) (node (node (lf 7896026202252887867526) (lf 16107044965) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1540280) (lf 1843420) (lf 3490139)) (node (lf 811043) (lf 113813212455051) (lf 1062978719843958954) (lf 3473791))) (node (node (node (lf 13356032135) (lf 15704809578) (lf 13356032135) (lf 13356032135)) (lf 62125695688749) (lf 16443482325) (lf 136905573990584)) (node (node (lf 3422724115) (lf 16107044931) (lf 3422724115) (lf 3422724115)) (lf 100617260679318) (lf 121510733439131) (lf 3162407)) (node (node (lf 972878684850651272) (lf 133057014022256) (lf 972878684850651272) (lf 972878684850651272)) (lf 1679561) (lf 1908965) (lf 3424615)) (node (lf 56628540203047) (lf 15906480269) (lf 139104127393965) (lf 9664503824))) (node (node (node (lf 9597722763) (lf 11677769774) (lf 9597722763) (lf 9597722763)) (lf 63225610002451) (lf 118761685926038) (lf 68727329366109)) (node (node (lf 15944596496403) (lf 136353267253326) (lf 15944596496403) (lf 15944596496403)) (lf 16711622837) (lf 68725987057693) (lf 3309881)) (node (lf 8043618171440365453450) (lf 98531217785703672605851654) (lf 127558852591782) (lf 3375473)) (node (lf 25841543503883) (lf 6510207049) (lf 132506990739632) (lf 113259898847256)))) (node (node (node (node (lf 1138823) (lf 117658213859356) (lf 1138823) (lf 1138823)) (lf 4094042157) (lf 63227757748243) (lf 68727329415253)) (node (node (lf 9731956875) (lf 133053121708086) (lf 9731956875) (lf 9731956875)) (lf 7852236853) (lf 103972048137830297449857048) (lf 8658034801)) (node (node (lf 10268893319) (lf 138553095848026) (lf 10268893319) (lf 10268893319)) (lf 12685107357) (lf 6510338127) (lf 3342675)) (node (lf 1228942) (lf 15638143177) (lf 59930565173323) (lf 3539321))) (node (node (node (lf 4764917767) (lf 1523875) (lf 4764917767) (lf 4764917767)) (lf 11142112670088899641358) (lf 6241820755) (lf 2039929)) (node (node (lf 1187857) (lf 16912957564) (lf 1187857) (lf 1187857)) (lf 30239992635415) (lf 136903761928345) (lf 3375385)) (node (node (lf 84628054252200188107210760) (lf 16644874360) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 614467) (lf 63229100089443) (lf 3375457)) (node (lf 1859747) (lf 129206509461643) (lf 68726792478797) (lf 85771570872336))) (node (node (node (lf 40133852274697) (lf 16241680498) (lf 40133852274697) (lf 40133852274697)) (lf 97318524526737) (lf 52232775721043) (lf 2072811)) (node (node (lf 5570256915) (lf 16643981379) (lf 5570256915) (lf 5570256915)) (lf 31339772715033) (lf 14698569931) (lf 3457327)) (node (node (lf 10537361555) (lf 138554706460786) (lf 10537361555) (lf 10537361555)) (lf 1876173) (lf 57731273252903) (lf 3228009)) (node (lf 127005875364007) (lf 5302214671) (lf 9298240007367613317292) (lf 131951059927056))) (node (node (node (lf 13624270987) (lf 131953073193006) (lf 13624270987) (lf 13624270987)) (lf 100617462112403) (lf 53332287348821) (lf 14020102025498824769596)) (node (node (lf 99516339626131) (lf 14362124374) (lf 99516339626131) (lf 99516339626131)) (lf 103916399648923) (lf 123709890977997) (lf 3178821)) (node (lf 86322065875085) (lf 127008023060679) (lf 62129454243881) (lf 3482023)) (node (lf 102816082665643) (lf 7583948817) (lf 1666395641519816786) (lf 10201374744)))) (node (node (node (node (lf 1204363) (lf 15369207836) (lf 1204363) (lf 1204363)) (lf 12684992683) (lf 120410953392339) (lf 112434528969722038816768052)) (node (node (lf 113809185431687) (lf 1597626) (lf 113809185431687) (lf 113809185431687)) (lf 16443154611) (lf 123709622509769) (lf 3187075)) (node (node (lf 118209782161559) (lf 128657893703776) (lf 118209782161559) (lf 118209782161559)) (lf 12684992669) (lf 1843297) (lf 3473751)) (node (lf 53328528777233) (lf 1663051) (lf 1630362445917470762) (lf 3391869))) (node (node (node (lf 10134560903) (lf 14362632278) (lf 10134560903) (lf 10134560903)) (lf 97318524477583) (lf 7852499029) (lf 13872528070710125199416)) (node (node (lf 97316511015049) (lf 14631329882) (lf 97316511015049) (lf 97316511015049)) (lf 11437260579116744491030) (lf 9150562459341049888920) (lf 3244321)) (node (node (lf 119309428007063) (lf 131956831289446) (lf 119309428007063) (lf 119309428007063)) (lf 1663171) (lf 8634112179769926238370) (lf 3514795)) (node (lf 1482925) (lf 630859) (lf 110016382146554406048989228) (lf 100065222246416))) (node (node (node (lf 109961364447366) (lf 100067235512366) (lf 109961364447366) (lf 109961364447366)) (lf 132503030849681) (lf 12617996333166656798742) (lf 1990875)) (node (node (lf 12013707411) (lf 117661569302606) (lf 12013707411) (lf 12013707411)) (lf 66524279021593) (lf 53332555817037) (lf 3277107)) (node (lf 102814874558611) (lf 47834058006599) (lf 1612345298024710182) (lf 3391851)) (node (lf 1035923583015338118) (lf 13893189830) (lf 8657969261) (lf 85772107743256))) (node (node (node (lf 86321394720907) (lf 12483739702) (lf 86321394720907) (lf 86321394720907)) (lf 133603213631667) (lf 66526963769431) (lf 16980484285)) (node (node (lf 954862087519248530) (lf 131955757547606) (lf 954862087519248530) (lf 954862087519248530)) (lf 12685107355) (lf 139103322218709) (lf 3342661)) (node (lf 121508719730837) (lf 127008023044231) (lf 66528037642281) (lf 3424627)) (node (lf 102816082649227) (lf 7584096329) (lf 16443662563) (lf 131951596797976)))) (node (node (node (node (lf 1597587) (lf 133051376877596) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 120410953375891) (lf 134706483601589)) (node (node (lf 11745222795) (lf 15033909344) (lf 11745222795) (lf 11745222795)) (lf 12685058197) (lf 119311441666201) (lf 3326211)) (node (node (lf 12282159239) (lf 138553498501216) (lf 12282159239) (lf 12282159239)) (lf 4228309039) (lf 6510288929) (lf 3211609)) (node (lf 1335331) (lf 50033081278475) (lf 15906726091) (lf 3359103))) (node (node (node (lf 11208351879) (lf 1335397) (lf 11208351879) (lf 11208351879)) (lf 96768768688270) (lf 14295916693) (lf 136905641107641)) (node (node (lf 96766755192972) (lf 15435874371) (lf 96766755192972) (lf 96766755192972)) (lf 828762948696850582) (lf 12765570287955625001034) (lf 3227941)) (node (node (lf 828746454143238280) (lf 131957099724906) (lf 828746454143238280) (lf 828746454143238280)) (lf 11953940565911115726914) (lf 860261) (lf 3309923)) (node (lf 1368103) (lf 14832738507) (lf 132507057873069) (lf 113259361976336))) (node (node (node (lf 5033287691) (lf 113261375242286) (lf 5033287691) (lf 5033287691)) (lf 1080961229026328720) (lf 119311441649815) (lf 1794235)) (node (node (lf 12013756563) (lf 126457662455886) (lf 12013756563) (lf 12013756563)) (lf 12416639129) (lf 68725718605901) (lf 3424567)) (node (lf 14698111123) (lf 47834057990151) (lf 127008828350631) (lf 3244397)) (node (lf 7046766631) (lf 113813011087502) (lf 16175169768) (lf 100065759117336))) (node (node (node (lf 112711552868493) (lf 117659958689846) (lf 112711552868493) (lf 112711552868493)) (lf 8929043885775664726162) (lf 66526963769429) (lf 1139544861982818492)) (node (node (lf 30238247673863) (lf 123159932829786) (lf 30238247673863) (lf 30238247673863)) (lf 12550758555) (lf 139103322218653) (lf 3162443)) (node (lf 990895282651873420) (lf 1646665) (lf 136905372803303) (lf 3309941)) (node (lf 8633913991695816810658) (lf 12396716473472743178256) (lf 16309313715) (lf 10469269532))))) (node (node (node (node (node (lf 286727) (lf 10469531676) (lf 286727) (lf 286727)) (lf 3288703019) (lf 63227623530515) (lf 68727597867123)) (node (node (lf 43433863553039) (lf 126456051843126) (lf 43433863553039) (lf 43433863553039)) (lf 4094074931) (lf 66526963769369) (lf 8658067577)) (node (node (lf 10268893331) (lf 131956025983066) (lf 10268893331) (lf 10268893331)) (lf 1423171020843745308) (lf 9298154428528259072156) (lf 3178833)) (node (lf 10335993998) (lf 14564270279) (lf 1117020816129425608) (lf 3449251))) (node (node (node (lf 2617368583) (lf 12214255651) (lf 2617368583) (lf 2617368583)) (lf 25841409253391) (lf 8929206034056095482002) (lf 9150688575524852891828)) (node (node (lf 113811198697607) (lf 16107651184) (lf 113811198697607) (lf 113811198697607)) (lf 31339772796951) (lf 136904298930377) (lf 3547567)) (node (node (lf 1253401) (lf 16108003440) (lf 1253401) (lf 1253401)) (lf 1540272) (lf 1843416) (lf 3539291)) (node (lf 1368227) (lf 120410282221707) (lf 1941613) (lf 3506559))) (node (node (node (lf 7305658333200028598407) (lf 16107044899) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695688745) (lf 14832803989) (lf 136904768684216)) (node (node (lf 1812127763) (lf 16107724912) (lf 1812127763) (lf 1812127763)) (lf 1515577) (lf 14832853195) (lf 3162411)) (node (node (lf 1269787) (lf 136355548954736) (lf 1269787) (lf 1269787)) (lf 1745097) (lf 1941733) (lf 3457383)) (node (lf 56628540137479) (lf 1062970472097464460) (lf 9298240007368016167084) (lf 15369109520))) (node (node (node (lf 10403029131) (lf 15369355310) (lf 10403029131) (lf 10403029131)) (lf 11289650596080848748562) (lf 118761685827734) (lf 68727329366077)) (node (node (lf 29139004497941) (lf 138552290541646) (lf 29139004497941) (lf 29139004497941)) (lf 136901614280857) (lf 68725718556701) (lf 3326269)) (node (lf 1286173) (lf 118211393167559) (lf 127008761233574) (lf 3408241)) (node (lf 58827026571307) (lf 7583948873) (lf 1990771) (lf 117657945423896)))) (node (node (node (node (lf 1204359) (lf 119857237147676) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 63228026183699) (lf 68727329415221)) (node (node (lf 96216999387275) (lf 136351656640566) (lf 96216999387275) (lf 96216999387275)) (lf 12416622771) (lf 123709622509781) (lf 8658034785)) (node (node (lf 12282175639) (lf 15033213024) (lf 12282175639) (lf 12282175639)) (lf 16980091067) (lf 6376087639) (lf 3359063)) (node (lf 10335993998) (lf 14564270217) (lf 59930565173291) (lf 3187075))) (node (node (node (lf 4765048839) (lf 1597475) (lf 4765048839) (lf 4765048839)) (lf 11142112669538808283150) (lf 7852433491) (lf 66528306077785)) (node (node (lf 2214731791) (lf 13826023502) (lf 2214731791) (lf 2214731791)) (lf 11437260579666835947558) (lf 9150593986187843240136) (lf 3490073)) (node (node (lf 101715094462613) (lf 16912449637) (lf 101715094462613) (lf 101715094462613)) (lf 680003) (lf 106993846205060452603936802) (lf 3408225)) (node (lf 10773348927599370633250) (lf 8043708269824413548682) (lf 68726792478765) (lf 9663963152))) (node (node (node (lf 84122371432583) (lf 16644333688) (lf 84122371432583) (lf 84122371432583)) (lf 132503030849709) (lf 52232775721031) (lf 2072795)) (node (node (lf 5570453523) (lf 16644595832) (lf 5570453523) (lf 5570453523)) (lf 66524279136297) (lf 990912328639266970) (lf 3506479)) (node (node (lf 10537361547) (lf 138555109113976) (lf 10537361547) (lf 10537361547)) (lf 1876181) (lf 1612345848116297798) (lf 3309929)) (node (lf 127005338427527) (lf 5302181903) (lf 1974385) (lf 133050571571216))) (node (node (node (lf 11476885643) (lf 133052584837166) (lf 11476885643) (lf 11476885643)) (lf 133602945179827) (lf 66526426882133) (lf 14020102025498287898684)) (node (node (lf 99516339658901) (lf 15369683030) (lf 99516339658901) (lf 99516339658901)) (lf 12685107379) (lf 139103322218715) (lf 3195205)) (node (lf 103914386186389) (lf 127008023109831) (lf 66527500755017) (lf 3539313)) (node (lf 96218878664843) (lf 7584096333) (lf 1666395641519816754) (lf 15369175064)))) (node (node (node (node (lf 1335435) (lf 126454307012636) (lf 1335435) (lf 1335435)) (lf 15906218155) (lf 133605092925651) (lf 139104933028083)) (node (node (lf 11745239183) (lf 13825949774) (lf 11745239183) (lf 11745239183)) (lf 12685090997) (lf 136904298930391) (lf 3260675)) (node (node (lf 12282159251) (lf 131956428636256) (lf 12282159251) (lf 12282159251)) (lf 16980091053) (lf 6510321753) (lf 3490135)) (node (lf 53328528744465) (lf 50033081294923) (lf 1630362445917274154) (lf 3416479))) (node (node (node (lf 11208302727) (lf 14631067738) (lf 11208302727) (lf 11208302727)) (lf 96218744414351) (lf 14564368595) (lf 13872528070710125068344)) (node (node (lf 792713258540826760) (lf 15033983072) (lf 792713258540826760) (lf 792713258540826760)) (lf 101717107957911) (lf 9150593986187843141784) (lf 3326241)) (node (node (lf 101715094446217) (lf 133056342933606) (lf 101715094446217) (lf 101715094446217)) (lf 1728707) (lf 8929260084949279064226) (lf 3539297)) (node (lf 1876141) (lf 7315497035) (lf 110016824881924623227781164) (lf 12483428368))) (node (node (node (lf 109961364504713) (lf 12483674158) (lf 109961364504713) (lf 109961364504713)) (lf 11879686289) (lf 12617996332616565440534) (lf 1990843)) (node (node (lf 10403111059) (lf 119860592590926) (lf 10403111059) (lf 10403111059)) (lf 11511025036863824265240) (lf 68725987057755) (lf 3309875)) (node (lf 120407060603027) (lf 56630151028807) (lf 128108608643271) (lf 3441003)) (node (lf 1035927981061849222) (lf 113813011087502) (lf 7584161841) (lf 10200834072))) (node (node (node (lf 95117487743115) (lf 12214362166) (lf 95117487743115) (lf 95117487743115)) (lf 133602945163411) (lf 53332287348761) (lf 16980353213)) (node (node (lf 1237015) (lf 133055269191766) (lf 1237015) (lf 1237015)) (lf 102816351084699) (lf 123709890928797) (lf 3162439)) (node (lf 846763051944411276) (lf 7896134315035445444742) (lf 62129453998121) (lf 3506547)) (node (lf 129205167055019) (lf 6510157841) (lf 16443662547) (lf 133051108442136)))) (node (node (node (node (lf 873787397950750854) (lf 136349911810076) (lf 873787397950750854) (lf 873787397950750854)) (lf 12684992653) (lf 133605092909203) (lf 139104933028053)) (node (node (lf 13892706443) (lf 1523813) (lf 13892706443) (lf 13892706443)) (lf 16443220149) (lf 136903762043033) (lf 3350935)) (node (node (lf 14429642887) (lf 15436914790) (lf 14429642887) (lf 14429642887)) (lf 12685090993) (lf 106390194929471084095537184) (lf 3359067)) (node (lf 319523) (lf 99740291179273090748661770) (lf 15906726059) (lf 3383707))) (node (node (node (lf 13355835527) (lf 1876131) (lf 13355835527) (lf 13355835527)) (lf 96768768655502) (lf 14832836821) (lf 136904835801273)) (node (node (lf 96766755192968) (lf 15436636262) (lf 96766755192968) (lf 96766755192968)) (lf 101167352135846) (lf 12765570287955625000986) (lf 3260709)) (node (node (lf 972861642219094152) (lf 133056611369066) (lf 972861642219094152) (lf 972861642219094152)) (lf 1646787) (lf 893029) (lf 3342691)) (node (lf 30239724216359) (lf 15906480331) (lf 139104396091597) (lf 117657408552976))) (node (node (node (lf 2885902347) (lf 117659421818926) (lf 2885902347) (lf 2885902347)) (lf 1466419) (lf 118211661586583) (lf 1135040162709586106)) (node (node (lf 14161240211) (lf 128656685744206) (lf 14161240211) (lf 14161240211)) (lf 16711622839) (lf 68725718605853) (lf 3473719)) (node (lf 12550627467) (lf 56630151012359) (lf 127558852821190) (lf 3309933)) (node (lf 7046832169) (lf 6510207053) (lf 132506990739632) (lf 12483493912))) (node (node (node (lf 918828891648401546) (lf 119858981978166) (lf 918828891648401546) (lf 918828891648401546)) (lf 8929061900174174208146) (lf 53332287332377) (lf 1056863)) (node (node (lf 47830433718279) (lf 14630559834) (lf 47830433718279) (lf 47830433718279)) (lf 846779546229620890) (lf 139103053717661) (lf 3342667)) (node (lf 8117414155484147122316) (lf 598087) (lf 132506789404873) (lf 3252619)) (node (lf 8633859947400709554314) (lf 1728595) (lf 16309182643) (lf 10940022812))))) (node (node (node (node (node (lf 548871) (lf 13087506460) (lf 548871) (lf 548871)) (lf 4094009387) (lf 63228026216531) (lf 66528306159701)) (node (node (lf 43433863536651) (lf 128655075131446) (lf 43433863536651) (lf 43433863536651)) (lf 7852171315) (lf 66526426767385) (lf 8658067569)) (node (node (lf 100615582834835) (lf 133055537627226) (lf 100615582834835) (lf 100615582834835)) (lf 12685107381) (lf 6510338139) (lf 3244369)) (node (lf 1261718) (lf 15638012103) (lf 1117024664621449416) (lf 3473785))) (node (node (node (lf 4764852231) (lf 12215148598) (lf 4764852231) (lf 4764852231)) (lf 11142112670088899674150) (lf 1744981) (lf 9298262528114529304756)) (node (node (lf 13892968591) (lf 16241868914) (lf 13892968591) (lf 13892968591)) (lf 34638441930775) (lf 123709622395033) (lf 3383707)) (node (node (lf 84628054144109948558278664) (lf 16241279077) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1507504) (lf 15101296856) (lf 3244381)) (node (lf 1400995) (lf 129207314800843) (lf 68727060930667) (lf 3539327))) (node (node (node (lf 13745036271623) (lf 16107462768) (lf 13745036271623) (lf 13745036271623)) (lf 62125695688721) (lf 9003002018649834406036) (lf 1121530463204868280)) (node (node (lf 3422740499) (lf 16241279043) (lf 3422740499) (lf 3422740499)) (lf 31339772813337) (lf 121510733373595) (lf 3408175)) (node (node (lf 50029725442067) (lf 138554572243056) (lf 50029725442067) (lf 50029725442067)) (lf 1876169) (lf 2007269) (lf 3539303)) (node (lf 88859811120682653817520134) (lf 1695823) (lf 8855504637150434525356) (lf 126453501706256))) (node (node (node (lf 10403045515) (lf 126455514972206) (lf 10403045515) (lf 10403045515)) (lf 11289920812058490978322) (lf 118211594469526) (lf 14020102025498824900700)) (node (node (lf 46731190542357) (lf 119861129461846) (lf 46731190542357) (lf 46731190542357)) (lf 16711622809) (lf 105181121517887267174711324) (lf 3350935)) (node (lf 33537319477275) (lf 127007486189767) (lf 1908841) (lf 3441009)) (node (lf 58827026554891) (lf 7584096335) (lf 64329148555347) (lf 119856968712216)))) (node (node (node (node (lf 1335431) (lf 123155772080156) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 102157552558725185994768402) (lf 68727597867093)) (node (node (lf 113809185431691) (lf 138550679928886) (lf 113809185431691) (lf 113809185431691)) (lf 12685058227) (lf 136903762043093) (lf 8657969249)) (node (node (lf 14429659287) (lf 15369764960) (lf 14429659287) (lf 14429659287)) (lf 12685058205) (lf 6376087631) (lf 3408215)) (node (lf 18143888220177) (lf 15638012041) (lf 58830516477995) (lf 3219847))) (node (node (node (lf 79187223900077411688054791) (lf 1597603) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 97318524510375) (lf 5704933397) (lf 66528306077753)) (node (node (lf 3288604689) (lf 14362001475) (lf 3288604689) (lf 3288604689)) (lf 11437260579666835947542) (lf 8265118743802991411352) (lf 3522841)) (node (node (lf 101715094462601) (lf 16913309820) (lf 101715094462601) (lf 101715094462601)) (lf 811075) (lf 106994141352965631956762658) (lf 3440993)) (node (lf 1417379) (lf 8634058123378647646346) (lf 68727060930637) (lf 10939924496))) (node (node (node (lf 83572548509830) (lf 16912449571) (lf 83572548509830) (lf 83572548509830)) (lf 11879702673) (lf 12617996333166656897094) (lf 2072763)) (node (node (lf 10134659219) (lf 16912449603) (lf 10134659219) (lf 10134659219)) (lf 66524279136281) (lf 1810525) (lf 3522863)) (node (lf 12550643867) (lf 1026937276964864194) (lf 1612345848116297766) (lf 3342697)) (node (lf 127005875298439) (lf 12322848423038629232654) (lf 7584194665) (lf 136349106503696))) (node (node (node (lf 13624369291) (lf 136351119769646) (lf 13624369291) (lf 13624369291)) (lf 102816485367955) (lf 48934106603545) (lf 16980549821)) (node (node (lf 954848893111279762) (lf 126458199326806) (lf 954848893111279762) (lf 954848893111279762)) (lf 103916399583387) (lf 123709890977949) (lf 3227973)) (node (lf 121506572230805) (lf 118211393151111) (lf 66527500754985) (lf 3359091)) (node (lf 129204361732267) (lf 6510190609) (lf 1666395641519685682) (lf 126454038577176)))) (node (node (node (node (lf 1597579) (lf 128653330300956) (lf 1597579) (lf 1597579)) (lf 12685025453) (lf 118211795902611) (lf 136905641320661)) (node (node (lf 13892722831) (lf 14362820694) (lf 13892722831) (lf 13892722831)) (lf 12416622741) (lf 123709622509721) (lf 3285391)) (node (node (lf 14429642899) (lf 133055940280416) (lf 14429642899) (lf 14429642899)) (lf 16980091037) (lf 53332555800609) (lf 3539287)) (node (lf 1297089471455658000) (lf 58829979623499) (lf 1630361895557480490) (lf 3441021))) (node (node (node (lf 13355786375) (lf 15033172003) (lf 13355786375) (lf 13355786375)) (lf 792729753094504590) (lf 14832804051) (lf 13872528070709319761976)) (node (node (lf 79724123619464) (lf 1597541) (lf 79724123619464) (lf 79724123619464)) (lf 101717107859607) (lf 9150593986187708924056) (lf 3178789)) (node (node (lf 119309428007061) (lf 136354877866086) (lf 119309428007061) (lf 119309428007061)) (lf 1859779) (lf 8929278099347788546210) (lf 3162467)) (node (lf 1876149) (lf 761933) (lf 139104396091627) (lf 9664225296))) (node (node (node (lf 1138699) (lf 11677491246) (lf 1138699) (lf 1138699)) (lf 16174686381) (lf 119311441748167) (lf 1925339)) (node (node (lf 12013723795) (lf 123159127523406) (lf 12013723795) (lf 12013723795)) (lf 12416639157) (lf 53332555816989) (lf 3359031)) (node (lf 102814874558603) (lf 56630687899719) (lf 128108608643239) (lf 3457387)) (node (lf 3288670247) (lf 13893189774) (lf 13577380161132188991536) (lf 10939990040))) (node (node (node (lf 112709673787531) (lf 13087719478) (lf 112709673787531) (lf 112709673787531)) (lf 6863008549520194945170) (lf 66526426882121) (lf 139104664395965)) (node (node (lf 30238247673875) (lf 136353804124246) (lf 30238247673875) (lf 30238247673875)) (lf 12550824107) (lf 139103322218701) (lf 3211591)) (node (lf 990878240020267148) (lf 8486430125394151096454) (lf 108807456308923179341512744) (lf 3178869)) (node (lf 129204361715851) (lf 7583899665) (lf 16443662515) (lf 136349643374616)))) (node (node (node (node (lf 1105927) (lf 138548935098396) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 8043744303020015894674) (lf 139104933028021)) (node (node (lf 113811198697611) (lf 1876154) (lf 113811198697611) (lf 113811198697611)) (lf 9002857885867424759956) (lf 136904298930389) (lf 3449251)) (node (node (lf 14429905047) (lf 15704342629) (lf 14429905047) (lf 14429905047)) (lf 12617973936) (lf 15101296856) (lf 3391835)) (node (lf 352291) (lf 120410416455883) (lf 15772442795) (lf 3408255))) (node (node (node (lf 11208417415) (lf 15436374118) (lf 11208417415) (lf 11208417415)) (lf 96218677297294) (lf 16443449557) (lf 136905574121688)) (node (node (lf 96766755176584) (lf 15704342595) (lf 96766755176584) (lf 96766755176584)) (lf 101167352135830) (lf 12765570287955624935450) (lf 3309861)) (node (node (lf 972878684850667668) (lf 136355146301546) (lf 972878684850667668) (lf 972878684850667668)) (lf 1679555) (lf 958565) (lf 3359079)) (node (lf 56628540153895) (lf 15906611405) (lf 139104396091565) (lf 119856431841296))) (node (node (node (lf 5033385995) (lf 119858445107246) (lf 5033385995) (lf 5033385995)) (lf 63225610018867) (lf 118761685926086) (lf 2072701)) (node (node (lf 14161436819) (lf 131955220676686) (lf 14161436819) (lf 14161436819)) (lf 136901614297241) (lf 68725987057749) (lf 3506487)) (node (lf 14698111115) (lf 56630687883271) (lf 127558852821158) (lf 3342701)) (node (lf 7046897705) (lf 7583948877) (lf 16175169712) (lf 10201096216))) (node (node (node (lf 918828892453707914) (lf 123157516910646) (lf 918828892453707914) (lf 918828892453707914)) (lf 8929061901273685835922) (lf 66526426865689) (lf 1056831)) (node (node (lf 47832447000599) (lf 15369715802) (lf 47832447000599) (lf 47832447000599)) (lf 1548349) (lf 139103053652125) (lf 3408207)) (node (lf 990895282651824268) (lf 7047028807) (lf 136904835915977) (lf 3375481)) (node (lf 8633913990596238000266) (lf 50033618231379) (lf 133605898215603) (lf 95667980976156))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 113260167282716) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315234859) (lf 50033618214931) (lf 66528306159669)) (node (node (lf 43433863536647) (lf 131953610063926) (lf 43433863536647) (lf 43433863536647)) (lf 4094107701) (lf 103972048106303450790821912) (lf 8658067553)) (node (node (lf 118207768879251) (lf 136354072559706) (lf 118207768879251) (lf 118207768879251)) (lf 12685107373) (lf 6510338135) (lf 3162451)) (node (lf 1261710) (lf 13490512009) (lf 1925227) (lf 3506553))) (node (node (node (lf 2617434119) (lf 1523747) (lf 2617434119) (lf 2617434119)) (lf 11142112670088899674126) (lf 5973385299) (lf 9298276040562678857908)) (node (node (lf 7600842263877932630150) (lf 16644522104) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 31339772698647) (lf 136904298930329) (lf 3522823)) (node (node (lf 84628054252200188107210772) (lf 16242221170) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 581699) (lf 1859683) (lf 3318163)) (node (lf 1466531) (lf 120410416439435) (lf 62129722712109) (lf 83572547584016))) (node (node (node (lf 22541666230281) (lf 16241279011) (lf 22541666230281) (lf 22541666230281)) (lf 11879702701) (lf 1761367) (lf 2072819)) (node (node (lf 3422773267) (lf 16241942642) (lf 3422773267) (lf 3422773267)) (lf 66524279136309) (lf 14832853147) (lf 3440943)) (node (node (lf 50029725442059) (lf 136355683172466) (lf 50029725442059) (lf 50029725442059)) (lf 1745101) (lf 1892455) (lf 3211625)) (node (lf 100617059360903) (lf 5302214727) (lf 9298226494919463764140) (lf 128652524994576))) (node (node (node (lf 11476787339) (lf 128654538260526) (lf 11476787339) (lf 11476787339)) (lf 102816619602099) (lf 1777753) (lf 14020102025498824900668)) (node (node (lf 86321931657363) (lf 123159664394326) (lf 86321931657363) (lf 86321931657363)) (lf 1116994424628740248) (lf 123709890978005) (lf 3547567)) (node (lf 51129505521691) (lf 113812943986823) (lf 66528037642343) (lf 3457393)) (node (lf 10994466657705893576714) (lf 6510206993) (lf 64329148424243) (lf 123155503644696)))) (node (node (node (node (lf 1597575) (lf 10469810204) (lf 1597575) (lf 1597575)) (lf 11879686315) (lf 102158438002440724053245970) (lf 68727597867061)) (node (node (lf 9731956871) (lf 1523779) (lf 9731956871) (lf 9731956871)) (lf 12148170901) (lf 119311441764505) (lf 3162371)) (node (node (lf 100615582834823) (lf 126458870415456) (lf 100615582834823) (lf 100615582834823)) (lf 16980091061) (lf 6376054863) (lf 3424599)) (node (lf 53328528777241) (lf 1044953874296258696) (lf 1630362445917470794) (lf 3375485))) (node (node (node (lf 9597689991) (lf 13825761358) (lf 9597689991) (lf 9597689991)) (lf 97318524510351) (lf 7852466261) (lf 13872528070710125199448)) (node (node (lf 97316511015053) (lf 14362894422) (lf 97316511015053) (lf 97316511015053)) (lf 11437260579666835849238) (lf 9150593986187843240088) (lf 3178785)) (node (node (lf 119307280507017) (lf 128658296356966) (lf 119307280507017) (lf 119307280507017)) (lf 1630403) (lf 133606435250403) (lf 3490145)) (node (lf 1482915) (lf 1679437) (lf 68727060930605) (lf 95667175669776))) (node (node (node (lf 109960827576454) (lf 16912769148) (lf 109960827576454) (lf 109960827576454)) (lf 16174686383) (lf 12617996333166656897046) (lf 1990891)) (node (node (lf 10403094675) (lf 16913031292) (lf 10403094675) (lf 10403094675)) (lf 66524279119897) (lf 53332555817045) (lf 3162419)) (node (lf 14698127515) (lf 1630279) (lf 1612345848116068390) (lf 3359083)) (node (lf 819750800901554310) (lf 113813078204559) (lf 62129722695729) (lf 138548129792016))) (node (node (node (lf 13624500363) (lf 138550143057966) (lf 13624500363) (lf 13624500363)) (lf 102816619585683) (lf 53332287348809) (lf 16980484317)) (node (node (lf 954862087250813074) (lf 128657222615126) (lf 954862087250813074) (lf 954862087250813074)) (lf 12685107371) (lf 139103053766813) (lf 3293509)) (node (lf 103914386186381) (lf 127007486173319) (lf 66528037642313) (lf 3391859)) (node (lf 129204227498123) (lf 7583932433) (lf 1666395090623021106) (lf 128653061865496)))) (node (node (node (node (lf 1335443) (lf 131951865233436) (lf 1335443) (lf 1335443)) (lf 11879686285) (lf 133605361377491) (lf 136905641320629)) (node (node (lf 113811198713999) (lf 14631256154) (lf 113811198713999) (lf 113811198713999)) (lf 16443187381) (lf 136903762043081) (lf 3293443)) (node (node (lf 118209782145171) (lf 136354475212896) (lf 118209782145171) (lf 118209782145171)) (lf 9298010295745849426076) (lf 6510321697) (lf 3178841)) (node (lf 1297089471455625232) (lf 58829979639883) (lf 15906726115) (lf 3539325))) (node (node (node (lf 10134610055) (lf 15033720928) (lf 10134610055) (lf 10134610055)) (lf 96768768688294) (lf 16443416787) (lf 136905641238745)) (node (node (lf 792713258540826760) (lf 1876163) (lf 792713258540826760) (lf 792713258540826760)) (lf 100617327796375) (lf 1794139) (lf 3195173)) (node (node (lf 119309428007049) (lf 138553901154406) (lf 119309428007049) (lf 119309428007049)) (lf 630857) (lf 827491) (lf 3260771)) (node (lf 125356406571170) (lf 893005) (lf 132507057873101) (lf 13087408144))) (node (node (node (lf 1812062219) (lf 13087653934) (lf 1812062219) (lf 1812062219)) (lf 16174686353) (lf 119311441748119) (lf 1925307)) (node (node (lf 14161207443) (lf 15369617486) (lf 14161207443) (lf 14161207443)) (lf 136901614297269) (lf 68725718605909) (lf 3408183)) (node (lf 12550627475) (lf 56630687948871) (lf 128108608413863) (lf 3178861)) (node (lf 3825541159) (lf 13893157006) (lf 132507057856689) (lf 95667712540696))) (node (node (node (lf 95118293082253) (lf 113261912113206) (lf 95118293082253) (lf 95118293082253)) (lf 8929061901273753084066) (lf 66526426882073) (lf 139104127525053)) (node (node (lf 47830433718291) (lf 138552827412566) (lf 47830433718291) (lf 47830433718291)) (lf 12550824091) (lf 123709890863261) (lf 3293511)) (node (lf 990895282651873428) (lf 8486466154191170060422) (lf 108807751488355205353373736) (lf 3277173)) (node (lf 6862972516324592599178) (lf 7584096273) (lf 134706483585203) (lf 138548666662936)))) (node (node (node (node (lf 2617319431) (lf 11677319203) (lf 2617319431) (lf 2617319431)) (lf 1433647) (lf 8929188018558074372242) (lf 136905641074869)) (node (node (lf 11745222791) (lf 15436562534) (lf 11745222791) (lf 11745222791)) (lf 1499191) (lf 123709622493337) (lf 3482023)) (node (node (lf 118209782145159) (lf 15705350250) (lf 118209782145159) (lf 118209782145159)) (lf 12617973936) (lf 15101296856) (lf 3440987)) (node (lf 417827) (lf 129206509478091) (lf 15772246187) (lf 3441023))) (node (node (node (lf 13355901063) (lf 15704342563) (lf 13355901063) (lf 13355901063)) (lf 1450033) (lf 14564368533) (lf 136905574121656)) (node (node (lf 1204243) (lf 15705071722) (lf 1204243) (lf 1204243)) (lf 101167352037526) (lf 12765570287405265141786) (lf 3326245)) (node (node (lf 972878684850667656) (lf 138554169589866) (lf 972878684850667656) (lf 972878684850667656)) (lf 1745091) (lf 1876195) (lf 3408231)) (node (lf 30239724199943) (lf 14832738445) (lf 132507057627309) (lf 123154966773776))) (node (node (node (lf 5033517067) (lf 123156980039726) (lf 5033517067) (lf 5033517067)) (lf 63225475784723) (lf 972895731106496662) (lf 70926889558125)) (node (node (lf 1220629) (lf 133054732320846) (lf 1220629) (lf 1220629)) (lf 12416622745) (lf 68725987057741) (lf 3522871)) (node (lf 14698373275) (lf 98530627489893313900199942) (lf 1044962122311188646) (lf 3285391)) (node (lf 1400875) (lf 5302231057) (lf 16175136944) (lf 13087473688))) (node (node (node (lf 1171471) (lf 12214640694) (lf 1171471) (lf 1171471)) (lf 1482805) (lf 66526963769417) (lf 778303)) (node (node (lf 47832446984211) (lf 126458467762266) (lf 47832446984211) (lf 47832446984211)) (lf 68723570810909) (lf 9298167940976811344028) (lf 3457359)) (node (lf 10403111055) (lf 729161) (lf 136905372803273) (lf 3408249)) (node (lf 8633913991695749628042) (lf 63227757764691) (lf 1099011914909499570) (lf 100066027552796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cf24a6c34f08b9 0x1e0c363473d8f36 0xf524a8c741129f 0x159c48b495380ce) (w 0x120c3f64955921e 0x244c24187f092af 0x255c48749599286 0x1e0c3c04957926a)) (q (w 0x1e043c1876492b7 0x257e01b83d692bb 0x1cb24b0c4990699 0x25963c089638f06) (w 0x1a024b3c5670c5d 0x1df24b4c6a50f32 0x1e6c3cc496b8f36 0x25b634087290f33))) (q (q (w 0x1f124b7c73d0ef9 0x1af24b8c93107ee 0xce40d586ef0e4e 0x25d634f874292e7) (w 0x1e643be49778aa2 0x259c4bcc6810f33 0x25ae4b586d492f7 0xaf24bec34f07a1)) (q (w 0xdac1e8497f8586 0x260e1fb87c69303 0xf52350c6a10f0d 0x7cc11e498580ca) (w 0x26260e08224930f 0x262e48184d5102d 0x6224c6c7a30d01 0x141c472498f8212)))) (q (q (q (w 0x142c47c49918a0a 0x1b3a4c8c99111ce 0x4740c546cf8f16 0xe142ab85829327) (w 0x265e1d083d0932b 0x17524ccc2970c4d 0x142121c2430ae2 0x25742ea499b8066)) (q (w 0x1a0c2d285670c6a 0x2676145827492bb 0x14824cfc5b50bb1 0xb7c0db49a189d6) (w 0x269625285229347 0x269e3c887930e55 0x6224d4c4a70a45 0x4340c249ab821a))) (q (q (w 0x61a4d7c85b135b 0x20c400d49b1814a 0x43409d49b3915e 0x29443b49b5892a) (w 0x1cc439749b790a2 0x1bfe3b486fe8e5f 0x24a417284a70c89 0x1c024dcc5410a8a)) (q (w 0x1a7436c47018e62 0x1c6e3cd871a9377 0x20cc00d49bd8e52 0x1c6c3c748339162) (w 0x213c467801a937f 0x20dc459801a9383 0x2244414801a906f 0x27160a4814b1387))))) (q (q (q (q (w 0xc944e3c215062d 0x1e7c34049c98642 0xd3427a85208f3f 0x272e29184a5093e) (w 0x13c627a84f10699 0x25824e6c2190645 0x23f44e54961891e 0x29446949cf9162)) (q (w 0x143c47249d190ba 0x22bc4e549d38a1a 0x234a4eac50b11d6 0x1b224ebc8330136) (w 0x26c46a49d98d3e 0x142c43d49db906e 0x142c47e49dd90f2 0x20ec00d49df91d6))) (q (q (w 0x5640ae801a9077 0x278e3cd86d493c3 0x1c3a350c6a10c65 0x1e6c38549e58f06) (w 0x11444f3c77d0e17 0x209400d49e98c66 0x1da43d049eb90ea 0x1b2634086c913db)) (q (w 0x42c09c49ef8452 0x1a8c36649f185b2 0x1c54366c2290d47 0x1a86350871293e7) (w 0xc8a4fac1eb0471 0x27e618989f7848e 0x62a4fdc7930f21 0xc140db49fd814a)))) (q (q (q (w 0x85444a88eb1062 0x280604d818693ff 0x91c0db4a0382b6 0x281e427886f140b) (w 0x281a4e7c4eb139d 0xc1c4d14a07925a 0x20964388881104a 0x6a504c0a50471)) (q (w 0x91c4294a0b82b6 0x227443889a30632 0x1a5436848299052 0x6da34ac6bb04ca) (w 0xce235dc8eb1062 0x213c0db49a38dd2 0xb7c326884f925a 0x6ac34d86be941b))) (q (q (w 0x1afe04c81868d37 0x55c507c1030309 0x284e30986409423 0x20c641888af1415) (w 0x282e44c85071129 0x28560d181a70581 0x57c0ad81571065 0x56c04c818a942f)) (q (w 0xcbc19984649433 0x2876127831e9437 0x1c7250fc1590309 0x2886386871d8f26) (w 0xf5a511c4f10a39 0x101425d4a2586d6 0x21bc1278944944f 0x28ae27885209453)))))) (q (q (q (q (q (w 0x28b6478857911d9 0x28be3438683122d 0x28c6344868d122d 0x1b62519c9750e21) (w 0xa6c0db494f929e 0x148251ac2150c82 0x28de05283d50772 0xc4c51cc2550645)) (q (w 0x1fdc34287f09477 0x68c0d382ba947b 0x129c4dc8a35147f 0xb6419083250c52) (w 0x110c0b880f0946b 0xcbc1bb41718532 0xcc41dc834c9483 0xaea521c52107a2))) (q (q (w 0x3340b84a45851a 0x5c60a0813f0a3e 0x28fc0e48a451409 0x33c0b580f0940b) (w 0x5c40c2843f0532 0xb64190810b13e2 0x24cc20288fe82e3 0x28fe0f8823c93e3)) (q (w 0x291619783350ac5 0x92c2ee8213046d 0x29262b3854e948f 0x292e41088570035) (w 0x285650d8a150035 0x33c221816d01e1 0x22ac417801a949b 0x293e2948910905f)))) (q (q (q (w 0x8e2528c28f01e1 0x1182529c09d03e2 0x74220ac48f082a 0x17d413d41d18346) (w 0x1cc43d14a558522 0x244c34589428f47 0x151431f4a319462 0xe242ef4a578a82)) (q (w 0x1d9e34f876694b3 0x296e42d847110d9 0x203448c84db11f1 0xe3e2bd838e94bb) (w 0x1df43a7c79b0e9d 0x29861b783d694bf 0x18d4531c5650bbd 0x299e0d882e694cb))) (q (q (w 0x1db23b8c7830ee1 0x168c2ed476d8f36 0x29a61b683d68f37 0x29ae48183f70f79) (w 0x29b6197833107a1 0x1b5a537c76d0ec1 0x61236bc76f0f26 0xa4c18b4a718292)) (q (w 0x29d63be863494e7 0x1e04334869d0f29 0x46c08a801a8f03 0x29e62a185c694ef) (w 0x1dfa53dc03f07ad 0x143447c4a7d93f6 0x1e2c3474a7f91aa 0x6ac00386b51503))))) (q (q (q (q (w 0x18c2541c1e303ca 0x2543d94a858aca 0x120c3194a879126 0x2a2e3c9876e9513) (w 0x2a362f5876d0ef9 0x1cfa547c5a30bb1 0x4e239fc76f0f26 0xe2c027476f8162)) (q (w 0x1a4434780069523 0x1a460a781868d1f 0x177a549c9fb0ec5 0x1041eb4a95849e) (w 0x2a6630185ec952f 0x18d254dc159106d 0x7f24b5c2af12d6 0x14244694a9d841e))) (q (q (w 0x19a253fca7f0a0a 0xb345444a9f8c06 0x2a86079818a9513 0x1542551c0a107a9) (w 0x14fc2994aa58382 0x2840c445338352 0x2aa62708664954f 0xf52555c5a30ccd)) (q (w 0xfdc46e4aad874a 0x2ac62b38a74955f 0x2ace0358067030d 0x1d5255ac43d0c45) (w 0x85411c47558ed2 0x1e4c3a847698422 0x2ade2bd85d88ea3 0x2844ed850513ad)))) (q (q (q (w 0x226255cca7f078a 0x5640ab88970a0a 0x2af611f85de9577 0x1c1e374878b0e0d) (w 0x238a37cc78b0df1 0x2945254abf8c06 0x2844c74ac18142 0x2b0e1c580bc931f)) (q (w 0x622562c5a50cd5 0x44c0c24ac7807a 0x12441b184629593 0x10cc21a851c9597) (w 0x1d063c18740959b 0xd323c1c36b07b1 0x1042324acf89d2 0x10ec1a64ad1807a))) (q (q (w 0x2b5605283d495a7 0x2b5e01e804108c5 0x175256cc38308c1 0x2b6e112854d0b16) (w 0xd3256ec5830bb1 0x119256fc48b0922 0x253c1124ae186da 0x2b8e251834c929f)) (q (w 0xd324b7c96f0a99 0xa5c3124ae5886a 0x2b3a573c63d0c86 0x36c0c24ae989ce) (w 0x3640c24aeb88c2 0x18ca577c2c115db 0x2bce3018af188ee 0x13a457acadf0a45))))))) (q (q (q (q (q (q (w 0x1b1c3a18ada95ef 0x1a9434e869f0ec2 0xabc36a86d90db6 0x19fc33d82cd0ace) (w 0x160431e469d8382 0x1a960fa823c8d3f 0xf4236ac7550b25 0x2541e946d9865e)) (q (w 0x273610e89cc8db7 0x26ca56dc0a507b1 0xb0257cc8330a16 0x61406c8afb83a2) (w 0x1f5400d4afd8226 0x8fc19247d58fbe 0x2c06249852295ff 0x2c0e46b850d11f9))) (q (q (w 0x2c1619282930645 0x2d2583c1b104b2 0x1ba2584c08900a2 0x2a0619c80071502) (w 0x3940708049008a 0x3860c681270252 0x267413a828d0641 0x19d414d86269617)) (q (w 0x238428689068ceb 0xc2c1848502961b 0x2c4622b8522961f 0x2c4e419850d105d) (w 0x2b9a58ac2e70641 0x61a58bc63d0a8a 0x143443b4b198112 0x14343f24b1b90f6)))) (q (q (q (w 0x12c42914b1d8fc2 0x234258fc341068e 0x2c864e988d30a16 0x61c591c0d30311) (w 0x23ac28788d6964b 0x20bc28789b2964f 0xc9410a83209653 0x2cb61f488f09657)) (q (w 0x962597c4a30a45 0x143c4554b319656 0x139c274834d115e 0x143c4774b338a42) (w 0x143c46e4b3591b6 0xe242914b3791e2 0x225428588969673 0x240434e89069677))) (q (q (w 0x21743f288ff1206 0x23b428588fe8d3b 0x1f8c28587e4967b 0x23c42858902967f) (w 0x14c629f85309683 0x14025a1c38306e5 0xf4227fc4ff068e 0x2b642324501874a)) (q (w 0x1a5634a81aa95b3 0xaf25a2c5590a65 0x1e643194b4784d2 0x2d2630187998d02) (w 0x1e725a5c96d0a35 0x1a0425c8b4d8e3a 0x141434384d3169f 0x11c168812896a3))))) (q (q (q (q (w 0xe4c1cc8a8096a7 0x2d5e249846096ab 0x163a2e3c3bd0b8d 0xe1c0284b598b4a) (w 0x15e42ef4035806a 0x101c1fe8a80870f 0x129424f834c96b7 0x127624e8ae296bb)) (q (w 0x177c2ec82190b8d 0x1954327842095c7 0x2e4017805096bf 0xdac2324b61817a) (w 0x2d9626984bc96c7 0x146a4c2c06d1309 0x1bea4dec4bb137a 0x1c1cd86990dca))) (q (q (w 0x2d9e04a81888df7 0x6025b4c3f70f5d 0x258c28d41818112 0xf94434470f8e1e) (w 0x63c0a587fc92c7 0x2db6241851a96d7 0x1e8e34087a30e25 0x2d2a5b7c79d0d01)) (q (w 0x1e4c5b74b7189c2 0x2dd63328b738f22 0xc825bbc4d31695 0x1e4c3ce4b798612) (w 0x1bc419c47918f22 0x1a044f687428de3 0x1d0e43485670a96 0x19aa389c7310e25)))) (q (q (q (w 0x1b7a3c8c6810f22 0xab43d286df8dce 0x3f416682ad8d02 0x215c41089e08f27) (w 0x117401f84608f3b 0x27b6161863093c3 0x14725bdc2c30649 0xdd422e4b7d88ce)) (q (w 0x119c22e4b7f93c2 0xf4455183769703 0x2e0e249851c86ef 0x7425c2c52110bd) (w 0x2e1e15d82bd007a 0x214a5c4c3bd0a39 0xef42904b8b82be 0x1cd43c586e8971b))) (q (q (w 0x159c2a546e98672 0x1cb44f2844e971f 0x1bb637683389723 0xdca5c9c09507a9) (w 0x2e562ad855d0082 0x18f25cbc5850ab5 0x208453b4b998af2 0x191c437482190ae)) (q (w 0x2e6e1cf837694ef 0x119c2914b9d869a 0x2e862668520973f 0x12d25d1c4cd0a49) (w 0x2e9622e84650222 0x1a02377c6ef0671 0x7642bb47a18f42 0x1f5a0ecc54b0aa2)))))) (q (q (q (q (q (w 0x119c2418461020e 0x1c1e3838338974f 0x21a2390c7310e41 0x1d0c4324ba992f6) (w 0x2ea65d488648e87 0x12ea5d5c52310bd 0x148a5a6c681169a 0x11725d6c5210876)) (q (w 0x15e42ec4baf86d6 0x2ece0a181849763 0x6145dac0650311 0x2ee64f3844c976f) (w 0x14ca5ddc2db0c81 0x3445284533866a 0x2d161978b4494a3 0x9ea298c1a90a61))) (q (q (w 0x68c0e7427b834e 0x1076199841c839f 0x1892311c5450c45 0x6a429a46258a8a) (w 0xdce19783728a6b 0x108213cc1a704f1 0x6940fb44218666 0x7e60d281f883ef)) (q (w 0x7ea0fec1a503f9 0xcc41d541fb834a 0x107e199841e8757 0x74a211c3330845) (w 0x69c13e41d38346 0x26562a0899484fb 0x18821bac32f06e9 0x69c13b46218a8a)))) (q (q (q (w 0x9d60d3827484ef 0x189a4ccc5451331 0x6940ff46278a8a 0xeb619883ac83ff) (w 0x16022e2c5430b89 0x15042c24bbd8a82 0x17262a185c88b0b 0x160a2e1c5430b85)) (q (w 0x69c4ce45838a82 0x29560d38a54933b 0x2ad2560c09b1581 0x69454e4ab58a8a) (w 0x2d0e1978b42953b 0x2d7a33ac4410ce9 0xc645c54b5f8666 0x259e34489669717))) (q (q (w 0xe6a2bac5390ae9 0x14e42bb439b8652 0x184629e86108aef 0x98a132c19f04c9) (w 0x14ec2d94263833e 0x16c629d85b08b67 0x103a206c32b0819 0x6740f3440f8656)) (q (w 0x66e0cd81c483cf 0xd7a0e2c32706c1 0x684296435f864e 0x14ae0d0852a86c3) (w 0x1052296c2d91049 0xd941c74107820e 0x10563458a88871f 0x90a412c50516c9))))) (q (q (q (q (w 0xb6441442438d12 0x2a260d38b0a9053 0x1bea502c31b1409 0x67454146fb8652) (w 0x2c2e1948b549507 0x2d6a5aac50516ed 0x14144de4b5b8656 0x2d961a08a42937b)) (q (w 0x1a34bc697000d 0x1a4c00346998d32 0xb6353802c800f 0x6aa349c6b50355) (w 0x1ae40d546a78d6e 0x6ae35e81aa8d6b 0x1a0219cc6eb0671 0x1cc435546818f4a))) (q (q (w 0x1ab637386ac8d57 0x1cd2016c6e70059 0x1e2c37946b78f16 0x1af63c586c08d73) (w 0x1a9a360c78b0d85 0x1e3419c46a78f1a 0x1b0e3bd87488673 0x1bb235ac77b0d69)) (q (w 0x1d7c39b46e78ef6 0x1e3af80068dd7 0x1a5a376c7270ded 0x1c9c37746978e4e) (w 0x1ace37286b28ddf 0x1a62371c6e50dc5 0x68c00d46998dca 0x6be0d7801a8347)))) (q (q (q (w 0x6a0d4c1a90035 0x69400d41998332 0x69e0d3801a834b 0x6a0d6c1ad0035) (w 0x20f400d46e59072 0x1bde424801a8de7 0x6a393c8450035 0x212c00d47318ff6)) (q (w 0x1cde420801a8e6b 0x6da00dc7ad0035 0x4c0db400d801a 0x5e00b81b68027) (w 0xd820dbc82d036d 0xcb42954361865a 0xd8629b83608a57 0x20ea295c5370a55))) (q (q (w 0xcd42984749916e 0x14d629f85348a63 0x6a233ac5450ce9 0x20ac0cc41a9866a) (w 0x1b9645a86e48333 0x1bca0dbc8b7036d 0x231c37b46f39176 0x1c9e46187268def)) (q (w 0x1cd2398c8050e61 0x22fc39b47359196 0x6e3db801a8e6f 0x2d923afc68716a9) (w 0x11ac377477b8692 0x2ee44b3478b88ea 0x1bf638e86fc8f1b 0x29e410c85830bbd)))))))) (q (q (q (q (q (q (q (w 0xd323d6cadd0f4b 0x1fee42b8863175a 0x214a416c2b31339 0x340d348398ca6) (w 0x13dc290483b8026 0x210638e8b6e907b 0x259a422c397169d 0x15b44b9484994fa)) (q (w 0xdc090484b8ad6 0x2bea45bc187030a 0xaf25a7c00b01ae 0x1a5c3694b5588ae) (w 0x2dde274852096cb 0x2ee631989e7089d 0x5da5dfc39d06ed 0x2b725e0c309029a))) (q (q (w 0x50c0c34bc38b76 0x1a41d64bc580fe 0x2f261eb83d1178f 0x17642ef821914f1) (w 0x2d643aa87a09797 0x2a025e6c86710d2 0x5d25e7c35906a2 0x2f460a5818700c2)) (q (w 0x10725e9c3110645 0xa640774bd581ae 0x6140ba8179019a 0x2f6603381fa97af) (w 0x2162549ca930ccd 0x2f6e1c883971302 0x292a34cc6990e11 0x4c384c017001a)))) (q (q (q (w 0xc8c16f825517bb 0x15825efc8630642 0x2f861a785650372 0x21625f1c35116b5) (w 0x2c0b04be587d2 0x21a42d2879097cf 0x44c15e479190ce 0x15e45714be984e6)) (q (w 0x2fb62d2886897d7 0x2fbe08b811f1495 0x1ff25f8c5d910d1 0xdc42324bf3829e) (w 0x2fde17e832297eb 0x2c2a5fcc9fb0cd1 0x1bf425c4bfb8816 0x2ff64df84ba8dfb))) (q (q (w 0x288625d8a21089d 0xc825dcc0fd1771 0xb845ee4bff8586 0x8fc5bd4c0190c6) (w 0x300e32b885296f7 0x2fe45b74c0590ce 0x301e2d28c0497f3 0x12e42f485890cc9)) (q (w 0x16e42ee458993f6 0x302e50683209813 0x303608c81131495 0x61a607c14d10a5) (w 0x3f42274c119582 0x305601c81a29827 0x18ca5dcc2cd1771 0xd4458547818f02))))) (q (q (q (q (w 0x1a9c3a38574982f 0x30660348a4a8d4f 0x2d6260dc08f0311 0x180c294896714be) (w 0x307608c818894bf 0xc8410a830d0e11 0x25ca384c863064a 0xc9260fc5af0b5a)) (q (w 0x3cc0c24c219662 0xc82612c1431847 0xc1c1914c2785fa 0x1902615c2551853) (w 0x30be1618c2d8c02 0xc825a7c0dd169d 0x8fc1914c3185b2 0x30d635680e09867))) (q (q (w 0x119261bc2d91841 0x81c2d94c398076 0x178261dc5950b1e 0x218c5ee4c3d84ae) (w 0x2f7261fc30f17bb 0x1c1c2074c41842a 0x11341e384b8881f 0x1e7c5b789e50e3a)) (q (w 0x15d60ee85748e0f 0x14a42f287990c5e 0x1d6461d879f12b6 0x100419c86e70e8e) (w 0x2dbc3a88397108a 0x118408687d69877 0x311612b87ae9887 0x1c1a623c3e70bba)))) (q (q (q (w 0x4342304c49880a 0x2114626c3fb1897 0x1d7634d875c989f 0x214a628c2570bb9) (w 0x30942274c538c9a 0xf6c61d4c55897e 0x314c4374c3b87c2 0x31662d2866498af)) (q (w 0x118c22e80d70841 0x2f7a62ec36918b7 0x311a62fc66905fa 0x8342d84c618b6a) (w 0x180c106c6650cd2 0x1b9c3ac8c6110de 0x21a442a886107b6 0x11e423f8b6f13f6))) (q (q (w 0x16c2631c86710da 0x313c63145b18eb2 0x119c52d84830fae 0x21ba631c86d07ca) (w 0x15945474c6198c2 0x180c547c62f0cca 0x27ec3cf895b18c2 0x16ac0d54c6196de)) (q (w 0x1994334828703ba 0x180c5a486ef0c5e 0x219c4228c3b0802 0x318c1f083db18c2) (w 0x1e7c5b7895b13f6 0x21b440f885510c2 0xc8a2d5c3e510d2 0x1ff418a8c3b84ae)))))) (q (q (q (q (q (w 0x31860c9818f0f5e 0x16ae2d584d318ad 0x219a1b4c3690ab5 0x120c3eb8c4f0c9e) (w 0x1762627c86b08ce 0x193c4354c63870a 0x16ac6278a5a98cb 0x95c2ef4c4f90da)) (q (w 0x21ba634c56518cf 0x10ac1a686650b76 0x168c4318857084a 0x1f5c24c8c4a98d7) (w 0x31ac332886f18c2 0xf841ed840f0856 0x1c744fd84bd0192 0x21145b78b4b07f6))) (q (q (w 0x168c6328867072e 0x3186223885510c2 0x30f2635c5ab18c9 0x1ebc215862f0aca) (w 0xf841ed83e7081e 0x256c38e84bd0192 0xe5c422879f16de 0x111c6308c6b10ce)) (q (w 0x16ac436885510c2 0x30f61f28869189e 0xd6422880210799 0x16541ab83608043) (w 0x1a3c02b805b079a 0x1bbc4d187390042 0x1c0425e83e107b6 0x26344f2871d0ea2)))) (q (q (q (w 0x219c1cb879f16de 0x1c1c20383fd18ca 0x21544308c3d10b6 0x8662785ab103e) (w 0x842698a7710d5 0xb0c61340218b56 0x1c1e62285e08b57 0x18ca53bc64b10b9)) (q (w 0x2f722bac62f0aea 0x1d1c2ba4c3d861a 0x1c942724c458672 0xc5419044e58dce) (w 0x17a4065840c8e4b 0x95c192440d8bd6 0xb0c1f387af189f 0x21ac1f288691692))) (q (q (w 0x8442e886d0ca2 0x31ae325886e98c3 0x3186010885d18c2 0x292a5fac11f17e9) (w 0x144c6304c6d8832 0x1b0e361875898df 0x1d3219bc3370ae9 0x269c28d4c718d36)) (q (w 0x168c6234c738cd2 0x180c5b789fb0cca 0x1d6c1064c7590d6 0x120c621420d8dde) (w 0x31bc63a841708ce 0x3184010885d14b6 0x32c34c475b90da 0x70c2f485eb081a))))) (q (q (q (q (w 0x152c2a880550c56 0x4441a78a4b10a2 0x2e9c230845d13c2 0x11c4233881f10aa) (w 0x32e24187d708f2 0x1d6c437802114ed 0x10363018c588043 0x612010c02112c5)) (q (w 0xe142ae469982be 0x2e4428d475b8ac6 0x2e4614d862693c3 0x267a5d3c37108c5) (w 0x36415e499f8712 0x31860108b849887 0xc8423382c30f31 0x133433482fd0a46))) (q (q (w 0x21b4435860318c2 0x27ec437802110be 0xd5c2264c6196de 0x318641c8c6098df) (w 0x317263ac4910a45 0x15ec5e54c5d8686 0x256c5474c778682 0xd645854a8f93f6)) (q (w 0x3cc227845308d6 0x12e40a18145030a 0x2dbc4f2871d0976 0x207c43084050f3e) (w 0x216a63cc37910da 0x1ff442e8c7918ea 0x133427884f909d6 0x318443188570a42)))) (q (q (q (w 0x191c435802110be 0x51c5ad402198c2 0x31e61c28ae698c3 0x22463dc1930f5d) (w 0x26bc0c388210fae 0x2ec263ec85b030a 0x31fe01089630b6a 0x2d82640c2db063d)) (q (w 0x87410d85e10afe 0xc941918c0105ca 0x841f387af04ae 0x19aa641c3e510d2) (w 0x11cc3eb49a7934e 0x292c08a810310b6 0x6140c380370112 0x320e641885e990b))) (q (q (w 0x15742ad8041039d 0xafc145827a990f 0x4640e68c898582 0xb0c23386409917) (w 0x323e2db85d8991b 0xd32648c57f0699 0xda2649c497091a 0xe0c5ca43698afa)) (q (w 0x12841a64c958ab6 0xb9419244a98952 0x32662208ae6992f 0x2b9a64dc5791732) (w 0x190264ec3430afe 0xb943214c9f8c4a 0x31b6636845c9943 0x328e30e82d70c7d))))))) (q (q (q (q (q (q (w 0x79a652c5231905 0x17a20f3c6930d82 0x1272360c79f0ee2 0x215c4318ca796ee) (w 0x320c0108ca510ba 0x329613782c09907 0x1902654c5650a9d 0xa6c3124cab85ae)) (q (w 0x17642dc8bdc995b 0x15e45cc8ae70c3e 0x217c010896310c6 0x12ec6128452995f) (w 0x1c84389840506ae 0x32c64358c83131a 0x50c63e8c850ebd 0x32745bf83fb0976))) (q (q (w 0xf941f388690f5e 0x841e2886310ae 0x32c442d898d0e42 0x320c43784d310ca) (w 0x3216324885f195e 0x32be1a183470ff5 0x2e0a642c5231909 0x16a45404cb189e2)) (q (w 0x163c1ad835300b6 0x2194294854b0b2a 0x1d4441289630af2 0x100420587210e82) (w 0x21144c6879f16de 0x8440f885510c2 0x134c433839710d6 0x258a1a9c5651906)))) (q (q (q (w 0x16945f845a98af2 0x18f430086650b46 0x219c01089690f1e 0x21bc1a98c8309a6) (w 0x82659cc8510be 0x314c65945a98b52 0x21142f286649967 0x25a45e6878f1746)) (q (w 0x32cc641839710d6 0x321443388690b4a 0x844318ae70af2 0x32d64378cb3195e) (w 0xd3c1ab8c5b10b5 0x152c2b28b16996f 0x14a43cf8741196e 0x21ac25b8cb510ca))) (q (q (w 0x846418c8510ce 0x211265accb3195e 0x32cc43584051746 0x2e8e64288671906) (w 0x2e8c42d8c5d1961 0x320c42b84b710c6 0x2e8e0108cb3196a 0x81c0ec86c30b65)) (q (w 0x16541c083b70b9a 0x1d043a8854b0b1e 0x14a465b879f16de 0x32d432e8ba310ca) (w 0x219c1cb8cb3195e 0x843148861190a 0x81e4358c83096e 0x2c2a361c40117f5))))) (q (q (q (q (w 0x17a42f78609018e 0x319c3d746c38d86 0x126c3eb875f0326 0x3124434885b0af2) (w 0x119c435802107ca 0x2e8e64184d3040e 0x2fee5d18c7f10dd 0x2f741f285c117e1)) (q (w 0x218c42b8c931946 0x2e8c43782070042 0xf1464a45c18b52 0x215c29a85a9040e) (w 0x17046434ba397f6 0x215c5fd85351746 0x3fc58545a98b52 0x16a442f45c186a2))) (q (q (w 0x1ebc2db8c508b53 0x21a442d83e71926 0x215c26983e51892 0x81c233802110c6) (w 0x2e8e4358c8310be 0x2e8c5f8c64910dd 0x2fee2028c6e9747 0x217c5d1835318ad)) (q (w 0x1d7c0c9870686a7 0x126c3eb885f12c6 0x26343898bfb10b6 0xd4c103802108ce) (w 0x1d44294858f0b46 0x16a4432886b16de 0x320c5d18867072e 0x1824374435398ae)))) (q (q (q (w 0x96c2f785ed0a56 0x3f41a88851057a 0x2fec227844d01e6 0x26343cf87130ee2) (w 0x119c42a88610c76 0x215c431849d075e 0x216c20284a70fae 0x81c01083530926)) (q (w 0x1b0a2d4cc8310d6 0x12e425d80fb06a2 0x1c843b8844f089a 0x10144c6879f0e26) (w 0x2c2c5d984be8c13 0x3cc07b80fb06a2 0x1c8426b844f089a 0x149c4c686090e26))) (q (q (w 0xf1440f8861192a 0x129c3eb885708ce 0xd4c249885b080a 0x320c43582070042) (w 0x2fea07bc5870b52 0x3dc5f845a98f46 0x124c42d85a910ca 0x320c103846706a6)) (q (w 0x315207bc02110d6 0xe5c4c687130e42 0x216c20280f710ce 0x81c23383530926) (w 0x86010886b1906 0x190a07bc6171955 0x1334335420785b6 0x8641c802086a7)))))) (q (q (q (q (q (w 0x118a304c307063d 0xe7c5c946c3823a 0x1ba643188571926 0x1134383c39112f9) (w 0x1f5a4b1c40516a2 0x216c24d86e918f6 0x1d7c4c6871312c6 0x8442c886b08ce)) (q (w 0x258e04a81868dd3 0x1c1c25c497d8286 0x1c1e385871b089a 0x1ba45d1c65510b9) (w 0x5343fe46e990de 0x196c3af818f18fa 0x1f5c223885d10de 0x2fc637484670936))) (q (q (w 0x113c624cc250975 0x10144c687130e42 0x2fc462ac85b18a3 0x2fc642e886b08ce) (w 0x2fce0c78bf318f9 0x111c24d87d71696 0x2f443844c5788ce 0x63c21d843f0ffa)) (q (w 0x1c2642f87d7095a 0x2efc2bc8c270f21 0x215c38484a1069a 0x18ec010885910c6) (w 0x119c42f8b4b0712 0x217c3748bf118ae 0xdac2ad46e990de 0x25441081888e13)))) (q (q (q (w 0x64c63e87af16d6 0x126c3eb875f0f23 0x216462a8467088e 0x258a5b5c4670042) (w 0x1ff45f8c7af029e 0xc82613c18f0326 0x1284172863f195a 0x8442c8c270fae)) (q (w 0x21bc5b5885d1696 0x217c374846710d6 0xf441c183768943 0x1e4622387908dd3) (w 0x1f5c01088591696 0x3154233885f0936 0x128453b846710d6 0x2194294854a8943))) (q (q (w 0xf444c08a77869e 0x2ebc53b845c96d7 0xe445a88a7787f6 0x4545384c5596d6) (w 0x216462a8c0494e3 0x1e7c3a085650042 0x187c3204c5590d6 0x9546008bdd0c3f)) (q (w 0xdb44af846298af 0x315662a886e92bf 0x168c2ec8c0710d1 0x18044b4878f0cca) (w 0x301e4378c550c7a 0x12e230dc61b0d3d 0x29de5b5839114ee 0x186a603cc53180d))))) (q (q (q (q (w 0x301c42f461b8686 0x1be41cd4c078942 0x161c1d8839b9346 0x1be602e885510c2) (w 0x190c15f857903a1 0x21441fb82dd10d2 0x1a3c04a81010f5e 0xd3c22980f30186)) (q (w 0x21541e883d51546 0x268c0108859103e 0x218437c8867072a 0x11a4237802110aa) (w 0x314423987d70e26 0x12e425d805d0722 0x21ac202898d0e42 0x1be61728640872b))) (q (q (w 0x217c603839510b5 0x140442c43958942 0xe745b54c078042 0x1e7c1a685650e82) (w 0x219c29a83690e12 0x2ebc1b58411180e 0x21ac431885710b6 0x304a1b4c02110b2)) (q (w 0xe545d14c0788e6 0x190c16e8c869747 0x199430086f885bb 0xb742bc88690b4a) (w 0x1e3c23982dd8fae 0xb7237cc86712d2 0x216437c8b4b184e 0x219c4b4878f0042)))) (q (q (q (w 0x2e8c29a864b10de 0x128442f885706d2 0x2fb216ec39510ba 0x18041a386651796) (w 0x219c431863d15ce 0xd3c636436990de 0x14a45b5854b074e 0x315c2ee46f992be)) (q (w 0x163c64e85a3069a 0xf441c8839d179a 0xda42b2854b069e 0x2164431885710de) (w 0x25a43c785290042 0x2dbc3a8879f0e82 0x1954325886b10ce 0xe5416e885d10ca))) (q (q (w 0x30641eb42dd8942 0xda61b5898112be 0xe56305825d0bd5 0x113c22680290389) (w 0xda406b8462838b 0x118a1b4cbaf06d6 0x2a3c39644a19042 0xedc106460b8e56)) (q (w 0xd8c62d420d8cca 0x25fc31a4a8f8686 0x37425c871f12b6 0xd1c5f78ba507f6) (w 0xe41d68a4b039e 0x2f6c233838900d2 0x21b41b4898107ae 0x158c2b2886705ba))))))))) (q (q (q (q (q (q (q (q (w 0x300c29a870906d6 0x2174010885910ae 0x104408b8b6292ff 0xe41a68a4b039e) (w 0xf5c1c4839d074e 0x218c42b83691302 0x1c242b1897f06d6 0x215c601853506d6)) (q (w 0x21721b4c02110b2 0x1034635497f98a2 0x219c43489690f1e 0x2f2c1d78c4496d7) (w 0x18bc1ff85650702 0x1e54385895b089a 0x2f7c17e86690f1e 0x182c28d8c270fae))) (q (q (w 0x2184325886f0c06 0x2dac2e5854710aa 0x8442c83d1069e 0x2e8e435885b12fe) (w 0x1f5a5b5cb6b12fd 0x1dfc61389fb18be 0x1594305862f0a36 0x192c4378bcb0c06)) (q (w 0x2e8c1ce8b6b0c17 0x216c4bf802110b2 0x217c1b48a5b10d6 0xda660182dd10da) (w 0xd7a4b2c9650a35 0x153419c802b0dea 0x159c1f883eb0c0a 0x218443487431752)))) (q (q (q (w 0x1d04432802110aa 0xfec23247438f3e 0xe4403484b91042 0x1ff2410c3d107ae) (w 0x1ebc0c88bdf187a 0x8641c883d5012a 0x15942d185df0b1e 0xd3c1b1854b15ba)) (q (w 0x1f5c43288631042 0x21645a587430f22 0x263439085290042 0x2dbc3a8879f0e82) (w 0x1d0e223886d10ca 0x29dc3158c4d0bd1 0x1d0c23384830fae 0x14a4010885910ba))) (q (q (w 0x1dc43a0898d0e42 0x21ac43688650f3e 0xe9c4b084a08e87 0x218c42b83d1073a) (w 0x12862238bf30fae 0x12841b6879d18f9 0x111c01088591696 0x17a431586f88943)) (q (w 0x128423380cb07f6 0x8442c8743096e 0x1e7c3b887410a52 0x32e435886d10ca) (w 0x169c2ea82030b21 0x153437781d70356 0xfac30286070c6a 0x21a45d4856707e2))))) (q (q (q (q (w 0x14a440f885510c2 0x1d044b4877d0ec2 0x21945b787510f3e 0xf441ce860a8407) (w 0xec402f8a808943 0x17642d1858f0b22 0x102401385650ad6 0x1134228854b07fe)) (q (w 0x80c250834f0aa2 0x216c52d8c5110ba 0x207c42a88610196 0x1c4c294802110b2) (w 0x1d443cf8741131a 0x219c436886516de 0xce437a402790d6 0x300c1b480268197))) (q (q (w 0x30fa013c2dd10be 0xc2c60542038626 0x15b40de854c85bb 0xda62028706837b) (w 0x1752250c34f0a95 0x18fc18f8565047e 0x169e16d83208ad7 0x182e37787790c21)) (q (w 0x2b4a013c839004d 0x15942b0462b8772 0xc8c1298a0c8deb 0x182a37cc30b0642) (w 0xf52144c289085e 0x45c230442f8752 0xa2433247078836 0xeec2ec42898cd6)))) (q (q (q (w 0x1de61888bdc8e87 0x11823c8c7fd061a 0xd045cd479d8836 0x26045e383d6903f) (w 0x1b40c3482186d6 0x1e9253bc3d912ff 0x9542ee47a58776 0x177410e832296d7)) (q (w 0x61a5d1c2551737 0x1d0c5e54bc7930a 0x1e963d28adc8e87 0x193c5e483851795) (w 0x2b925e6c3410ca2 0x25e431a4ae58772 0x2fb62bc870897b7 0x214a5f7c0b1009d))) (q (q (w 0x9c269885d0cb2 0xf5a013c85f10de 0x10cc2104bf3812a 0x118c06b8bae9807) (w 0x34c5b14c0b86d6 0x314c0134c1381b6 0x156c1c48b96804f 0x309e3be862e9833)) (q (w 0x2fca3b9c7130ee5 0xd9c1eb4c3d869e 0x30fe202844e86cf 0x1132622c1490305) (w 0x180c5d44c4d880a 0x314629080269753 0x314e30184051771 0x3192558c9691561)))))) (q (q (q (q (q (w 0x524564885118a6 0x119c437885d1582 0x216c5ae87d710da 0x13b45e4849d15be) (w 0x1fec291838307ae 0x21640138c5109ee 0x314642b88630042 0x2ea23d1c7a31899)) (q (w 0x124c1b5886d15ba 0x218c0108859004e 0x1e8c42d4ba988ce 0x1dec1de834f1752) (w 0x148423385030682 0x21640138caf0a46 0x3144437885d0042 0x2ea626183d08f47))) (q (q (w 0x13a43fd8c518706 0x1e8c0108859004e 0x9c29180270a42 0x315607e82ae8f47) (w 0x1e8c41cc83910d5 0x315e56081888f47 0x218c62fc4a31455 0x19243d14c6590ae)) (q (w 0x218c51587a298d7 0x2f22636c02710ae 0x31b41a08c6f8706 0x86010885918d6) (w 0xd041c1899f1791 0x9c0108522933f 0x8601387a31342 0x176431d82030641)))) (q (q (q (w 0x19c46008320804f 0x9e01382038b7a 0x311a3d1c61d0c81 0x21a4345886d0406) (w 0x2164343886f0d1a 0xc144294c4790be 0x2f74600832118d7 0x31b6010868310da)) (q (w 0x1a1443485dd04aa 0x16fc6364c7b8042 0x21a44318857093a 0x84341886d0d0a) (w 0x311c636cc7b0a46 0x148a63dc86f0042 0x218c42b8c5f98be 0x1a244368c7b188e))) (q (q (w 0x28aa63ec8690042 0x31fe43188570712 0x31fc2ec866f0a41 0x31ec0108c470a46) (w 0xef42ec4c4798fa 0x9c4364c7b869a 0x21a4343886f0d16 0x1e8c5ee40278d1a)) (q (w 0x80c2ee82551802 0x21a443780270407 0x1a2c346868710da 0x31b443740278042) (w 0x217a636c02710be 0x3196636802718ca 0x267c27880271709 0x3194436868910d2))))) (q (q (q (q (w 0x311c010886310ae 0x148c636802710be 0x156a5c2c02710be 0x329c4364c478af2) (w 0x319643188570d06 0x217c63289a110dd 0x9e5c28021004e 0x21b4434820310dd)) (q (w 0x2eac345868d0d0e 0x196a010c0270042 0x31ac5ee40278b42 0x80e1928321042a) (w 0x269c28d4b858c76 0xe242c249a789c2 0x18925c2cb851757 0x18fa632c63f087a))) (q (q (w 0x44c13d4c6b8536 0xc92636c2bb057e 0x31ca620cc6b1882 0x6446394c7d89c2) (w 0x31041904c7389c2 0x94c5b44b85970a 0x3004183832316d3 0x21a45c28c4190a6)) (q (w 0x2fc442c4b8590be 0xf941fb885d0ffa 0x27ec20684d309c2 0x19f430186330efe) (w 0x119c60282c30042 0xa4c3bc4bf19072 0x19f430187808ef3 0x80c5f888688f03)))) (q (q (q (w 0x217c4378b8510da 0x183c3068c1e970b 0x1e46270879097e3 0x4fc0c480b11841) (w 0x2da65b48c00980b 0x256c31986031071 0x20e6010867d0e5a 0x1f5c0c78c0f0ff9)) (q (w 0x94c0c38bdd05be 0xfdc42c87af012a 0x21b441c851b07ca 0x8433e832316d2) (w 0xc1c6004b698586 0x86c05c4c0f90a6 0x1ebc42c809517ba 0x20e428d819107ca))) (q (q (w 0x1de43fe8c0f10da 0x19f45b4831b0526 0x9623bcc2c30042 0x1a440bc8217015e) (w 0x21743fe8323029e 0x133426984e10f22 0x3c23bcc8690ef2 0xbc22f813b0872)) (q (w 0x5340ad8a4b0076 0x4344d78a110312 0x11c43eb82df10a6 0x31044368a5b0906) (w 0x2e1410188690ef2 0x68a101c86f10be 0x21da3bcc03d01ae 0xfdc3d8479187ce))))))) (q (q (q (q (q (q (w 0x26be1f288769073 0x118a52dc14913d5 0xf9443e4b69892a 0xf9c3d84b85910e) (w 0x31fe04a88389883 0x21444db80931881 0x310663f89ae936f 0x221a63fc3e910ed)) (q (w 0x15c460f49af935e 0x52c52d4c838ade 0x21f441c888694b7 0x13dc279834c9073) (w 0x5c00989ea990b 0x180c2f44cab9102 0xe411881ce995f 0x32ce26a89bc9963))) (q (q (w 0x8e2655c00d1955 0x10cc20e4cb58496 0x32e60e9823c996f 0x2b3a65dc52110f9) (w 0x2a7411e4acf8876 0x323c24e4cbd8476 0x32fe0a68186991f 0x2f52660c0a507ad)) (q (w 0x1c2c53a4bd58866 0x56c0ab89ea94eb 0x12bc1a184b29987 0x12ce4408caa895f) (w 0xc82655c98513d5 0x331e1868cc585be 0xc825e9c25317a5 0xd405a4cc9861a)))) (q (q (q (w 0xc4418684b29997 0x2f41c68b60999b 0x333e4ad8966871b 0x624668c03b08c5) (w 0xc1c18284b299a7 0x335e1de8adc99ab 0x1ea66cc6871695 0x5d60ba81770436)) (q (w 0x12ca655c0d31955 0x93c2ee4cdb85be 0x326664c863c99bb 0x17a2573cbbd15cd) (w 0x1b5c1574cdf8e7e 0x190c30082c30bd2 0x1de423146d78c7a 0x6e44b54ce188ba))) (q (q (w 0x25ae2ad85630aca 0x338e06a8037034d 0x17aa672c24b0bb9 0x1a8c113473f8e7e) (w 0x287e08a8a1e99cf 0x118a674c1150309 0xdb45708ceb9806 0x33b608d883695c3)) (q (w 0x32f2677c0d5034d 0x32e40358cf183a6 0x33d64c2816099e7 0x33de11e806b1979) (w 0x1ac56d836b1971 0xdd267cc18700da 0x11942308cfb8706 0x33fe1f487be99fb))))) (q (q (q (q (w 0xafa680c5791529 0x68c11e4d038392 0xcc456d4d05834a 0xdac56d4d07865e) (w 0x8ec11c806f03a6 0x26c53b4adb814a 0x46c08a883294ef 0x342e0e785629a13)) (q (w 0x612686c45916cd 0x26c55c8d091576 0x3422687c99114fe 0x29fc6878189178e) (w 0x2f1c41b4d0f9322 0x264408d811513b6 0x343c2828a7f078a 0x61455d8ab89323))) (q (q (w 0x6224c8c9910312 0x25544894a7f8236 0x2a6e0ae8a9a9573 0x226255dc0a11839) (w 0x158260ec9910cb2 0x4543ea4d0f8712 0xdac2b14d118fc6 0x34560ae81869a27)) (q (w 0x345e0c3815f1385 0x282e4c886591415 0x270a68cc36b1a15 0x287c32c809b0142) (w 0x142444989911416 0x14264c88659183a 0x345a60ec1c10de5 0x61c0c4815d0236)))) (q (q (q (w 0x26445058a1f0a12 0x26460e88c888a13 0x1eca505c5290bd1 0x295c4944d17848a) (w 0xc9c065835e9a37 0xd7e54585ec8197 0x246a2f6c6a30449 0x347629f85410e12)) (q (w 0x1764631838908c5 0xe241c2846298c7 0x118401d8cfa9a3f 0xe46444cfb88ca) (w 0xec2b14d219322 0xfa44ed4d238072 0xfdc3934d2587ee 0x228a693c8370036))) (q (q (w 0x44c4d94d298bba 0x440904d2b8232 0x34ac0c54d2d8012 0xaec08c8cee9a5f) (w 0x29f43334d31857e 0x34d60e0890e9a67 0x34de5e5838507ad 0x20ca69cc5790ab9)) (q (w 0x142269dc1030212 0x1fc0c44d3d8a46 0xfc0698af89a7f 0x2c840c4818707ae) (w 0xc945d88b309a83 0x2c7c5088b3a9663 0x29041a68b311a87 0x87c45889df0706)))))) (q (q (q (q (q (w 0x275c04a85230876 0x2c846a080a113a6 0x242417e866b0b46 0x133433d83210ce6) (w 0x24126a2c5090a42 0x12743278907153e 0x27ec6a2877b1792 0x350403f82290d8a)) (q (w 0x133421d86731212 0x19fc33d85230a42 0xbf44588b2113be 0x1424192823f0642) (w 0x194c59d4d458a16 0x33c02781389a8f 0x28453040cf830a 0x148c31585209a93))) (q (q (w 0x14241ea83d706ca 0x25469d80ce9a97 0x2cf46a48af91a96 0x277c5908d450382) (w 0x12c2067c50b1162 0xd341de80cf1662 0x2cf46a58095043e 0x277c4588d450382)) (q (w 0x148421d850b1642 0xd9468740cf8a12 0x2cf40dc80cf1663 0x148c5908d450382) (w 0x2bb415e40cf8a12 0x2845634b3d8226 0x21ec6988b3d1066 0x142c4588b21019e)))) (q (q (q (w 0x343e62f8508819f 0x34ee08c811315f1 0x351648286031211 0x2cea6a5c36509e1) (w 0x2842858185142e 0x35365908d3b0312 0xf4a6a7c6571675 0x12741dc83bf1996)) (q (w 0x2c8404a8d4087a7 0x321c6a385349aa3 0x87c28588b10c76 0xd043bd8a411a86) (w 0x2844e989d70a06 0x14846a7843b1642 0x35342848d410a46 0x1a726a1c50b019e))) (q (q (w 0xd345e480f306ca 0x13dc0c28b5d093a 0x172c1228d430292 0x275c10f88b113be) (w 0x10ec59080a113a6 0x350429185211a9e 0x14242858d510f7a 0x5a34ecd4d13ba)) (q (w 0xd3416f83bd16d6 0x2b8c31d83890962 0x22c44ef869d1682 0x2c8405089d313ae) (w 0x148c2908d4f0876 0x33c284850b1a82 0x13d463784f0819f 0x148c2908d4f019e))))) (q (q (q (q (w 0x22c459089df0a12 0x148428440cf8a16 0xe161c28a408d3b 0x25fa4ebc3831481) (w 0xf5459089dd8136 0x33e59080cf0136 0x20ca5a0c14b030d 0x34c1eb8985007e)) (q (w 0x142c4e88189030e 0x33e59080cf13a6 0xbce11e82f30581 0x1eca2bfc57f0bb1) (w 0x274e44989d187d2 0x23526a0c5631779 0x1b241154d4399fe 0x27be0e089ee8d93))) (q (q (w 0x61269acd3510f9 0x2e1443b4d47829a 0x243c1f28930970b 0x138428d4d4d91b2) (w 0x354e12687ca9aa3 0x249c009800d0ded 0x355e123800c9aab 0x7f26acc2471075)) (q (w 0x22726adc2370422 0x2eca6aec0171422 0x136c28f84bd0262 0xd241a58811161e) (w 0x357e18484b70cfe 0x4c00681a5046d 0x4c00681a3036e 0xc8c5068d5f1ac3)))) (q (q (q (w 0x270a6afc2df036e 0x358e44e8013001a 0x249a6b0c1b71ac1 0x204426d8a9f0ca6) (w 0x1c6c3c78d611252 0xbf4172867d1abe 0xc24506831917ba 0xb642598d5d1ac6)) (q (w 0x1d22506c32305be 0x6140c381090132 0x20ca6afc8fd02be 0x357c009800d0cb2) (w 0x2f746ae8d63141a 0xb7c16c84b30632 0x359604f8188941b 0x5645074d678212))) (q (q (w 0x35ae18c88529ad3 0xfa4451452d8a5a 0x1ecc1f48d289adb 0x8e405280931126) (w 0xc1c108821d0a5a 0x4c39b4d298646 0x235a6b7c91f1ace 0x359c1cb874914a6)) (q (w 0x195c6b78d611abe 0x7c404c823894a7 0x35745298d629abf 0x12cc506831917ba) (w 0x283616f82d91a52 0x294e41783e50e4d 0x359c6af87491ac1 0x11c44de4d299422)))))))) (q (q (q (q (q (q (q (w 0x8dc0328c14937b 0x30a46944c158472 0xc645ee4c2985be 0xc8c694ccd5060e) (w 0x30a616f82d91852 0x14b6614852d0645 0x224c6aec3e70f65 0x8e405280931abf)) (q (w 0x358a6b7c3230422 0x227444c8d6f002e 0xb7c5068c290a5a 0x2640d382fa8a5b) (w 0x6dc6b38187045e 0xfa44174a0d9422 0x6c6828c29814a 0x28346b3815b0e4e))) (q (q (w 0x6dc126824f1422 0x20a418d82df048e 0x194c13c4a0d8a5a 0x2b045f24d6f85f6) (w 0x56c52581090312 0x28445ef88691ade 0x2f7410782530f5e 0x4245538c7e8f5f)) (q (w 0x1ec45088d6f1986 0x83c6158253110e 0x28343d7831919b6 0xb64296831b1052) (w 0x5c6b0452d85be 0x130421a84208f5f 0x13065468630886b 0x20a633e8d330c61)))) (q (q (q (w 0x43e0e3810f0581 0x20a62d285671051 0x62a506c0390311 0x6ba546c10302ae) (w 0x1772560c099013e 0x42c0c24bdf8426 0x25964b2863297cb 0x31fe01c80a503a1)) (q (w 0x26f26b0c75b06e5 0x224a4dec67d080a 0x1ecc44c8d7187ce 0xfdc4514d73814a) (w 0x35de04f818a9aeb 0x1ea2557c3e7155d 0x20726bcc81707ee 0x22626bdc4d309aa))) (q (q (w 0x35f645187b307ee 0x357a6bfc15b1abd 0xf9c4174d8182ae 0x35fc6c08d838036) (w 0x56c0ab88369aff 0xfdc3d94d819132 0xfa43934d859146 0x2fd65fa8cfa9b0f)) (q (w 0x55c6c4c89d002d 0x363620b81609b17 0x29a6c7c11d0311 0x31fa6c8ccfb0392) (w 0x177c4514c7f96c6 0x20026c9ca8707ca 0x364a6cac7db031e 0x12d41a5801704a6))))) (q (q (q (q (w 0x2f26c9c0a90a22 0x362c56f825300f2 0x26546c98d81113a 0xe0c50d82db05aa) (w 0x3644296803508c2 0x3641608d8f18fe 0x47450a80db08ca 0x31fe33e8cb280f3)) (q (w 0x32ce46983e51205 0x364e40d84830fa1 0x365e48384830fc9 0x1e608e8bb500f1) (w 0x224a5dacd1f0b05 0x274c4514d1f87d2 0x47403c818493a7 0x36661888d6280f3))) (q (q (w 0x2a9c0c485fb17e9 0x1e400582c11912 0x1e408e8a0d023a 0x35945db89c280f3) (w 0x27c04c89c29b37 0x270c08d8d9a9b3b 0x358c123823503d6 0x20026cdc2e11b3a)) (q (w 0xc8a6cfc89909aa 0x91c11b82470422 0xb846cd8d891b43 0x368e0528d709b37) (w 0x11841f384931b01 0x1ecc08a818501b6 0x2940498d9d1126 0x91c4fa4da5813e)))) (q (q (q (w 0x45401e8d631386 0xb846cd8da50312 0x36966b588709b37 0x74a6cdc0791b36) (w 0x369e11c8237013e 0x7f26d1cda31ad5 0x74c2ee80090b36 0x36a46d1823a9b53)) (q (w 0x14b453383f71146 0x35c26d1c8711ad6 0x35c26d4c59f0f06 0x72c6d481fd15b6) (w 0x299c6d18d730476 0x2a403c88711ad6 0x2b6e2968d9b0a22 0x8e26b8c0f901c1))) (q (q (w 0x21c46b58adb1ae6 0x2b6e28880a900f2 0x35ac56d824f1ae9 0xd8256dc07910e2) (w 0x347a6b9c69b0e76 0x148456f83b915aa 0x224454a88a30a46 0x1e44388d6b113a)) (q (w 0x229c16186350aca 0x28aa6d1c67d1b36 0x347a6d4c5230922 0x347e4388d6b014a) (w 0x1e42968d9b05cd 0x52c07088009b37 0x45408d89c300aa 0x347c0c4818701e6)))))) (q (q (q (q (q (w 0xb0c2918adf075e 0x226c44e888f1122 0x1ab429687db104e 0x2b6c44c8da30f12) (w 0x93c451478980f2 0x366c14983230f12 0x2e7c03c88711ad6 0x2bd23c4cadb1132)) (q (w 0x1ac11c4adb907a 0x61c08a811b1386 0x1ecc12680930312 0x1e44388d6b0f12) (w 0x8e4176832280f3 0x46c0ad801b049a 0x1e40c48187022a 0x33a60ab8ce88f13))) (q (q (w 0x27c04980990035 0x1e467487891a3f 0x366e1f287c88f13 0x28526d1c3f71271) (w 0x71c1604dab823a 0x36be170800c9b5b 0x8bc6d8c2ef0645 0x36cc17c81869b67)) (q (w 0x19342814db580f2 0x20dc19f833d0a42 0x5346828d071afe 0x61c08d815b02be) (w 0x33a43c480a90312 0xc1c0db4d7f80f2 0x8dc19181a30526 0x36e61278d869b6f)))) (q (q (q (w 0x20bc6da87891b6e 0x35fc04c809f014a 0x35ba3c4c07919d2 0x28526bfc2fb0516) (w 0x36d608e8089011e 0x2fd26dbcacd0841 0x2854050803b19d6 0x30026ddc15b02be)) (q (w 0xb8416d84b30632 0x10cc32984209803 0xec6dec46508c6 0x1964674811b0312) (w 0x330c18c8a4a9b7f 0x83c6b7815b1b7e 0xb8416d8ce90646 0x1e43c48c01060e))) (q (q (w 0x19fc37e83cc9b83 0x217418c887a8dfb 0x292c18c89ea9b87 0x217c18c887c9497) (w 0x202c270890890bf 0xf9c4694d7b9af6 0x2afe55f88de9b8b 0x371e3e786030f95)) (q (w 0x372633f867d12c9 0x1e02525cdab1495 0x21b44358dcb89b6 0x1e26e6c7fd10de) (w 0x372c4444dbf9b7e 0xc643ff888b111a 0xa4c1734dcb9b9a 0x61408e852d1b82))))) (q (q (q (q (w 0x33a46df8a4b02b6 0xbea6e0c78900f2 0x37046bf4dcf8516 0x6140c3811d00ce) (w 0x33a46df8a4b02b6 0x7ea03cc0790f12 0xa2c0d882fb0cae 0x19fc33e8c529497)) (q (w 0x19fc5104c5388ee 0x21e418c885a9443 0x136c2028a209aff 0x222c446888908ee) (w 0x21aa6dfc7d90ffe 0x1f5c436886f18a6 0x19343298dbf0632 0x50c0af814d1b86))) (q (q (w 0x3cc6bf82e11496 0x292e03c852d1a5a 0x148c26d84671441 0x21bc0a1814d0ffa) (w 0x61c67182fa9b7f 0x83c1018dbf19c7 0x21ac2028bdd1856 0x19fc32686530646)) (q (w 0x217a42bc85701e6 0x50c51084731b7e 0x5343fe886f09b6 0x34b442b8d7e8ffb) (w 0x215e2968a4b00f2 0x215c6dfc6591b85 0x11cc291885e90af 0x136c2028a2108ce)))) (q (q (q (w 0x1934329888d1112 0x338c0a1814d0ffe 0x12cc10786591b86 0xc6443a87d90646) (w 0x3cc6bf8a4b10ae 0x215e03c852d1a5a 0x217e17d80d51add 0x220a387c70f187d)) (q (w 0xd5c37e4a4b8a52 0xe5c20284db1106 0x2214444888d0ac6 0x195c329864d0a6a) (w 0x1fc01c803b10ee 0x35fc42b8189154e 0x1ffc661887500f2 0xbc40af887b029a))) (q (q (w 0xb0c3298dca8dfb 0x11dc185830905fa 0x215c1838c011116 0x14b43ec86fd030a) (w 0x1bf66df80791afe 0x193443584050ff9 0xc643eb80fd0ca6 0x370c03c8d7f0a5a)) (q (w 0x37323fec6fd1716 0xc2c43684770ca6 0x215c17e8c0f0612 0x1e46bf82c3030a) (w 0x14b437e83190fae 0x196442e47fd8ffa 0x1bf637e83190ffa 0x1ff633f867d13c1))))))) (q (q (q (q (q (q (w 0x2f8a42bc3051a51 0x215c190485d86b2 0xfdc3d346fd8dfa 0xc8c176823490af) (w 0xbb61828320846b 0x1fc4491800d0a5a 0x2d6a4f0c24f048e 0x8f21c9c3990726)) (q (w 0xfa43f0439985f2 0x9344f087a707ae 0x62401f803d046a 0x1bf404f81871ace) (w 0x27861f387e0846b 0x34125c5c15b030d 0xc841238305036e 0x2f8e37e8b8b064a))) (q (q (w 0x347a600c52d151a 0x264052882f1b72 0x1bf42968c0f864a 0xbea600cc011422) (w 0x91c00b830504da 0xc1c00b426d845e 0x9b419283230526 0x2643ea87eb02ae)) (q (w 0x34a611a8c010dfa 0x1f526dcc157030d 0x34a411a8c011716 0x1ea11acd291b72) (w 0x30060b98177077e 0x6140908789181d 0x8d409186fd013e 0xf41cc4c0f830e)))) (q (q (q (w 0xf44c34d298312 0x36fe67f8912930f 0xf9c3dd4dc191aa 0x366c3dc4dcb91a2) (w 0x27c6948c0e9b37 0x2abc6cd4d298dfa 0x2f8a6e6cdc1155f 0x1bf40bf81210f12)) (q (w 0x303c69482350246 0x1c9c6148188846b 0x1bf4126824f0036 0x8d4607815b1a52) (w 0xc1c18287ae846b 0x56c3a483230f13 0x1bf46078d29046a 0xd142a08b94846b))) (q (q (w 0xc1400b81d30a7e 0x235a3a4c0190016 0x2f8e3e1892307d2 0x140a607cdb90469) (w 0x612614c3410686 0x35ec52e4d2981aa 0x3746614852094bb 0x9b23a4c749046d)) (q (w 0xc1c3a4824f17c6 0x33a4008801919c6 0x1bf460780a50126 0x36cc11a8157030a) (w 0x2df211ac6fd181e 0x72c11d46fd899a 0x1d445ac47499a46 0x194c29a855c96fb))))) (q (q (q (q (w 0xf411d4be38cae 0x193c2994c0f806e 0xe242c04ce38b42 0x190a6d9c63f0c82) (w 0x189421e83430b02 0x159c2ea45819b66 0x37562bc85da9ba7 0x1c526ebc7510b21)) (q (w 0xe5c25e4dd98d46 0x337e66f854a9bb7 0x2ee26eec63b1755 0x15ec1a64bb988ee) (w 0x11c4b9457b8b6e 0xb6c3044ddf8092 0x29041dc8bc89bc3 0x1a2c4a54de386ee))) (q (q (w 0xaea517ca2f1232 0x25dc3d04de585b6 0x11dc3ed49778a52 0x11dc3ec4de7914e) (w 0x8c41924de99116 0x37b610e85dc9bd7 0x346a6f7c1a31a61 0x1f9a6f8c90d08e2)) (q (w 0x245a6f9c47108ee 0x37ce6f987f508e6 0x37d647384830fc5 0x9ea577c11315dd) (w 0x17de14885f701ba 0x68a6fbcc990a39 0x23d26fcc15902ba 0x24fa6f9cdf31bea)))) (q (q (q (w 0x11cc4684df5872e 0xa4415d4dfb8fc2 0x37fe50a89b29bfb 0xe8e27483a30995) (w 0x380648884730fdd 0x380e3f984731229 0x38161238313063d 0x33e2703c067046d)) (q (w 0x381c11d4cf9813a 0x38265ae85229c0f 0x264c0ad81571bfd 0xe141eb4e0b823a) (w 0x34de1a08d369c1b 0x383e1a083ad07a9 0x1cda708c2e50641 0x247c6d78013002e))) (q (q (w 0x341c4174daf85c2 0x9542594e138346 0x12ce12984b29c2b 0x382270bc4ed0a41) (w 0x12445674e1989ee 0x143c58d88791c37 0x14244408875078a 0x40c08489ea9637)) (q (w 0x14d619a85349c3b 0x1de2067c447019d 0x115c5ea47798666 0x10d606d843497ab) (w 0x34aa2e3c5430b8d 0xb6466d4d2b823a 0x18ae198862a99b7 0x3872572c33315c9)))))) (q (q (q (q (q (w 0x27542844e1d8216 0x20ee00b883a93ab 0x2b1254fc683153d 0x142c61f4ac58d0a) (w 0x387e0848c1a987f 0x358a6d6c11f1b59 0x14345fd4d899b12 0x32761a28c9c97f7)) (q (w 0x34ba101c5090405 0x150c2bd4d2f9326 0x1dee1a3877a8af7 0x186a207c32b081d) (w 0x2c645461b8696 0x182e29e860a9917 0x16a21cdc3290735 0x2467c45a98a1a))) (q (q (w 0x36ce52b8db299f3 0x25ea5fac03717e9 0x24584497b8d12 0x2d263418b489613) (w 0x307a5dfc341177d 0x14e46414c1f8a76 0x31ce3438c729907 0x212a5f8c53b17e1)) (q (w 0xe46c845398a72 0x20ee0db883a9097 0x3132603c507180d 0x125c5474c4d8a16) (w 0x2a3e32c8dbc892f 0x2112206c6890819 0x142c1b448458a1a 0x98c02e8b648a17)))) (q (q (q (w 0x12e406180fb050a 0x30fc2f785e90976 0x30e33f8529080a 0x3ee03684c50759) (w 0x1a8261cc0371871 0x31fa350cc4d0c06 0x5246004c7f880a 0x3006008830d01d2)) (q (w 0x2f9a6c8c5290a99 0x155c0e94be78012 0x19f44d34dbd8082 0xc3c18f49a78cfe) (w 0xf9c3e74e2185aa 0xf9c4034e2391c6 0x84c0fe4e258f52 0xc7a713c2371c0e))) (q (q (w 0x12745dd4e2985aa 0x38b61a08a789c57 0x153a717c49d0a45 0x44c5a3454f86ae) (w 0x38ce2cf82389c63 0x2f7271ac3e70f89 0x2c0e84e3785aa 0x150c2ed4e3984f6)) (q (w 0xd5c49b4e3b8a82 0xa3415e4e3d91c6 0x39061ba84629c7f 0xafa713ce270bb9) (w 0x38b42c14e43806e 0x19fc33e8c7c9c5b 0x391616d832498fb 0x36ca723c1491591))))) (q (q (q (q (w 0x383c5204e498392 0x392e03783d49c1f 0x4c726c1b70345 0x394672482be9c9f) (w 0x14d260ac06b1829 0x1d6c2c24e538b3a 0xfa446c475b8aba 0xfa43e64e558f8a)) (q (w 0x238272cc8e11caf 0x29d42284e5b87ce 0x19fc33e83570ace 0x3976315852094eb) (w 0x397e49b85671295 0x2b12730c0930311 0x38dc1904e6389b6 0x399e2bc863e9ccb))) (q (q (w 0xd9a734c28d170d 0x71c0d143678142 0x4646824e6b9a62 0x28c53d4e6d8226) (w 0x18fc14882bc8147 0x24cc2b389469cdf 0x39ce00b8d049ce3 0x91c0db8d570026)) (q (w 0x4c00b86f29ceb 0xb5473bc2471aae 0x5c39a4e799236 0x39ee494800d0026) (w 0x39f612382d505b6 0x310a6b0cd610ac5 0x39b44fe8c438226 0x39fe68380a51cd6)))) (q (q (q (w 0x3c4d98d2b1435 0x23e461f88e69d03 0x180c47b4e83922a 0xe5c2ca4e8591e6) (w 0x17641e08bca9d0f 0x3a2e03c82bc9d13 0x1772746c2d50641 0x10dc2304e8f8b7a)) (q (w 0x3a4e2468bba9d23 0x3a5611d899507ad 0xaf26f0c2551bc1 0x10142f44e978222) (w 0x120c2708dc89d33 0x3a6e27b8ade9b93 0x24b274ec3010355 0x3a7e49489270c06))) (q (q (w 0x1cd44e086031aa9 0x3a7c0068013002e 0x1f2c1f488de9d43 0x3a961fa86ee9d47) (w 0x6a2753c3e911c5 0x14fc0068013002e 0x3aae133883a9d53 0x4c756c0170345)) (q (w 0x91c3044eaf836e 0x10de21b86249d63 0x2502312cea70f9d 0x2412753c9450c06) (w 0xc7a759c81909b6 0x29bc2ea4eb5845a 0x19f429485670bd6 0x3ade10281e694df)))))))))) (q (q (q (q (q (w 0x21e275cc6031115 0x14a45c74de99bd2 0x1b6636c86e89d77 0x8e2374c5670c61) (w 0x54417d4ebd84a2 0x19f42604ebf8612 0x19fc33e8b6c8983 0x286c1c18ad296db)) (q (w 0x25ca569c46108ca 0xf743784ec18c1e 0x30fa762c69b1d87 0xe47214ec788ee) (w 0x3b260e3823c9c87 0x2a7a39fc73f0a99 0x2ff633f84db17fa 0x9bc17d80d30579))) (q (q (w 0x2ff62028bfc9d97 0x177a537c5a514dd 0x38b42ef4ecd845a 0x3b3e08b82bc9c5b) (w 0x2a7a768c1c90575 0x81a5b9c68316e6 0x1c041e64c6598ca 0x33a43ed4ed3931a)) (q (w 0xf5404d87d51dab 0x2cfc248862b1546 0x1b3276bc7eb163a 0x17543ec876b0382) (w 0x159c2d28ac9048a 0x1f5c3f887d50f4e 0xe9c03f80a1012a 0xf5c6608ae3098a)))) (q (q (q (w 0x19743f587ed0db2 0x14043f7867f0d06 0x13163f1850f0fc2 0x1f52280c39115a9) (w 0xee404d8adf1816 0x1fac1b5898107ae 0x1b366a485090fbe 0x13a41a683651751)) (q (w 0x1fac3668b3f09ce 0x1fd21b2c5090fbe 0x12741c18389098a 0x139c1a683651a7a) (w 0x1fdc27487df0fd6 0x14221b2c50909d6 0x1f7c3f5836515ee 0xd9476b852286cb))) (q (q (w 0x2b7c69e43658a12 0x14243f58b1d09d2 0x1f8428787e30fbe 0x46c688436586ca) (w 0x4643ea44c5888e 0x29474a46cd8226 0x4c00b87d48ed7 0x2bde3f5800d0fd6)) (q (w 0x5c009800d0e6d 0x340d24b1d923e 0x344174b3f802e 0x2ea646b80170026) (w 0x344646c81c110ed 0x321a74ac2690575 0xc2c6c44ed78af2 0x3b6e1878ed98626))))) (q (q (q (w 0x150c2ec4edd8642 0x184c31f4edf8a82 0x3b8629488fe8c27 0x3b8e46a839711f1) (w 0x3622772c31910e1 0xb842de8ee78c9a 0xb847734ee99dba 0x227276ecedd1dd7)) (q (w 0xc6c2ed4eed8c9a 0x3bc671d87ae9ddf 0x237a779c1d31c0d 0x2dac76e4ef58106) (w 0x120c5a54b6b9dd2 0x22643ed8edd8d16 0x3b743f94ee98a12 0x3ba276ec509122a))) (q (w 0xb7c6c44ef79dca 0x3bde42988a71dee 0x3bdc77cc2d51b11 0x20dc26a88329def) (w 0x367c44b4efb8e62 0x5c00688369dfb 0x1f9c16f8eff8026 0x3c063df880d031a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,125356406571143),(9,125356406571147),(11,125356406571155),(13,657604719695413264),(16,95663820357678),(19,623994928519799479781247369386),(22,130868802688602808906743815),(26,13355909257),(60,14429921343),(81,113811198763143),(97,2268352339660451890939053325606752926706107787283351748633),(101,247614002861602096447494873094),(103,14630510679),(112,3122240455364105195389349438561857214248787978),(123,1121529912375042229),(125,1053963822531436699),(131,118211795427475),(135,824256600088977543),(184,123707340300424),(186,66498447057536491931697290),(192,84672462856331),(204,80273610948643),(205,10847144912192706764806),(209,873790146729820294),(210,873792345753075846),(211,873796743799586950),(212,124804368777350),(213,14905419600110310195234),(214,873793445264703622),(215,873797843311214726),(219,13087703212),(222,13208413748962376736809),(226,6937391252185562137352696987500616),(231,100067236438150),(232,126455515504774),(233,126456052375686),(236,7302553858654636807934968194465862),(243,247603725590029681966163705866),(251,837765199746654346),(252,1053944579064430763),(253,1053937981860438154),(254,1053944578930204810),(255,1053944579064422538),(257,1135039062526509102),(259,136904768684215),(262,517250467903347459517702984790224400875586),(282,12550848575),(289,13577348635934796931113),(305,1378131176279400466),(306,1378164161628233746),(310,68915671597550781978534031),(314,837769598330101906),(315,1089973376620331187),(316,1089971177462849682),(317,1089973376486105234),(318,1089973376620322962),(324,4237315833064303522959802078134545244209348674),(342,38689094494807957900247062),(366,1139513521605910652),(374,12550865077),(377,56524034363536096271450254),(411,7627077366491404415415201427030093),(412,14499591248083033849922),(425,14020520861914041778236),(431,1878064824006098994),(432,194621209362531),(434,121506236194840),(435,13893181575),(436,1022601038604063690028279857239),(441,963883583378350214),(442,1035941177416278150),(443,8486466158039662133442),(450,1049465171377447046),(451,136905372786864),(454,1049435480402305164),(455,8892371093803075444872),(457,2028466291749516073564784185065478),(458,13651153627726985224245),(460,842269348727054478),(461,262473514573395310948597170186),(465,8302021236950171861131),(469,981897982156300426),(470,1053962173263995018),(489,41376846315334957961761766466668077198),(518,114852565094406983399596124),(519,282280555275775397087943393298),(522,13872496542762679066649),(526,981902380739747986),(527,1089988771796639890),(528,1089990970819895442),(529,1089990970954113170),(535,129206508961931),(538,133055739748507),(539,1135041812513841332),(587,9187568539678377894089),(590,9187505493132019597506),(592,1612398074985767010),(596,9187505488733100589209),(599,1117015867454570648),(601,819754100107386934),(608,299616552599050415966396022834),(610,968357492902936600),(626,2515266406971510306941989988876316),(632,9335079445721964413122),(639,1135030266232520860),(640,13892968523),(644,1835103),(645,124829228345221518832894039),(661,194620672491619),(662,12416393279),(664,15705358563),(665,16242229475),(666,16242262243),(668,2454431560583041301546289728946210),(679,13208337187767973437478),(693,911199133549168778855748345964),(698,7627077366491404415415201427030088),(699,13282196226605859799080),(701,72846525446946367144100034),(703,136905372827849),(704,623997044361407791260415492276),(705,136355080093896),(706,136355549880520),(708,4650209049288385189583074884517069763633700946),(723,16711647415),(724,316947410474810426097557692478),(725,499769),(728,14610325769466728251436),(729,13429788193594314162220),(736,136128068501605072126751663333406916403206),(737,1135039063399415980),(738,1080994218401956012),(739,1135037413930541228),(740,1135039063399170220),(758,15975159617400802197542),(763,134704335896755),(772,102816686669997),(773,297140974714950986839901093940),(776,13724918087124272185396),(777,1139547611231748280),(781,9335174029561080512725),(783,1121515068766748853),(784,1135043461982863540),(785,1117027414004367540),(786,1135020365459718257),(787,1135043461982617780),(789,1026942225639629000),(826,136355885326525),(832,237503102304318),(839,14351864145614343323654),(840,14698127502),(841,14315123789751604543522),(842,282280554021248159845097685010),(843,14942159955973048975366),(844,14698373270),(845,15089887040847405711394),(846,1802335),(847,75264635363109006095352008),(848,2596457950851484363689409118781496),(849,3547439),(850,1058442130840731787),(851,2271889873848535090615370251567138),(853,3514649),(854,3547417),(857,3350817),(858,14647165183078376472610),(859,3187043),(860,3187015),(861,117659825176662),(862,3186983),(863,11745312907),(864,38689906390261073732845630),(865,118761685827767),(868,38689094494803009225408526),(870,824242304827080728),(871,3186995),(874,1914089222441615402),(875,41376927422658410936198717563786805270),(876,1035947225669820618),(877,113813011087505),(879,3547447),(881,3350845),(882,80273610948709),(883,14647165200672710262850),(884,113643749955257346237980728),(885,3285347),(886,3318087),(887,14942313105852063088706),(888,15052993570294320398402),(889,1035908187906162790),(890,127006881923177),(891,1089951383434608754),(892,1139513520330776700),(893,262466865186225991416331452422),(894,15100256345),(895,3481935),(896,3514703),(899,1094493471136735379),(900,1044962122311327951),(901,3383639),(903,21269980649851854681295169527417667606),(905,3514711),(909,3383643),(910,3416411),(912,3514715),(914,16980050077),(915,1080944184179867760),(919,3514721),(920,702641815480746012),(922,1116972981198831736),(923,1053922586415644778),(926,3383655),(927,35063091988392191935791142),(928,3449191),(929,1135039612953886923),(932,1040455770549117063),(935,3383659),(936,3416427),(938,3481963),(941,1117024664487215270),(942,13466573562360965169186),(943,4612122917624927993888),(947,3481969),(948,103915594293390),(949,1117020814585495727),(950,3383667),(951,55617118538808251510825103),(952,3449203),(953,3039575),(956,116009685147786),(957,123708951339206),(960,309521584070553927758970847288),(961,1040449725315760270),(964,1026924631440097455),(965,122408203798455938494070850),(966,2454458798286921186300601679102022),(968,927841585306451985),(969,316949223531480426020239458329),(972,38690090862203211029659704),(973,132506721845357),(974,1094493471136465043),(975,230906032537662),(976,233105055793214),(977,1139547609419415733),(978,623996742093032377857938645192),(982,623996742093032377857938653384),(983,1026919682899566764),(1002,684627416971264024),(1021,1013422079767593006),(1022,240188176162233725026115518486),(1039,8671005660219421860034),(1040,8634116677871190270156),(1042,12765709902292852490266),(1044,2535600817008984079946625629782072),(1046,837771247530205330),(1047,927821796849270862),(1048,7896048721899956518998),(1049,981864992377716826),(1051,1008886590141939808),(1052,1080987068086222902),(1053,125356406628524),(1054,15101173917),(1056,190773858123838),(1058,38689574245281106435366974),(1060,14056963983500848717912),(1061,4361238061868040971532107659731082),(1063,138550546104444),(1067,684626315781611544),(1070,2028466291749516073565333873770506),(1071,56826413423925238221193367),(1115,963870386151424146),(1190,118761685925959),(1191,11474154063415671603238),(1192,2941231),(1193,113813010866315),(1194,9150621011627119288416),(1195,9150621011629736509529),(1196,9150666047626010296409),(1197,3449209),(1198,309521583996834513706558095408),(1199,118761685901447),(1200,8412692696941886718105),(1201,13892796561),(1202,2596448045819348736855267885908000),(1203,13872496542763753201752),(1204,227057741840446),(1205,38386042693122816755359914631568482326),(1206,194072393007166),(1207,1697914241036337190),(1208,1080990364070625377),(1209,2028448957264014187371642338213922),(1210,3481959),(1211,316947410622438425180156444710),(1212,207266532540478),(1213,36574286196931022201487422),(1214,13892722715),(1215,13624262795),(1216,127008023109834),(1217,1053921485226066017),(1218,13892804747),(1219,8670811983991209574535),(1220,91277699689437103546294314),(1221,8855419025868775497821),(1222,235304079048766),(1223,13892788359),(1224,599232499111764944048062873734),(1225,118209782169742),(1226,136355079839911),(1227,113813212414091),(1228,1135043461982617785),(1229,109962371203209),(1230,837771247731761298),(1231,9335137988668561154249),(1232,16980386011),(1233,14315123807345938333762),(1234,15101141145),(1235,309517654397539365418002808861),(1236,16711950489),(1237,14429659278),(1238,14429667481),(1239,1080977172481187894),(1240,13892968602),(1241,963850593868234838),(1242,1013428123927216264),(1243,819733753772818478),(1244,125909182128248),(1245,3449143),(1246,2454456317570733495200563322945562),(1247,3121499),(1248,1134987379708313724),(1249,102264380407942),(1250,102265118744710),(1251,9298010295745849467036),(1252,1135009373028253852),(1253,1139536065151385753),(1254,1941677),(1255,1139534415615172698),(1256,102264245985359),(1257,131955221282960),(1258,1139528363737342043),(1259,1035947225669755014),(1260,3481903),(1261,8264798949191549976654),(1262,13893197963),(1263,125908712865887),(1264,927825092631789585),(1265,3383607),(1266,3449175),(1267,3088727),(1268,2596448045819238029366477877346326),(1269,819735405792378934),(1270,13872784779737511657576),(1271,316943783365179566349508534286),(1272,8929260079443331440723),(1273,12654745684133082873870),(1274,792729753295634571),(1275,12617900205),(1276,16979976365),(1277,3416445),(1278,113811198787734),(1279,117660429197398),(1280,13892796555),(1281,13893066891),(1282,8523422686684984516783),(1283,1135006074023149614),(1284,113811266068650),(1285,13651113095330943262802),(1286,11208409223),(1287,10336018579),(1288,12550611091),(1289,1139547611231617208),(1290,7932924192900087103622),(1291,102814740168794),(1292,102816082477195),(1293,14430003350),(1294,132503769120943),(1295,14698602643),(1296,227808473537925018619830550550),(1297,9335079445721628868802),(1298,127008023109774),(1299,104576326571191325424279578),(1300,1135004421198839854),(1301,1139536065151434946),(1302,9187528005075795230806),(1303,138555109933185),(1304,136355549806721),(1305,2941271),(1306,136904298651801),(1307,123708951339183),(1308,16174776493),(1309,16980517037),(1310,1135039057694302232),(1311,842269348726947979),(1312,1035945575462789254),(1313,8412728724089839616198),(1314,15503745190),(1315,132502896615590),(1316,13208413754460270542886),(1317,8486321992267675230262),(1318,121508115734677),(1319,8634085096041432768608),(1320,116560246309013),(1321,8855364977177434046561),(1322,134702658117778),(1323,16711983288),(1324,132505715417264),(1325,819741454247182390),(1326,1135030266030686301),(1327,309521584070648513799190675530),(1328,127007485706375),(1329,16174678121),(1330,113647919167122581708537912),(1331,1116994424628682904),(1332,118211392684167),(1333,1080983767000817754),(1334,1695939),(1335,20771641892938202267211529747220021296),(1336,14429692051),(1337,9298010295746184970396),(1338,2454451367623817491130021256298518),(1339,13893157003),(1340,1135037413930401964),(1341,113809588076679),(1342,3121529),(1343,14429569159),(1344,2028448957264014187361744988487686),(1345,2170465435547780508135207559380998),(1346,13873000952519625441336),(1347,102264178589712),(1348,102266796662930),(1349,3416435),(1350,102814606057614),(1351,968382784086392978),(1352,119306676412550),(1353,13614273655877214765116),(1354,16175136943),(1355,113810661818503),(1356,13651153631026661179442),(1357,1008926723457204320),(1358,1053944579265749130),(1359,14020088512500852293692),(1360,10335928343),(1361,13893189767),(1362,13208332681418425950255),(1363,13892763783),(1364,114852675792886373586575389),(1365,14020592919508079771708),(1366,129207314800782),(1367,131955220938849),(1368,316949224232528776009641082936),(1369,1400971),(1370,1117027414004408500),(1371,132506990731465),(1372,9150666050929376960608),(1373,13893034119),(1374,16175136817),(1375,9298248997517256466510),(1376,873797845257437327),(1377,977391631870337164),(1378,14020088508102268911676),(1379,11208343687),(1380,12282183827),(1381,1013428127551529110),(1382,15101239507),(1383,68917073748282960992862402),(1384,118211594215559),(1385,8412710711340798935190),(1386,13893189807),(1387,118761685573767),(1388,118211594494102),(1389,1026944424528593053),(1390,9150670557827942875336),(1391,8412728726839155589314),(1392,73148055835488931839885447),(1393,9298244509318241878237),(1394,1026942225236975816),(1395,5111783787408652626005325860470984),(1396,8412728729038447247554),(1397,118761685434515),(1398,12013715603),(1399,12282282131),(1400,113643749955257344492765209),(1401,930969599781064652067789275161),(1402,1026944424528675010),(1403,98967590469656),(1404,8043744266731232739423),(1405,8486326530506415587462),(1406,1035928531287302278),(1407,1507377),(1408,16711950551),(1409,125908712800351),(1410,1482928),(1411,131953543463056),(1412,900803498089742475),(1413,2028466290842674116885172300431366),(1414,1117012568180719711),(1415,8154442781860312883387),(1416,123709488259223),(1417,8043708237934213775455),(1418,1116996073896181912),(1419,9298280542513307254996),(1420,10335953035),(1421,8154438261760695328822),(1422,128654941454442),(1423,1117016417008984216),(1424,119861130412127),(1425,10403078286),(1426,1204366),(1427,125908444364895),(1428,7896134285344537362527),(1429,1507501),(1430,1080981564085100561),(1431,16711950537),(1432,1040450824827379878),(1433,68917073739273012220854367),(1434,1053959974374162527),(1435,1080981572138434655),(1436,15638208713),(1437,119861130248287),(1438,12349530259),(1439,8412589094906856038538),(1440,10537255051),(1441,977398780709625990),(1442,133056142303399),(1443,828762948898046099),(1444,37783396492988639521259576),(1445,38689205319407381657403424),(1446,38689094629935189986885658),(1447,1035943925054292115),(1448,4612122917624525439038),(1449,693282995252667918627511648273),(1450,8006855317920656318642),(1451,1121520016703504534),(1452,13356005721448725102666),(1453,2028466291749516060052333485178886),(1454,8412728726838417309849),(1455,129206845071506),(1456,900816692699078796),(1457,1040449725517127830),(1458,11326598117525976858630),(1459,13892763793),(1460,1013428126947156118),(1461,16980582641),(1462,106389936675052950703570969),(1463,228707009282110),(1464,316950432568012044583183843357),(1465,37783396492988639789695036),(1466,38690238436163497690366014),(1467,15101288653),(1468,12550865053),(1469,466993),(1470,15385147569556775780426),(1471,69521204589670402503540930),(1472,118211594469465),(1473,136904298954967),(1474,1080987069697146934),(1475,1035929081647349934),(1476,130307229155533),(1477,12550520971),(1478,15906644173),(1479,13208413754460270772294),(1480,1135043461982617789),(1481,13893189777),(1482,70126220951341723301773506),(1483,74962256293719262832951494),(1484,1121530463808970968),(1485,16174678189),(1486,581901340111435754874072531138),(1487,1843289),(1488,1843293),(1489,1974445),(1490,614085967264501865862003212471),(1491,1040450275608019079),(1492,113261778665550),(1493,136355549880537),(1494,1843413),(1495,1040450275608510671),(1496,136905372827879),(1497,1228827),(1498,1117020816129319062),(1499,1228939),(1500,316949224343168704206558650393),(1501,136905573990583),(1502,131957033582792),(1503,8486488679886425268418),(1504,120958829699220),(1505,76473708761179824573751496),(1506,221199),(1507,13892698251),(1508,1053962173465329862),(1509,1135039612953886924),(1510,1135040712935071945),(1511,16617114724944771795730637837180223498),(1512,120956816359563),(1513,11611119761),(1514,119861331779735),(1515,8117522241875204046988),(1516,1053937981860438159),(1517,38690090808160015501213752),(1518,98967724851246),(1519,132502963724459),(1520,127000640020519),(1521,1044962120163614886),(1522,12282183833),(1523,981886983818403975),(1524,133603012305043),(1525,76171514199766513923948765),(1526,9187564043226314367183),(1527,900817241850847366),(1528,2535600817311215543840439949131810),(1529,13893157009),(1530,7933045820878834753671),(1531,1441853),(1532,38690238436155800974508092),(1533,103367400792108542938767439),(1534,2535600816705940878209742134288410),(1535,1540153),(1536,815246101091344528),(1537,1089990971155439762),(1538,72543518999077242902093974),(1539,12618009843415447429145),(1540,132506923172013),(1541,1040450275608486035),(1542,824254399454986286),(1543,96768768532615),(1544,113809789435950),(1545,1040449725315375251),(1546,7158129430351393734795),(1547,16617195862012337906097615151594356742),(1548,74962256293719262833090758),(1549,10067517575),(1550,69518621698681120282239015),(1551,2535581007851665260734022372622370),(1552,131953744789648),(1553,1261591),(1554,221207),(1555,15200693644017212915800),(1556,1135028616763613340),(1557,16174768301),(1558,136903694680181),(1559,136903694131257),(1560,12617965721),(1561,1540145),(1562,4828247463051697865716831886419456869456289802),(1563,1080964527561056400),(1564,118211594018951),(1565,16174776465),(1566,13892722759),(1567,12618090910408166268950),(1568,819733754846912566),(1569,101167351947411),(1570,86321730314382),(1571,1121528813870399686),(1572,12765570287955625000983),(1573,118761685926041),(1574,12618090910408166268998),(1575,16174743697),(1576,995415928736440521),(1577,309521584070549423609587621913),(1578,93694961032856553415557145),(1579,113809521000494),(1580,114852675792886373922201692),(1581,8929206035155875692742),(1582,8929264583050610270409),(1583,1139547610225057986),(1584,16617195862012035563948715911860674566),(1585,1085497266998419606),(1586,76171514204269010885206196),(1587,16175136913),(1588,16174424169),(1589,1121523863249158325),(1590,8929061902373466046630),(1591,8634058130525741744329),(1592,13318999609771288756258),(1593,309520072249205630018011766801),(1594,15101255881),(1595,1135039612953878729),(1596,623997044361353740367232049351),(1597,72846340947973834312057026),(1598,309520072249178594676352221213),(1599,2332717292293872877564855278870554),(1600,136901815623856),(1601,2535600816102142132265419658395682),(1602,8412728729037172129949),(1603,1044962122311057582),(1604,8929061901822569136274),(1605,1089998115900416135),(1606,136905572950073),(1607,616566986015765833424005963970),(1608,75264524651118265860980930),(1609,9187505488733838868674),(1610,70126220951343373106135234),(1611,16711549081),(1612,76171514204269013838307544),(1613,623997044361412295409798979800),(1614,9298280542513911234761),(1615,76171514204260216671240372),(1616,136904768684185),(1617,1139547610493149365),(1618,842273746773524627),(1619,9187505493132153921730),(1620,1612416766616059942),(1621,7637771786870221488182),(1622,1135041812513849533),(1623,13651153631026661310546),(1624,100067437764751),(1625,1080983771161567322),(1626,1085463729074946190),(1627,981904030141407378),(1628,8486322025257252274310),(1629,120958493655094),(1630,8633913992245169733770),(1631,12550643854),(1632,13893157039),(1633,842273196279382070),(1634,12617949337),(1635,12147990681),(1636,12349513885),(1637,896299898462388364),(1638,103916063924278),(1639,15532703509397612847192),(1640,972895727079514247),(1641,118761685434503),(1642,103916399673398),(1643,74962293182703810289180872),(1644,37782510954696409776373792),(1645,101716369547318),(1646,16175169711),(1647,35063091988392191936053318),(1648,7969961822627082592394),(1649,1062978720112394410),(1650,132506990272685),(1651,15975159617400802197518),(1652,14429937811),(1653,73148055835491134084399250),(1654,8265109701964690702432),(1655,873796744135131270),(1656,579425458483194356599268393094),(1657,579425458483194356600140841094),(1658,8043712763525281833106),(1659,8633913992245169840270),(1660,968387731553378443),(1661,8486470663288824971407),(1662,8486470663288824971398),(1663,1008885488952279119),(1664,136905372786863),(1665,1040432681274695830),(1666,7158124910807975280774),(1667,13893132463),(1668,981902926401323098),(1669,8523413684433464967302),(1670,977399330532548753),(1671,1139547610224803935),(1672,8486430115490425069607),(1673,1040455773166624934),(1674,14698004619),(1675,837748703111815215),(1676,69823804979453883109982342),(1677,15369437304),(1678,125908511481958),(1679,96217066496016),(1680,599232499111764944048062873743),(1681,127008760782983),(1682,8264798949191550115857),(1683,8855446041971129401478),(1684,12013748371),(1685,100615448510550),(1686,963870386017198219),(1687,824243403734728790),(1688,873799495061913738),(1689,13909421561056567590972),(1690,8486511180284925698087),(1691,9298244509316563935374),(1692,1121528813870399654),(1693,8043744287073070301279),(1694,1769567),(1695,1228815),(1696,8855486618351999434918),(1697,1008919575893254240),(1698,9298249004114326233178),(1699,12550643862),(1700,15503843463),(1701,626467483757213892971438072002),(1702,1080990369440186470),(1703,129207247749215),(1704,871548477895258300936769241117),(1705,1089968428347703312),(1706,1089970077414080626),(1707,1026919682966675591),(1708,68915929865480813361356946),(1709,70729134154481968390389898),(1710,102264245854287),(1711,113262181089377),(1712,8523413693231168536710),(1713,102266662387858),(1714,11745280135),(1715,11745304711),(1716,14698094739),(1717,102266258841655),(1718,131953878229009),(1719,56826413423925238221193362),(1720,25577393810342749760629556947743772732714110763015),(1721,282281160255261575416230772770),(1722,131953878376465),(1723,96217603424391),(1724,1080949682140356636),(1725,1135026963334570077),(1726,131956429242512),(1727,963870387493060671),(1728,123155705282656),(1729,7600716163088030679137),(1730,131953878761569),(1731,8855094756801476419601),(1732,12483723436),(1733,98967590494355),(1734,601703846640862854327546560650),(1735,14429905038),(1736,13208386729564038815782),(1737,9150287705671201398812),(1738,837755302799220769),(1739,9150566928848098377817),(1740,851282596235288722),(1741,1080977169931051024),(1742,102266326630543),(1743,1008908581582119003),(1744,11745468582),(1745,1080992560543703057),(1746,102266796621887),(1747,1035927981665935530),(1748,1139536065151557826),(1749,968374534997622918),(1750,968374537145409671),(1751,1121524962492252266),(1752,12550799531),(1753,1121530463741853880),(1754,968374534997680271),(1755,1089994819513245842),(1756,12550561934),(1757,599227965676834866890716364943),(1758,128106460790951),(1759,1080987065535692879),(1760,1080987069696835680),(1761,981884786002575423),(1762,981897974974726161),(1763,9298248963432396005392),(1764,2535600817008393585952042715947033),(1765,963883579619418198),(1766,131956429406352),(1767,6936818046562083356826),(1768,1135030815786868892),(1769,111225898316026438285582384),(1770,1121528814205984944),(1771,1878060425422848042),(1772,2810159),(1773,104576031423286146071388186),(1774,131957033476281),(1775,16617053857904990317674203731435069449),(1776,1121528810917257389),(1777,4746653366473757432138642799214726),(1778,136901480038566),(1779,1116994972370542679),(1780,9150548930945954291766),(1781,101166815174799),(1782,132503836164269),(1783,7158165463545855164550),(1784,1031447472318914647),(1785,1117015867252736089),(1786,9298212923638247186507),(1787,76171514204269013838340312),(1788,986394982230483078),(1789,7896134288640320413774),(1790,1103483076057931942),(1791,6752183951195412414550),(1792,8634085116382599127127),(1793,8929233021562488823895),(1794,139100570378413),(1795,96768768655499),(1796,1026944423790395545),(1797,7932942225440269975638),(1798,8597218683924583137414),(1799,4746653365566915461945481910894726),(1800,16711647385),(1801,6457112607209724887118),(1802,1085467577835462710),(1803,15101288605),(1804,8412728729036769173657),(1805,68917073748282960992985282),(1806,84122774093878),(1807,10268844167),(1808,139100503318704),(1809,1135020365459718241),(1810,927827294809759772),(1811,8892384588107202551974),(1812,103366375415984),(1813,75264635309063060177043639),(1814,623996742093045890855978008748),(1815,1121521666641985730),(1816,101167352160403),(1817,1058457524674879630),(1818,1035907085978312783),(1819,833266548055834670),(1820,73148498426727470214791335),(1821,16175112368),(1822,9298194954321929101383),(1823,851281496925184150),(1824,69521204589668203077222534),(1825,101167351849095),(1826,16711606448),(1827,12282208403),(1828,75264635363083714307678375),(1829,113810930253963),(1830,6641602577490366251142),(1831,8412526040113690591366),(1832,75264635363083714307678358),(1833,16242204843),(1834,1035941173657477222),(1835,1116971880479072335),(1836,1117005966950203505),(1837,1117005965339402257),(1838,1026944424662884552),(1839,9298276032309361516649),(1840,11745280145),(1841,114852565058373786857340957),(1842,846777346937946158),(1843,1121530463808970936),(1844,8486353555403318927534),(1845,7158165463547801387146),(1846,7158160955548516860042),(1847,9187523484988258820246),(1848,9150675058121249792105),(1849,564559297458000805906732892294),(1850,1026919682966675598),(1851,8486529193589360418918),(1852,8486335540454650929254),(1853,136351522848888),(1854,833266548257185912),(1855,932346290217803914),(1856,878302542450212950),(1857,846824135148410040490903928854),(1858,9298249001915302977622),(1859,13355924648408021327914),(1860,1135039612953886861),(1861,968374537145204799),(1862,12617965749),(1863,139104395591853),(1864,1103500670391722134),(1865,1121530462063993015),(1866,828762948898177171),(1867,968375087236792473),(1868,13651113095330339184727),(1869,68917073748281861346967709),(1870,1000293334364073782189368819741),(1871,1135043461781430389),(1872,9298276038910189863029),(1873,1089984369185931377),(1874,122407908650548009623896081),(1875,9298249016208954138736),(1876,15235186860),(1877,1026923531660058796),(1878,68915929865476964399267974),(1879,1026919682631065734),(1880,102816686661805),(1881,8929206002164486258781),(1882,846777896760860839),(1883,247606445894493750965576155146),(1884,9150404784419448447030),(1885,108203325485551235583762502),(1886,1085463728873414798),(1887,842270998262947987),(1888,170161290407195015609613930756355599433762),(1889,123314603015258981706301506),(1890,18777373889420107413318357340679110690),(1891,103367622207080622914215958),(1892,824254950485901447),(1893,6936818046012461760659),(1894,1085495065290563751),(1895,968375087236792467),(1896,1040432681274720431),(1897,38689094571379048176926734),(1898,118207701737496),(1899,9187564043226314096814),(1900,16980091060),(1901,2072765),(1902,599230684468377668925912498208),(1903,1974501),(1904,8486484121854260568154),(1905,8265123242997524987979),(1906,102266795712559),(1907,16980017324),(1908,67706708771828323725066272),(1909,139104932536492),(1910,2072805),(1911,1085497268139172025),(1912,1085466478055383212),(1913,8486322025807343607942),(1914,8929151935873978343439),(1915,614085966194469092603820998688),(1916,102266998022316),(1917,67707889381477186628796509),(1918,1008926175781945437),(1919,1026943872423788640),(1920,564568364586101836767797444641)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c0e39881910035 0x3c160098017001a 0x3c1e0c8818f0f4d 0x3c0478282df1002) (w 0x1ea77bcefd1dee 0x5de0be817700c6 0x3bdc0bb82951b11 0x150c12b824f0a42)) (q (w 0x17642de85bb0bbe 0x16ee325864d16d6 0x16f618d86710bb5 0x3bfa77bc0130035) (w 0x343794eff921a 0x3c0648d8013002e 0x16f42dd866f0bb1 0xc8433885d88b77))) (q (q (w 0xc3c19045bb8b76 0x19c600b8d548b7b 0x2a022f6c5ed0d01 0x253c1554f09876a) (w 0x3c2e21e8998929f 0x253a786c0370309 0x150431e494f8382 0x934191463d8a8a)) (q (w 0x3c4611a88929e1f 0x18c2789c2530645 0x1374377497992f2 0x61c0a589b29e2b) (w 0x137e26f8f149e2f 0x35ce301860f1ae5 0x89411380230335 0x66e74286308047)))) (q (q (q (w 0x26ca78ac14d12c5 0x18b4333415182a2 0x198c2ea462d8baa 0x52450746638c62) (w 0x2460488a609e33 0x164278dc093030d 0x27411c4f1d8eaa 0x3c866918d609e3f)) (q (w 0xc2456284e11011 0x52c58c4f2385fa 0x1de61d387789e4b 0x26ca793c18f134d) (w 0x129c3204f29813e 0x16c635a85b09e57 0x2092796c83d1c11 0x10466045018a02))) (q (q (w 0x3112797c23d1972 0xc4435d4c458206 0x3cce66383231e63 0x332458f829502ed) (w 0x331c12386ba9e6b 0xc347984f339e66 0x3cde5d08ac49e63 0x3ce630b82e10c81)) (q (w 0x2d2a79dc03d1979 0x3545764f3d9be6 0x2a4279fc28d04ea 0xa6409e81390066) (w 0x13e429040338526 0x3d0e21f817c9e83 0xd327a2c2e10641 0x3d1e2ee8a59077a))))) (q (q (q (q (w 0x2a121c6c38d0bc1 0x95c3dd4a8592b6 0x3d2e63b834c9e93 0x1aea7a6c5a50ba9) (w 0xa143344f4f9e8a 0x3d4e26986689ea3 0x5245908aa71365 0x6140c48065029e)) (q (w 0x14842748e2e9eab 0x148427b8e2e9eaf 0x3d6e5d08a9e9eb3 0x3d760c38b2502c1) (w 0x6ac29586070bd5 0x8fc11446078e72 0x3d1e21d8f469ebf 0x3caa7b0c25511e1))) (q (q (w 0x18e428f4f6385ca 0xce438c84868c73 0x177c2df8c90890f 0x303c67745bf8bba) (w 0x72468182bb1c0e 0x36cc14885808e33 0x3d9629485ee9923 0x184c7b3c3891779)) (q (w 0xe2432046139426 0x284e651861d177a 0xaea3aec75d0b65 0x2d27b4c28d0526) (w 0xcc15c412f825e 0x93c5c34033851a 0x396a15cc2db0af2 0x101454c4e5b88e2)))) (q (q (q (w 0x3db63af887a9ed7 0x241a5b2cb6504c9 0xe6a7b7c94b09a6 0xf9c5d4439b80ba) (w 0x3dce1fb89449ee3 0x114a72dce5b0a35 0x2d927bac3270656 0x2502063c19f018e)) (q (w 0xf9449c4b6587ca 0x2a927bcc8db1eef 0x8546ea4f7b86ae 0x11c43e64dd5843a) (w 0x388a72dce5b0a36 0x396c7bece2509c2 0x237c1f387ca9cb7 0x3e0634289129eff))) (q (q (w 0x3e0e28d84d31b89 0x8e25fcc4d317f1 0x3e160f482498492 0x3e1e00781cf1489) (w 0x2cfa7b6cf6d1119 0x313259fc1b70026 0xd5c4bb4f89869e 0x249c3384f8b8382)) (q (w 0x360e6c188368ce3 0x3e364a284d31205 0x3e3e3e784d30f79 0x12f425c80c90d1d) (w 0x21604380850792 0x21e19a832f0ab5 0x5427c8ceab170d 0xf14557415182aa)))))) (q (q (q (q (q (w 0x4ce09980bc82ab 0x3bde00680171ded 0xe6a7c9c04f0281 0x2d9446f439b8762) (w 0x3e5e1f288a29f2b 0x15422a7c1c10a9d 0x643794f9986ae 0x169446e4f9b802a)) (q (w 0xa6c3204f9d91b6 0x3400b87309f3f 0x3e5c4494fa18026 0x6060a581809f2f) (w 0x4c00680170e4d 0x248446089729f47 0x6ec35348439086 0x25ce0a587368d4f))) (q (q (w 0x3e9649f84d31201 0x342a7d3c3e5105d 0x185c31f4fa9869e 0x3eb610e85da9f57) (w 0x36427d7c20f167d 0x2dac49e4fb18382 0x229a7d9c93f1272 0x3ed644f88a30dd2)) (q (w 0x38927dbc5670a9d 0x2512712ce2316e2 0x33127dcc68d0d0e 0x6c412c4fbb861e) (w 0x345e68b88a29f7b 0x1f3a7dfc2351b49 0xc1c7894fc187d2 0x3f1612a831e9f87)))) (q (q (q (w 0xc8412982d51cf5 0x344194fc78646 0x3e8a7e4c0170026 0x120c4704fa39246) (w 0x23f47e44fcb8fc2 0x3f3624188a69f93 0xf9c3e684830f4d 0x1eea7e5c51b1f96)) (q (w 0x3bda7e7c7e30326 0x64c3d44ef78f86 0x3e823e8cf070fa2 0x3c4a783caf7031e) (w 0x120c4a54fd18626 0x3f343ed4fd38fee 0x3f56270881a9f9b 0x3f5e28d84d31c45))) (q (q (w 0x3e367c783f71f19 0x3f667e584d31fa5 0x3f6e3fb847311ed 0x3f7612982571f45) (w 0x3f5a7eacfd51295 0x297479e4fd79fb2 0x3f6623987ec9e7b 0x3f7e3f0818f100d)) (q (w 0x205a7f0cb490ce1 0xf947f1c7f1031e 0x63c4084fe59fbe 0x31b2783cf0715ee) (w 0x110c0774fe79ed2 0x20ea077c17302f2 0x94c18e41799a36 0xc441868fc89fd3))))) (q (q (q (q (w 0x3fb61fb8f8e9fd7 0xafc232804119f9 0x24246cb8f829fdf 0x365e7e58fd71f1e) (w 0x17cc2fd8b551775 0x18fc2aa85fe8be7 0x117431b855a96ab 0x11642ab82069f07)) (q (w 0x37945aa85f11f06 0x158a2f8c5f3057a 0x119215bc2b708b2 0xadc15f8f838aae) (w 0x17e42fa8bbb0c7e 0xc7a15bc5f30be2 0x17fa2f8c2551f5a 0x3e3428d45f3887a))) (q (q (w 0xc841868e4e8bf3 0x30642314e4f9656 0xd41c584629f1b 0xd1c25a4f8f80a2) (w 0x213c7f08e7a9faf 0xb6c7378c649fc3 0x37fc1d389809cdf 0x34845344ff1839a)) (q (w 0x9a444a8ff103a2 0x1a42d04269843e 0x16e42ed85550166 0x38ec009807303de) (w 0x302400b407384ae 0x7347c780730346 0x95c71d8a1b05aa 0x25145a4894080e7)))) (q (q (q (w 0x237c5a488e28167 0xdac68e8f8c83df 0x31743bc898094d3 0x347460c8b97175e) (w 0x1de63ad854706d6 0x2e5e64481cd1bfd 0x2642534c54714d1 0x2a5e6448d21152e)) (q (w 0xb6c52b8de11f21 0x37867af831e9813 0x156a0f7c1ef11c1 0x2cc4a14f5f8a82) (w 0x7be0f783e50167 0x2ef41a18389193d 0xb6c5c3826718ca 0x1f246e38966993f))) (q (q (w 0x118a7c6c7cd12e2 0xc4c7e24f8f86d6 0x6dc0068eac9f23 0xe0c25a4ead8026) (w 0x10827e2c46108ca 0x17de06e85f71d26 0x188a05bc063016d 0xada311cab51d22)) (q (w 0x68c6f242b785b6 0x20ec0068ab5802e 0x331c1888013036e 0xfc22c8b429d23) (w 0x3fc610c82589d27 0x3fce40d8b731031 0x31947fac29b0b4d 0xc827fbc5791cce))))))) (q (q (q (q (q (q (w 0x2d1a748ca571d22 0x15e41034105820a 0x4f421c8a50968f 0x10e60888e9708c2) (w 0x31b22c0ca570b01 0x236a528cb871c72 0x16945ba4e3987ca 0x1ca472d8dca9ff3)) (q (w 0x20447d04dcb92d2 0x3fa61838fe89ff7 0xc8418283071f41 0x3622408cb791022) (w 0x33241908fa18622 0x31dc30a84ac9ffb 0x193c5a38e67056e 0x20ec1a58fc4856f))) (q (q (w 0x47415e826b0bf6 0x20ee2888f3c8c2b 0xafc2f885fb1f05 0x17c608e8615057a) (w 0x19447fe87d11075 0x185628882b70be2 0x36666648d990641 0x165409280451505)) (q (w 0x17fc222852701be 0xf641a683910c32 0x101c1a7809b132e 0x2d4c2288def07f6) (w 0xaf407981190ffa 0x1ab45f4827f04d6 0x1ca43a7870b0e66 0xc7a06fc19316da)))) (q (q (q (w 0x358c092c2551bda 0x357c5e680df0c33 0x229c2698d9909fe 0x1ecc4508897112a) (w 0x226c44788911152 0x12bc30a889d0fb6 0x194415b85f11be6 0x37e3278be90a22)) (q (w 0x2472181611a5d 0x2e1c1358618856f 0x37e10f8be901be 0x37c43e181930e1d) (w 0x4746f78f310026 0x6dc42784d301e6 0x3fac15e8d5515ee 0x3324190827b0622))) (q (q (w 0x311a2f8c5111c8e 0x12b41c18ab70b2e 0x399c737843d023a 0x3cf230acb470af2) (w 0x186628886150caa 0x118c21980dd16bd 0x3f2a399c36b16c6 0x47415e873312da)) (q (w 0x17c452e87d10c32 0x37c30a86551916 0x1d3419b46198a22 0xc04332869b0b62) (w 0x27ec4ad82d1059e 0x1cac3968dc918fa 0x229c7e68b6d0c06 0x226c4548801114a))))) (q (q (q (q (w 0x185430c87db104e 0x19542f887d114ba 0x151c2e585110b0e 0x366219bc0df1916) (w 0x116425645b19c8e 0x311c63b8e6f087a 0x14d45a385791cce 0xcc41d38dee8be3)) (q (w 0x26c1978dee874f 0xe9e1d383d507a2 0x8fc1ce8e3b0699 0x37411484450996) (w 0x18840dc807f01a2 0x38c4698818b057a 0x6400881590226 0x1a8c1c784cd074e))) (q (q (w 0x12bc3408dcb1696 0x1f44645804d1be6 0xcdc2f8865b0b62 0x3782026c51101be) (w 0x9ea068c6a3051a 0x111c5b182690832 0x9ec068868081bb 0x1fc06e80a70022)) (q (w 0x286c0dc8df90316 0x13408e82bd057e 0xcdc32d8c8b043e 0xfcc2ba404d81be) (w 0xc044ad869b0e9a 0x31f439682d1059e 0x13843018b6d1b92 0x200445288a71f9a)))) (q (q (q (w 0x209c44d88a90f66 0x1f442f8804d0fb6 0x14442a383370b62 0x3fba026c0df0b96) (w 0x34608e85f7152e 0x22541f383691125 0x3443d988a5112e 0x2eec233851b0e52)) (q (w 0x332452a87d114ba 0x87c5288b871c62 0x195402680df0a22 0x3766648a5081a3) (w 0x29440e88e31056d 0x9a608e82bf088e 0x229c44a876d1ed5 0x1ca445488a5112e))) (q (q (w 0x96c1348df30a36 0x3743e88b8714ba 0x144410f865501a2 0xe9a068c04d01be) (w 0x196c6af8a970232 0x37610f8a511c62 0x3f2c7e984e11b25 0x25a439487d11c4a)) (q (w 0x34406f80dc84d3 0x11cc478404d809a 0x3dcc3e740d18fe2 0x37e70088ee81bb) (w 0x308215bc14b1401 0x2252026c21f009a 0x35e2167c7db08e6 0x37606e82d196e2)))))) (q (q (q (q (q (w 0x308219bcab303ed 0x390c6f74369843e 0xe3e0c281890296 0xe9e723811d1436) (w 0x2fa41c781191bdd 0x111666481b6871f 0xe3e5958f25071e 0x2d54219857d0959)) (q (w 0x17c613580f70c7e 0x3f7c04a8cf5030d 0x17de41d8fe307ca 0x200445085a51e4d) (w 0x17dc3ed88a91146 0x4742f88df30ca2 0xa6c5c382bd0c9e 0x95c18b826b1ed2))) (q (q (w 0xc8419282fd04a6 0xe3c5f48511043e 0x22468a438f809a 0x37bc0e68d308be3) (w 0x1866044897e8c2b 0x2d2a310c1191835 0x2cac22247339fca 0x391c3108f251bde)) (q (w 0x1d36301897a888b 0x9a222c4450099 0x37bc2e485f10c32 0x1554256833f068e) (w 0x190431f811d0afa 0x3da414d8e3f170e 0x95c18b8337051a 0x18842d3832504a6)))) (q (q (q (w 0x3fcc40e4027967a 0x37cc3ed8b4b031e 0x225a41dc51114ba 0x229c44a880117fa) (w 0x50c41d88a9114a 0x270c04485f1030e 0x94c18b8e3f023a 0x1884190832505fa)) (q (w 0xe3c2228027167a 0x9e10f8511009a 0x4fa026cdb51b1d 0x3a444e3438f809e) (w 0xe3c25585a7192e 0x9ac50a833b067e 0x2fa415e8e431bde 0x42c0c2818900ca))) (q (q (w 0xcfc255813c871f 0xe9c13d828f0676 0x19415e8e431bde 0x391c08581850312) (w 0xcc4e3427b9d22 0xe3c13d8321064a 0x2cf44e1427b8216 0x387c0c2818900ca)) (q (w 0x1444013810b04f6 0x9ee72389c2804f 0xc440098e3b155d 0x26c03080ef0636) (w 0xb6416a814b030e 0x2a9c6af438f9c8e 0x9c1c7827b0232 0x3f142ac85f284f7))))) (q (q (q (q (w 0x3ba4453438f88ca 0x11162fe855e874f 0x12ae12a8fad0645 0x229c31a85651b12) (w 0x37cc28d872d12b6 0x29a2f9c51114ba 0x1940b08c130016 0x17cc08e81850312)) (q (w 0xb54161821f0ca2 0xb6413d87d105b6 0x28522fecd85004e 0x20ee03280a71826) (w 0x17ce3e886510be5 0x5824b6c00b15f9 0x6140c4897f80ca 0xb0c2f9811d0ca2))) (q (q (w 0x9ec16d82d905aa 0x87c01385fd12da 0x105e20b8c3884f7 0x362213dc27b1b09) (w 0x37b453945f397a6 0xb5412b8c3b0be6 0x265e13d85fd804e 0x6a45e98e4d0eb5)) (q (w 0xb6c16a8e471e4a 0x5645644a978c42 0xad40d4875a956f 0xf945434b478226) (w 0x2a45a381891146 0xb6c4cb827b0c42 0xbf44d34a87804e 0x2284789818f0b4a)))) (q (q (q (w 0x1f6c45488a31002 0xad42fb875b1d52 0x2a1c00880890312 0xb6416a85111be6) (w 0x193c13d8a970ca2 0x17de01382db132e 0x106c383838f15dd 0x17dc08e804d04e6)) (q (w 0x9c16d82d90a22 0x94c6c4438f84f6 0x2240c380630172 0x18841c7896d1386) (w 0x9c16a821f04f6 0x1df45328fd484f7 0x37221c7c9691696 0x229445388010c06))) (q (q (w 0x28e22fbc7db1152 0xb546c489978622 0x3f8412a838e934f 0x17dc16a85111be6) (w 0xb6416d827b0fa2 0x6221c7c0270586 0x28e608e81851076 0xe3e01389a7071d)) (q (w 0x87c13d8c8b1472 0x1847d080ee934f 0x391c4e1814b030e 0x1f442fb80dc94cb) (w 0x28e46f989a714ca 0xb0c288821f1916 0x9c16d82d905aa 0x34840c440dd84f6)))))))) (q (q (q (q (q (q (q (w 0x36124d3c11d12da 0x87c06e89a7071e 0x36542fb40dd84f6 0x17de79289c2871f) (w 0x29922fec5fd01b9 0x2543994a878c42 0x2b240ac818914ba 0x17f4543838f0226)) (q (w 0x37cc16182d501ba 0x9c16d82d90a22 0x94c7f04a9784f6 0x2240c380630172) (w 0x18846f98a971386 0xb5406e8a87071e 0xb6416d827b0a22 0x7ba54bc0270586))) (q (q (w 0x36c609846108ce 0x4740268185134e 0x17f4543838f152e 0xb6416d827b01ba) (w 0x87c01382c305aa 0x34ac3878832804f 0x37608980f30dee 0x62a0f7cef50f95)) (q (w 0x73469182c105ee 0x3ee1dc80fa84f7 0x13121c7c11d1d15 0x42c36644c5821a) (w 0x1b3600a8e808bfb 0x382a543c91b1ced 0xcf45df4a97888e 0x207e19e881e968f)))) (q (q (q (w 0x2aa25a9c1b11801 0x1a246e94aa98d0e 0x79e0ce81e696ab 0x37225afc19d1d6d) (w 0x6846b94b6d831e 0xce1498032977f 0x1d724f7c31913dd 0x6cc2df453b8a76)) (q (w 0x1d763438bf88b7f 0x3e2a387c5050e1d 0xb6c6324bcd8a1e 0x2fe62868ed297d3) (w 0x396a5feca571921 0x143404245078a0e 0x1b3600c86cc810b 0x376a600c6871ea5))) (q (q (w 0x14f45df4c138a1a 0x1a8634186a0977f 0x1d72623ce3b1e8d 0xc645e645058a0a) (w 0xb6c7fb8c088ebb 0x9ec0ad8a14979b 0x9ee08e8ce9030a 0x31f2604c3bd0bc1)) (q (w 0x31cc4b487c31e0a 0x138454f84710f1e 0x39ec7508ffb0d76 0xc1412b884f0ce2) (w 0xc8419282fd0612 0x3c1c6a84c659856 0x69417d4c739ff6 0x3bc01b82b300c2))))) (q (q (q (q (w 0xc247238187030a 0x1e1c3978c73029a 0x39ec7508df30c66 0xb5466d81b7109e) (w 0x2f3414f8c650586 0x30ac10f85110ca6 0x36ec0c442b3804e 0x4743c3cce9030a)) (q (w 0xace01386530566 0x3a847fd85a51551 0x2aa658e8fa3109e 0x69a5e6c3f71f19) (w 0x256c5e64c658136 0x3a9c5784bcd8e5a 0x31ce3f8894311e2 0x37263ec2b306d1))) (q (q (w 0x614044810b1be6 0x3763108511030e 0x169430189bd16e9 0x1c9c4d989c10dee) (w 0x55c50b87350e6e 0x188406e814302b6 0x17f40c787309923 0x61c0c28ac90112)) (q (w 0x297406e45fd8c42 0xc8417883090bfa 0x185206ec5110cb2 0xc1464f81b70026) (w 0x37452b85a7167a 0x9c10f8c7d1fd2 0x26f416840dd8566 0x1cd44d989c10dee)))) (q (q (q (w 0x55c0ad8143142e 0x56c39a89b308e2 0x194c06e42d182ae 0xb440c240dd804e) (w 0x2f343ad82b5039a 0x17e4396895b18e6 0x37cc16187d114ba 0x962168c5350a22)) (q (w 0x391c0778323042e 0xb6416a814d0612 0xacc10f82d10bf3 0x196406e82d905b6) (w 0x63c3ea42d1804e 0x17f40ad81570e62 0x19642888a5d1922 0x2bc19145fd8c42))) (q (q (w 0x391c0c3872d81de 0xb442fe814d0612 0xb6c16a82b3004e 0x9c32b80dd05b2) (w 0x33aa06ec0270ca6 0x9a159cc390076 0x194c06e811d0f0e 0x13543d44027804e)) (q (w 0x84c59f40dd8f7a 0x17f6326802685a3 0xc84189830f1b12 0x42c6024787804e) (w 0x26f619284671be6 0x2f366c28fd11b11 0x30163d981930fb5 0x9c3c382d51799)))))) (q (q (q (q (q (w 0xc3c6c447878bfa 0x1e1c77c83211f22 0x1e1c51d80270bfa 0x3ef47144027804e) (w 0x83c0fd45fd861e 0x37cc16c89bc8f0f 0x16f616a85bc937b 0x19459e8e431429)) (q (w 0x2f3608e81850312 0x1e3a639c5a51221 0x23e452e840d0a16 0x195c4888d430cb2) (w 0x1622285c9171232 0x15322c4c71d1516 0x88629485910442 0x25a263ec5651e99))) (q (q (w 0x1d8439e874f0442 0x3602110c5a516aa 0x3a0c0798185154e 0x1df41ab870b11aa) (w 0x23e420289670f1a 0x19644de891511ce 0x180c44c8913122e 0x1e3648b89151232)) (q (w 0x142c18485f90641 0x142e0138913043e 0x142a4decb3d0c29 0x142e01388e71be6) (w 0xb640c2815b1379 0x2454459850b0216 0x9c10f878d121e 0x1e361618c208a17)))) (q (q (q (w 0x142e013850b1131 0x61c5648089106d 0x32463108d810c42 0x30ac77f82d505d9) (w 0x9c648850b1132 0x32462b382208a17 0x327e2918bad0961 0x30842fc8ceb9ba2)) (q (w 0x142c10f8c370cb2 0x33aa68ac65b19eb 0x2aec0d64d21986e 0x52c2d083310756) (w 0x3fc410b820f01de 0x391c7d0832304b2 0x30dc58f8d151a42 0x87c2998cf50a16))) (q (q (w 0x22821d5c36905aa 0x345c454889f1922 0x225255dc8a3114e 0x2dcc3c08c919bce) (w 0xeac32a8aba8f03 0xeae67a88a519ea 0x2aee0c282b50eb5 0x2aec68ac15d1385)) (q (w 0x2adc10f8c211916 0x327c5328dd09577 0x322c61b85351576 0x2aee10f8c2105aa) (w 0x85c16a80ef19d5 0x379c4f44d218646 0xd3c45388a90c06 0x161407982b50ac2))))) (q (q (q (q (w 0x52c0328dd10312 0x322c4e186550586 0x195461b8d21112a 0x308419182591576) (w 0x87c2858cf50756 0x1c6c26d8a268b0b 0x18cc3be8801112e 0x27a64538de70c06)) (q (w 0x391c0a188a9112a 0xb0c61b85851592 0x2aec32a821f1842 0x16162858cf50756) (w 0x3aa464f83111ba1 0xb540c282b50eb6 0x50c4f488a8944f 0x1614513889514ca))) (q (q (w 0xb541618c8b186e 0x2aec32a821f1842 0x22942858cf50756 0xc2467543ab99ea) (w 0x2e842c445858642 0x101432b877f163a 0x39ec7e486bb15e2 0x19c44278af71d42)) (q (w 0x19642c282c305aa 0x161628583ab1f86 0x5c40c480b10649 0x33aa2c4c10b05b2) (w 0x3da452849e99992 0x1614310821f03a2 0x142c1d585890642 0x6dc79289bc944f)))) (q (q (q (w 0x136c4004a65862e 0x27a45324abb912e 0xeac2c48585144e 0x142c1908325042a) (w 0x17c455b89c2944f 0x16143108a2714cb 0x289e28583ab0b12 0x2d8261bcf131b11)) (q (w 0x36245e9821b1ba2 0x289c16a8c370636 0x142c1d585890b0a 0x289c3108a64944f) (w 0x142c1d585890b0a 0x12ec26d8ffa8757 0x3cc0c28143029a 0x1df4385871b1d8e))) (q (q (w 0x3f2435d8af1080a 0x213c57b8ea11cf6 0x161616182d50ce2 0x1c2c38d8c491d8d) (w 0x136c2028a9f0f1e 0x2bdc73d8fc90d76 0xc147fd8671109e 0x161419082fd0612)) (q (w 0xbc2c4804e8b0b 0x42c4d281710312 0x30ac32c858482e3 0x9546c4458582e2) (w 0xc8419182d50c43 0x142c1d58585144f 0x30de03280a694cb 0x27a419282151b11))))))) (q (q (q (q (q (q (w 0xeac2c28a6502e2 0x2aec3c049e98a16 0x36244cb8cea8f03 0xeac2c2817105aa) (w 0x2b8a4f4c9e90a16 0x148464f83890caa 0x132a532c1b50a46 0x299418b4c4980d2)) (q (w 0xc8419282151c2e 0xe2464f4a6582e2 0x33d610e85230bc2 0xb546c482550646) (w 0x5c42c289e914ca 0x397a1d5c50b0756 0x147a285cbdb1692 0x39ea279c4f31e86))) (q (q (w 0x19c22c2c307060a 0x38224f4c307060a 0x3bfa532c52109d2 0x9c44c8215060a) (w 0xeac2d382db064a 0x340098ab49a43 0x18a418281b702f2 0x2ad610a82db14ae)) (q (w 0x31b400680171c9d 0x1d45844d2f862e 0x295c44889c31c56 0x348459e82db146a) (w 0x18fc7b4857d039a 0x34bc1468b870536 0x295c10a8ab51842 0x87c16d83250b4e)))) (q (q (q (w 0xae431f40758756 0xae616d828d0536 0xae45f4857914a1 0x169c1928ab500ea) (w 0x1d610f83ab05b6 0x114461f835711fd 0x62461b81848757 0x16f476c832097d3)) (q (w 0x2e840614c3780ea 0x1df4385871b0eda 0x229c45285670c6a 0x1482061c827111e) (w 0x2fa42918c191a96 0x227c3ad8c8b056a 0x379c45088970186 0x22543ed88911146))) (q (q (w 0x193416c82c3053e 0x227a061c21f0a6a 0x15942b3834f0ab6 0x379c44b8635189a) (w 0x279444a88a71146 0x30c4b4877d0f3e 0x192429a81b304a6 0x226429084eb1b12)) (q (w 0x16f4191864d004e 0x30dc16182d900ea 0x3b6403a864d114a 0x3b9a061c0750b7a) (w 0x1d406185bd1476 0xad67568c6c8187 0x295c2d3830b0626 0x1d42de80c305b6))))) (q (q (q (q (w 0x148c6378c9e80eb 0x2c7c1f488930187 0x193c3d988a30ca2 0x194c44c8ef904a6) (w 0x1d4191832105b2 0x2c7c0614c37804e 0x30dc3298a268187 0x16246754a2780ea)) (q (w 0x8546c4830d0ca2 0x308403a8a270ca6 0x87c18d86531132 0x16260138075144e) (w 0x33aa61bcf751159 0x9c44c8c6f8ca2 0x2c146c4831105b2 0x289c2c483250ca6))) (q (q (w 0x2b0c5b0458980ea 0x348610d8ac38a46 0x2e1c63b8171193d 0xc9410a8d8904d6) (w 0x193c0138899144e 0x87c03a85890ca6 0xc6c67a8d889a5f 0x226469782d505b2)) (q (w 0x16243298a27004e 0x1d603a864700ea 0x246a2c4cd3312cd 0x24b4493892314de) (w 0x247c12d8eab1d3e 0x2db47fd4a279d56 0x29be750884f15ee 0x243a5b6c1c90eb5)))) (q (q (q (w 0x246448a89130e9a 0x225423888988e9b 0x2f6c2858e7099eb 0x34be30187f68a17) (w 0x1e544ad89671e01 0x2bdc2d284770cce 0x1aec750884f1f46 0xbf41828307163a)) (q (w 0x379c30185889a67 0x2294451889f0b4a 0x162645088951152 0x214c182830717b9) (w 0x72452287189a97 0x358e71685dc9aab 0x39f47f08a6f1dfd 0x91c19082c305aa))) (q (q (w 0x195c69985849ae7 0x35ce6f98d731af3 0x3bfc73d8a6f1fc1 0xc8c19283070586) (w 0x29be6f98d73160a 0x2a1c3ca8471199d 0x3bfc5548e7b1d42 0xc1432b89ff1f46)) (q (w 0xb6419283211d62 0x1d6a4ffc20314de 0x195c537c1c90a6a 0x3e8c4ae8b1c9553) (w 0x39e46f98a070cae 0xb5473e823f048e 0xc841918c310586 0x80c55489ff0612)))))) (q (q (q (q (q (w 0x91c77c49ff80ea 0x35ce1268d7c999f 0x14fc7548a051d19 0xca6c7c24716da) (w 0x35f2019c3170216 0xc8c18b87690126 0x36226b9cd73160a 0x333c1908d7d861a)) (q (w 0xc8a6cac2471ae6 0x35cc6ca8b051f42 0x27fe03a820313fe 0x1fee3fd86591ba1) (w 0x35ce4ff8b1f00ea 0x3e8c35d847712b9 0x39e458e8a0715ee 0x195c16182d51cfa))) (q (q (w 0x3656123823f0642 0x35ce03a8d731af2 0x2c7c6b98aa90ff5 0x352a3fdc9ff00ea) (w 0x35ce16c832100ea 0x2c742d28a9316a9 0xbf411f8a870cae 0x2aa410a83051f46)) (q (w 0x281c6b985851d42 0xb641908215060a 0x17e23fdc0750ff6 0x17e616a8bdd04a6) (w 0x30c42fc8aa91b29 0x1d43fd83090642 0x2aa432b8d328bf3 0xc1c16c8e371cf6)))) (q (q (q (w 0x17e45828323064a 0x27ec7ad45f980ea 0x379c30189670efe 0x22a445288a3113e) (w 0x333c19082fd112a 0x27fc03a88531b1e 0x1fee2fc88a70bf2 0xc84123824d0065)) (q (w 0x214c1238d7d05b2 0xb6419080750bf2 0x19543c040338ff6 0x162645488a50b12) (w 0x1622059c50b0165 0x362418888a705fa 0xb0c1918b050bf2 0x142e019832505b2))) (q (q (w 0x2db40e48e53046d 0x17e442980330a16 0x352c732403380ea 0x93c5828ef08a17) (w 0xcc5d1850b0b13 0x9345fb403380ea 0xfdc4fd87b3158a 0x225c269851b0e56)) (q (w 0x142e32788a10ca2 0xc8c4fd82fd1e6d 0x257431a823f0efe 0x16c463745f98ace) (w 0x22a445385f90586 0x193c4508c911146 0x2c147d045b1913e 0x63c12683231002))))) (q (q (q (q (w 0x16c444c850b180a 0x1f6c45188a910a6 0x1d401986531922 0x8dc1088d888a17) (w 0x363c0e48b050646 0xcc32988530a16 0xc444fb450b80ea 0xc8c7038d5a8b63)) (q (w 0x3e4a395cd8f0392 0x194420e8cb70686 0xa64082810f0bfe 0x934190829b04d6) (w 0x91c6c482d9064a 0x14c428582d9064a 0x194c429864f0e56 0x358a082c03300ea))) (q (q (w 0x43e1278a1d1bda 0x43c16a8b9b0f5d 0x194c429824f1c76 0xcc082864f00ea) (w 0x93c0e48e26821f 0x1d4087865310a6 0xce01981050c9e 0x246448889550441)) (q (w 0x2454489890f122e 0x43e5e68032820b 0xb0c03c8b9f0165 0x8fc01381050066) (w 0x238405081ac820b 0x6240c283e902b6 0x1f34465896d023a 0x4144a18e7b1f8e)))) (q (q (q (w 0xcc08782d50636 0x17c1438b5e820b 0x1644333863103ae 0x27ec4ad854d0b1e) (w 0x1d8c3b2873d0e9e 0x14a430185d50ec2 0x21ac43385670b4a 0x2184436886f10ca)) (q (w 0x8fc08281d790d2 0x153401580ca820b 0x88603c89688197 0x3a842d286670f1e) (w 0xc1c7d1884f163a 0x2c14191832505fa 0x25e2082c1050066 0x245c48c860312aa))) (q (q (w 0x36da285c9151226 0x6146748cfb02be 0x47403c850b0312 0x4123b1c2c30066) (w 0x9143e241058cae 0x194c08247659262 0x71c04c8a96820b 0x1e413782bf1cd6)) (q (w 0x111c366811d071e 0x53413487628f03 0x6240c2804d014a 0x4743c08bcd19d2) (w 0x1f1a082c1050066 0x3c02134c8db07d2 0x3e8c75086310ace 0x41632981048ec7))))))))) (q (q (q (q (q (q (q (q (w 0x8fc5138fe91841 0x75c013874d04e2 0x12542c28271047e 0xc94190843908ce) (w 0x41416c8e9716f2 0x14a439f41d78066 0x3a84755891b0ace 0x39ec58e86711f46)) (q (w 0x99c12d81d71d62 0x9c408882bf0372 0xcc08282d91d2e 0x91c6c441058cae) (w 0x2cc5cf850a8223 0xcc429802700f2 0x75e08782c3020a 0x2d540ea805f03cd))) (q (q (w 0x1d9c2a6858f0b22 0x1e14141873d0e9e 0x8047da84c10efa 0x159c2d285291052) (w 0x228444f8d890c06 0x22a445288a31136 0x120c291850a80bf 0x2cc23386030fe6)) (q (w 0x7564b4877d0c62 0x14a45c7834f0d85 0x159c0ea8949127e 0x1e7c3a082d90066) (w 0x87c02f80b308ce 0xb0c08282d503ae 0x148c4ab41d5821e 0x148c4ac41e788ce)))) (q (q (q (w 0x2cc23381e703aa 0x4140eb821f00be 0x43c16c82d50586 0x2aea02fc105114e) (w 0x24620eac66b0ca2 0x2d54233852318e6 0x227c4b487611562 0x4444298079004e)) (q (w 0xb5416181050066 0x19920ebc10f047e 0x3a920f3c60d09c6 0xc440ea426787de) (w 0x75c02f832305fa 0x43c16a8d890b4a 0x148c44c405f820a 0x256c31a84670906))) (q (q (w 0x4143ed805f0f2a 0x159c08782d90586 0x41445481051142 0x4144518105113e) (w 0x1df202fc105114e 0x22943018fb50442 0x43c08280330586 0x17c32781051152)) (q (w 0xc44123831e80bf 0x17c08288a683ab 0x4163bc8a6880bf 0x20ec5fa8c03174d) (w 0x6140c4804d02be 0x14d4082811d19d2 0xcc02f865703af 0x1340ac865a8443))))) (q (q (q (q (w 0x322c08e81851472 0x884019805f04e3 0x3c4c10d8b608873 0x37442338fe104a6) (w 0x36d406d889908c2 0x4740c281891472 0xb6416a82c31916 0x214c013810f00f2)) (q (w 0xcc02f86550442 0x363461c410f8872 0x17fa110c0650016 0x9cc23285591e16) (w 0x37fc20d8aef0e0e 0x6140c480650442 0x2f34110c447023a 0x17c019810f0ca6))) (q (q (w 0xbbc1088a72821f 0x363c1928323046e 0x43e02f810f0392 0x6c21ccd87105d) (w 0x195c32981d68983 0x37fa0ebc05f0066 0x47472381850296 0x17c01984471916)) (q (w 0xb020ebc1d7021e 0x7341b88ddd088a 0x6246ff8c39174e 0x2f3472381850296) (w 0x75c222c447023a 0x43e087805f0066 0x14d42ce8d8f046d 0x43c02f81c916da)))) (q (q (q (w 0x14bc329872a83af 0x17c0878b6d03ae 0x43e6458a3880bf 0x75e5e684450441) (w 0x3f846ff846719a1 0xb0c16a807902b6 0x2f3467481850312 0xcc6158447023a)) (q (w 0xb54664444580be 0xcc22289a689c7 0x195c29a827a888b 0x2e5c0398aee84f7) (w 0x19413d8271021e 0x2f340c2818905b2 0x311a039c447023a 0x9ee291852104ae))) (q (q (w 0x195427384e91e95 0xcc03984448a17 0x19444bf407380be 0x4740c2818912da) (w 0x111601980730ca6 0x265c297c4e31b11 0x17c0398653088a 0x37fc7548d22888b)) (q (w 0x8840a48065132e 0x2f340c2818905aa 0x194c361c447023a 0x17c0198073088a) (w 0x111661587ae80e7 0x93c08e8bb50bbd 0xce019805f00e6 0x1c6416a82d10bb9)))))) (q (q (q (q (q (w 0xcc0e48237148a 0x17c039824f1c76 0x20da02fc64d0067 0x1d2039c7271f4e) (w 0x1c6602f8853134e 0x1c62395ce551261 0x362238cc0330c8e 0x1c640198e050b7a)) (q (w 0x27e46c4473f80be 0x17c019873f05aa 0x11c477f405f8e32 0x229a38cc6bb1cf6) (w 0x9a449c473f99ea 0x1347e88d8a84d3 0x16f408e810f030a 0x17c019885300ea))) (q (q (w 0xcc32380330c9a 0x1343238a6e809b 0x17e019805f0c92 0x93c7108e8f0f5d) (w 0x17c2dd8541009a 0x9cc767404d8066 0x1d604c8b8a80bf 0x43e137811715f5)) (q (w 0x3292046c08d085d 0x1354387474d83a2 0x1d3e6838d048e1f 0x1cc23bcc1570309) (w 0x1e060ad8157029a 0x1e160ad81570e4d 0x1fee0ac8d2b1429 0x20a609e8a910271)))) (q (q (q (w 0x20ee2ff86471e15 0x21860ab815b0e69 0x3902432cf250e69 0x10ce21083430866) (w 0x6860cf81a10bdd 0x3af2037c06f12a5 0x10147b2408b8116 0x10ce2198cfc90cf)) (q (w 0x2b72436cbc30699 0xf441a083490776 0x16e4672486f9792 0x1fee0ae87fa92a7) (w 0x1fea4aac34f10dd 0x14a474347fb888e 0x2469d8aa692bb 0x2834644496d9642))) (q (q (w 0x25e608c800b0ca2 0x25e220fcacd083d 0x337a34cc1190d32 0x25b2224c4490896) (w 0x17ec160444b8d32 0x47c0c480391872 0x47c0c4496d8896 0x2c57049798896)) (q (w 0xace00582b2934f 0x47c34c896d12f2 0x143446e411f8896 0x14346a2444b9206) (w 0x5745004699957e 0x1d3e052874e92db 0x47c695850f105d 0x27de0ae86be92f3))))) (q (q (q (q (w 0x34ec4ffc09b178d 0x2bf40b04a079642 0x6147aa809b014a 0x2c8450386530312) (w 0xf42503c0cf023e 0x27d40094a0d88b2 0x47450349f59cea 0x288c2844a278ca2)) (q (w 0x124c24589989447 0x106c383805f0bfe 0x264a02fc50904e6 0x17c6ff809b130a) (w 0x47c323864f0a62 0x19445038a27019e 0x106c5db8dfe84e7 0x289c0678a0719fa))) (q (q (w 0x9ce3288273023e 0x1c1e1a783fb1701 0x256c5c78a0b0c5e 0x1e3c3ca873d0eda) (w 0x10342b385290cf6 0x24b474f89290e7b 0x246c4918927123e 0x289e249863c9417)) (q (w 0x1b6239ec6030e79 0x28e62338a5f0722 0x297e00a80190e4d 0x29a6199832f08b9) (w 0x29be47a850f11c1 0x1cdc3798a390ded 0x14744e087270e6a 0x47c55b896d0a12)))) (q (q (q (w 0x28e6139864b0caa 0x159c29484491091 0x1bdc30185a50cca 0x26cc39a87370de6) (w 0x2adc33d89c10e4e 0x133426183d50136 0x9cc08f86551472 0x1fec0c244498c96)) (q (w 0x1124424c11d0ff7 0x107c2844449823e 0x2c6432c89d2883f 0x47c55b8b2902ba) (w 0x112608f88490892 0x47c4b686591385 0xe8c7174849956e 0x2ca400a815d083e))) (q (q (w 0x47c55b8b270a12 0xe8e424844904e6 0x118c2088c7906e9 0x4742498cfd0c7a) (w 0x192c22488490746 0xdd6139811f0a12 0x47c0c480a515f9 0x34ac08f89b30747)) (q (w 0x10461ba80cf13fe 0x47408f83a31429 0x2b544c843a38822 0x26c4c98a9700da) (w 0x104408e83a30022 0x2b221d1c273023e 0x47467e843301b6 0x9cc1ba83a31642))))))) (q (q (q (q (q (q (w 0x12444364273823e 0x15043a143758916 0x15043d643a38f4a 0x124c1ba44119796) (w 0x2b741de841086eb 0x1d0a1b1c86f06c6 0x1b641d283a30712 0xcc4261851d093a)) (q (w 0x2f2c2a0838507a2 0x47c5a3864b0caa 0x30a1d1c2730a12 0x14244ea864916d6) (w 0xe8c06788e504e6 0x29041a08bca883f 0x140a219c86f070a 0x112634e843b1c8e))) (q (q (w 0x1b6422483a915f1 0x47c219881f0a46 0x107c1d182730a12 0x2be469d874c8867) (w 0x1b644eb83a11982 0x277c284811f093a 0x10cc1d180cf115e 0x147464e8de28893)) (q (w 0x142408f865b0892 0x33c4578a0704e6 0x107e219841f0746 0x10cc20f881f1c5d) (w 0xe8c06789df115e 0x47c3fd43a38a12 0x10ce1d1841f823a 0x142476f83751445)))) (q (q (q (w 0x43c02f865a86eb 0xf5457d809b034e 0x16dc1dd853115aa 0x47c2498adf15ba) (w 0x2b2c1ba8edf0866 0x111c3668509023a 0x319202fc2730746 0x2b541ea8afb169e)) (q (w 0x17c28e846115ca 0x4743668acb1dbe 0x9cc08f83a3088e 0x2684284405f8a12) (w 0x1042087c05f1642 0x14842748ae30712 0xe8e5938b210a12 0x61455b801512f1))) (q (q (w 0x128c34e84c7159e 0x9cc08786550746 0x17c5938b210a12 0x5400c8b28821f) (w 0x142408785228747 0x225a219c41f021f 0x238a224c8930a1a 0x318a3a6c9090a1a)) (q (w 0x1e9628484f10cde 0x124c2488cd715bd 0x10cc581869d1a7a 0x17c28482730d9a) (w 0x306202fc10f088e 0x55c59d410f9ebe 0x42c0c480651bfe 0x142408f80c317ca))))) (q (q (q (q (w 0x10ba139c849019e 0x30a464f442f8136 0x2be44de8e4705b2 0x47c1398649085e) (w 0x142402f8521115e 0x26f2139c849019e 0x18ac1ea809b05b6 0x148c29082730946)) (q (w 0x212406788af13be 0x43a139c50900be 0x195429a85231686 0x9cc590805f0ca2) (w 0xd345978509023e 0x142434e84e909ce 0x9cc1d18b271642 0x142c29042d9823e))) (q (q (w 0xe8c16c864b0867 0x14241398b21164e 0x344a139c05f023e 0xdac6058ce10352) (w 0xb642488e5c85b3 0xdac1eb833100d2 0x47c2848d1d1302 0xe8e139805f0a8e)) (q (w 0xcda20fc41f04e5 0x9c456185a1041e 0x33a40e48b451096 0xefc2328a1515de) (w 0x19431584f1077a 0x12542488adf086a 0x142429181850312 0x1b3408e8b03023e)))) (q (q (q (w 0x9cc22383a3083e 0x75a138c69d00be 0x1942788a1519d2 0x6140c484930922) (w 0x47c28482710a46 0x107c366811d1606 0x17c13984470746 0x155c160411f8d3a)) (q (w 0x75e23084630bf6 0x2b7c5e684f70441 0x194c5718beb03ae 0x1a743d282710c9e) (w 0x9cc223811d0d9a 0x47c02f85091dbe 0xeec65885dc80bf 0x26046898a251042))) (q (q (w 0xcc41cf8ade823f 0xcbc2db8ade83af 0x75c4c083d115ba 0x412110c51d0922) (w 0xd3208fc535023e 0x124c24889291196 0x1d8c53e840c84e3 0x24b44938929123e)) (q (w 0x9ce0da81b31246 0x2d7431982cd06c9 0xe8e284867b08ce 0x107e4c083b91041) (w 0x64589436386c6 0x35c22fdc00f002a 0x46c60d40018002 0x17c58d88768ec7)))))) (q (q (q (q (q (w 0x233c2fc8f9a8f4b 0x282c5678a5f117e 0x46c22c896b0822 0x131c29a818501e6) (w 0x119c33f867b0ca2 0xd9416684eb099a 0x122c2748271092a 0x10a208c6550a12)) (q (w 0x46c159837115a2 0x342c22c8be8898f 0x30ec1278053098e 0x2b7c1de805f15ba) (w 0x27ec33482fd0646 0xb3423386330efe 0x1d34266849506ca 0x2c0c2fd84f10d32))) (q (q (w 0x19ec3d28411161a 0x2402263c5090d3a 0x112c7ce85a50a1a 0x10844fd8665098e) (w 0x196c3198ce90efe 0x119c33d86990a6a 0x2c3416684cd0916 0x13c43a6849506ca)) (q (w 0x10442848b030bf6 0x612225c69d0f4a 0x194c22444c78236 0x1a743d284110896) (w 0x112c32b84488897 0x34f434e87a50822 0x112e0868e608893 0x2cca286cae90a41)))) (q (q (q (w 0x2c8428485fb964e 0x143c47144498892 0x1a6623b87e08cff 0x17fc41d86750641) (w 0x61404d816101b2 0x28341ea84550a62 0x32143158a431302 0x2eb42248a6d1a7a)) (q (w 0x24b222ac6530a12 0x3b7c7d182cd0bf2 0x6cc4408d1d123e 0x12541b28455036a) (w 0x142433d8d3d08ce 0x115233ac44900be 0x148432386751252 0x25466544558a12))) (q (q (w 0x1cf439b46758db6 0x1bdc37989c10e4e 0x2a8c04d865b19d2 0x13341b1862b07aa) (w 0x14242918521023e 0x47e22a844900be 0xf54551809b0e69 0x148431588a719d2)) (q (w 0x1124284811f0a46 0xb3476f8272823f 0x148424a84cd06ca 0x24a444088210a46) (w 0x142433d811f0692 0x47e22a844900be 0x34144fe815719e5 0x330467c836d08b2))))) (q (q (q (q (w 0x9ce536805f014a 0x14221b1c5691505 0x47c2248a6d1456 0x7044b786348d3b) (w 0x9cc1b28863059a 0x148c2908467092a 0x246c49185290ace 0x247c493882106ea)) (q (w 0x1a741a489291102 0x142433d8455023e 0x47e2248a6d00be 0xf52139c1150f39) (w 0xdd60c3836581f6 0xcdc0d88a671391 0x148464283bd0b42 0x260456a85330cae))) (q (q (w 0x17c0eb8adf0c92 0x1254327844914da 0x34341eb44558a12 0x11640c44533812a) (w 0x14cc61080a51982 0x11540da8edf05ce 0x17c2848d3d092a 0x148208fc449023e)) (q (w 0x11245368509159e 0x148222acd3d023e 0x34f422a88810822 0x47e08f805f0a12) (w 0xf54551809b1365 0x327c2908a110c56 0x277c69e84490a12 0x104608f80cf112a)))) (q (q (q (w 0x143222ac64d1129 0x1044224850914da 0xb0c32c89c88893 0x10343ca895b0c66) (w 0x247c32889271d3e 0x19ec76f86551246 0x133449481b508ce 0x14844e7892d09da)) (q (w 0x34f408f834b0962 0x112420884b70a12 0x35240d1875a823f 0x2c82208cd490352) (w 0x1126284811f18ea 0x14ce08f8c750a11 0x14cc44a86570185 0x33c08f8509134a))) (q (q (w 0x19fc47b44498892 0x2ec10b807c8cff 0x143c46f407d816a 0xe8c3d2450f91e6) (w 0xe8e1a283410676 0x2cd234ec6510891 0x176459b840d0caa 0x1dfc4fd86650b46)) (q (w 0x1a7428786030746 0x34f42908389099a 0x112408f85090cf6 0x2684299867f14de) (w 0x34f21d1c4490a12 0xe8c224811f18a2 0x377a08fc5090a42 0xe8e093812901c6)))))))) (q (q (q (q (q (q (q (w 0x2252224c5791929 0x18ec643450f8cae 0xddc29a8beb1842 0x343c02f88950ca6) (w 0x12741df867515aa 0x2c8425384a30c56 0x33c29089df115e 0x47c28485230926)) (q (w 0x128c24985fa819f 0x14ce284811f0a46 0x130c0528c8706ed 0x2ba429f854106ea) (w 0x128c249852100be 0x14cc08f85090a46 0x33c2998a6d019e 0x148c2498d4e80bf))) (q (q (w 0x195402f8509023e 0x7c465c405f80be 0x2c940908188819f 0xdd608d8cd2823f) (w 0xc941918a6714e5 0x248c461834c8a13 0x17ee0ad8b188a67 0x25a233ac11b154d)) (q (w 0x2c14173467b80be 0x1a2434189448cff 0x238c60989088d3b 0x2104609473d927e) (w 0xec01b84628e9b 0x1a0c34289428eb7 0x1e9602f804d0f3b 0x20da3d6ce231231)))) (q (q (q (w 0x25123fdc72707ca 0xc347a2482187ca 0x3c941ba89c29093 0xf9c3d9865304e6) (w 0x148c44c889309fe 0x21021bac6530c8e 0x212e609884180be 0x12d2431c2cd17b5)) (q (w 0x12d66648cc70c76 0x218a436c3e51131 0x1a0c36188711dca 0x12544538add0fb6) (w 0x159445484670926 0x194c44e8ae30712 0x1b0e02f864f0c8e 0x214c36184b509fd))) (q (q (w 0x175c12a824f1b12 0x191c5718c470712 0x194c44e843b0c9e 0x2dbc2938b7c896b) (w 0x1a141268d6b190e 0x1ecc2848bab00be 0xb342fc889f07d2 0x229c3d287db10e2)) (q (w 0x124c24a8491190a 0x1a141cb889d08ce 0x228c43688a91146 0x22843238897096a) (w 0xdd4449864f0ca6 0xdd632988910ca6 0x1b2225ac6171731 0x2442361c05f0382))))) (q (q (q (q (w 0x1b2602f88d50e9a 0x20b23a6c0890e6d 0x18f434f47a581aa 0x2b144df8c128d3f) (w 0x218e34e894a905b 0x6a4b4cc731225 0x16c4754496b8106 0xa2c190496f998e)) (q (w 0x26fe1cb8b5892f3 0x273e29f8541190d 0x2372128c2510475 0x24e24e9c8e10d12) (w 0x240a4eac93d0d12 0x39ea4efc9070d12 0x395a503ceff0d16 0x12442784a0b8d12))) (q (q (w 0x285624a8522941b 0x1ec23cec79d10c5 0x10a431c7c50382 0x1dc0fd404386e2) (w 0xd2466b4a2380e2 0x297e0a689ac9473 0x228a537ca1505cd 0x2462543c89310da)) (q (w 0x7c40d2496992d2 0x24c40e088869523 0x3ee47c089189527 0x1e7e02f879e952f) (w 0x2d32554cb071629 0x16d466e4ac980be 0x2b2e5ea82bc8b6b 0x2b366428e9b18b9)))) (q (q (q (w 0x6924b2c05f12c9 0x45e1608dad022e 0x146a226c05f0899 0x17c25e451b80be) (w 0x12ee02f84ba897b 0x114225cc05f0971 0x17c229445180be 0x113e02f844e88a7)) (q (w 0xf3225fc05f097d 0x17c5a543cd80be 0x2b9602f8b4895c3 0x1e4a156c05f0559) (w 0x17c3cc479380be 0x1a0602f86808f33 0x2632577c05f16dd 0x17c3d0498d80be))) (q (q (w 0x2be602f8bb88f43 0x712010c05f0041 0x17c4bb41c580be 0x1b0602f86c092ef) (w 0x2dd24bdc05f12f5 0x17c5b94afb80be 0x2c0e02f8cd895fb 0x27ba2f6c05f0bd9)) (q (w 0x17c7ba49ef80be 0x9e02f8026960f 0x2ac2059c05f0165 0x17c7fc4ab180be) (w 0xeae02f83aa961b 0x365a589c05f1aa1 0x17c5ed4b1b80be 0x2c9e02f8b709643)))))) (q (q (q (q (q (w 0x30da399c05f0e65 0x17c0264b2980be 0xce02f8032809b 0x31a02fc0371d91) (w 0x2dac4a440c7828e 0x2cbe34686871282 0x317a599c71d0979 0x338a59ac8c7124e)) (q (w 0xc84182865b066e 0x17645d886710c76 0x2b3c1de824f04aa 0x12742518c470c56) (w 0x231c49385230a42 0x21243384337966a 0xb8430f4acf932e 0x2cd662f89488c3f))) (q (q (w 0x5e259bc71308a1 0x2b2c2ff4b3b84d6 0x2d0e12780209597 0x3f40e089f308a1) (w 0x9542df49f38cfa 0x2f540058be88b7f 0x272414685ff196e 0xc340db4b458642)) (q (w 0x9541278b45190a 0x18ec192832104ae 0x18ac36c85310c6e 0x194c76f8beb15c6) (w 0x124c19b86470c9e 0x194429085230946 0xb843d74337866e 0x3e8c342884e8c6f)))) (q (q (q (w 0x23da5a4c2e1168b 0x340476b4b4b8c9a 0xace01b82b2969b 0x4fc61080b1192d) (w 0xb9424d810d1356 0x4fe1f389148163 0x1902566c4ed1599 0x19c25a7c2d71bfa)) (q (w 0xb6c2d38325042a 0x2d866e88b0896bf 0x148a5b6c5350ac5 0x8641c34b6f988e) (w 0x52437b4b719762 0x6060c08e1f030a 0x2dce04780890ded 0x3c945a0809b1efd))) (q (q (w 0x42408186f696eb 0x61c0a688a496f3 0xc44186867096fb 0x1f2c5b98b7c9703) (w 0x2dd45bc87f30326 0x237c61d8b649717 0x2e2c0698b8112c6 0x2de43f981930f96)) (q (w 0x56c4524b6596ea 0x1f2c5bc8089030e 0x20640c781910fe6 0xb7c3384b6596ca) (w 0x6125c0c32516eb 0xd3c2284b8b96ca 0x1bdc0508f7e972f 0x62403281490302))))) (q (q (q (q (w 0x2dcc0ab88a48303 0x60440c81910f96 0x6065b28b8b0312 0x6140a48b730311) (w 0x63c3e588191717 0x2d940c087f30326 0x2f4c66486708303 0x2bc18d817296cb)) (q (w 0x2bc5828670815f 0x2f4c0bf8b73019a 0x2d965c58b7d16ca 0x2e2e0c085211229) (w 0x332419083110ce1 0x2e6e18682e69733 0x3ef45a98ac116f9 0x2e645cd8323162a))) (q (q (w 0x13e42e5869d009a 0x249c4638f59128e 0x60448a8b650a42 0x2e6666088de96fb) (w 0x8a433582050d4d 0x2c84351878f044e 0x7bc4f786810cf6 0xc643418847124a)) (q (w 0xd9c53b86f68d4f 0x21ac2ec85a30d4e 0x2d4c582823f049e 0x2224166867104fe) (w 0xe0c1c48683009a 0x13e4642894906f2 0x265c4a38b8b099a 0x119c5be8941159e)))) (q (q (q (w 0x60448a88c7124e 0x132353c7f316ca 0x1a9c2914207840e 0x2292353c181122a) (w 0xc047624acf846a 0x183c3068c1f0cd6 0x1e643c785710ade 0x2b3c166867b1642)) (q (w 0x24944a3804d1112 0x22925b2c847118a 0x2df61708321060a 0xe4c5ad81470979) (w 0x1144227835106b2 0x3f44c687130e42 0x2df45af8889159e 0x23cc1d784e9120a))) (q (q (w 0x13345b28493093a 0x249c291852108ce 0x24544238925118e 0x1a9c3f988190302) (w 0x31c25e4b5b91be 0x114422783590726 0x1e643898721050a 0xb3407e8793131a)) (q (w 0x23cc4828889159e 0x13ac4a3804d06f2 0x119c26684f1141a 0x249c291852118be) (w 0x211c4628925118e 0x20643f98181122a 0x237c5ad89490d4e 0x1a1459a8946818f))))))) (q (q (w 0x245446389270d12 0x34b420843798302 0xb345588933144a 0x251c0268889159e) (w 0x119c2e587f3118e 0x1484592818907a6 0xde406380950a46 0x60448a88c7124e)) (w 0x1a9c40c818d0f96 0xc78fe6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3122240455364105195389350213347628507411390471),(3,14794586003383372562438),(6,125356406571143),(9,125356406571147),(11,125356406571155),(13,657604719695413264),(16,11677450286),(17,6126015639875800311292665824362536),(19,100613904670767),(22,130868802688602808906743815),(25,138555109597312),(26,13355909257),(33,69823398930376540992635015),(38,16644497536),(47,824254950485975175),(55,13892935819),(57,8855446074956612452486),(58,12550791307),(60,14429921343),(62,7526974223339490459784),(66,7890714018136336792444254701240335),(67,15571148995),(69,1085463728873414795),(70,129206508986507),(72,127007485730951),(81,113811198763143),(87,55919350011728506337239183),(88,1121528263040417945),(89,41875712504042078660114793303865016376),(91,6493952051612128206984),(97,74962034905763282190721176),(99,1089954680358707233),(101,487301631484064890391735115939970007236679),(103,69520134529876093897367686),(104,8855401009271242760281),(110,8043483056850581823504),(111,8634085150470546735193),(112,3122240455364105195389349438561857214248787978),(119,56826155056903920744022156),(123,1121529912375042229),(125,128657693171867),(130,74962330121229603585056975),(131,118211795427475),(135,9150666051479267909830),(136,102266662428847),(139,532372856547274895651708911754),(143,963870386017124486),(146,16174743725),(151,8006576061755792933004),(153,6826088024929591238796),(159,1089994262777028625),(168,7896048723000072126550),(170,131951059804239),(184,15100993689),(186,66498447057536491931697290),(187,66498447197157976588845200),(188,828761299496566904),(192,133048558166049),(204,80273610948643),(205,7626810005900735780738608136896568),(208,203417369329699),(209,873790146729820294),(210,873792345753075846),(211,873796743799586950),(212,124804368777350),(213,14905419600110310195234),(214,873793445264703622),(215,873797843311214726),(219,13087703212),(222,13208413748962376736809),(226,846849518089030855946956030024),(231,100067236438150),(232,126455515504774),(233,126456052375686),(234,101166815223965),(235,71032804631086303169601739),(236,7302553858654636807934968194465862),(243,114852675792889122365546525),(247,8929151952371149299727),(251,837765199746654346),(252,1053944579064430763),(253,1053937981860438154),(254,1053944578930204810),(255,1053944579064422538),(257,1135039062526509102),(259,127557845835904),(262,517250467903347459517702984790224400875586),(272,614091105937177056826095231183),(282,12550848575),(289,13577348635934796931113),(292,788225053955334286),(296,1085463728604979342),(305,1378131176279400466),(306,1378164161628233746),(307,14942371661443848749073),(308,1080992567254974570),(310,68915671597550781978534031),(312,8302012232500166361208),(313,133605160050835),(314,837769598330101906),(315,1089973376620331187),(316,1089971177462849682),(317,132506252230801),(318,1089973376620322962),(324,4237315833064303522959802078134545244209348674),(342,4722645736836559159318),(345,1089990971020664967),(346,73148424639753374668325036),(347,13892821131),(348,9187564020133684224177),(359,963872585040011353),(360,130307430187179),(364,69823436044572409723961478),(366,1139513521605910652),(374,12550865077),(377,56524034363536096271450254),(411,136905372737650),(412,14499591248083033849922),(425,14020520861914041778236),(431,1878064824006098994),(432,194621209362531),(433,153825410402615862992344288626162146623494),(434,1053963822732370062),(435,13893181575),(436,131953744543791),(441,963883583378350214),(442,1094496220117393614),(443,8486466158039662133442),(450,1049465171377447046),(451,136905372786864),(454,8892393589807288295564),(455,118209782366271),(457,2028466291749516073564784185065478),(458,13651153627726985224245),(460,842269348727054478),(461,32040223946947669726396443),(465,209530010094338696736556621852831749666599765115322385),(467,74961665795205130460053536),(469,846820508149126327687409426454),(470,1053962173263995018),(486,1504245711217672206),(518,114852565094406983399596124),(519,282280555275775397087943393298),(520,74962256293707715812933770),(522,13872496542762679066649),(523,1094495120403849351),(526,981902380739747986),(527,8634116679520659103951),(528,1089990970819895442),(529,1089990970954113170),(535,15772278923),(537,76171219006822039359807682),(538,133055739748507),(539,1135041812513841332),(540,8855364977177434046481),(546,8892357567059462586543),(548,616566985868164853188513087682),(549,118209245290641),(550,1540279456911474758),(551,1540279456911474710),(552,1540279456911376406),(553,1540278906820018198),(554,16980295766),(579,2434136767347830231678982132613144),(587,9187568539678377894089),(590,9187505493132019597506),(592,1612398074985767010),(596,9187505488733100589209),(597,16175136941),(599,1117015867454570648),(601,819754100107386934),(602,9187573055923462799541),(604,1558296054712647754),(605,1558296054712647706),(606,1558296054712582170),(607,1558295504352788506),(608,8855364977177836732550),(610,118207634554904),(611,14429667463),(623,122408351372412926619615298),(625,12282405021),(626,2515266406971510306941989988876316),(632,9335079445721964413122),(633,1013427026764472460),(639,1135030266232520860),(640,104579721136910600143331354),(642,4612208489316584243260),(643,58491143595836943550005854831098126368),(644,76171477058551796005568664),(645,623994626103886146435678953666),(646,1026944424797077698),(647,15772336214),(653,12987084341976316444704),(661,194620672491619),(662,12416393279),(663,102266863714461),(664,15705358563),(665,1080980472493310064),(666,16242262243),(668,2454431560583041301546289728946210),(669,307042983687456028022492430370),(679,108202698242195238399959087),(693,911199133549168778855748345964),(698,7627077366491404415415201427030088),(699,13282196226605859799080),(701,72846525446946367144100034),(703,136905372827849),(704,76171514204273412018733236),(705,136355080093896),(706,136352126951544),(708,16174669996),(723,16711647415),(724,316947410474810426097557692478),(725,499769),(728,11745468573),(729,13429788193594314162220),(730,139104396075183),(733,16980517096),(734,16980041909),(735,1121528812595069101),(736,136128068501605072126751663333406916403206),(737,1135039063399415980),(738,1080994218401956012),(739,1135037413930541228),(740,1135039063399170220),(758,4722645732437975711782),(760,14698029195),(761,102266662264977),(763,837755852152774790),(764,4563859111255079386727093814100024),(765,12550545547),(766,9335133465825064108176),(771,549957784193497929607120731413282958934050),(772,102816686669997),(773,297140974714950986839901093940),(776,13724918087124272185396),(777,9335174031211019157688),(778,8523269561548874596490),(780,13624287371),(781,9335174029561080512725),(783,136903694917813),(784,132503634870449),(785,9150688575523980214422),(786,1135020365459718257),(787,1135043461982617780),(789,1026942225639629000),(790,63145794043468081231188187460934246448),(795,9187505471139035340972),(796,1121531012490952889),(798,16711983320),(817,62481180045575623294736281731837919280),(824,133052987965554),(826,14430101639),(829,27717009470),(831,1116994424628707480),(832,28992077886),(839,14351864145614343323654),(840,14698127502),(841,14315123789751604543522),(842,282280554021248159845097685010),(843,14942159955973048975366),(844,7600743172038122463310),(845,15089887040847405711394),(846,138554572284025),(847,9187577558973267247304),(848,309521584070549424160954171448),(849,3547439),(850,1058442130840731787),(851,1089957431687921697),(853,3514649),(854,3547417),(857,3350817),(858,14647165183078376472610),(859,3187043),(860,3187015),(861,117659825176662),(862,3186983),(863,11745312907),(864,4722888963654916128830),(865,38689426536200734379425806),(868,4746638506656493238599231621021722),(870,13087727702),(871,3186995),(874,1914089222441615402),(875,41376927422658410936198717563786805270),(876,1035947225669820618),(877,113813011087505),(879,3547447),(881,3350845),(882,80273610948709),(883,14647165200672710262850),(884,113643749955257346237980728),(885,3285347),(886,3318087),(887,14942313105852063088706),(888,15052993570294320398402),(889,1035908187906162790),(890,127006881923177),(891,1089951383434608754),(892,1139513520330776700),(893,262466865186225991416331452422),(894,15100256345),(895,3481935),(896,3514703),(899,118203473354823),(900,1044962122311327951),(901,3383639),(903,2596433184796258281169245700333590),(905,3514711),(908,9150593984536293769305),(909,3383643),(910,3416411),(912,3514715),(914,16980050077),(915,1080944184179867760),(917,1080990368231719014),(918,465519862226156918735029543055),(919,3514721),(920,702641815480746012),(921,4868288383326301830103629057163326),(922,1116972981198831736),(923,1053922586415644778),(926,856730678146176996341057290266),(927,1117015867253014617),(928,3449191),(929,1135039612953886923),(932,1040455770549117063),(934,8633733831765856927850),(935,932341339932147846),(936,3416427),(938,3481963),(941,118761685377159),(942,316947410622438421332469669935),(943,4612122917624927993888),(945,14429593735),(946,8855473062466562695215),(947,3481969),(948,103915594293390),(949,1117020814585495727),(950,3383667),(951,55617118538808251510825103),(952,3449203),(953,3039575),(956,12550586515),(957,123708951339206),(960,102814740168732),(961,1040449725315760270),(962,1080966725309087856),(963,1053939631262097546),(964,1026924631440097455),(965,122408203798455938494070850),(966,131953073455161),(968,927841585306451985),(969,38690090731581227435180057),(972,4722911482202137542712),(973,132506721845357),(974,138555110064257),(975,28186771518),(976,28455206974),(977,1139547609419415733),(978,102266997989527),(982,1135030265225281660),(983,1026919682899566764),(1000,702645114417979425),(1002,684627416971264024),(1021,8855446041970726715471),(1022,240188176162233725026115518486),(1032,12550864924),(1039,1058472370632253645),(1040,1135039055814991951),(1042,12765709902292852490266),(1044,6789090952341408055430),(1046,309519165923766794971609792538),(1047,927821796849270862),(1048,7896048721899956518998),(1049,981864992377716826),(1051,1008886590141939808),(1052,1080987068086222902),(1053,74962366951659658565591218),(1054,15101173917),(1056,23287824446),(1057,594245071879327059109264850984),(1058,38689574245281106435366974),(1060,16711590045),(1061,38689574245281106233901082),(1063,138550546104444),(1067,684626315781611544),(1070,2028466291749516073565333873770506),(1071,56826413423925238221193367),(1072,1116995522328051832),(1073,8486322008206566809616),(1074,9150292205975515480184),(1075,111829881547431942942285874),(1078,123157785485391),(1079,74962293200719308108980422),(1115,963870386151424146),(1190,118761685925959),(1191,255034388509275425107414999082),(1192,2941231),(1193,132506923163821),(1194,74962293200719308108980295),(1195,9150621011629736509529),(1196,9150666047626010296409),(1197,3449209),(1198,109412029908202684592807978),(1199,118761685901447),(1200,8412692696941886718105),(1201,13892796561),(1202,316949224343182217754622492704),(1203,13872496542763753201752),(1204,9298240005718076661856),(1205,44131105699797614385815567),(1206,14698537099),(1207,124806315090073),(1208,1080990364070625377),(1209,8633783376859517468778),(1210,3481959),(1211,38689869460746876463071270),(1212,12617949363),(1213,4464634545523806371902),(1214,13892722715),(1215,8043618171440365453455),(1216,127008023109834),(1217,1053921485226066017),(1218,13892804747),(1219,8670811983991209574535),(1220,91277699689437103546294314),(1221,8855419025868775497821),(1222,28723642430),(1223,13892788359),(1224,599232499111764944048062873734),(1225,118209782169742),(1226,136355079839911),(1227,16174653597),(1228,1135043461982617785),(1229,109962371203209),(1230,837771247731761298),(1231,9335137988668561154249),(1232,16980386011),(1233,14315123807345938333762),(1234,15101141145),(1235,8929206034605582499975),(1236,16711950489),(1237,14429659278),(1238,14429667481),(1239,1080977172481187894),(1240,13892968602),(1241,963850593868234838),(1242,1013428123927216264),(1243,819733753772818478),(1244,125909182128248),(1245,3449143),(1246,1040438178900009098),(1247,109412398870107956041179215),(1248,1134987379708313724),(1249,102264380407942),(1250,102265118744710),(1251,9298010295745849467036),(1252,1135009373028253852),(1253,1139536065151385753),(1254,1941677),(1255,127008962429102),(1256,102264245985359),(1257,1117024662808698958),(1258,1117024664687747178),(1259,1035947225669755014),(1260,3481903),(1261,8264798949191549976654),(1262,13893197963),(1263,1117024663614005338),(1264,927825092631789585),(1265,3383607),(1266,3449175),(1267,3088727),(1268,133053592068210),(1269,819735405792378934),(1270,13872784779737511657576),(1271,4722830383871055749134),(1272,8929260079443331440723),(1273,21435890738124688206222996670974730254),(1274,1026919682832187531),(1275,14698274955),(1276,16979976365),(1277,3416445),(1278,113811198787734),(1279,1695883),(1280,13892796555),(1281,13893066891),(1282,8523422686684984516783),(1283,1117015864971198593),(1284,113811266068650),(1285,1116971881083052111),(1286,76472970819354333613318338),(1287,10336018579),(1288,12550611091),(1289,76473745650164369412513973),(1290,15101255833),(1291,102814740168794),(1292,102816082477195),(1293,14430003350),(1294,132503769120943),(1295,14698602643),(1296,227808473537925018619830550550),(1297,8633859946850014077069),(1298,127008023109774),(1299,136904567431383),(1300,1135004421198839854),(1301,1139536065151434946),(1302,9187528005075795230806),(1303,138555109933185),(1304,136355549806721),(1305,2941271),(1306,136904298651801),(1307,123708951339183),(1308,9150670554528803823816),(1309,16980517037),(1310,1135039057694302232),(1311,842269348726947979),(1312,1035945575462789254),(1313,8412728724089839616198),(1314,15503745190),(1315,132502896615590),(1316,13208413754460270542886),(1317,8486321992267675230262),(1318,121508115734677),(1319,8634085096041432768608),(1320,73148498426729669506531502),(1321,8855364977177434046561),(1322,134702658117778),(1323,16711983288),(1324,132505715417264),(1325,819741454247182390),(1326,1135030266030686301),(1327,118210050629785),(1328,127007485706375),(1329,16174678121),(1330,1026944424797028505),(1331,1116994424628682904),(1332,14497276099),(1333,1080983767000817754),(1334,1695939),(1335,9150598488686012580020),(1336,14429692051),(1337,9298010295746184970396),(1338,2454451367623817491130021256298518),(1339,13893157003),(1340,1135037413930401964),(1341,113809588076679),(1342,3121529),(1343,14429569159),(1344,2028448957264014187361744988487686),(1345,2170465435547780508135207559380998),(1346,15533207919153485086776),(1347,131956429406394),(1348,102266796662930),(1349,3416435),(1350,102814606057614),(1351,968382784086392978),(1352,7158178969948368552070),(1353,8855473083357954695207),(1354,16175136943),(1355,138554573062273),(1356,13651153631026661179442),(1357,1008926723457204320),(1358,1053944579265749130),(1359,14020088512500852293692),(1360,10335928343),(1361,13893189767),(1362,13208332681418425950255),(1363,13892763783),(1364,74962256100039186598527120),(1365,14020592919508079771708),(1366,129207314800782),(1367,131955220938849),(1368,38690090848697359949873208),(1369,1400971),(1370,1121500223614935217),(1371,14698340499),(1372,9150666050929376960608),(1373,981886983818158173),(1374,16175136817),(1375,9298248997517256466510),(1376,873797845257437327),(1377,1013406683383341196),(1378,14020088508102268911676),(1379,11208343687),(1380,4722780864068645797914),(1381,604188189753717388217981264050),(1382,599232802892935526924194168989),(1383,133053121708095),(1384,118211594215559),(1385,8412710711340798935190),(1386,13893189807),(1387,118761685573767),(1388,118211594494102),(1389,1026944424528593053),(1390,9150670557827942875336),(1391,8412728726839155589314),(1392,4722803382616941117472),(1393,9298244509318241878237),(1394,4612231017210124419128),(1395,5111783787408652626005325860470984),(1396,8412728729038447247554),(1397,118761685434515),(1398,12013715603),(1399,27918336062),(1400,113643749955257344492765209),(1401,930969599781064652067789275161),(1402,1026944424528675010),(1403,98967590469656),(1404,38690090862199362336251929),(1405,4722929496601989447742),(1406,4612231017210392854588),(1407,1507377),(1408,16711950551),(1409,4612122918174683807776),(1410,1482928),(1411,188022327369750),(1412,900803498089742475),(1413,2028466290842674116885172300431366),(1414,38690238436166247341850686),(1415,8154442781860312883387),(1416,123709488259223),(1417,106390195055573522660458525),(1418,1116996073896181912),(1419,9298280542513307254996),(1420,10335953035),(1421,58491143595840572172175143684769849376),(1422,128654941454442),(1423,1117016417008984216),(1424,4722911475605067776056),(1425,10403078286),(1426,1204366),(1427,38690238350584107506073629),(1428,188030850195478),(1429,1507501),(1430,1080981564085100561),(1431,1121529356780191841),(1432,1040450824827379878),(1433,1878051628255887386),(1435,1932092624492609558),(1436,15638208713),(1437,8965946382771606093944),(1438,12349530259),(1439,125356406571179),(1440,10537255051),(1441,132503029923886),(1442,1135039059573702785),(1443,1035948325181448397),(1444,9298280541410641150081),(1445,117660294545494),(1446,1121528813870399670),(1447,1121515066753458342),(1448,4612122917624525439038),(1449,99516339609744),(1450,13577348635934797389872),(1451,1121520016703504534),(1452,13356005721448725102666),(1454,8412728726838417309849),(1456,623989789920668042692085776523),(1457,1040449725517127830),(1459,13892763793),(1460,1013428126947156118),(1461,16980582641),(1462,1089999768187879590),(1463,1085491220087062704),(1464,136905372786861),(1465,1089951383904444530),(1466,1089972826193207410),(1467,15101288653),(1468,1089955232597753970),(1469,466993),(1471,69521204589670402503540930),(1472,1089967878390882418),(1473,136904298954967),(1474,1080987069697146934),(1475,1035929081647349934),(1476,130307229155533),(1478,15906644173),(1479,13208413754460270772294),(1480,1135043461982617789),(1481,13893189777),(1482,70126220951341723301773506),(1483,1540340479873966102),(1484,1089979973219795022),(1486,581901340111435754874072531138),(1487,1843289),(1488,1843293),(1489,1974445),(1490,614085967264501865862003212471),(1492,113261778665550),(1493,136355549880537),(1494,1843413),(1495,1040450275608510671),(1496,136905372827879),(1497,1228827),(1499,1228939),(1501,136905573990583),(1502,131957033582792),(1503,37783396502000237560561704),(1504,120958829699220),(1505,76473708761179824573751496),(1506,221199),(1508,1053962173465329862),(1509,1135039612953886924),(1510,14429913271),(1511,16617114724944771795730637837180223498),(1512,120956816359563),(1513,11611119761),(1515,8117522241875204046988),(1516,1053937981860438159),(1519,132502963724459),(1520,127000640020519),(1521,1044962120163614886),(1522,12282183833),(1523,981886983818403975),(1524,927837190817448070),(1525,76171514199766513923948765),(1526,9187564043226314367183),(1527,900817241850847366),(1528,2535600817311215543840439949131810),(1529,13893157009),(1531,1441853),(1532,38688983890914605919617038),(1533,103367400792108542938767439),(1534,76171514204273412018733235),(1535,1540153),(1536,14020088509750865256508),(1537,1089990971155439762),(1538,837753103239094305),(1539,12618009843415447429145),(1540,1085495068377850032),(1542,824254399454986286),(1543,96768768532615),(1544,113809789435950),(1545,12765628834750780792858),(1546,7158129430351393734795),(1547,16617195862012337906097615151594356742),(1550,69518621698681120282239015),(1551,2535581007851665260734022372622370),(1552,131953744789648),(1553,1261591),(1554,221207),(1555,15200693644017212915800),(1557,16174768301),(1558,136903694680181),(1559,136903694131257),(1561,1540145),(1562,4828247463051697865716831886419456869456289802),(1564,118211594018951),(1565,16174776465),(1566,13892722759),(1567,12618090910408166268950),(1568,819733754846912566),(1569,101167351947411),(1570,86321931640974),(1571,1085489020795371696),(1572,8117553796209653702795),(1573,118761685926041),(1574,12618090910408166268998),(1575,16174743697),(1577,309521584070549423609587621913),(1578,93694961032856553415557145),(1579,113809521000494),(1580,114852675792886373922201692),(1581,8929206035155875692742),(1583,1139547610225057986),(1584,16617195862012035563948715911860674566),(1587,16175136913),(1588,16174424169),(1589,1121523863249158325),(1590,8929061902373466046630),(1592,13318999609771288756258),(1595,1135039612953878729),(1597,72846340947973834312057026),(1598,111229772163813712088358960),(1599,2332717292293872877564855278870554),(1600,136901815623856),(1601,2535600816102142132265419658395682),(1602,8412728729037172129949),(1603,1044962122311057582),(1604,8929061901822569136274),(1606,136905572950073),(1607,616566986015765833424005963970),(1608,1117010367815549017),(1609,9187505488733838868674),(1610,70126220951343373106135234),(1611,16711549081),(1612,76171514204269013838307544),(1613,623997044361412295409798979800),(1614,9298280542513911234761),(1615,1117016417008943256),(1616,136904768684185),(1617,1139547610493149365),(1619,9187505493132153921730),(1620,1612416766616059942),(1621,7637771786870221488182),(1622,1135041812513849533),(1623,13651153631026661310546),(1624,100067437764751),(1625,1080983771161567322),(1626,1085463729074946190),(1627,981904030141407378),(1628,8486322025257252274310),(1629,120958493655094),(1630,8633913992245169733770),(1631,12550643854),(1632,13893157039),(1633,842273196279382070),(1634,12617949337),(1635,12147990681),(1636,12349513885),(1638,103916063924278),(1642,103916399673398),(1643,74962293182703810289180872),(1645,101716369547318),(1651,15975159617400802197518),(1652,14429937811),(1653,76171477234211975232454808),(1654,8265109701964690702432),(1655,873796744135131270),(1656,579425458483194356599268393094),(1657,579425458483194356600140841094),(1658,1008923976758403161),(1659,8633913992245169840270),(1662,8486470663288824971398),(1663,1008885488952279119),(1665,1040432681274695830),(1666,7158124910807975280774),(1667,13893132463),(1668,981902926401323098),(1669,8523413684433464967302),(1672,8486430115490425069607),(1673,1040455773166624934),(1674,986390583378591878),(1675,1080966174814380079),(1676,69823804979453883109982342),(1677,15369437304),(1679,96217066496016),(1680,8301886110267505574033),(1681,127008760782983),(1682,8264798949191550115857),(1683,8855446041971129401478),(1684,12013748371),(1686,963870386017198219),(1687,9297843626821280489496),(1688,873799495061913738),(1690,8486511180284925698087),(1691,9298244509316563935374),(1692,1121528813870399654),(1695,1228815),(1696,8855486618351999434918),(1697,1008919575893254240),(1699,12550643862),(1700,15503843463),(1702,1080990369440186470),(1705,1089968428347703312),(1706,1040432681274704047),(1707,1026919682966675591),(1708,68915929865480813361356946),(1710,102264245854287),(1711,113262181089377),(1712,8523413693231168536710),(1714,11745280135),(1715,11745304711),(1716,14698094739),(1718,131953878229009),(1719,56826413423925238221193362),(1722,131953878376465),(1723,96217603424391),(1725,1135026963334570077),(1727,963870387493060671),(1728,123155705282656),(1729,8265069166819131080838),(1730,131953878761569),(1732,12483723436),(1736,13208386729564038815782),(1737,9150287705671201398812),(1741,1080977169931051024),(1742,102266326630543),(1743,1008908581582119003),(1744,11745468582),(1745,1080992560543703057),(1746,102266796621887),(1747,1035927981665935530),(1748,1139536065151557826),(1749,968374534997622918),(1751,1121524962492252266),(1752,12550799531),(1753,1121530463741853880),(1756,12550561934),(1758,128106460790951),(1759,1080987065535692879),(1760,1080987069696835680),(1761,981884786002575423),(1762,981897974974726161),(1763,9298248963432396005392),(1766,131956429406352),(1767,6936818046562083356826),(1768,1135030815786868892),(1770,1121528813870096557),(1771,1878060425422848042),(1772,2810159),(1774,131957033476281),(1778,136901480038566),(1779,1116994972370542679),(1780,9150548930945954291766),(1781,101166815174799),(1782,132503836164269),(1785,1117015867252736089),(1786,9298212923638247186507),(1787,76171514204269013838340312),(1788,986394982230483078),(1789,7896134288640320413774),(1793,8929233021562488823895),(1794,139100570378413),(1795,96768768655499),(1796,1026944423790395545),(1798,8597218683924583137414),(1799,4746653365566915461945481910894726),(1800,16711647385),(1801,6457112607209724887118),(1802,1085467577835462710),(1803,15101288605),(1804,8412728729036769173657),(1805,68917073748282960992985282),(1806,84122774093878),(1807,10268844167),(1813,75264635309063060177043639),(1815,1121521666641985730),(1817,1058457524674879630),(1818,1035907085978312783),(1820,1053955570086527073),(1821,16175112368),(1822,9298194954321929101383),(1825,101167351849095),(1826,16711606448),(1828,75264635363083714307678375),(1829,113810930253963),(1832,75264635363083714307678358),(1833,16242204843),(1836,1117005966950203505),(1838,1026944424662884552),(1840,11745280145),(1841,114852565058373786857340957),(1844,8486353555403318927534),(1846,7158160955548516860042),(1849,564559297458000805906732892294),(1850,1026919682966675598),(1853,136351522848888),(1855,932346290217803914),(1857,846824135148410040490903928854),(1858,9298249001915302977622),(1859,13355924648408021327914),(1860,1135039612953886861),(1862,12617965749),(1863,139104395591853),(1865,119310837670039),(1866,828762948898177171),(1868,13651113095330339184727),(1869,68917073748281861346967709),(1870,1000293334364073782189368819741),(1872,9298276038910189863029),(1873,1089984369185931377),(1876,15235186860),(1878,125356406571175),(1879,1026919682631065734),(1881,8929206002164486258781),(1882,846777896760860839),(1884,9150404784419448447030),(1885,108203325485551235583762502),(1887,842270998262947987),(1888,170161290407195015609613930756355599433762),(1889,123314603015258981706301506),(1891,103367622207080622914215958),(1893,6936818046012461760659),(1894,1085495065290563751),(1896,1040432681274720431),(1898,118207701737496),(1899,9187564043226314096814),(1901,2072765),(1902,599230684468377668925912498208),(1903,1974501),(1904,8486484121854260568154),(1905,8265123242997524987979),(1907,16980017324),(1909,139104932536492),(1910,2072805),(1911,1085497268139172025),(1913,8486322025807343607942),(1915,98967590404112),(1917,67707889381477186628796509),(1918,1008926175781945437),(1919,123157383315552),(1920,126455918198886),(1921,47153494062834282639663137),(1923,6641602571443454615585),(1924,2028471242602572963435951522136070),(1926,10335936647),(1927,12617900177),(1928,113261912113215),(1929,12617883793),(1930,113812004118673),(1931,7895913608963064643670),(1932,10537345171),(1933,11745312913),(1934,1914089222441812010),(1935,932341891634380939),(1936,8523413693231168536719),(1937,7707845544853093525944491200749654),(1938,10537279627),(1939,309517654397539365418002784281),(1940,7895994673756424454230),(1941,1121530462734844057),(1942,1026944423119003801),(1943,8486434619096563007630),(1944,117660429033558),(1945,963866538062061654),(1946,41210631956251515439571128432574267536),(1948,136905506881717),(1949,70729023424464184121835655),(1951,103916332564659),(1952,16980385949),(1954,16711647413),(1956,1085485169819435024),(1959,1121513967577301078),(1960,114852675792873176225456179),(1963,1121521666642108610),(1964,1121521666641903773),(1965,14020538874663015440444),(1966,981886983818297482),(1968,963867638647095382),(1969,136905574064281),(1971,131957033582809),(1972,103916131229862),(1974,623987672972052396215984635936),(1975,9298276025712023183453),(1976,927840490828341265),(1979,1080992560543703119),(1980,1080992567254663265),(1981,108202661326189092844003375),(1982,9298086840444423774301),(1983,1089984369185931361),(1986,842269349196734606),(1987,127006680727726),(1988,12618469225971206258775),(1991,1040450275608486038),(1994,1090003065044353121),(1995,131955221282913),(1996,13208332681419566997542),(1999,1121515067156136117),(2001,131953476337776),(2002,9298212975316300472413),(2004,8523413675636834746439),(2005,1121529913448792245),(2007,125356406612139),(2008,108203104088588605979025455),(2009,1053910490579599466),(2011,886401642303803698614343491631),(2012,138554572284001),(2013,16980025497),(2014,1080963428250927248),(2015,12215238719),(2016,1134986279256989775),(2017,12550774929),(2020,119858848432218),(2023,7895891089862395871265),(2024,16979959953),(2027,9150593986187239162008),(2028,8486186877131357364311),(2029,9298122867041077305433),(2030,98967925956720),(2033,8855139800492855271457),(2035,8929075414271926919334),(2038,9298140877040802078813),(2040,1080994214576504976),(2042,136905640829109),(2045,98967590502428)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c21bcc6770bc1 0x95c61d8b051a42 0x6343e580c71282 0x24543f986a71032) (w 0x27a445240c78302 0x177412a8b750642 0x148c2908b5d077a 0x60448a88c7124e)) (q (w 0x26465a43d3818e 0x147c526813a8d4f 0x15c42b78ec0949b 0x252459087990856) (w 0x13c41d789051592 0x119c5ae8ae9099a 0x50c29189a50a42 0x24944638927030a))) (q (q (w 0x60448a8847118a 0x1a2429682c30402 0x250406382e5128e 0x4c4291456f87a6) (w 0x31c0c089150ade 0x19ec3c741319656 0x229259ac66b0adf 0xd4c2904b5b8cae)) (q (w 0xd4e2d2867b0f1e 0xbf44a48b5b1276 0x24540988b750642 0x31c0858acf0302) (w 0x272c1e989410d12 0x24544638927128e 0x31c4d480c70302 0x2fba085c181122a)))) (q (q (q (w 0x19c414c8139005e 0x42c0c48523094a 0x4c45ba83250642 0x31e0638181122a) (w 0x142085c0111829 0x2cbc4a340518716 0x2740d341318d16 0x180c4f38af08303)) (q (w 0xd3c66043d39d8e 0x2bc61cc818a93cf 0x2b221b7c36f1981 0x101425f4b2f880a) (w 0x2d96744817c96bf 0x2dd6009800d1ce5 0x7e40fe809d1c95 0x7ec5ec8e4a96fb))) (q (q (w 0xb8c59f4b8b95aa 0x2e6e07e845285c7 0x15fc1a68bb1103d 0x1534519844e8aff) (w 0x304a519c1c101fa 0x15e40434ba78e42 0x2b7c1c48c94976b 0x133425c4bb9869a)) (q (w 0x27ce1ab89f2978f 0x22ba30ac2d70c29 0x15c3474bd594d2 0x2f7632488be97b7) (w 0x6a5cac0871729 0x21c25fac0150032 0x12ea605c89f13de 0x10142294c15880a))))) (q (q (q (q (w 0xd561aa854a9833 0x92260dc68511c5 0x1c4c229424983da 0x15be2b786669853) (w 0x3c3a1afc35f15dd 0x55c7944c318612 0x63466287e2986f 0xb7c3268cea98a3)) (q (w 0xc1432c832105c2 0x5340574c5d912a 0xa545828c5d197e 0x2be44a83050642) (w 0x5cc17d86571445 0x20240a682950516 0x1f8c05788e7031e 0xc14126832105be))) (q (q (w 0x3f0c35d8895160a 0x1b543d040af912a 0x20246228f168dab 0x239c7e787bb0322) (w 0xc246b74a23815e 0x19c5f28895188b 0x331c51189b300ca 0x1eec0c888091e32)) (q (w 0x288e05788e71f9e 0x4240c2814d1129 0x6447e788091446 0x288e05787bb11ce) (w 0x331435d82551659 0x234405787bb0646 0xc1418386ba965b 0x263c44a8b2d17cb)))) (q (q (q (w 0x5347868cbe965b 0x1aec3448f6098bb 0x2252631c8f5009a 0x1f8c0c6880918ba) (w 0x2cb605787bb165a 0x20240c681710fc5 0x288c05787bb1e62 0x169c16a8c629447)) (q (w 0x288e51183230642 0x317644a86851695 0x534631c85f0309 0x1f8c7d7818d1012) (w 0x1eec47582e505c2 0xc845118895015e 0x56c6b74c658646 0x22545968a111366))) (q (q (w 0x288c4758b151f5e 0x482632cc650646 0x20240a8818516a6 0xc8463282df18a2) (w 0x225459680af0f76 0x2be44a8be51446 0x146a0a8ccc71add 0xdc09d4a2389a6)) (q (w 0x12c05e80bb02d2 0x110e22180f08277 0x3eaa596c29318d5 0x1d543d04c5185c2) (w 0x31ae329889498cb 0x15be2d286850add 0x1534637c9750f41 0x31ce5f283208a9b)))))) (q (q (q (q (q (w 0x2252418c831030d 0x2545564c7398e6 0x31d629a8c86955b 0x30cc2f64c798cae) (w 0x23dc342885b1afe 0xb7c35d4c8b88aa 0x28444c78830994b 0x27bc03f808311a2)) (q (w 0xc8c7e1823f0f76 0x2a1463c483190b6 0x23b46358e850f3e 0xb0c6bf88791062) (w 0x225422a88f70d0a 0x31cc17288f5194a 0x31e463e88ee9063 0x1e843b388950cae))) (q (q (w 0x115447b86851afe 0x23b46358c33150b 0x31ae42d88790382 0x3e41b14c7d9916) (w 0xabc2ea825d04c2 0x1d9c2d288ed0556 0x23bc4798a850dbe 0x195c32986810f42)) (q (w 0x22b4474889518fa 0xb0c42d8d7f10f2 0x115447b868518e6 0x30cc63588310fc6) (w 0x398207cc89517ca 0x30dc0c2436381e6 0xabc0798a190312 0x26ec07c8879112a)))) (q (q (q (w 0xb0c63947678f3e 0x8d444a47678ece 0x1d9e62e87670fc7 0x30c42d88f351629) (w 0x136c47388091e66 0x23d420684cd09a6 0x23dc47988ef01f2 0x1e3c32c88e50c9a)) (q (w 0x317428787e30cf6 0x3d3a418c8950ca6 0x2a1626d88090b62 0x1aec0f48247046d) (w 0x2c34300856b05c2 0x1d842d28831150a 0x317433d88f711ca 0x3e43f1864d0cb2))) (q (q (w 0x23bc3b381b9112a 0x2e8447340f98a1e 0x19ec3c78f23158a 0xc2c47b86850fc6) (w 0x143c47780f905fa 0x2f9419140f9912a 0x3e4478824f112a 0x1d9e1278da68ad7)) (q (w 0x14d23f1c2cd0f31 0x3d22418c8950cae 0x2a1611f82270106 0xb840cdc19b11e9) (w 0x1aec5f2831f0586 0x2392618c5d70aca 0x23d454c840b0cb2 0x23b45418ed704c2))))) (q (q (q (q (w 0x8a44f781bb037e 0x1eec35d808304fe 0x8fc12a8257150a 0x21e445688e9112a) (w 0x20c447980f911e2 0x1e7c3b886810d46 0x20c62b5885b1afe 0x163c2948a2d0335)) (q (w 0xb0c32c88e5072e 0x15942d18c310c12 0x23dc41885df0bba 0x23bc47980f911e2) (w 0x1e843aa867b0efa 0x15ac4688d7f0a1e 0x66e44a864d112a 0xf541bb8cb117c5))) (q (q (w 0x22545e587430682 0x23c42ef819b115e 0x66e22a858701f2 0x23ba22ac1430979) (w 0x66e44a819b0cae 0xc82287c67b0ef9 0x19ec3be88f513da 0x18243268e848c13)) (q (w 0x15ac6bf889517ca 0x66c2bc88f50aca 0x3ec2304c0f911e2 0x195c47988ef18de) (w 0x66c2b2860911da 0x216c6bf8879112a 0x2f947a7419b8ad6 0x2d2c34188f51856)))) (q (q (q (w 0x3e447888950336 0x1b5207cc8950ca6 0x311c290419b872e 0x182611a88708ad7) (w 0x8a236ac3b907a1 0xf8c76148319a2e 0x21e67d7832290b7 0x263244ac56b0a45)) (q (w 0x23d61ab88ad966e 0x29fa4f6ca5b0309 0x180c57d4a2d813e 0x2cde1c1862a950b) (w 0x11425a5c3d507ae 0x12f4478871f13ca 0x2ba43ce89030926 0x133449188c309e2))) (q (q (w 0x2ccc4ef471f88ce 0x1e7422884eb0e1a 0x1c7c24884a311e2 0x2d2c46e83cb0792) (w 0x3cc0a184cd08ce 0x6240c385210a46 0x148a1e4c07f1246 0xf541eb8521166e)) (q (w 0x124c506879c8e3f 0x148429189231186 0x1b644f988dc93bf 0x24c623388f11262) (w 0x228c4f9c65318f1 0x8fc12388691262 0x228a434c8871bba 0xb6c4348323060e))))))) (q (q (q (q (q (q (w 0x1fc44ef8fa31656 0x230c24e83b9094e 0x21a629085231246 0xb8419083051145) (w 0x1934451486990d2 0x244c1e488690f3a 0xbfc18086928793 0x277e75a8eca9263)) (q (w 0xce326879d0065 0x148a599c29b1c91 0x136c40a4b379696 0x31942ca4be5927e) (w 0x87433b85c69863 0x1e9c16687cc8cef 0x169c55a8324986f 0x264c7064c5d85b6))) (q (q (w 0xb5c73f8009130a 0x4545784993814a 0x33042cf838503fa 0x341c0e981a507aa) (w 0x7f2632c06f014a 0x28c2cf8dbd15e2 0x319405283d51982 0x36f4660459f80de)) (q (w 0x15e44c9859f047a 0x18fa2cfc1b1014a 0x16dc2bf4af19ece 0x250419b89468aff) (w 0x19c22dbc6850d06 0x19445654c6584aa 0x293e527890e98d7 0x3062637c4730f4d)))) (q (q (q (w 0x27c42274c1986ae 0x26c51f49f191ea 0x3460688912947f 0x38ea639c3ab11a5) (w 0x1a2c4b24c79849e 0x1a9404e8aae92cb 0x3441f28dfa8d4b 0x322e7478a2e98fb)) (q (w 0x3296453868b1131 0x3da65aca6d1155 0xb5c13586171596 0x2b2e126832481ef) (w 0x11cc665c0fd08a1 0x334614f8234999f 0x2c8e0528b231361 0x1b44e180a30311))) (q (q (w 0x33440528b231362 0x193455f4cd195aa 0xa7c7884abf8ca6 0x8d44294cd199a2) (w 0x334614f831919a2 0x56c0ab8c0d18ad 0x3042606c85310a2 0x30340c288510226)) (q (w 0x270a42cccd110b2 0x390c03285a705d2 0xaf40c482db1886 0x303633e804d05b6) (w 0x7447de85570db5 0x27247b482b9165a 0x270c62f814b00da 0xc9455a88911126))))) (q (q (q (q (w 0x303408c8d810b4e 0xb6c3148d1b1886 0x270a036c67d009a 0x44c62e88931402) (w 0x1b433e804d0232 0x19f4013806d030a 0x1b666888590c12 0x39b236dccd10c11)) (q (w 0x341c0c38189130a 0x216603686db014a 0x264c10389d707ad 0xb6c73f8009014a) (w 0x42c4d84207809a 0xbca4c9cd07049a 0x22ac0ab8d05038e 0x216403686db1126))) (q (q (w 0x1e2417d42f38316 0x1b446b82310466 0x9bc16088591126 0xbcc04f882f02ae) (w 0x1b6c03688591126 0x2164449806d1432 0x20bc03a88928467 0x1b6c11981190226)) (q (w 0x275a036c85900da 0x17d45fe411388b2 0x340c14881791c0a 0xb6c31482bd1ca2) (w 0x91c1924119809a 0x2ea2119c04d05b6 0x13416d8e491fea 0x3da42d342338466)))) (q (q (q (w 0xb6c52b8d5904df 0x1346f280d51156 0x13416d8233064a 0x84450442338232) (w 0x194429880f70f5e 0xc7c6aa8a570c9e 0x160207bc04d05b6 0x3f9c724866d0536)) (q (w 0xb6c6aa831f01ee 0x47410340f7809a 0x13416d81c90b02 0xfc03781a4823b) (w 0x602103c23d07ae 0x2bc45228207006e 0x31b406a8b4f0522 0x13416d811d1bca))) (q (q (w 0x6060528206823b 0x328c1c48bbd148a 0x379463680d5169e 0x39d2103c04d05b6) (w 0x81c72482310c3a 0x13416d8a57023a 0x8c430b8e74823b 0x47459d8de51c92)) (q (w 0x46411980f7048e 0x13416d8a570c52 0xcbc19883d881ef 0x4762ab83d68233) (w 0x295c75782150b4d 0xc9401e804d05b6 0x2cb2103c04d05b6 0x74402685a7023a)))))) (q (q (q (q (q (w 0x308208ec03d040e 0x854757420785b6 0x2541034233864a 0x3f9a08ec04d023a) (w 0xc9412985a71676 0x81e6f282db0c52 0xb6c08e8c21009a 0x8540bc411d809a)) (q (w 0x169c1468629064a 0x13416d82bd047b 0x2eb4521411d823a 0x8f616d823c8523) (w 0x3de07b811d1125 0x4762de82330b4d 0x295c46e868511c6 0x155c14842f385b6))) (q (q (w 0x8cc5c384a3165a 0x295c56585a70a46 0x379416d82bd007a 0xb6c52b811c8467) (w 0x10fc06680ec823b 0x187418787a3053a 0x8cc08e8a9681db 0x379415e803d05e6)) (q (w 0x39ea08ec0f705b6 0x3f44119cfa30d12 0x3202148c79d0b7a 0x47214ec31304a6) (w 0x47607b8291047a 0x148211ecc1b11b9 0x283406142f38ce6 0x272c324864b0a42)))) (q (q (q (w 0x248c46183d98a46 0xf6221fc79d1462 0x10fc34489291196 0x3dc4e9879d1462) (w 0x392474a818087b3 0xb6c2fe861d1ca2 0x10fe16d8b2a8303 0x169c6108b331ed1)) (q (w 0x47416d843f1f46 0x474610445987b2 0x35022fac3d905b6 0x191c1c48e930a6a) (w 0x328c3d18e511c92 0xb6c7028ba90c3a 0x29140c08c6c8bfb 0x60632382db0392))) (q (q (w 0x191c0c08a130569 0x17d43248e050bfa 0xf6416d8a57023a 0xb6c595884e8303) (w 0x3ce47b38c508beb 0xb6c7fa8db28bfb 0x28142d345f58bea 0xb6c52b85f51aaa)) (q (w 0x116434281811842 0x3dc08e83d905b6 0x9bc092817881ef 0x47631482db1bca) (w 0x3da4190412581ee 0x1a0c427418185aa 0x6041ecce7b04df 0x148c2908c4704aa))))) (q (q (q (q (w 0x3dc0928a2f196a 0x49408e804c824b 0x3754757411d81ee 0x49615e8b87007a) (w 0x32040928ded02f1 0x49616d8a570c52 0x295c09282551d59 0xae4192412585b6)) (q (w 0x49616d81250b4e 0x290c1de85570bb1 0x142c2718dd10a06 0x2d2c01c81d11d5e) (w 0x3b7c2918bad0a42 0x4940268a2f04aa 0x7442198bc888b3 0xf4401c83bb0b32))) (q (q (w 0x177c2ee899507ae 0x28bc65a8edf08b2 0x3dc08e8125009a 0x4962db8948823b) (w 0x281a219ca2f0099 0x11665b58a3b0b7a 0x3dc08e8b6b009a 0x14844cf84f08a17)) (q (w 0x166676f85231342 0x3dc08e850b196a 0x28ec2de8ba8823b 0x2382285c11d01ee) (w 0x17d602685b78d06 0xc9415c82551751 0x238c2fa82db0b4e 0x47608e80f70a16)))) (q (q (q (w 0x474285c24f0649 0x3a3c471461d81ee 0xb5416d85f50f5e 0x4741278e3b0c3a) (w 0x296428e45f581ee 0xf442c1886f0986 0x17744ca81c90b72 0x1ebc16d85df148e)) (q (w 0x322c1278e3b05aa 0xb5416d804d0f5e 0x17d4192824f1c76 0x3de07b811d049e) (w 0xce07b8c5d0065 0x161208ecc5d01ed 0x3a34137c30504de 0x6dc2cc44c387b2))) (q (q (w 0x130c2de84591752 0xcc07b804d1856 0x11c428d4033823a 0x476050818a81ef) (w 0x1cda168c54305a1 0x130e6b48e1f0be2 0x2c4a138c48b04e1 0x5408545f58d0e)) (q (w 0x7ae0f586a68217 0x288a30ec3191311 0x1a0c0f3466d8d0e 0x19ce3418af283cf) (w 0x9ba353cc5d040d 0x3b7c571426f8616 0x216676f8adc8db7 0xdda4c4ca6916fd)))))))) (q (q (q (q (q (q (q (w 0x21c64a437794da 0x267e31e8c98810f 0x1b24e9c3e900d9 0xd0466b49d794ea) (w 0xf4e34183d2940f 0x2c320dbc1b716e9 0x1a1c5934a198d0a 0x291e1358c6a9447)) (q (w 0x3b253ac63d15cd 0x1a2433140ed85c2 0x600180008cc7 0xe8a001c69d0165) (w 0xfc08940b3831a 0xe8e5a4879c8227 0x1b0a34ec6891561 0xd2450346c38632))) (q (q (w 0x2a163418a84940f 0x112216bc2d71425 0x185c5234449976a 0x600280008c2f) (w 0x32001c6290005 0x4246bb400585be 0x291e66388789427 0x2ac668c8d231449)) (q (w 0x10cc02684591461 0x3bbc73489c88867 0x31dc33b85230712 0x1166026879d0866) (w 0xc8c16a825507b1 0x1164518c79d0642 0x24b41a684ed08b3 0x1a0c46784e909ce)))) (q (q (q (w 0x1964219804d09d6 0x2ad42c28a30956b 0x1164219804d09d6 0x2ad449488cb069a) (w 0x13ac27484ed09ce 0x2dba22cc433009a 0x1e7422c824f1196 0x139e219804d09d6)) (q (w 0x139c34188cf16dd 0x13ac3ce8459049e 0x148432a8433009a 0x282c1e444598866) (w 0x241c341890889cf 0x1f3c34187cc89db 0x91c3b483228b0b 0x86c10e838c9417))) (q (q (w 0x229c34188a8871b 0x5c60b884329463 0xb540b88bcd19d5 0x1164219804d07b2) (w 0x16f477341719746 0x5c65d1817105ab 0x3ba22cc3d90099 0x14bc0b840ef80c2)) (q (w 0x193422c452f9746 0x2e8c0b884e30a5e 0xa4614884e682e3 0x11664518689114d) (w 0x14440b882910099 0x10fc026c0330866 0xa4667f803282e3 0x31742de86130569))))) (q (q (q (q (w 0x13416d86291a36 0xa6c6d942b58a8e 0xad462e85a71392 0x13416d854702e2) (w 0x17c430a42b582c6 0x279461f8909156e 0x3cc11489490d8e 0x15540dc84670c2e)) (q (w 0x2eec15e80211f7a 0x8fc5028b2d0302 0xc944e4829b051a 0x18a468d8c5d0b4e) (w 0x58c33e804d05b6 0xad43428937119e 0x5e475682ba856b 0x13416d86291a36))) (q (q (w 0x2cac16a82b482f3 0x2eea15ac04d05b6 0x23dc4e484930536 0x169c62e82db1232) (w 0xad459582d5009a 0x1a340b1804d05b6 0xefc29042b58d0a 0x30844cd82bb816a)) (q (w 0x2eec7158e490712 0x28d40c0829b165a 0xb5448c88cf1392 0x18a468d85a71656) (w 0x1a14346804d05b6 0x13415a8c5d00fe 0x1fc15d42b582c6 0xf40288c2110d2)))) (q (q (q (w 0xaf45dd8e2b1c92 0x28d40c0828d0536 0x2cac16a8a971392 0xad44618c5d0b4e) (w 0xb6c3148d1b02c6 0x1a1440b4051809a 0x5e427182b5903a 0x13416d8b2b05aa)) (q (w 0x3a4c5b6405180a2 0xf143d182d704d6 0xb6c15f8de50066 0x1a147e0426b809a) (w 0x2c2215ec3c90577 0x14844de849d077e 0x28d43148d1b1122 0x2eec596838918ba))) (q (q (w 0xc9410a81790536 0x308402685a705b6 0x60414d8db31c92 0xb6c192821502f2) (w 0x32f20c0c04d0b4e 0x17e02f85630b3a 0x294216ace450099 0x184c16b81791c0a)) (q (w 0x13216bc04d05b6 0x1924135443398ba 0xb6c70281c902f2 0x350a135c2d7009a) (w 0x244c2de8179053a 0xf141358853004e 0x604028804d0066 0x2ff2135c04d18ba)))))) (q (q (q (q (q (w 0xb6c3148b871676 0x5c60b8826b009a 0x22cc02682db1a61 0x6040288203004e) (w 0x2cf441b429d84d6 0x9c0b8829d039a 0x14402682db0406 0x17a0b8c26b0302)) (q (w 0x29146778e43007e 0x7247688d0318ba 0x2d3a02fc04d05b6 0x303c73a8a5515e2) (w 0x5c402f86291a36 0x379415f80d518ba 0x1fec02682db1c86 0xcc6f282bf01aa))) (q (q (w 0x7360c0804d05b6 0x1340b882db1bd6 0x91c3b48c80853b 0x17c02685fd02f2) (w 0x226214ec29d02e2 0x93469389df02aa 0xa742c0829b063e 0xb6c6d9803304d6)) (q (w 0x71c026818100be 0xca02fc171039a 0xf140c08dc102aa 0xb6c56541558066) (w 0x1320b8c155009a 0x10cc0b881d1040e 0x55602f800902aa 0x244a0b8c6a70099)))) (q (q (q (w 0x80c01381710522 0x5c60c0805104d6 0x158c29a86a51b7d 0x356459d8b4f1d26) (w 0x5c46aa8247049a 0xcc1e28de5057e 0x13416d86291a36 0x17c00880150302)) (q (w 0x9c44c401182aa 0x55400881c90406 0x10cc135818100a2 0x5e415c85a68023) (w 0x13416a801104aa 0x9e6f68a1c8023 0x243c48a8a4f0a99 0x1367be8ae08067))) (q (q (w 0x2422028c1ed1b4d 0x109c207405f9bea 0x10f431340c98192 0x234c26988e282ab) (w 0x5e61ab844c82e3 0xec402e83c70df5 0x12ec54c80c50052 0x1c6c3b6844f0972)) (q (w 0x11c426984050e16 0x1761438e9c8053 0x37445c98e5d0a45 0x60676f8f2c818b) (w 0x31ea0e3ceb31291 0x4407c41cd8876 0x220c07e87ec83a3 0x6220bcc179089e))))) (q (q (q (q (w 0x5ca101c109005e 0x2cd2103c2fb051e 0x1b6a135c5dd0b46 0x2be2147c5d90cde) (w 0x18e433c4291880a 0xae61ab8eba853b 0xafe44e889109e1 0xb5600883151629)) (q (w 0x1ef216bc6ff0f41 0xb6e1f487c70336 0x240447282b911fd 0x2eac2914427920e) (w 0x10f600882348867 0xb6221fc4670cd9 0x257c4c083d700d2 0x32e065854a85b3))) (q (q (w 0x1542226ce530ac5 0x23d20e1c35d0386 0x2d0c1c344e381fa 0x1c844d187cd010a) (w 0xf6c1f0847b0906 0x1f043da8ae1131a 0x3732042c7a70f56 0x14a420744e7878a)) (q (w 0x304c3a3814503b2 0x120c39089750672 0xf841e5847b08e6 0x2d444c687a107b6) (w 0x172c04287c515c2 0x1a1c3e087b509ce 0x1e9c1cb87bf09c2 0x7662f18c9c810b)))) (q (q (q (w 0x1c043dd894d0799 0x2b844c6846708e6 0x1a1c25c83fb010a 0x1e9c1cb87bf09c2) (w 0x2163df86871082 0x2d642f286530f95 0xa1c13243399432 0x100415782b10cd2)) (q (w 0x1a3c373802b0856 0xfe438187050d9e 0x148428183af0672 0x1fc1e6837b175a) (w 0x14440c2818701e6 0x19743d587c10f6a 0x443d88397096e 0x1a0436f8701108a))) (q (q (w 0x50c57789fb0ea2 0xae4c687211826 0x61408687d10109 0x194c3e584050f76) (w 0x51c0a2802b0f7e 0x21143908c130286 0xae26d8163131a 0x3bdc042c2e105d9)) (q (w 0x161434287c91856 0x1ecc21e865d0056 0xec41db858e8057 0xec61a3857e8673) (w 0xede209848f08c1 0x3bfa1fcc68715f5 0x227a247c293043a 0x2212273c8a10a52))))))) (q (q (q (q (q (q (w 0x294797452f9496 0x15561bd8b8e8a9b 0xf322bfcc850a41 0x1d047bd45818e02) (w 0xf34361879f0b1a 0x2a0216bc35705ae 0x1004743805b06b6 0xf3419c837b0816)) (q (w 0xe5c42285291826 0x1c843d087550dfe 0x3c34348405b931a 0x1594250458d829e) (w 0x167659c85828943 0x23ec4928e9911d1 0x29ea29bc53d0a6e 0x1c4c227453d806e))) (q (q (w 0x1a2c3438fb28b4f 0x2404e80ce8b7b 0x7f40048ef2813b 0x93c6d38211019f) (w 0x173454245e5943a 0xb0c40888008b9b 0x144c572881a8bfb 0x181a289c80d0bfa)) (q (w 0x1ba42b88c830506 0x16bc30186890c62 0xa0c14383028507 0x16b437886ef0dc6) (w 0x2bf454287710b5e 0x200c3fc880f0f3e 0x1df43018a190d12 0x1a2423c847f0cf6)))) (q (q (q (w 0xa0e289880d1036 0xa0c33d85cd184d 0x206c30186890a26 0x100432a880a8507) (w 0x1a6c39d852b0d82 0x2a1414385af1906 0x200c3fc880f15fa 0x180c50c88150d12)) (q (w 0x1a24319862f03ba 0x1a24287860312f6 0xc0e1418b9f1036 0xa0e1818ba10505) (w 0x46c26281930035 0x3aa469c4303822a 0x95464b44c59d5a 0x123420989888a1f))) (q (q (w 0x4545b144138686 0x28404d81a90836 0x294512448d944a 0xc3418880168a27) (w 0x322417a82c08b5f 0x11346b0800b007e 0x3f6448742c19ca6 0x1afc04f89c2889b)) (q (w 0x447df45cd830e 0x11cc07e87fc8bfb 0x325c4534607831e 0x27ec3d98a9f049a) (w 0x2884386819102ca 0x17f433e8c3f0e1e 0x21c420286070fb6 0x31fa309c4d30022))))) (q (q (q (q (w 0x2b2c3d981911766 0x14b42fe861301e6 0x21c420286070fb6 0x2722309c4d30022) (w 0x119c39f83211f3e 0x181c3ed852d0c26 0x197443888a5080a 0x58c26985110022)) (q (w 0x443278235088e 0x93c1268d848c0f 0x195c03c85fd064a 0x181e008860701f2) (w 0xa8461f87731531 0x1df2150c405054a 0xa8431986a10052 0x19f4453873f0c06))) (q (q (w 0x21c441380f90a22 0x16c46c440298022 0x17f445280291092 0x161c21e88010c9e) (w 0x46c4e140298c0e 0x17346ce814b0312 0xa432b880114e2 0x8ea014c5fd0c0e)) (q (w 0x44126809303a6 0x274c3d942a18016 0x93c12688a3054b 0x61c59289c30216) (w 0xf4a085c5fd087a 0x33243ed88a70586 0x2f9c6b380f91092 0x42c6078a7f1aae)))) (q (q (q (w 0x2274008864f114a 0x10f40c480f3030e 0x35b2085c4b70bfa 0x314c3ed43d3849e) (w 0x21c403c852d01f2 0x10f4008864f114a 0x93c4e988a28c0f 0x1ecc4538607064a)) (q (w 0x17f421e810b0126 0x24c1e987b28c0f 0x184e6ee852287a7 0xebc0a38c350e29) (w 0x119c24e8a21187e 0x37543098df7080a 0x200455d80fd1b4e 0x16bc3ed80f903da))) (q (q (w 0x325c16180790c6e 0x181c1e983250646 0x36743d9864f114a 0x21c444c810b0126) (w 0x226c447889d1122 0x12dc014843d104e 0x17f4008806d0cba 0x51c61a87968053)) (q (w 0x228c015882d158a 0x209c0368c091586 0xa4450888f1136 0x1e407c80fd0586) (w 0x2004438852d0fb6 0x119c10d82fd1576 0xc8c291849d075e 0xb846c485b1048e)))))) (q (q (q (q (q (w 0x227425b85fd0022 0x369a085c5211122 0x148a1e9c2111baa 0x42e08586078c76) (w 0xf9445183d30645 0xb846c4824700da 0x42c44c85fd0022 0x6c40ea89c88217)) (q (w 0x75608585fd0cba 0x1b456583e90055 0x212440080291142 0x17f408581d51b12) (w 0xac54a88a28057 0x15e42f2402b8bfa 0x9344e841d58022 0x75445183250bcb))) (q (q (w 0x17f4036810b0056 0x93415240298052 0x42e19285fd0057 0x42e085850b1145) (w 0x2c143d741d58bfa 0x19fa152c89d049e 0x75401480110a5a 0x299c15288a30056)) (q (w 0x4401481d50a5a 0x4411a80298bfa 0x38ec58284448057 0xbf4015826a854b) (w 0x1ebc1868a5d145e 0x197450e8e3b004e 0x33c6d34027896e 0x177c013857907a6)))) (q (q (q (w 0x9e1528011143a 0x15e431b8bdf1b4d 0x9e0138e3b0022 0x2ce059842d024d) (w 0x46c067c15b0ded 0x1bda135c189030e 0x6140af815b0566 0x28e2216cce904d6)) (q (w 0x250468584930922 0xd3c2918af50a42 0x263438083cd1d46 0x19344828125072e) (w 0x14d449d88df0cb2 0x1bdc32b80990136 0x1fc5b9842d006e 0x231c4938ce904d6))) (q (q (w 0xf32216c011159e 0xe5c38089331f52 0x21ac46f898d05ae 0x26404d85351276) (w 0x1fc00888890cae 0x27a417d4445920a 0xdc092844519de 0x2b3c46381850c9a)) (q (w 0x184e21688f30022 0x21146098c611031 0x2ee426684f7075e 0x148c2908bad1266) (w 0xf341a8835706b2 0xe5c4c687010e42 0x249c492884711be 0x24ec29a8905118e))))) (q (q (q (q (w 0x184c3c38db086a3 0x26c05086f702ae 0x19340928351014a 0x1fc0088acf0cae) (w 0x212a1a8c42d11e6 0x184e4828125038e 0x331432b841f0185 0x168220fc521060a)) (q (w 0x18ac0e685530af6 0x148c32d8b311486 0x107a2a9cbad0a42 0x24cc2a9865717d6) (w 0x2d2c03f8cb113de 0x231c49385230a42 0x3194444823f024a 0x3c9453886f68aa7))) (q (q (w 0x10ac207457b8ec6 0x184c4228a19028a 0x111c2bd8819038e 0xac25b8125124a) (w 0xff4422440f9292 0x304a26bc02b09ae 0x50c4f8857b8dfa 0x1fc0c4818701e6)) (q (w 0xd842a38357079a 0x23cc26b86ef0e72 0xf741f18ea3081e 0x23141e28397137e) (w 0x1c4c38084b7124a 0x1e843aa898d0e42 0x103e4a481250056 0x1bda30ac011159d)))) (q (q (q (w 0x222230bc09f0132 0x291c17d46278022 0x33c0c346398612 0x33e5088b731c3e) (w 0x1a0c47986590889 0x25240848b79021a 0x18543268185030e 0x237c1a8813e888b)) (q (w 0x2de437b8189154e 0x1f2c222815f02b6 0x33e4a38a11019e 0x33c17289e90641) (w 0x89c0f08006819f 0x1a5413282410da2 0x4a415780c1003e 0x1b7c1428571024e))) (q (q (w 0x1f8c59086a30d5a 0x23cc23b86810f26 0x24944628847085a 0x251c166886b0c2a) (w 0x33c3f980111112 0x6ac0f0868e800f 0x268c11380c1003e 0x49c09482af0dde)) (q (w 0xfac2e982850ae2 0x1ab436f843107e2 0xab43f18b210d46 0x120c166868115c2) (w 0x211c4a38007122a 0x222430a8925118a 0x21ac06787f30022 0x254674826a800f))))))))) (q (q (q (q (q (q (q (q (w 0x380c46f87cb11e6 0x144457083e507ee 0x2dcc135401f8c2a 0x2fcc46f40c199d2) (w 0x23cc66783e5069e 0x1fcc00888890182 0x1f2c30a879f13ca 0x103c49d40c187ee)) (q (w 0x241406288df0cae 0x148c24e84e909ea 0x249c46385211eb2 0x15846ee8c20827f) (w 0x24cc1a782290372 0x1a044f788ad0d46 0x91400888890c2a 0x119c4a0886b0f96))) (q (q (w 0x10b4479813f0a46 0x250400380c1122a 0x30448a4007819e 0x1c07e88f3085a) (w 0x33c3f980111112 0x3d1443c40079282 0x4fe32689488183 0x31c4a080070d0a)) (q (w 0x135432c8904800f 0x78465f881883c3 0x1fc09880c7003e 0x71e32681c6803f) (w 0x78613282ff1ea1 0xb2402e86110cd1 0x7841568793058a 0x1a3c34b87750da6)))) (q (q (q (w 0x12f41fe840700b2 0x2bbc39089fb0976 0x24944628847131a 0x19344a481250c2a) (w 0x23cc482801d038e 0x56c37b80f31032 0x32fc216814302be 0x24540c38b250312)) (q (w 0x1fcc0088889003e 0x1c03f8941019e 0x7e14a8172800f 0x2fcc04a80350175) (w 0x162c065403584ae 0x176411f85650bda 0x24cc2d181c10bba 0x24ec4a48bed0512))) (q (q (w 0x195c32688f30a6a 0xfcc1f68e0308f6 0x2b843a089fb128e 0x23143cf8aef1dba) (w 0x444448615124a 0x1f2c48a83c50fe6 0x1c43580cf006a 0xd4269813e806b)) (q (w 0x2f6201ac905122a 0x311c5a585530cae 0x249c29085230b32 0x30ac008886b118e) (w 0x31c01a405d800e 0x15945f1403580ba 0x24cc0dc84771642 0xb844f78229128e))))) (q (q (q (q (w 0xc8411f8c650586 0x4444488c70646 0x7bc30a86810d46 0x10b447989e91876) (w 0x95c4f4832280bb 0xd402e89151efe 0x1c06787f310d6 0x193409240078cb2)) (q (w 0x1e0038131122a 0xd658282e70649 0x1142003c0071149 0x209202ec35708e2) (w 0x2645a040bb8722 0x33e04f8986818f 0xf9c4a082510f95 0x28c00388df07ca))) (q (q (w 0xf6003809f007a 0x1c30a89e71159 0x23cc701813101e6 0x2de401e86f7022a) (w 0x3c6c3e540a38a22 0x55c05188df07ce 0xf6003803d0dee 0x160a045c08b1efd)) (q (w 0x1d0c338859f0aae 0x330404c81eb1a6e 0x354a051c00715aa 0x28c09fc94107ee) (w 0x3c7c51f86570c9a 0x28e01e800703e2 0xf40f8808b1f2a 0xa9201ec0a3000e)))) (q (q (q (w 0x3b3469c408b849e 0x1afc00340a38af2 0xd440c341c782b6 0xf448a80d30cb2) (w 0x2e620e3c1c70dee 0x19340a1815f0c26 0x1c30a8cbf030e 0x195c01b803f1276)) (q (w 0xf601e8915038e 0x164c0ef8d530471 0x1f2c04b83d50722 0x29400341c7800e) (w 0x7ae01e88a483c3 0x24520f7c2cd055d 0x332a120c131024a 0x93c09f425188ee))) (q (q (w 0x7860f083d4827f 0xc9209fc13f000d 0x17746d382130c6e 0x440038927070e) (w 0x24ec2d281c684cb 0x237c04b83d51c66 0x1f2c132894107ca 0x4c43d08755000e)) (q (w 0xb420e3c13f0c2a 0xe1c2ee8da7160a 0x1c0e383f71282 0x22920e3c011027e) (w 0x71e0e389490c9a 0x2c1461d821d0ce1 0xf944a085dd1efe 0x22b2132c13f11be)))))) (q (q (q (q (q (w 0xdac479847106c6 0x177c4a08a491266 0xf5c0dc834f132a 0x1d0400380970476) (w 0x4fc30a81310f3e 0x4c613281c7128e 0xfdc4a0876b0bbd 0x71c13281310f96)) (q (w 0x1dea098c007027e 0x148c48a413f86d6 0xf43bc41c78262 0x381c30b821103fa) (w 0xc8c5ad823b046e 0x37e4309403d800e 0xabc07981850286 0x90446f86810dbe))) (q (q (w 0x84418889f91412 0xf40dc81cb0ce2 0xc8c1928b050586 0x24ec0038615118e) (w 0x2224098891516b6 0x29438f403d8022 0x245449383e911be 0x93c4a08d530262)) (q (w 0x237a01ec007007a 0x231c2b5426589c6 0x1c1278131122a 0x147427885c684d7) (w 0x17746d3821304d6 0x1c4638927049e 0xa7c01e8131122a 0x3c3c0f08ea284d7)))) (q (q (q (w 0x19ec3c78ac505fa 0x13c431589490482 0x18544638927099a 0x24ec0988915000e) (w 0x14840e3826b1282 0x9920f0c131122a 0x119c1c188f31982 0x1c30a852315ea)) (q (w 0x38243f9803d1266 0x231c09889150682 0x2962120c1e1124e 0x1a244a08265849e) (w 0x249c2918c5f128e 0x24540928007118e 0x4960f082410262 0x4c448a82650a45))) (q (q (w 0xb3434e41e1800e 0x382429187f308ce 0x7844a08e2f128e 0x185446389270682) (w 0xf44998131122a 0x1a7423381c683c3 0x71e01e89330c2a 0x2e0432b857f0a11)) (q (w 0x78414f88c7124e 0x494098891512a6 0x1a120c007049e 0x71c4a082410b6a) (w 0x3a8a0e3c629024a 0x4f424a849f173a 0x19c44a0829903d6 0xc94190824f048e))))) (q (q (q (q (w 0xb0c16687f31596 0x245400388c7124e 0x784092803d0262 0x2cb41904131838e) (w 0x2ef433881c785c2 0xf4003824f048e 0x786098894703c2 0xc946d381ed0c6d)) (q (w 0x784003803d124e 0x4c44a38125053e 0x3bc0c340078c4e 0x97c20185ee807b) (w 0x1d5c3ac868f0dce 0x76c2e785b30a76 0xdf402c80250416 0x1a8c6c8822b0bda))) (q (q (w 0x2a2c3d089750d02 0x14a461883b315de 0x59c0b28a9e804b 0x1924697897a80b3) (w 0x193c00340ef8fea 0x26043f680ef024b 0x1f7c56f8467073e 0x1f8403684930fd6)) (q (w 0x12445c6885881df 0x124c3f587df15be 0x1a745bd85d48263 0x4c43f885670b4a) (w 0x1fdc341867b0ec2 0x1fbc03684670c8e 0x4c624987f50fda 0x18144ba85550195)))) (q (q (q (w 0x1a242b3897b0f42 0xebc23384470fd2 0x1fac3ef806d15be 0x32e00384930fea) (w 0x164414382050a71 0x1e3c3aa862f0cce 0x19ec3d084290efa 0x1a0c5728a850d82)) (q (w 0x21643fb85a30c06 0x1fac3ee87d31786 0x1fb429487f5075e 0x59406587f082cb) (w 0x1fb409880070a52 0x2b7c249849108ce 0x1fbc3f587df00da 0x1f7c56f87e1027e))) (q (q (w 0x281c11040cb8fd6 0x4c407787f08263 0x1f84065839f1302 0x1fac3ef8adf0926) (w 0x3be306885a8197 0x1f6a098c3750a41 0xac3f2413f8cae 0x1f6c32686590fee)) (q (w 0x59e51587f682cb 0x12443f587df1455 0x3a4c69f8bf883c3 0x18bc2b2855b069e) (w 0x1a0c1cb867b0efa 0x14d43fb87e50c06 0x194c3268659000e 0xf1424987f508ce))))))) (q (q (q (q (q (q (w 0x594065813f0fde 0x7b6328800683d7 0x15ba0f5c1eb0fb5 0x194409842058c06) (w 0x88606583c50417 0x5944bd860302cd 0x1fac3ef849108ce 0x1c24987f50fe2)) (q (w 0x5960f587ed0442 0x93c3eb808313dd 0x59e00887d9047e 0xc7c2f082fd1555) (w 0x313c2b287a702ce 0x1df43c782c30c5e 0x119c21e867b0f32 0x5940f587ed0196))) (q (q (w 0x7843fb86830fb6 0x1a0b2c4930fea 0x1fdc0b286030416 0x1fd406583c503c2) (w 0x59629180cb8926 0x26fa0b3c36b05b1 0x13444d141e18a52 0x29c43ea41eb899e)) (q (w 0x1f6a105c7631e4a 0x1f54044818702b6 0x215a110ced50ec6 0x2aa2120c0d108e6) (w 0x3f4443425f8022 0x37428d42658fe2 0x3f474140dd87ee 0x1a3444c426b8fce)))) (q (q (q (w 0x32945b582859146 0xb6634685bc854b 0xbb21a8c647000d 0x24f46158b1d1b5e) (w 0x2284326893f0d06 0x317c49f43839272 0xe0c2e5868513aa 0x22fc48f82d91222)) (q (w 0x226434388a885b3 0x29a152c2a50707 0x6140c38d2d006e 0x34c090439f8022) (w 0xe7c5f38be90767 0x95c1bc43ed8022 0x2d741c483ed1876 0x148427a84f909e2))) (q (q (w 0x16646d489a10a46 0x2274448821f08b2 0x1934448889d18be 0x233c34188ca86f3) (w 0xff60da83d887e7 0x40dd80f51505 0x1a8c356822901c2 0x238c40e87230106)) (q (w 0x24ac466888d0e7a 0x7940ce80110cfa 0x30e4021400185b2 0x1a0c430811b15a2) (w 0x50c21a841f0002 0xb0c14582fb10b2 0x1614029827f0642 0x8fc12b83d904de))))) (q (q (q (q (w 0x13a41de84cd0bba 0x2b7c29083af09ee 0x30ac32983f307fa 0x125406584910f3a) (w 0x119c1bc81df0926 0x12c41c4828e8003 0xf6421d8305198a 0x28ca021c79d1856)) (q (w 0xa3c7e48565080a 0x2bdc78085290cb2 0x4419b8e151762 0xaec1bb823c80a7) (w 0x14c5a240cb928a 0xb641928b2b0b8e 0x129c00880f908ce 0x3d61bc80010086))) (q (q (w 0x87c31d801113e5 0x3d41bc80010086 0xabc4f186a88577 0x99454982b501c2) (w 0x230444387f10f92 0x386008867d1242 0xef40708c2b00a5 0x7940ce83af09ee)) (q (w 0x4407c846705b2 0xde40008043094e 0x14e7ee80f50586 0x10ec0298bcb0a65) (w 0x10c07a863b0946 0x32a029c3790002 0x2d144968fc30c56 0xaec02985cb0d0a)))) (q (q (q (w 0xde400080430946 0x19dc2f083a280a7 0x18ec0298323060e 0xde4000804301ea) (w 0x41bc8043010a 0x16dc47140018a42 0x1f3c34287c88087 0x2234342888680a7)) (q (w 0x429140cb8022 0x3865cf8c3e8003 0x1d1207ac6dd0e26 0x1140e1835d005a) (w 0x313c54187b30102 0xb0c16282c904c2 0x3f407a82af0562 0x704447889b0cfa))) (q (q (w 0xb44d487da805b 0x224444e8f57112e 0xb644f8a31066e 0x139c0168b0101f1) (w 0xcdc2f185351dae 0x22a451886851146 0x441bc800110e2 0x213a000c2d9043e)) (q (w 0x2dac0428eff0d0e 0x1934517402d9856 0x193454b4045805a 0x600082a5008a) (w 0x11646786851185 0x24aa040c653000d 0x3ec207ac9210d0a 0x9da0cec61d12a2)))))) (q (q (q (q (q (w 0xa2c32681c38c8e 0x3c020f2c0110642 0x3aa41ec8ed7129e 0x19f4161828b1c2a) (w 0x96c000821f0022 0x222a152c255047e 0xc8215dc88d0d06 0x1fda152c1e5054a)) (q (w 0x2bb44ce42c58d0a 0x318a164c0110f4a 0xa2c17b82d98022 0xc841d1820f0592) (w 0x79619181e5054a 0x83e29184a71585 0x44145c30b1e7d 0x9e41748d28854b))) (q (q (w 0xc1c164427784ee 0x7941468325168a 0xb260f280110516 0x8545a282a503c9) (w 0xb260f2828d0592 0x4419b85e304ed 0x9de16481e5051a 0x441ec83071e7d)) (q (w 0x9de13b81e5051a 0x9da15dc0110575 0x9de0f280110516 0x4454b830b0385) (w 0xb41c141c3851a 0x70c152802d945e 0x14d20e1c1e504ee 0x442bc8ed718a2)))) (q (q (q (w 0xa4c6f68d8883cb 0xfec5ab4277864a 0x3cc07e85e901f2 0x26ec2c882af0cbe) (w 0x1b1436387511516 0x61a145c0110cfa 0xa2c115807f05e2 0x213c57b85290382)) (q (w 0xcdc1728daf19aa 0xc1418380110cfa 0xb413b83250586 0x9dc183826f0002) (w 0x24dc34189348457 0xa2e183826e84ef 0xa2c7808ea91dad 0xa2e0088307060a))) (q (q (w 0x14d476b88bb1129 0x8ac00883370bc6 0xf62115c21f005a 0x8ac146cb051746) (w 0x3b5c44f422b8646 0xb419b85e30a6a 0xbb4152c21f0022 0x3b5c12a8f0105c2)) (q (w 0xb419b85e30a6a 0xb26115821f0022 0xb84190830510e1 0x8ac16481c11c2a) (w 0xf4443b42c98022 0x21ec1c88397069e 0x14bc7ab85950aa2 0x220443a88851106))))) (q (q (q (q (w 0x2282174c3370022 0xbb658e8daf05da 0x2145d48e871f91 0x71c6c442f78cb2) (w 0xe441a783d105ee 0x6742ca85510aca 0x1b143a883370a52 0x19f411286c70e82)) (q (w 0xa941458320833b 0xbb40ce8f0105c2 0x1b1c3a8874105d2 0x3b5c16482250d8a) (w 0x19f419b85e30a6a 0x8fc12a821f0022 0x676000822b005a 0xd3c3c380091a15))) (q (q (w 0xe5c0a183cd05f6 0x24f2112c0111826 0x892145c93f0d06 0x1b14365871d0e02) (w 0x2ac40218083044e 0x31dc2908c9f099a 0xa2c2c280110cfa 0x33140008257047e)) (q (w 0x194c29a83d9005a 0x954137865909da 0x6740e1821f0456 0x15444aa8042805b) (w 0x1b1c3a887411d0e 0x70430e85290d8a 0x1c276802d04ee 0x8fc00086530cb2)))) (q (q (q (w 0x67414582bb0456 0x1c09880f8805b 0x6740168a308087 0x2dac3268ca4805b) (w 0x175c2dd4131805a 0x13c20cec02d0646 0x148c1c488591f0e 0x3b7c2dd8b6b0022)) (q (w 0x6740168131043e 0xb417981310a42 0x1a1449c402d8262 0xfa41e44131927e) (w 0xf220cec0531f72 0x3f416241c38ba2 0x896065801104ca 0x8ae7d1868d1dfd))) (q (q (w 0x128c08f8ae917cd 0x148479586410926 0xc84424829b060a 0x1141d18b4514ae) (w 0x83a13bc1870022 0xa2e78982530436 0xa16326802d0509 0xa7429184a3057d)) (q (w 0x193401683211fe2 0x3622142c285043e 0xa14129832105c2 0x8aa142c3230c9a) (w 0xa141878313005a 0x224444e8c5e8457 0x8ac142830b053b 0x6d40d982328457)))))))) (q (q (q (q (q (q (w 0xa1632684588467 0xda2115c02d0456 0x3d62152c02d0152 0x1e7415283a30366) (w 0xb41158a97008a 0x8ac2908a96854b 0x148c54b42bb805a 0xb40548d16858b)) (q (w 0x11446ec82268593 0xf4459b834f00fe 0x3e4574822507da 0x119c24984a30c56) (w 0x410f80110cfa 0x8ac54b80450f3a 0xb24112c523005a 0xa940548a97060e))) (q (q (w 0xe8c0d9879d05ca 0xb2615d802d0456 0x6cc0548225152d 0x1e7417282bb0746) (w 0x8fc115802d054a 0x8f2112c2c90646 0x56c0d68aa3057a 0x89416c815701f6)) (q (w 0x6cc15d82c90182 0x1143ce83a305c2 0x2a4016822b1f72 0x2a410f802d1842) (w 0x6d40d98b4481f7 0x8ac31f879c844b 0x149c6eb42a5805a 0x89c6b086c50386)))) (q (q (q (w 0x9dc03f8cb1011e 0x18ac5c982a5177a 0x4433e84930946 0x14840988fb90002) (w 0x8fc54b879d044a 0xa6c07d8053064a 0xb45a283a30642 0x8ac54b85230456)) (q (w 0x3ec029828b005a 0x8ac0168a970f3a 0x228c34288a88003 0x3ee18280c0805b) (w 0x4c600086571121 0x25d42a78c6907d9 0xd5c7ac84530e22 0x224c44f80fd080a))) (q (q (w 0x87c44e8871112e 0x1c32a86570262 0x4407c80010c9e 0x323c64d85208387) (w 0x87c0088579139e 0x8ae000864f0c92 0x148c40f8edf0939 0x4c411580010386)) (q (w 0x195c324802d1602 0x4fc000402d8002 0x1924000402d805a 0x161c5ee83f28263) (w 0x432b8a30827f 0x1e72016c131005a 0x4fc01682331396 0x33141ec413f8002))))) (q (q (q (q (w 0x4fc5188c2b04de 0xb44d4802d0262 0x187c64e834c805b 0xe0a09fcb6b1e72) (w 0x2dac01680010cae 0x70c3248a968387 0x28ba000c001005a 0x601680010262)) (q (w 0x84191824f0509 0x3e2016c67d0002 0x4c62338493187e 0x19f400089f90041) (w 0x70c77583208387 0xa32016cedb005a 0x84016879d049e 0x325c0e1c67d0002))) (q (q (w 0x93c4d48a968457 0x19f400080210456 0x672115c1c3005a 0x4010824f049a) (w 0x29411e802d0cfa 0x19f40008021049e 0x14345f3419d805a 0x128c0ce8187023e)) (q (w 0xc8418285230926 0x8945a283a31992 0x93c1238a97008a 0x19f400080210022) (w 0x47e11581c3005a 0x19f400082390041 0x210c342884c833b 0x12407180e50166)))) (q (q (q (w 0x49c22783af008e 0x70c233849d0252 0x89407a8045152e 0x2c1c355818d005a) (w 0xabc36e85230e26 0xad454b80cb0372 0x4010809300a6 0x11e11b802d0cfa)) (q (w 0xb0c079811501f2 0x6b42d882010022 0xe8c0ce809f0132 0x19f40008021064a) (w 0x11a024c02d008a 0x36c5ab80f901fa 0x2640d68049030a 0x8042d8819d013e))) (q (q (w 0x32c19282c30746 0x4454b8045147a 0xb433e80010042 0x11608f822b0386) (w 0x1146d383870385 0x40108011023e 0xb416240458cfa 0xc8c1088636808f)) (q (w 0x38ec02281c3064a 0x19f40008021049e 0xe8a023c0470093 0x12419183250422) (w 0x3d72024c045005a 0xc3418281891a5a 0x11c54b84a70022 0x2a72029c02d0386)))))) (q (q (w 0xc84029865513ee 0xe8c0228b3f045e 0x2a5c2498225048e 0x12412781c3008e) (w 0xb433e80010042 0x91c1128b3f01f6 0x70c0228049049e 0x19f40008021005a)) (q (w 0x195c1a98b1c8003 0xbf4182884f1f46 0x41238011046a 0x2941b289b0805b) (w 0x195c1f48ba90a42 0x22cfa31dee 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,129),(1,623994928667391393435467890744),(2,1026922431410020487),(3,1982578),(6,125356406571143),(8,183),(9,125356406571147),(11,125356406571155),(13,657604719695413264),(15,6936809037162194616460),(16,11677450286),(17,6126015639875800311292665824362536),(18,95792299224248597953014906984616354941461959855620130),(19,5050916749138959127952607618768987),(20,102262970736703),(21,8389353535),(22,76171182086290851149258927),(25,4908922549543589146268020377108518),(26,136351657099416),(30,56826155056903920744022155),(33,8302016731149977403478),(34,72543851053983017890840720),(38,5111677298569826727285816451121184),(40,8671005642625155195053),(44,114852565094406978030247963),(45,1427404240375257292179721552501433272480579598),(46,103367622153040725921095702),(47,9298212975317508284491),(54,639039),(55,13892935819),(57,8855446074956612452486),(58,12550791307),(60,14429921343),(62,7526974223339490459784),(64,1532018),(66,16711639221),(67,8560329705974532849870),(69,16174768303),(70,129206508986507),(72,127007485730951),(78,8486434621845811880075),(81,9187564043226314039467),(87,14362001441),(88,1121528263040417945),(91,6493952051612128206984),(93,12766061198457352970266),(96,136904500019371),(97,74962034905763282190721176),(98,76170739364449026380628113),(99,11745337483),(100,282280555386464868729455443995),(103,1058448728514551943),(104,8855446079355061403737),(110,7139947969495936618815935855919136),(111,8634085150470546735193),(112,12618586319561517883414),(118,76473745384423402216030359),(119,1010196855453372310602627276866),(123,106390195037559124419862560),(124,14362787926),(130,74962330121229603585056975),(131,118211795427475),(133,102266930847807),(135,9150666051479267909830),(136,102266662428847),(137,126458401448087),(139,532372856547274895651708911754),(140,13893132430),(142,113809789468807),(146,1925234),(151,8006576061755792933004),(152,846826250805483333048840445974),(153,6826088024929591238796),(157,65288488220254285113467015),(159,75264524628593670117408949),(168,465521978768750508364916793490),(170,1135043461982658740),(178,123709487775768),(179,1040450275608486082),(184,9298140911124588765262),(186,66498447057536491931697290),(187,66498447197157976588845200),(188,846820506821127387566534443087),(192,1085491218274820249),(204,80273610948643),(205,38689611206323248063561770),(208,203417369329699),(209,873790146729820294),(210,873792345753075846),(211,873796743799586950),(212,124804368777350),(213,14905419600110310195234),(214,873793445264703622),(215,873797843311214726),(219,1026919682832433294),(222,13208413748962376736809),(226,846849518089030855946956030024),(227,16712007861),(230,72846340947973834647601346),(231,100067236438150),(232,1753174),(233,126456052375686),(234,12483756095),(235,71032804631086303169601739),(236,9298280541962477576307),(240,896306371617738378730550288463),(242,9187564044875917074606),(243,14020088512500382474269),(245,117269494288334069109948482),(246,1794162),(247,93696215411453014768295958),(251,837765199746654346),(252,1053944579064430763),(253,1053937981860438154),(254,1053944578930204810),(255,1053944579064422538),(257,10268778631),(258,37783396492999086156791868),(259,56826413419416140163268748),(261,968360241749172248),(262,517250467903347459517702984790224400875586),(263,1121520014085726348),(272,118207701721112),(282,12550848575),(288,594278926598772041047759069271),(289,13577348635934796931113),(292,1058442131310518414),(296,12618117929805699014681),(303,9150666027836277719184),(305,1378131176279400466),(306,8855256894083166822423),(307,14942371661443848749073),(308,1080992567254974570),(309,56829405717592269223790770980137918519),(310,68915671597550781978534031),(312,1013429227600052344),(313,133605160050835),(314,837769598330101906),(316,1089971177462849682),(317,132506252230801),(318,1089973376620322962),(321,74959156763271189135605788),(324,4237315833064303522959802078134545244209348674),(327,132506856521949),(328,316949224343263281998092230681),(334,139104932864186),(336,126455582449809),(342,4722645736836559159318),(345,1089990971020664967),(347,13892821131),(348,886401642377635721902182555727),(351,1139534415615557818),(352,73148535446330701119840422),(359,963872585040011353),(360,15906275499),(362,1139547057247461528),(363,2596413379568870830008062401961998),(364,846779546363838618),(365,4746623632637671686579169576599594),(366,1139513521605910652),(369,9187505471138766872729),(385,7932780074412939157537),(412,199018786078797),(424,2072690),(426,13208337187768711700553),(431,4722888963653842223154),(432,194621209362531),(433,11745239063),(435,13893181575),(436,131953744543791),(439,127007485976711),(441,963883583378350214),(442,1094496220117393614),(443,1035945575932575944),(450,1049465171377447046),(451,136905372786864),(454,8892181920626211225745),(455,118209782366271),(457,2028466291749516073564784185065478),(458,13651153627726985224245),(460,842269348727054478),(461,32040223946947669726396443),(463,7896134300738774040720),(467,74961665795205130460053536),(469,846820508149126327687409426454),(470,1053962173263995018),(472,616566986015747811327707029698),(473,7896026203902222459014),(475,1094492921246458006),(486,1504245711217672206),(489,75264524452934591073083565),(508,4612208495364301094974),(518,114852565094406983399596124),(520,74962256293707715812933770),(521,9187573049875075080398),(522,13872496542762679066649),(523,1094495120403849351),(526,981902380739747986),(528,1089990970819895442),(529,1089990970954113170),(531,59487983428382150590640564383324520527),(535,15772278923),(537,136355549880545),(538,133055739748507),(539,1135041812513841332),(540,8855364977177434046481),(542,1531967),(543,12987485177736650776608),(545,995394484165582994),(548,75264524642109967430238414),(549,118209245290641),(550,8486511163792654278743),(551,1540279456911474710),(552,1540279456911376406),(553,1540278906820018198),(554,1558330689396105290),(579,2434136767347830231678982132613144),(582,1094501718279512271),(583,1067476269674209376),(587,9187568539678377894089),(590,9187505493132019597506),(592,1612416773058781282),(596,9187505488733100589209),(597,16175136941),(599,1117015867454570648),(601,819754100107386934),(602,9187573055923462799541),(604,1558296054712647754),(606,1558296054712582170),(607,1558295504352788506),(608,8855364977177836732550),(609,1053962719596781674),(610,9187564043226448298156),(611,14429667463),(619,38690238395621754725376079),(623,122408351372412926619615298),(626,2515266406971510306941989988876316),(627,1053968769125081187),(632,9335079445721964413122),(633,1013427026764472460),(639,1135030266232520860),(640,104579721136910600143331354),(642,4612208489316584243260),(643,58491143595836943550005854831098126368),(644,76171477058551796005568664),(645,16174743727),(647,136905372311705),(649,127008023109807),(653,12987084341976316444704),(661,194620672491619),(662,12416393279),(663,8634112154473641828406),(664,15705358563),(666,16242262243),(667,1666464917665529957),(669,307042983687456028022492430370),(670,13892771975),(678,1035941725963935914),(679,108202698242195238399959087),(698,7627077366491404415415201427030088),(699,13282196226605859799080),(701,104580384913433786791354394),(704,1932087675817869326),(708,16174669996),(710,14698127495),(716,1139543211977072834),(718,136355080093921),(723,1932092624492707862),(724,316947410474810426097557692478),(725,499769),(727,125357010428051),(728,11745468573),(733,16980517096),(735,1121528812595069101),(736,136128068501605072126751663333406916403206),(737,1135039063399415980),(738,1080994218401956012),(739,1135037413930541228),(740,1135039063399170220),(742,102266326696082),(754,837766849214947407),(758,4722645732437975711782),(760,14698029195),(761,102266662264977),(762,12987070831177165439005),(763,837755852152774790),(764,4563859111255079386727093814100024),(765,12550545547),(766,1425471),(771,136904835866809),(772,12214329398),(773,297140974714950986839901093940),(776,13724918087124272185396),(780,13624287371),(781,9335174029561080512725),(783,136903694917813),(784,132503634870449),(785,9150688575523980214422),(786,1135020365459718257),(789,1026942225639629000),(790,63145794043468081231188187460934246448),(795,9187505471139035340972),(796,8412557568608946045081),(798,16711983320),(817,7627097172625338603273428251639856),(822,12987070831177367224352),(825,113643639274792352479641625),(826,14430101639),(829,27717009470),(832,28992077886),(839,14351864145614343323654),(840,14698127502),(841,14315123789751604543522),(844,7600743172038122463310),(846,4464621029226359275576),(847,9187577558973267247304),(849,3547439),(857,3350817),(858,14647165183078376472610),(859,3187043),(860,3187015),(861,117659825176662),(862,3186983),(863,11745312907),(864,4722888963654916128830),(865,4722830383870988599310),(868,4746638506656493238599231621021722),(870,13087727702),(874,121509928083654),(875,41376927422658410936198717563786805270),(876,1035947225669820618),(877,1135039612953886941),(879,3547447),(882,80273610948709),(885,3285347),(886,3318087),(887,14942313105852063088706),(889,1035908187906162790),(890,127006881923177),(892,1139513520330776700),(894,15100256345),(896,3514703),(899,118203473354823),(900,1044962122311327951),(901,3383639),(905,3514711),(908,9150593984536293769305),(910,3416411),(912,3514715),(914,16980050077),(915,1080944184179867760),(917,1080990368231719014),(918,465519862226156918735029543055),(919,3514721),(920,702641815480746012),(921,4868288383326301830103629057163326),(922,1116972981198831736),(923,1053922586415644778),(926,856730678146176996341057290266),(927,1117015867253014617),(928,3449191),(929,1135039612953886923),(932,1040455770549117063),(934,8633733831765856927850),(935,932341339932147846),(936,3416427),(938,3481963),(941,118761685377159),(942,316947410622438421332469669935),(943,4612122917624927993888),(945,14429593735),(946,8855473062466562695215),(947,1085493966248730794),(950,3383667),(951,55617118538808251510825103),(952,3449203),(957,123708951339206),(960,102814740168732),(961,1040449725315760270),(962,1080966725309087856),(963,1053939631262097546),(964,1026924631440097455),(965,122408203798455938494070850),(966,131953073455161),(968,927841585306451985),(972,4722911482202137542712),(973,132506721845357),(975,28186771518),(976,28455206974),(982,1135030265225281660),(983,1026919682899566764),(1000,702645114417979425),(1002,684627416971264024),(1009,38690090862199910749888537),(1039,1058472370632253645),(1040,1135039055814991951),(1044,6789090952341408055430),(1047,927821796849270862),(1048,747788326140383911643862843406),(1049,981864992377716826),(1051,1008886590141939808),(1052,1080987068086222902),(1053,74962366951659658565591218),(1054,15101173917),(1058,38689574245281106435366974),(1060,16711590045),(1063,138550546104444),(1070,2028466291749516073565333873770506),(1071,56826413423925238221193367),(1072,1116995522328051832),(1073,8486322008206566809616),(1074,9150292205975515480184),(1075,111829881547431942942285874),(1078,123157785485391),(1079,74962293200719308108980422),(1084,125356943507627),(1098,132506252230832),(1115,963870386151424146),(1146,38689426653311919024750614),(1176,117270416639030957860732957),(1195,9150621011629736509529),(1196,9150666047626010296409),(1197,3449209),(1198,109412029908202684592807978),(1200,8412692696941886718105),(1201,13892796561),(1202,36574286124867380446691360),(1203,13872496542763753201752),(1204,9298240005718076661856),(1205,44131105699797614385815567),(1206,14698537099),(1207,124806315090073),(1208,1080990364070625377),(1209,8633783376859517468778),(1210,3481959),(1211,38689869460746876463071270),(1212,12617949363),(1214,13892722715),(1215,8043618171440365453455),(1216,127008023109834),(1217,1053921485226066017),(1218,13892804747),(1221,8855419025868775497821),(1222,28723642430),(1223,13892788359),(1224,599232499111764944048062873734),(1225,113811198713995),(1227,16174653597),(1228,1135043461982617785),(1231,9298280542513307295960),(1232,16980386011),(1234,15101141145),(1235,8929206034605582499975),(1236,16711950489),(1237,14429659278),(1238,14429667481),(1239,1080977172481187894),(1240,13892968602),(1241,963850593868234838),(1242,1013428123927216264),(1243,819733753772818478),(1244,125909182128248),(1245,3449143),(1247,109412398870107956041179215),(1248,1134987379708313724),(1249,102264380407942),(1250,102265118744710),(1251,9298010295745849467036),(1252,1135009373028253852),(1253,1139536065151385753),(1254,1941677),(1255,127008962429102),(1256,102264245985359),(1259,299615645461891783584133873686),(1260,3481903),(1261,8264798949191549976654),(1262,13893197963),(1264,927825092631789585),(1266,3449175),(1269,819735405792378934),(1270,819741453911638070),(1271,4722830383871055749134),(1273,1044962119693811886),(1274,1026919682832187531),(1275,14698274955),(1276,16979976365),(1277,3416445),(1278,113811198787734),(1279,1695883),(1280,13892796555),(1281,13893066891),(1283,1117025214175879373),(1285,11745468558),(1286,76472970819354333613318338),(1287,10336018579),(1288,12550611091),(1289,96217603448967),(1290,15101255833),(1291,102814740168794),(1292,4612208498113751253054),(1293,14430003350),(1294,132503769120943),(1295,14698602643),(1297,4612122915973915475997),(1298,127008023109774),(1299,136904567431383),(1300,1135004421198839854),(1302,14429839495),(1307,123708951339183),(1309,16980517037),(1312,1035945575462789254),(1315,1026924080610386073),(1316,13208413754460270542886),(1318,68010047157495888950247560),(1319,8634112177563386011744),(1321,8855364977177434046561),(1323,16711983288),(1325,819741454247182390),(1326,1135030266030686301),(1327,118210050629785),(1328,127007485706375),(1329,16174678121),(1330,1026944424797028505),(1331,1116994424628682904),(1332,14497276099),(1333,1080983767000817754),(1334,1695939),(1335,9150598488686012580020),(1336,14429692051),(1337,9298010295746184970396),(1338,623997044361407791259610415304),(1339,13893157003),(1340,1135037413930401964),(1341,113809588076679),(1342,3121529),(1343,14429569159),(1345,2170465435547780508135207559380998),(1346,4612231017211466842174),(1347,131956429406394),(1348,102266796662930),(1350,102814606057614),(1351,968382784086392978),(1352,7158178969948368552070),(1353,8855473083357954695207),(1357,1008926723457204320),(1358,1053944579265749130),(1359,14020088512500852293692),(1360,10335928343),(1361,13893189767),(1362,13208332681418425950255),(1363,13892763783),(1366,129207314800785),(1367,131955220938849),(1368,8523413693780991590574),(1369,1400971),(1372,9150666050929376960608),(1373,981886983818158173),(1374,16175136817),(1375,927844335696650318),(1376,873797845257437327),(1378,14020088508102268911676),(1379,11208343687),(1380,4722780864068645797914),(1381,12349464721),(1382,599232802892935526924194168989),(1385,8412710711340798935190),(1387,118761685573767),(1388,118211594494102),(1389,1026944424528593053),(1391,8412728726839155589314),(1392,4722803382616941117472),(1394,4612231017210124419128),(1396,8412728729038447247554),(1397,118761685434515),(1399,27918336062),(1402,1026944424528675010),(1405,4722929496601989447742),(1406,4612231017210392854588),(1407,1507377),(1408,16711950551),(1409,4612122918174683807776),(1410,1482928),(1413,2028466290842674116885172300431366),(1415,8154442781860312883387),(1416,123709488259223),(1418,1116996073896181912),(1419,9298280542513307254996),(1420,10335953035),(1421,58491143595840572172175143684769849376),(1422,128654941454442),(1423,1117016417008984216),(1424,4722911475605067776056),(1425,13892968595),(1428,188030850195478),(1429,1507501),(1431,38689869393186286123597850),(1435,1026944424931352718),(1439,125356406571179),(1440,10537255051),(1443,1035948325181448397),(1445,1026942225639661710),(1446,1121528813870399670),(1448,4612122917624525439038),(1449,99516339609744),(1450,13577348635934797389872),(1451,1121520016703504534),(1452,13356005721448725102666),(1454,8412728726838417309849),(1455,12765664862997775466522),(1456,623989789920668042692085776523),(1458,623994626214584622525451575444),(1459,13892763793),(1460,1013428126947156118),(1461,16980582641),(1464,136905372786861),(1467,15101288653),(1470,1053956124741828779),(1473,136904298954967),(1474,1080987069697146934),(1476,130307229155533),(1477,1053956125815570603),(1480,1135043461982617789),(1482,8560329705974331457736),(1483,1540340479873966102),(1485,12617964804669589348377),(1487,1843289),(1488,1843293),(1489,1974445),(1490,614085967264501865862003212471),(1491,15827788350986566361114),(1492,113261778665550),(1494,1843413),(1495,1040450275608510671),(1496,136905372827879),(1497,1228827),(1498,136905372786883),(1499,1228939),(1502,131957033582792),(1503,37783396502000237560561704),(1504,120958829699220),(1506,221199),(1507,1558366973212639306),(1508,1053962173465329862),(1511,16617114724944771795730637837180223498),(1512,120956816359563),(1513,11611119761),(1514,14497112150),(1515,8117522241875204046988),(1517,117570471080877648846643206),(1520,127000640020519),(1522,9298212941231439978587),(1523,981886983818403975),(1524,927837190817448070),(1527,900817241850847366),(1528,2535600817311215543840439949131810),(1529,13893157009),(1530,107212048482320),(1531,1441853),(1532,38688983890914605919617038),(1533,103367400792108542938767439),(1535,1540153),(1536,14020088509750865256508),(1537,1089990971155439762),(1538,837753103239094305),(1539,12618009843415447429145),(1541,69520097636362101646024718),(1543,96768768532615),(1545,12765628834750780792858),(1546,12765664863547799822362),(1547,16617195862012337906097615151594356742),(1548,103367400792108542871592982),(1550,69518621698681120282239015),(1551,2535581007851665260734022372622370),(1552,131953744789648),(1553,1261591),(1554,221207),(1556,1932092074401251350),(1557,16174768301),(1558,136903694680181),(1559,136903694131257),(1561,1540145),(1563,9150269686871960772624),(1564,118211594018951),(1565,16174776465),(1566,13892722759),(1567,12618090910408166268950),(1568,819733754846912566),(1570,56523997492568146146705554),(1572,8117553796209653702795),(1573,118761685926041),(1574,12618090910408166268998),(1575,16174743697),(1576,136905507012789),(1578,93694961032856553415557145),(1580,114852675792886373922201692),(1581,8929206035155875692742),(1583,1139547610225057986),(1587,16175136913),(1588,16174424169),(1591,5608458770086332391440),(1592,13318999609771288756258),(1593,6937153602761000305435512970862614),(1594,8929278101547080138926),(1595,1135039612953878729),(1596,16175112367),(1598,72543814282106352517783641),(1602,8412728729037172129949),(1603,1044962122311057582),(1606,136905572950073),(1608,1117010367815549017),(1609,9187505488733838868674),(1611,16711549081),(1615,1117016417008943256),(1616,136904768684185),(1619,9187505493132153921730),(1620,1612416766616059942),(1621,7637771786870221488182),(1622,1135041812513849533),(1623,13651153631026661310546),(1625,1080983771161567322),(1626,1597518),(1627,981904030141407378),(1628,8486322025257252274310),(1629,120958493655094),(1630,8633913992245169733770),(1631,12550643854),(1632,13893157039),(1633,842273196279382070),(1634,12617949337),(1635,12147990681),(1636,12349513885),(1638,103916063924278),(1639,12618009843414642122777),(1642,103916399673398),(1645,101716369547318),(1651,15975159617400802197518),(1652,14429937811),(1653,76171477234211975232454808),(1654,8265109701964690702432),(1655,873796744135131270),(1656,579425458483194356599268393094),(1657,579425458483194356600140841094),(1658,1008923976758403161),(1659,8633913992245169840270),(1662,8486470663288824971398),(1668,981902926401323098),(1669,8523413684433464967302),(1672,8486430115490425069607),(1673,1040455773166624934),(1674,986390583378591878),(1675,1080966174814380079),(1676,69823804979453883109982342),(1677,15369437304),(1679,96217066496016),(1681,127008760782983),(1682,8264798949191550115857),(1686,963870386017198219),(1690,8486511180284925698087),(1692,1121528813870399654),(1699,12550643862),(1700,15503843463),(1702,1080990369440186470),(1707,1026919682966675591),(1710,102264245854287),(1711,113262181089377),(1712,8523413693231168536710),(1714,11745280135),(1715,11745304711),(1716,14698094739),(1719,56826413423925238221193362),(1722,131953878376465),(1725,1135026963334570077),(1728,123155705282656),(1729,8265069166819131080838),(1732,12483723436),(1736,13208386729564038815782),(1737,9150287705671201398812),(1741,1080977169931051024),(1743,1008908581582119003),(1744,11745468582),(1745,1080992560543703057),(1746,102266796621887),(1747,1035927981665935530),(1748,1139536065151557826),(1749,968374534997622918),(1751,1121524962492252266),(1756,12550561934),(1761,981884786002575423),(1762,981897974974726161),(1763,9298248963432396005392),(1766,131956429406352),(1767,6936818046562083356826),(1768,1135030815786868892),(1774,131957033476281),(1779,1116994972370542679),(1780,9150548930945954291766),(1785,1117015867252736089),(1796,1026944423790395545),(1799,4746653365566915461945481910894726),(1800,16711647385),(1801,6457112607209724887118),(1802,1085467577835462710),(1803,15101288605),(1804,8412728729036769173657),(1805,68917073748282960992985282),(1806,84122774093878),(1807,10268844167),(1815,1121521666641985730),(1818,1035907085978312783),(1820,1053955570086527073),(1822,9298194954321929101383),(1836,1117005966950203505),(1840,11745280145),(1841,114852565058373786857340957),(1869,68917073748281861346967709),(1872,9298276038910189863029),(1878,125356406571175),(1884,9150404784419448447030),(1887,842270998262947987),(1891,103367622207080622914215958),(1894,1085495065290563751),(1899,9187564043226314096814),(1903,1974501),(1904,8486484121854260568154),(1905,8265123242997524987979),(1907,16980017324),(1910,2072805),(1913,8486322025807343607942),(1915,98967590404112),(1917,67707889381477186628796509),(1918,1008926175781945437),(1920,126455918198886),(1921,47153494062834282639663137),(1923,6641602571443454615585),(1924,2028471242602572963435951522136070),(1927,12617900177),(1929,12617883793),(1930,113812004118673),(1932,10537345171),(1933,11745312913),(1934,1914089222441812010),(1936,8523413693231168536719),(1938,10537279627),(1939,309517654397539365418002784281),(1942,1026944423119003801),(1948,136905506881717),(1949,70729023424464184121835655),(1952,16980385949),(1963,1121521666642108610),(1964,1121521666641903773),(1965,14020538874663015440444),(1966,981886983818297482),(1969,136905574064281),(1974,623987672972052396215984635936),(1975,9298276025712023183453),(1976,927840490828341265),(1979,1080992560543703119),(1980,1080992567254663265),(1986,842269349196734606),(1987,127006680727726),(1988,12618469225971206258775),(1991,1040450275608486038),(1995,131955221282913),(1996,13208332681419566997542),(2001,131953476337776),(2002,9298212975316300472413),(2008,108203104088588605979025455),(2009,1053910490579599466),(2011,886401642303803698614343491631),(2013,16980025497),(2014,1080963428250927248),(2015,12215238719),(2017,12550774929),(2020,119858848432218),(2024,16979959953),(2027,9150593986187239162008),(2029,9298122867041077305433),(2033,8855139800492855271457),(2038,9298140877040802078813),(2040,1080994214576504976),(2045,98967590502428)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11e170865919d5 0x9340168321008a 0x11c190402d848e 0x1a022c123060a) (w 0xe7c0a18653165e 0x223443d84b309b6 0x11e000801101f2 0x3f0c2d28a8305b5)) (q (w 0x24bc5498d11126e 0x48401f85631e02 0x6e40dd81c1037e 0x2ca4157853702ae) (w 0x1dc412e826105b2 0x14d43c387131376 0xab44c6879f000e 0x8d401086530cae))) (q (q (w 0x34b4079831b0586 0x24ba024c0010022 0x6fc54187371a46 0xabc29b82270376) (w 0x276412e82611652 0x14d438989bb0ee2 0x1e7c3d089ef000e 0x194c32b82ad131a)) (q (w 0x6240ad815700fe 0x11c02480fd030a 0xb401080f9047e 0x58c02282c3046a) (w 0x196400080110246 0x2c3c1a48016808f 0x23c2908bad0242 0x441cf8185030e)))) (q (q (q (w 0xc8432c82f1060e 0x11c091802d008a 0xd2c281404582c6 0x11e06285210692) (w 0x163c42286610d81 0xe5c01587a10eaa 0x12d426240498002 0x64c3ea405396e2)) (q (w 0x225c01488a88167 0x3165c883208053 0x420286030d81 0x13642d68afa8197) (w 0x20c3d940e38002 0x3d64b5882e81cb 0x3ee43180831a21 0x224a08fcca90c85))) (q (q (w 0x31d2093c7b30106 0x17fc00341298c92 0x70e2f18534833b 0x1082112c5e304f1) (w 0x428d42278bc6 0x8be00086328457 0x18ba119c0010c69 0x431842378002)) (q (w 0x9be2f18422847b 0x199213bc41b000d 0x433542798002 0xa2e00085d4850b) (w 0x196a146c0010cd1 0x178c13e42a58bc6 0xad62f18b1684fb 0xab215dc00115c1))))) (q (q (q (q (w 0x178c62d42ad8002 0xb16000867a857b 0x15d2164c0010f31 0x434042d98002) (w 0xba6000879e85b7 0x2632176c00115dd 0x43d042f18002 0xbde000884485e7)) (q (w 0x16a2144c0010511 0x178c24b43378002 0xd962f1899086a7 0x32b21bcc5e314e9) (w 0x178c4cf43838bc6 0xef62f184348747 0x1b021e4c00112ed 0x178c6e343d98002))) (q (q (w 0xfce2f18ea087db 0x2fe21fec00115f5 0x42f644038002 0x103e00089ee880f) (w 0x141a106c0010419 0x43ae441b8002 0xe2f18002883f 0x188a082c5e30209)) (q (w 0x458d44218bc6 0x10a600085f88847 0x1cca216c0011641 0x20ec00344358002) (w 0xace2f182b28877 0x1a222c5e3134d 0x4361437586ea 0x125e0008ac888b3)))) (q (q (q (w 0x2cba139c273000d 0x460544a38002 0x12d679c80068963 0x23d221bc5e3086d) (w 0x314400344bb8002 0x66e000819a899f 0x300a07bc00101ed 0x178c01944d18bc6)) (q (w 0x402640338002 0xd7e000835e809b 0x1f8a26cc00118b1 0x414844e38002) (w 0x123624680068523 0x16a276c0010d91 0x416b405b8002 0x13de2f1853685af))) (q (q (w 0x1a1dbc3b7000d 0x178c16044138826 0x135e00084d68583 0x2b3220bc417000d) (w 0x401245078bc6 0x1436000862c804b 0x9aa000c00101b9 0x14c00340dd8bc6)) (q (w 0x14e2f18128800f 0x4a643d802b1119 0x2640528ce90981 0x22c51681871e36) (w 0x2404015893e84d7 0x136c5d382f08983 0x19344e0451b8056 0x285c3c081430a36)))))) (q (q (q (q (q (w 0x1d3c41786570e6e 0x9ac0ab8a2d02b6 0x14ce38e82ec84d7 0x27aa29aca630479) (w 0x7d465c45379b56 0x1afa0fac0090132 0x724160453980d6 0xbcc2948f1c8583)) (q (w 0x1b446c88db0aa7 0x66c77085908aab 0x7f22abc2f30eaa 0x84c2cd855b9566) (w 0xac18c8a288ac3 0xe3c6e18129063e 0xe3e326807904d6 0x23dc3a989e51831))) (q (q (w 0xe5c0158593126e 0x23e423889068ad7 0x15945c482b50adf 0x1d041d5854b08ce) (w 0x14a42c8875313ca 0x15ac47288ff06ae 0x308c1a385a30aae 0x29e42e185cb071e)) (q (w 0x193417c82ef05ea 0x77c2d185570ac2 0x3bca1c7c2130b36 0x170c0048011049e) (w 0x196432581fd03f2 0x1554109859b071e 0xe3e2d181df0b36 0x59428e846709c5)))) (q (q (q (w 0x134c5f289110302 0x130445f8603150a 0x1964480864d127e 0x604060893c8303) (w 0x168c2a18011110a 0xe3c2e185c705de 0x3062cd82130c9a 0x24f430082e30c81)) (q (w 0x24447d2847107f2 0xcdc2338b8901be 0x24fc48080c111de 0x193432c8a790982) (w 0x77c2aa82130a86 0x166c1c7892f0b46 0x3062cd838f1142 0x84c326853903f1))) (q (q (w 0x6046b041f98b36 0x221476b81cf127a 0x170c0f880110386 0x240fc82a50b8e) (w 0x166c06082130b46 0x72408b82c08303 0x3a6074817a822f 0x175c3a4826b1ac1)) (q (w 0x19342e181c30aba 0x60410981fb03fa 0x28720bdc59b0182 0x1e544ad823d0586) (w 0x180c0748be504f2 0x177c168893d0aca 0x8b40e581a3070e 0x170c49f83c102f6))))) (q (q (q (q (w 0xbe417785c714f2 0x6040fe81fb0c9a 0x30410985a31202 0x2282074c59b117e) (w 0x166c074817b8cb2 0x606766855c81d3 0x726449819b112d 0x8f455f860300bd)) (q (w 0x241a02fc6590c9a 0x164c02f88e10336 0xba4179895b0eaa 0x77c2d1831f0586) (w 0x1594051865901d2 0x70c0fd81810bae 0xbbc32685c30182 0x84c2cd8ab303fa))) (q (q (w 0x29e419e8117046a 0x7f40fd864d05ea 0x84c2cd80c11566 0x204109855a80bf) (w 0x2e2a02fc59b00be 0x84c2cd8a790776 0xf2444f40a380be 0x19345be40c19142)) (q (w 0x17c109859b0146 0x28e2b38d9080bf 0x3a6325864d112d 0x228444f8fb110e1) (w 0x60626682ba822f 0x66e44c8efd0575 0x27aa0f8c64d10e1 0x7e65388f250ec6)))) (q (q (q (w 0x3c9470f8e1d13d9 0x8b60c782ba8427 0x223457285ab15f9 0x2d2a160c88b04f3) (w 0x8b443e42e382fe 0x133424d84930fb2 0x602116c7ff08ce 0x2204506887d08ce)) (q (w 0x1be43d8418190ea 0x6040c781910fb2 0x220432e8a0d10fa 0x63c511418190ea) (w 0x222c0c0827885df 0x1ffc23384cd045a 0x182423382ba8303 0x1384326888c845b))) (q (q (w 0x26b2116c7ff045a 0x1f643d887631986 0x1ffc116818f0322 0x60630481811976) (w 0x21c2116c3411fad 0x17c44f541818302 0x1f643d88e1f1ad2 0xbd60c782798322)) (q (w 0x21ec4408875194d 0x18241788713187e 0xc7e0c080f908ce 0x21f417782791445) (w 0x119c61f887b063e 0x223417887130ffe 0x18240c080f903e2 0x2d9c12b8b8484f3))))))) (q (q (q (q (q (q (w 0x1f640c887b1192e 0x119c43e82ef1446 0x128a18fc88d0ffe 0x2ddc43d84db1766) (w 0x9e4079831f093a 0x22343ff88751102 0x18240c080f903e2 0xc8417e8f5a84f3)) (q (w 0x2b9416282c30f1e 0x7c444682791116 0x21ea18fc4670c12 0x128c1c7c8710cb2) (w 0x119c51184e100b2 0x2234162878f0ffe 0x60407c860903e2 0x21c202cc2791116))) (q (q (w 0xc7c43e41818cb2 0x2794174405980b2 0x3d641604279987e 0x220429084cd09f2) (w 0x164304846710ea 0x336c11685c48583 0x19242dd83230432 0x10b430085650cf2)) (q (w 0xc5419082c30592 0x3334191422d88ce 0x2d40388e1c8593 0x3f0c43841838306) (w 0xc8466a8870863f 0x63c3ec831f19b6 0x148443e81910f62 0xbd427f431f8ffe)))) (q (q (q (w 0x1ffc18f81f110fa 0x220443a8e0885eb 0x4de09b80bc8757 0x3bc14643bb864a) (w 0x12cc4438cc505fa 0x222c3c783bb04ae 0xefc29184a7058a 0x11c35988770756)) (q (w 0x21fc0918a65032e 0x182443a888110e6 0xc7c26681f1111a 0x3be05482f50a22) (w 0x1f6412b804510e1 0x11c29182c106ea 0x3bc0f8831f09d2 0x2c7c10787ff05ea))) (q (q (w 0x148c02382c106ea 0xc7c0f884e9077e 0x140a022c0ef05ea 0xbd418f81f1175a) (w 0x2212022c181008a 0x21dc28d80ef824a 0x21ec29182e30582 0x61c70e814302ba)) (q (w 0x7c444688810312 0x1143d8818d0fb2 0x5763ff831f05ea 0x3cc227885d08a1) (w 0x26c04c8be910ee 0x208c43f800900aa 0x133460980ee80ab 0x263c661887081df))))) (q (q (q (q (w 0x6140a180ef10ee 0x1c4c39080551c3a 0x125443d80f905e2 0xebc27484670582) (w 0x21d44408e090a46 0x1ec40c687d90c12 0x1ffc18f82f5008a 0x12cc05e404582ba)) (q (w 0x2f670e813880ab 0x1c405e81690305 0x27aa038c045016a 0x2f2077c089011e) (w 0x3ba05ec0710112 0x11403880bd01ce 0x1dc16f805480e3 0x156038804519b6))) (q (q (w 0x1140778a5b141d 0x61a038c0550096 0x154025804514b6 0x3334190405580e2) (w 0xc8a05ec04500e3 0x336c188817d042e 0x27aa05ec045017a 0x5764c78a5b1402)) (q (w 0x21f43c880451e32 0x21d402280bd1c32 0x2f602a87b11102 0x4d470a85251b99) (w 0x3ac02a83210646 0x61405e816d02d6 0x1c202ac0451c3a 0x1540a581850256)))) (q (q (q (w 0x39c0ae80bd008a 0x11202ac045017a 0x333458a40718592 0x22047ac8055008a) (w 0xb2205ec04510ea 0x1140c987b10966 0x1543ec80bd10fa 0x4ae1608522817b)) (q (w 0x4ac43e848315c9 0xc8416182e11116 0x7c44468609061a 0x2f402a87d9008a) (w 0x6245308caa8257 0x310443b8883030e 0x37cc30483e50d3a 0xb0c424888b03f2))) (q (q (w 0x221c02280bd1992 0x1f640c987b104ae 0x1c643e807100aa 0x49435a81e31109) (w 0x1af42b886a30046 0x1ac434e842d05b6 0x21444438de90d5e 0x93412b81f9032a)) (q (w 0x1824411887f0152 0x4ac13f805502c6 0x2124445823f0a22 0x11405e8cc90586) (w 0x49479d402380e2 0x2b044f58cbf0312 0x1140958875018e 0x49414740a9817a)))))) (q (q (q (q (q (w 0x2a412f85230712 0x8c5a98177190a 0x21246648295107a 0x11443a8881061a) (w 0x4ac05e81b100aa 0x8e05e8b0500e2 0xbca022c2790101 0x8542ee405592ea)) (q (w 0x2a6202835e80e3 0x2f64538cf50335 0x502095c1e91b4d 0x73a025c0050096) (w 0x19343ed41358022 0x57613c88968283 0x3c3c0b4cc051131 0x22620b6c0111f7e))) (q (q (w 0x3f40b6815d08e6 0x4418a864d03e2 0x13e427780af0282 0x5de32689c282db) (w 0x6065388f250ec6 0x6240c1c303106d 0x30e40c1419594fe 0x13f427c819515a6)) (q (w 0x13bc27d8a71044e 0x1f0a0c1c16d0302 0x65648687eb0326 0x2d04030801f0079) (w 0x6040ca81830296 0x5b427c8a710e4a 0x454676401f862a 0x24c696807c807b)))) (q (q (q (w 0x309413c407d9cc2 0x1f40578fbf0946 0x148c1c5846715be 0x4400f84cd09e2) (w 0x6d4773416d89ea 0x193415f41819fa2 0x5b60c0816d0676 0x19347df80fd02b9)) (q (w 0x119c56f807d015e 0x1f9427885230716 0x7c0b688fd1162 0x13d4275801103e2) (w 0x202c0c687e480fb 0x19343d9415d8f7a 0x1934400416d831a 0x7c03e816d0303))) (q (q (w 0x63c0c0407d8282 0x193444c401f803e 0x7e03e801f02db 0x1d8c01e8d810309) (w 0x2246c0818680fb 0x50203ec76300fa 0x634406401f803e 0x5063e887bf0fce)) (q (w 0x60e77b81911ff5 0x65e40081910f65 0x272a0b6c16d0c9a 0x12c403f81270232) (w 0x84326823f00a6 0x27e421983231f7e 0x440d98a3b0626 0x26a47dd8d8900a7))))) (q (q (q (q (w 0x14c16e801f02da 0x5b400f865d1352 0x49e32e86f880a7 0x8ac1f2847b0419) (w 0xb620b6c7290f1e 0x1d7c1c741f98e96 0x119c160887d041f 0xffc27242278046)) (q (w 0x21fc441817917f6 0x19240e1844910e6 0xf141f283e1110e 0x21f402c816308ce) (w 0x3e425483b50582 0x223444088751926 0x89c5b5888c84ff 0x3a47c48bc8857f))) (q (q (w 0x30f462640e98c96 0x1ec4074865510f6 0x3e415f888707ee 0x223443a88811926) (w 0x2794113827f10ee 0xb0443e82bb05d2 0xf62074c02308ce 0xd52113c3ff0862)) (q (w 0x1024131427f8702 0x1b4c1ec85eb0502 0x13943778eb915ca 0x220c297822704fe) (w 0x1640b1887310fe 0x119c01182bb076a 0x1dc43a082c110fa 0xb4a0b1c88b05d2)))) (q (q (q (w 0x1d2c16c8205050e 0xe040ee86ef0dc2 0x137475c8ae5046e 0x21f4233887310fe) (w 0x77644583b50582 0x12ba0e2c4050389 0x70c38481dd0246 0x8dc32a8565110a)) (q (w 0x151c3af8eb910f6 0x119c01182bb10ee 0xba44ad82c110fa 0x48e03680e91116) (w 0x22340eec22d00b1 0x21f444582bb099a 0x119c011806d0582 0x48e03680e90246))) (q (q (w 0x222c15d84cd03b9 0x18243af888d01d2 0x119c43d82c110fa 0x19540b141dd8046) (w 0x77425b83c50246 0x84c3d8412381d2 0x3e4091887707ce 0x21f4440887512c2)) (q (w 0x14da091c0590582 0x6142c684571892 0x48c2578a710d22 0xaec07484cd029e) (w 0x21f402c802308ce 0x3a630481dd0582 0x83c091c1f11119 0xb0443e84670046)))))))) (q (q (q (q (q (q (q (w 0x4a432c8da482c7 0x48e091865d02c6 0x29c429b4163945a 0x48c02c8163018e) (w 0x387452d818a82c7 0x12b40638d67136e 0xb0443e805902c6 0x87c07483470682)) (q (w 0x146c39b40598246 0x285c70989c101d3 0x50c54686570f02 0xd142a08b948247) (w 0x4a618c812882c7 0x2b920eec3e70f4d 0x9e44848907059a 0xa8c1af41f181fa))) (q (q (w 0x101413c860315ca 0x1f643f287f70fea 0x84e63787be841f 0x245a116c405180d) (w 0xe5c41742639ede 0x55c50b8b5f0e6e 0xbc213fc5330286 0x2c8c3a742819852)) (q (w 0x3e8a143c0751a92 0xafe5d48ef707d2 0x9fc6b3802d1b99 0x93c12680f900ea) (w 0x61c0a68011046a 0xb632682870cae 0x482091c123030d 0x72c0c481231b72)))) (q (q (q (w 0xb400880750476 0xa1c15f402d8c9a 0xb4182808b0126 0x72e32b81c28247) (w 0x72c6b082310645 0xa1c0168123013e 0x48e2fe8020805b 0x35a42e641cb805a)) (q (w 0x5660ac8d148463 0x9fe190829b1391 0xbb215fc4db1829 0x3622160cac513f6) (w 0xb260d981b5087a 0xad2169c5a50aa5 0xd2c1a4892904e2 0x125462542b58a82))) (q (q (w 0x674040827485b3 0x9d62a2853f036a 0x6547838f1511ad 0xb94233875f07ca) (w 0x28641f9863d14ae 0xac2698edf1246 0x20432b88fd123e 0x213c288889d0cb2)) (q (w 0xae0da81b31dda 0x1faa0cac011139d 0x1aec16ec2c318aa 0x28c15a8d1b1372) (w 0x70444e8657123e 0xba478086df0e82 0x6d410f819505b6 0x4416488810366))))) (q (q (q (q (w 0xac4868edf1246 0xa1c2a642b59dda 0xad401089b105f2 0xa1e44e80110592) (w 0x9d420e845b1981 0x29459181ed0312 0x9d614380110696 0x24a45aa8a6f15fd)) (q (w 0x3bb442785a5144e 0x49448f82c50ec2 0xb2476f8923050e 0x3c04008802b121a) (w 0x6d40d98275032a 0x148c2338428856b 0x16945aa8aff0586 0xb143b08eed109e))) (q (q (w 0x248c1438125123e 0xac48682c91dbe 0x6cc13a81951e02 0x26e416e4287836a) (w 0xad435d82871a36 0x840ca8f010382 0x6d416d86df04ea 0x243416488810366)) (q (w 0x1aea0cac0110056 0xb9c1578a2701fa 0x22040d981b50586 0x44015890d0592) (w 0xf2c20742758fd6 0x346c57f8a49050f 0x220417487410382 0xb240ca88d70042)))) (q (q (q (w 0x2da447542b58022 0x159c524854f069e 0x9d415789b901e6 0x1b7c3a082b50586) (w 0x65446b82db05d2 0xb2401088810382 0x86008802b121a 0x860108edf1245)) (q (w 0x15040108c871235 0xb9a010c0110a7e 0x3bdc2918acb092a 0x6d463c892307d2) (w 0x65446b80110366 0xac4868a270042 0x65429f816284eb 0xd8c228416384ea))) (q (q (w 0xfa477b852308ce 0x27940108edf1246 0x58c780835705d2 0x235c0da81b30d76) (w 0x9d4015890d0592 0x1b41404021832a 0x2ba465b402b878a 0x4844d285230a42)) (q (w 0x2c4401080d70666 0xaa0b1c0110a7a 0x482015c3fb01e6 0x65600880d70a7a) (w 0x6ce1a3839d0839 0x116c0b18a770079 0x34245a889c0836b 0x35c1fd83c500da)))))) (q (q (q (q (q (w 0xd440da8a770236 0x115c22d82bd0722 0xeb20dac1950992 0x6d41a3827593ba) (w 0x19244e041b58992 0xea401e8d0916a2 0x65408d81b5074a 0x35c1fd83c500da)) (q (w 0x4920b1c39102c6 0x43406b83a504de 0x6cc13a419582c6 0x65406b8163021a) (w 0xd3c01540d78992 0xf44008845b01f2 0xfdc549402b81ae 0xf2206bc8631a6a))) (q (q (w 0x27ac37987370382 0xc24523815082c7 0x14c40ce41518042 0x4442f4195824a) (w 0x6d60108ada8367 0x9be01085b10f5d 0x101c16d80fb19cd 0x8c7b6887c81f7)) (q (w 0x4a6094820f03e2 0xd32107c29516c9 0x844e542758042 0xaf60108b5c856b) (w 0x4a00bc021002d 0x8400640138042 0xb260108c92801b 0x355a16ec02118bd)))) (q (q (q (w 0x8431542e38042 0x9b6010826c85eb 0x1e2218fc0210f5d 0x8456943418042) (w 0xd1e0108e08868b 0x3cb21a4c0211eb1 0x8459f434b8042 0x75e01081d6869b)) (q (w 0x2ba21aac02113e9 0x8474d43638042 0x6de01081b68703 0x2d2a1c5c0210c6d) (w 0x8457a438f8042 0xea60108878874b 0x121d5c0211d59 0x840e640058042))) (q (q (w 0xec601083b0839b 0x18e21dac021166d 0x8426243bf8042 0xfce01085ae87b3) (w 0x3d5a1fcc02114c9 0x846d443ff8042 0x4fe010813e880f 0x38ba204c0210a0d)) (q (w 0x84003441d8042 0x12e010804a800f 0x83a010c0211c35 0x3f40f7420f851e) (w 0xa3e582831e83df 0x7f611c8a0b03f9 0xc8411f82fd0a19 0x114218fc2c3064a))))) (q (q (q (q (w 0x12f41c983c70202 0x1c4c28b83e1092e 0x32ba1c9c2f10e42 0x204195c32b065a) (w 0xc641748771111e 0x1df416185348853 0x1db41278341143a 0x10a4301832b10aa)) (q (w 0xcae040864d119a 0x204214c1c31699 0xcac4648587053e 0x16c4147432b911e) (w 0x2ebc0158f8e8863 0x93c663826e8893 0x22f432b888e84df 0x1542a8432b8656))) (q (q (w 0x10f444740558382 0x116e045888e88af 0x116c42a831900a9 0xcb4193832b1172) (w 0x2d6432688cc80ab 0x195c45e82f30eaa 0x154460832d0652 0x2e0a02ac88f08ae)) (q (w 0x44439431986ea 0x75c4c0405580aa 0x9e43008c8c83af 0x2702193c35f055a) (w 0x472194c11b022a 0x1d8c432432b8236 0x8441a6432d94e2 0xaec7f6894486bf)))) (q (q (q (w 0x142a120c2410ebe 0x385c28444578a5a 0x116e127801107fe 0xc946c483d305cd) (w 0x441278323160a 0x3efc008823508ae 0x9ac2fe43d38022 0x115c03c810a88af)) (q (w 0xd8c29240798bfa 0x440888da48217 0xc4c78989d08223 0xf4c451806d1b12) (w 0x1b42f28b050c9a 0x441e988a31b4a 0x149443644578c9a 0x10341a784cd021e))) (q (q (w 0x227c38589fb04a2 0x19cc4eb877d0efe 0x228c03688a71922 0x3f422b88a907a6) (w 0x21c403c80f90fb6 0x22840ea82c30022 0x3774085410f8386 0xe8c292410b8afa)) (q (w 0x3c9a043c10b010e 0x369a085c7db059e 0x20040858899010e 0xc8c188821105fa) (w 0x43c17081111b12 0xf1445081c30b4a 0xf4c4518da500da 0x4401488a91122))))))) (q (q (q (q (q (q (w 0x19540ea807908ae 0x562036c4570052 0xa403682311ace 0x8d422b80111b4a) (w 0x7b4014406d8022 0xa622b843d00da 0x3c22036c5670465 0x100c25c84bf00ae)) (q (w 0x101423a846b1616 0x1c5a02bc02900aa 0x12241e684bf17b6 0x23b203cc0551616) (w 0xa41784087889a 0x43e01482da8217 0x2d42088c055179d 0xa416241d58052))) (q (q (w 0x8d601482ac8463 0xa41e482a908a5 0xab601482ec8553 0x228a162c2df1f45) (w 0x29c0c342db8cb2 0xe8e3c288a285db 0xaea1e9ca0f0016 0xa425142bb8052)) (q (w 0x262c7f1822a8807 0x10f667488a2881b 0x34400882650089 0xb6c481843d11e2) (w 0x11601488a307a6 0x34601481c103dd 0x1c4c07080811145 0x33a407988f105e2)))) (q (q (q (w 0x55c16d8903030a 0x11601480451146 0xaba070c0290451 0xa415542298052) (w 0xaae01482b084cb 0x2b92157c0551505 0xa43af42b18052 0xba601482e885b7)) (q (w 0xbda178c02905e5 0x1543c542f38052 0xf4e02a86ee85ef 0xa2221ec0550d1d) (w 0x154305428980aa 0x114e02a8c1e889b 0x2fc219bc029066d 0xa436b445780aa))) (q (q (w 0xf2601483c888d7 0xff223ac05509bd 0xa457e43fd8052 0x12760148b028913) (w 0x832251c0290a09 0xa4001420d80aa 0x12a6014869c8007 0x10b2256c0291431)) (q (w 0x154133442d8052 0x12be0148a2284cf 0x125a21ac0290869 0xa441844978052) (w 0x12de0148a848967 0x121a25dc0290975 0xa4019448780aa 0x136014804c8067))))) (q (q (q (q (w 0xe9a25fc02909c5 0xa427643a78052 0xa402a805a8983 0xb5e01482d680b7) (w 0x38a141c0290505 0xa401240e38052 0x1540f5402580aa 0x32e01480ca83d7)) (q (w 0x58a102c0290409 0xa407d41638052 0xb4e01482d281f7 0x5b2177c02905dd) (w 0xa4140405580aa 0x9e6014827882db 0xb020cdc0290335 0xa42a942818052))) (q (q (w 0x30601480c08583 0x2f20e4c0290391 0xa40f840bd8052 0x89e014822683e3) (w 0xe4a0f7c02903dd 0xa419343938052 0x9060148240864f 0x2a22014c0290151)) (q (w 0x4458a40a98022 0x37606e88e6898b 0x1422016c26b0059 0x1c4c08544c98022) (w 0x218c1e487c489bb 0x179c2d344df8f8e 0x3f425f82350216 0x64c3f644e1859a)))) (q (q (q (w 0x2cc00d44e38f8a 0x238416687e08167 0x10f621e869289cb 0x1e9c274c2570069) (w 0x13ae1f287f107ce 0x1d3a01ac24f0069 0xc3477b44ed958e 0x148445944ef8622)) (q (w 0x13d6008887489e3 0x342c2b181e90755 0x6c401644f9865e 0x6a404084f91a16) (w 0x444e181a5065e 0x9601282c0805b 0x196439b895d1065 0x3cc60c44f98cae))) (q (q (w 0x3d21b2c6cd06ca 0x13ee1e281231e26 0x46403f845909e9 0x11641b288748233) (w 0x1954108883309f6 0x20bc27c81ff03ee 0xbc438987550232 0x48c0d281df0216)) (q (w 0x7fa08cc02d0de6 0x46608c81250102 0x230a0fbccb50349 0x2c2a0ffc2d30bba) (w 0x494678436588d2 0x44040802d0232 0x7cc4e1446980fe 0xbc43aa895d117e)))))) (q (q (q (q (q (w 0x1bcc0fb81df08d2 0x69408c8833005a 0x11a613589b283e7 0x195439b8a9d03fd) (w 0x1b3202fc1ed00be 0x25d429481b91f32 0xbc439b8cbd19e2 0x1bcc0fb81ed0caa)) (q (w 0x4640f9865900fe 0x27020f9c1a5005a 0x1bcc0ef864b00be 0x17e0d2802d0cb2) (w 0x6961ab85810215 0xb4379839708d2 0x195c39b81f303ee 0x270c02f88330232))) (q (q (w 0x177c12b84ee805b 0x7ce12b84c880bf 0x83c19041ff8fa2 0x17e092805f098a) (w 0x1f3461b84830859 0x120c166842c841f 0x17c2b2820f065a 0x44011819303fe)) (q (w 0x297421a405f8102 0x294a0ffc5111b26 0x29c45578f250ec6 0x7b40c7805f03fe) (w 0x30ec2e2405f86a2 0x19e432483c100f6 0xa5414b8bd102fa 0x1c9418a82d514ce)))) (q (q (q (w 0x12fa00fc011003e 0x5f63e683ed0906 0x120c0ffc603097d 0x1d8c792832d1382) (w 0x8c538801f02fa 0x5f602f81930022 0xb3415881811039 0x17c0be8d931036)) (q (w 0x17e0088023031e 0x204c36f81c10451 0x18640918783021e 0x3cc08a87311326) (w 0x2543b18b67059a 0x8c0c787d11036 0x270a0bec05f0022 0xadc5388f150ec6))) (q (q (w 0x6c1818aa68303 0x29c415b8181041f 0x17e02f817d0326 0x83a0becacb0245) (w 0x6063e88a71056e 0x83e3c089c51001 0x60404a8763030e 0x3c1a0c0c18f0326)) (q (w 0xa564008fc3010a 0xd346c4814d1889 0xa544248a7117a6 0xa5602f818f0022) (w 0xa5e0c48b410605 0x366c16ac9971ded 0xa543e881811092 0x125a02fc19300be))))) (q (q (q (q (w 0x13ac3f0418187f6 0x88611087d0852b 0x278415b80a10165 0x29c410587a7052e) (w 0x1f9a02fc05f0442 0x53444c40b382ca 0x17c44c416580be 0xc241038d6e8417)) (q (w 0xf403380610416 0x29c40b28185030e 0x1efa01ec05f0022 0xf4406818d00fa) (w 0x22a201ec05f0166 0x119c0b2c8a703fe 0x101c290852306ea 0x5fc00c80db16ae))) (q (q (w 0x27147ae8161012a 0x2cc008802302b2 0x7fe3b1803d00be 0x254103c3750a41) (w 0x61408a89c28417 0x8920ffc76303fe 0x4404082eb12f2 0x3b5c39a422199d2)) (q (w 0xa0454f86f30e4e 0x1cdc26d878f00b6 0xc2432b87310462 0x88417d820b05fa) (w 0x1fc04a89c1105e 0x1b9400881870c9a 0x196441981a90332 0x1d8c674821f0232)))) (q (q (q (w 0x3a632b80e88233 0x19344e08047105e 0x50c67486591066 0x1d8c08c8781029a) (w 0x2d8208cc03d03fe 0x17c458c840700c6 0xf408c80151e4a 0x1ecc0c6880080c7)) (q (w 0x17c059814b0233 0xe045eb419980c6 0x7043b241ff8916 0x7fc291420b8966) (w 0x18c02f80b30232 0x61c030803d002a 0x26042ce40618332 0x124424981cd05ea))) (q (q (w 0x205a0ccc5230a42 0x1f120e6c7c9031a 0x26043e68c370952 0x148c1dc84670926) (w 0x12a20ffc3a50a42 0x206c4098221859a 0xee423384931302 0x6341d285210a46)) (q (w 0x8c0cc81cd03fe 0xf402f80b30022 0x3ef44e341ff80c6 0x29a112c25f0992) (w 0x847ae83750566 0xf40ff85210a46 0x860308063043e 0x1863db818d1009))))))))) (q (q (q (q (q (q (q (q (w 0x18c02f80b30042 0x7c15888ce8043 0x6741a880c4803f 0x9c4166801f0876) (w 0xcf453484670926 0x8c19a8333067e 0x2a402f80b30022 0x6d400fc03d14e2)) (q (w 0x2072010c03d0042 0xa0a054c7cf031a 0x316314848909b6 0x73417e815d0102) (w 0x97c184830b0152 0x18c010821f0c52 0x2a20aec05f0166 0xbec17e83090912))) (q (q (w 0x1334033823504b6 0x14841ba818701e6 0x280c0ad8be9080e 0x196410f8009002a) (w 0x7360088023059a 0xac20ffc4c705d9 0xec22f823588ce 0x5fe10f80a702fe)) (q (w 0x46c00d818d0f01 0xef4054817f0312 0x33a410f81ff029a 0x2a60088023059a) (w 0x5fe1e28cb50331 0x101c29080a906e9 0x5fc0ff814d00c2 0x17c059815d039a)))) (q (q (q (w 0x8432c8063043e 0x6343e64021807a 0x17c0598b011036 0x6d4010803d00c6) (w 0x9c45ea4063807a 0x84031833d0153 0x2a2010c03d088e 0x182031c33d088e)) (q (w 0x24c11c401f803e 0x64007802d049a 0x17c059801f002a 0x7e010812304d6) (w 0x2cc0da826b0231 0x84091801f00be 0x84411c405f807a 0x24c0da840714e6))) (q (q (w 0x17c5658f0f049a 0x84091826b003e 0xa0c40b401f807a 0x263c0bb4021903a) (w 0xf64d689ab00ca 0x5c01e800d014d 0xf64d689ab00ca 0xc8c2108ff10cf1)) (q (w 0xf41898a3b0162 0x13f41a2403d821a 0x26b401e83bd00a6 0xd4400f8fbb021a) (w 0xb147a08d24807b 0x27e477b872504de 0x268454d40539f76 0x5c02981611e06))))) (q (q (q (q (w 0xf413589f91ace 0x3eec4d689ab00ca 0x5c4e1403d803e 0xf43b181271fa2) (w 0x26b44d580651f76 0x49439b403d803e 0x134c08587211826 0x270441b81ed1f92)) (q (w 0x50c0328017105e 0x25450a8763135a 0xeec13940539356 0x3c4c129821b035a) (w 0x286c4d6806500a6 0x14e08689ab0ec6 0x37344cb8c2b02c1 0x14c20b800b142a))) (q (q (w 0x43455389ad00ca 0x20a2005c00d1356 0x67202fc32102d6 0x17c17289990302) (w 0x7b47e4818309a6 0x6a44e081a7106e 0x50c4d58065002e 0x14c50a83b7135a)) (q (w 0xf4005810d1436 0x36840534061803e 0x10ec0ca8559091a 0x2724232849b02aa) (w 0x3c6413b80d904e6 0x2c03081ad19d2 0x26b44d5806500a6 0x7c0868a1b007a)))) (q (q (q (w 0x12641018bee80a7 0xc8414c813d0272 0xb7c08689ab160a 0x14e0298061803e) (w 0x1bcc43083d90161 0x48c26d840f0912 0x1cc418b826b142e 0x2a64e082fd135a)) (q (w 0x2a402f816b0edd 0x8fc4d5806500fe 0xc841928215002e 0xf0a02fc9ad021a) (w 0xeec05340a9879e 0x112c0cb8d808163 0x87410d80a90162 0x33a44d580650636))) (q (q (w 0x14c030805f002e 0x119423080110046 0x2b6450d810704ea 0x36c16c84ff021a) (w 0xf400f8f19135a 0x2a405340b1943e 0x3c4c10c8217048e 0x9d427f80b10646)) (q (w 0x41c16c8ad908ca 0x287c78c801701b6 0x1844d689ab00ca 0x7c0868a1b007a) (w 0x20bc1b586f28153 0x48c54780e9081e 0x50c419816104d6 0x57c0ac40b18e62)))))) (q (q (q (q (q (w 0x270a058c10d0162 0xc8c11f80b114be 0x8c01e89c100fe 0x26ac03280a90022) (w 0x8ba058c01f135a 0x20dc2338c0114fa 0x36608682d908c2 0xef428f84a3106d)) (q (w 0x19441980d909a2 0x53c53940d98c06 0x2c417e80d902be 0x2a44e08735035a) (w 0x17c16182e51436 0x26b44d58065021a 0x8c029803d003e 0x1d6a02fc0610022))) (q (q (w 0x272445382c3046a 0x2c624a8a4c8153 0x2a9c3b1803d0f59 0x26ac02f802f0162) (w 0x7c4d6810d00c2 0x36615989aa8163 0x53c4e482e50151 0x3644d589ad02be)) (q (w 0x14c030805f0162 0x10b200fc01f007a 0x1344232403d94c6 0x8fc258405388c6) (w 0x1861b1852080bf 0x2a620c81530995 0x48a058c0450e4d 0xc8206cc07f081e)))) (q (q (q (w 0xb4184872d1b9e 0x53408d8f25030e 0x3a66a38ce914be 0x41e3b18a710bed) (w 0x82414240e981d2 0xf4c14581ab0a2e 0xfc430683eb08ae 0x1df416582c7046e)) (q (w 0x8c421689fb0ec2 0x260a093c471055a 0xdc3a6413d849a 0xc341888b1c82a7) (w 0x1dc6628b1c82ab 0x54c097415d82aa 0x12c4b9412f96ce 0x4bc71c404b9656))) (q (q (w 0x3ac49c81730096 0x2cac18e8b1d04ae 0x1cda025c15d02aa 0x4dc05c813b00ca) (w 0x2c74129815d02e6 0x4cc0aa804b05be 0x12c16f8b1d04a6 0x5240b9404b82ba)) (q (w 0x5540ae804b01ce 0x39e6278f768097 0x61406683f302e5 0x54c0c340eb8292) (w 0xc40c4412f830a 0x52c39b808f016a 0x2282018c0eb025e 0x10b205ac12f029a))))) (q (q (q (q (w 0x8a449e81b90dea 0x221407e82c31b5e 0x39c008810f0dbe 0x258c46d84bb125e) (w 0xc403b80b50292 0x42c3898ccf069e 0x12c3f780df01fa 0x4444280af0a22)) (q (w 0x5541904031803e 0x2c744cb8da28097 0x64c3f7804b05be 0x2282018c0310f8e) (w 0x1f1c044818702b6 0x12e01888150322 0x61446d81430725 0x12c39b810316ce))) (q (q (w 0x2bc48e883f1c3e 0x240400f8011110a 0x1f1c0c787ef0986 0x146401888150322) (w 0x28442fd87368063 0x2c72025c8a11c3e 0x1cda03bcfbb1476 0x1dc7d28d6912da)) (q (w 0xfdc46d8939131e 0x1f1c01882bb07ce 0xa6c58e404b8096 0x1cda03bc3210c82) (w 0x1da032c06501b6 0xb9464b8321042a 0x26b43ad806480ef 0x11c447789ab1896)))) (q (q (q (w 0x12c2338077127a 0x106408a84608097 0x2b5c3ad8cbc80cb 0x27dc39b40778012) (w 0x37c32c807700ca 0x196025851108ce 0x20543e3824d0861 0x24e401884af07ee)) (q (w 0x1de032864b127e 0x93c25784311029 0xc4325893f00ee 0xb3401e406580ca) (w 0x221401882db1f66 0x240402587ef0022 0xfdc49c824f1272 0x205418a8f0f0f8e))) (q (q (w 0xb6c15d893f09aa 0xf603289010062 0x12d42ed82d11b4d 0x3ecc1528027070e) (w 0x172c1278b6b0116 0x9e49e89010022 0x12c3f784831ef2 0x1444032803d08ce)) (q (w 0x4456b81d280ef 0x22c09e823a8117 0x24e403b8449014a 0x119c06f8483004e) (w 0x12c3f78511007a 0x70c246402780ca 0xf601380111562 0x47a032c64d1141))))))) (q (q (q (q (q (q (w 0x8a422e82c3069e 0x752015c0f30056 0x11841fd84970736 0x119c23d84810056) (w 0x19449f8fa505b6 0x43c17486df0e82 0x1fbc018891d1202 0x24bc0e083c50096)) (q (w 0x22140138123007a 0xdb439b40658022 0x25b423084630832 0x1b7c3a0802a80ef) (w 0x1de03b810f05d2 0x133455180a90e6d 0xe7417782bb102a 0x22fc03b84670592))) (q (q (w 0x70402587ef0062 0x9c091803d125e 0x1944b68011110a 0xf4325893e807b) (w 0xfcc619403d80ca 0x15e440a86590962 0x2dac3a182ef1f4a 0x1cdc1fb89391f66)) (q (w 0x1a403f80a10f8e 0xd3c1e883d717e6 0x42c15d8713199e 0x48c3f788850062) (w 0x444778629004e 0x1444025803d01be 0x3ecc616820c804f 0xf941bf846708f6)))) (q (q (q (w 0x212440a84d50576 0x1e3c314891d05c2 0x1fbc0bd89010462 0xc401388db0096) (w 0x9541c68f12807b 0xf9c49c8b1d0f8e 0x9c46d804b07ca 0x180c4b24027807a)) (q (w 0x193449f8fa50102 0x4444282cd0062 0x1fbc013893d0906 0x228432c88a10096) (w 0xf60f48122804f 0x21dc43d83371105 0x71435c81ea8097 0xaec3898c4d06f6))) (q (q (w 0x9e463940658216 0xba407e89e500d3 0x91c028404b8096 0xb6c45440518022) (w 0x22e125812a80ef 0x49a054c3ab1ac1 0xbcc47040b58ace 0xf9407b88e081bf)) (q (w 0x3ae0eb816681cf 0x19b208fc6d51791 0x1cfa093c8990e7e 0x7e2095c4670892) (w 0x3dc44c412f88ea 0x39c4a14133914e 0x81445440e781ee 0x4de45388a11146))))) (q (q (q (q (w 0x83209dc4c111f1 0x134c16d83e108f2 0x22a444b88930c06 0x8c43c7889b114e) (w 0x11e423f820c827b 0x8c43c784d305b6 0x52e5cf842c8293 0x241a0a9c3390a75)) (q (w 0x32ca0aac9351832 0x12941b1415d8cda 0x5ae34c88e082cf 0xac20b9c0110851) (w 0x1d843c785a5063e 0x268423382311152 0x228c32a85231142 0x13843ed4177914e))) (q (q (w 0xc6018891082f7 0x331c4b782e30151 0x22a2054c4310b62 0x9c4884181958a) (w 0x186c21b869e8307 0x6361a1861f08c2 0x2d600f80b5015d 0x9205dc0bb07a9)) (q (w 0xd74157402585a6 0x15a4130825d004a 0x70408b82ab0182 0x21c444f88271136) (w 0xba43a089bb1142 0x2d605a88a8804b 0x8a2060c02b0319 0x5ac036418d859a)))) (q (q (q (w 0x237446c88e109ca 0x5ae50e812280db 0xd411f80d90769 0x441a488950a42) (w 0x8ca01ac3c5196a 0x306444940d9859a 0x13740c9c89f112e 0x1f6c0f788a6832b)) (q (w 0xe2436d419d8382 0xffc4d08521193e 0x6a61fc817f0a46 0x229a0dcc24f0991) (w 0x227c45187db0442 0x74e00884e8839b 0x47c1da83cf0db1 0x5fe0bf85230a42))) (q (q (w 0x75e04b824d03f9 0x9341248b05036d 0x2340b041e9812e 0xc941298d891992) (w 0x227c0e082290586 0x258c5b380d301e6 0x22a2046c1e90246 0x226444b86490176)) (q (w 0x2ab44be810b0e42 0x26ac1d340bb812a 0x225c45484d3024e 0x4ac03b41eb9132) (w 0x2fca03bc899112e 0x258c5b38159007e 0x3c3c149835483f3 0x48c0be809703ae)))))) (q (q (q (q (q (w 0xc3c6cf8180812f 0xbf44518d891992 0xc94190825704a6 0x2444c289c282fb) (w 0xb0c11481c1113e 0x43c36f889702fa 0x25c0c182310f1e 0x2d9c4b180d301e6)) (q (w 0x33da04bc0bb03f2 0x26c40528b2309da 0x60629e8aa68177 0x3b5c5a341d782b2) (w 0x1334400804502ea 0x59415d84af07ee 0x287c06687db059e 0x61c05089c31ad2))) (q (q (w 0x1ecc45481d7030a 0x70c4b680bb0022 0x192c0f686551132 0x14044544175812e) (w 0x3b409541d7912e 0xd54679819b1f76 0x192405d8009056e 0x62413e889903ae)) (q (w 0x26c40528b230286 0x3b608587210022 0x270a0a4c6030291 0x1b7c33a802b15d6) (w 0x66e1748741021e 0xddc202839103a9 0x229c0ec819b03a2 0x10bc45184670292)))) (q (q (q (w 0x227c1fb866d0382 0x226c44b87b31152 0x161c091810b0e5e 0x3b5c2cb8bb08293) (w 0x1ecc03b83f71146 0x192407681490022 0x52644c809702ea 0x229c051886f1145)) (q (w 0x2dac6ba41d7913e 0x2a942a4834f03ae 0x442738117113e 0x48c3d982e90e82) (w 0x352409a8d1283af 0x226c1e2806503a2 0x1962a388971132 0xb3c0ecc2e51841))) (q (q (w 0x119c095844916d6 0x22640e181d700ca 0xf42032c0ed0306 0x2a942b2834f0e86) (w 0x4ae2738117113e 0x228c0958ed700ed 0x22643d9806507ee 0x3b409181490386)) (q (w 0x25c17487410022 0x49c454406582ea 0x19409240ed912e 0x26c44c280ba824f) (w 0x1fc10584b08293 0x7e6032835083af 0x26c42a6806b0175 0x119c13989c280d7))))) (q (q (q (q (w 0x22a40f5866d0136 0x42c3978675112e 0x3b6085872f01da 0x624015811307ad) (w 0xba43a0810f0dbe 0x22a421f819a8227 0x704089809b112e 0x8a2089c10b0e5e)) (q (w 0x1fc0c480f30f1a 0x36220cdc1230966 0x119c16784b50a1e 0x7ae44b88a90cda) (w 0x227c0e081130336 0x1ac091889901da 0x1a8c085872f0022 0x3462076c10f0dbe))) (q (q (w 0x44e0088675091a 0x49c0fc807701d9 0x1de04b817500ca 0x74453581d90481) (w 0x15e425583d883b3 0x44c0ec81e503fb 0x3b403b88990292 0x5d4032812703f2)) (q (w 0x7d43a74065812e 0x144c08940779646 0xdbc217874e812f 0x303c0c440ed9646) (w 0x440528077049e 0x93c505828e8227 0x1944384127814a 0x4443840658022)))) (q (q (q (w 0x134233875a8293 0x163408d87630312 0x93c1c58324809b 0xacc53f417580a2) (w 0x61406d8cfc83b3 0x7960ec89c3022a 0x7e644c80651f2d 0x172c2c381750279)) (q (w 0x30bc11441758c92 0xb6c0e0805508ce 0x227c3ed83e109a6 0x8c444d88931152) (w 0x43409e810f0dbe 0x79444b8bb701e6 0x172c2c381750246 0xd9202ac8990c92))) (q (q (w 0xb6c0ea810101fe 0x224c454819307c2 0x10140d0810b0e26 0x13dc44b82e90ee2) (w 0x1540e882e90ee2 0x19540fc88990c92 0x35940ac405580ca 0x180c0974175830a)) (q (w 0x229c099873f07c2 0x74444d88931152 0x8c43be810b0e5e 0x11c40ae8820825f) (w 0x39e073817104c6 0x19242e585870279 0x4ce0fc865500ca 0x15e425581c707b1)))))))) (q (q (q (q (q (q (w 0x4f40998898827b 0x48a02ac05503f2 0x28b40ac41338b12 0x1e6a0b8ca1f0b9a) (w 0xf1c3d9858f04ae 0x45c552856507ce 0x1d0400881710246 0x227c156875105d2)) (q (w 0x443b3417189ce 0xf2c02f85e0838f 0x48c08b8aa50aca 0x163c0ef85a3038e) (w 0x5c444b839712ba 0xba43a081830022 0x224c44c82ad0ea2 0x225a02fc4e7113e))) (q (q (w 0xcdc09180f302ea 0x74439f841f00ba 0x224c44f88a700be 0x226408587130306) (w 0x2c141af832280bb 0x357202fc24f038e 0x13450f89c30be2 0xf2c02d41719126)) (q (w 0x7440b8889709a6 0x139c454841f154a 0x226c4138893113e 0x17c0918b6b0e82) (w 0x60c02e889905d2 0x2c1412b8d5c80bb 0x26b20b8ca3b1b12 0xa943ed804d02b2)))) (q (q (q (w 0x4bc4548603082a 0x172c44988a702e2 0x17409e88990a8e 0x15403282310efa) (w 0x1560f6804d83f2 0x17651d8fbb1b11 0x2c1378013014d 0x41c21189ab198e)) (q (w 0x25fc4d5400b932e 0x7cc211412f935a 0xaec2338273025e 0x42c397800b1af6) (w 0x213c16d8fc88017 0x5c64cb8cc70e32 0x1cbc0b884e90845 0x2f444c80110216))) (q (q (w 0x2e44c83510016 0x41c4248f7105a9 0x30ec77b40bd932e 0x1c20985bf062e) (w 0x224c23383e7096a 0x1e05e8d7b0576 0x42c003872f03d5 0x22641a880550016)) (q (w 0x524026806503f2 0x1032005c891000f 0x11244ab40018002 0x704070404d88ce) (w 0x1ea44098083048a 0x229a02ac807102e 0x2422032c7db01b2 0x1f8205ec7f7045a))))) (q (q (q (q (w 0x133c0fe40d983ba 0xad2083c1730af2 0x2e7c25441499122 0x5d623b84e082e3) (w 0x71e03b8be71361 0x263c00a80191385 0x2e7c0e641dd856a 0x159c08b41dd83ba)) (q (w 0x44451889f114e 0x5e208bc2e90e82 0x1b421384051922 0x224420381d11146) (w 0x42c38989a10292 0xba43a082310efa 0x732036c1dd0022 0x1b41a841499922))) (q (q (w 0x5e6005806d8c92 0x64a0e6c1430805 0x5e20eec7db01fa 0x259a0bcc00b053a) (w 0x227c4538603173e 0x224a0f5c8a31152 0x228c44f88a71f6e 0xbf45ff866283f3)) (q (w 0x229c68b80c50ace 0x227c0fec8a31152 0x225c11887610efa 0x6d403b80470246) (w 0x13ca0ffc0110cea 0xb8c03d8275061a 0x71c1b38aa7181e 0x1dc02881f5146e)))) (q (q (q (w 0x7f203dc01103d2 0x1d840a4834b008e 0x227c44b82310efa 0x1ee03d812303fe) (w 0x7a629080950769 0x2c03dc07b0249 0x52a0fec1790caa 0x229c44f8567059a)) (q (w 0x28b40588a150166 0x52e288801103ea 0x7fe11482cd114d 0x7fc101c1c1113d) (w 0x2edc079810d0166 0x14440a5812303ca 0x15a086c10f0dbe 0xcdc1ab80ff0202))) (q (q (w 0x1c4c44b88930326 0x209c453810b0e42 0xba43b884f703a2 0x7e40914057913e) (w 0x49408680568297 0x2c32a81fd00af 0x15e32a8056821b 0xb42d089cd0b91)) (q (w 0x5400c8331067a 0x434016c335001e 0x45c091410d82f2 0x59c29040bb8176) (w 0x25b405d81ec82cf 0x61c4c28f5c8177 0xd2c02381d70327 0x1ac091810f0d46)))))) (q (q (q (q (q (w 0x11c11241d78022 0x7940da814883cb 0x4405d806b03ae 0x1df40f581ec8177) (w 0x93409141d78462 0x4b405b816083cb 0x24c1a5824d0206 0x2de7308acb1e36)) (q (w 0x228444982b9114d 0x5c2096c1d11146 0x18940f5c5a5063e 0x3964118878f0ec2) (w 0x52c05b82691146 0x7440eb82e90e82 0x2de44f80bb142a 0x229c1668b9f0005))) (q (q (w 0x227a001c5110166 0xba43a08003025a 0x81a001c0b70176 0x52400181d70176) (w 0x7ac45f4003816e 0x230c46588bb119e 0x8c43b0878f0006 0x2de0bc800b021a)) (q (w 0x345c207807f0325 0x48c44f81e90692 0x441a48655038e 0x2c040ee81d08177) (w 0xb9413f8644821b 0x37445de810d094e 0x43608587130692 0xb409283ff0176)))) (q (q (q (w 0x1b7c351819a805b 0x80c008806b021e 0xd2403580470246 0x2ee1ff802d0022) (w 0xf8c1ee82ff0899 0x12b417982810856 0x225c450810d1002 0x224c31488a31152)) (q (w 0xb405d83ff0692 0x224405dc521099a 0x2de0058179016e 0x207c15e80350a05) (w 0x6642918bad0a42 0x4361278894806b 0x2847808b530de5 0x207c1c780350a06))) (q (q (w 0x2e8c2178bad0a42 0x9ec32a81990a46 0x148450383a4806b 0x5260ce8122825b) (w 0x5242908a07068d 0x43c09686df03a2 0x2c096c89f021a 0x6a40bf4149816e)) (q (w 0x8a416687da8297 0x1fc111818901e6 0x8fc07d84b1114e 0x385c09184c903e6) (w 0x43c36f83f908b6 0x312a07dc0110296 0x4bc4d6849501b6 0x304c5e282d681b7))))) (q (q (q (w 0x744097c8971142 0x17c449812301b6 0x1c84290834b099a 0x3ee07d814b0216) (w 0x48c11f80e50961 0x224c0dc84c903e6 0x396008814b036a 0x5e608786df0339)) (q (w 0x5e40c9c05f0245 0x227c07d80e503a2 0x3ee448814881cb 0x30520a4c3b10839) (w 0x42c44b81430e42 0x2c040e88149073e 0x9ec09284cd1352 0x436086852107fe))) (q (q (w 0x744449812f113d 0x17c58087210246 0x52c1ff84cd0216 0x224402fc10d0a42) (w 0x2de00580b701f6 0x24c207dc17b114d 0x3140e282370ae6 0xd2c37682f70042)) (q (w 0x14ac3ed87390d6e 0x180c065829101c6 0x228c45488a7112e 0x42c38983c5104e) (w 0x1dc427b82310efa 0x3ac32481d105d2 0x4942c385470caa 0x18b))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,7140002457596458209535986141691936),(1,5111781310923889784506926216200247),(2,101716369547399),(3,123158322954272),(5,15033909280),(6,12081004679),(8,183),(9,12081004683),(11,12081004691),(13,657604719695413264),(15,1761313),(16,9298276037809067155484),(17,12214255649),(18,4746653355894327899029282692128790),(19,15704342625),(20,522480784801194034),(21,59489240974911546821687636308655530022),(22,623997044287598296967239122999),(24,128657893703713),(25,70730646958599258543751206),(26,623994626251469106223670378551),(30,102815948431406),(33,8302016731149977403478),(34,16107331696),(35,9298172442926432616593),(36,37783175096033157212422223),(37,569518312129322200471960215577),(38,74961665925839760250421337),(40,129208052736173),(41,8043748798918967836787),(42,6125881981042496839604277747245084),(43,614090803705731160367116533815),(44,119309226369078),(45,2332742054721878788405404268511246),(46,139104395673753),(47,75264524637605816503320631),(48,123709756604610),(49,123709488128120),(50,113648177466588802914648119),(52,846820508149536170096974290966),(53,8634112168222302585007),(54,76473708756676224744898615),(55,13892935819),(56,132506990387373),(57,8855446074956612452486),(58,12550791307),(59,8671005656369453195398),(60,17377065107396725235215872413134773559489896203139951542550534),(61,343045836792535509779543297359512029577271),(62,123159731904608),(64,1532018),(66,16711639221),(67,8486511197880870289497),(69,8892366574258851537069),(70,767593857235322302338568429623),(72,127007485730951),(75,127008023109746),(78,8486434621845811880075),(81,108203325485551235583762470),(84,8523359645635513131161),(87,14362001441),(88,131950657454192),(89,118207701319704),(90,41874454695026774669114608864253460513),(91,126456319893536),(93,623997044287575776218242826295),(94,6937208072120736654353789046415415),(96,32704556089745844000011707178544847631378790408230),(97,74962034905763282190721176),(98,5030631863957386559216116357873719),(99,11745337483),(100,282280555386464868729455443995),(101,4612231017210795745367),(103,1058448728514551943),(104,93696215596118192817561625),(107,72544035688058038629294119),(108,927825095786504216),(109,8302016736098048508057),(110,6937138747480824195424324179132471),(111,74961001415156162498355282),(112,1360113478899384334),(113,563013732679770189),(114,5111781311226121239410583509876791),(115,58491143595847221928563082456961048608),(116,14429692049),(117,8671010169866900070594),(118,129208120107183),(119,819735406262214710),(122,62265066808017147323080719),(123,12987052816778924843040),(124,14362787926),(125,74960263689512799970189367),(130,74962256293718162583183475),(131,136905372811495),(133,428),(135,432),(136,2028456387322359838346022978994186),(137,1085496718249287855),(139,74962256307231158541639727),(140,837755302261825561),(142,113809789468807),(143,1053963823470993606),(145,1425454),(146,1925234),(147,16174932143),(148,41875712459469586383053874963440918575),(149,487326225001291244468859455561918526709807),(150,74962293182702159209644087),(151,57493857441342941973450397310511407151),(152,846826250805483333048840445974),(153,16174645294),(154,11678310534),(155,76171477301774763856650300),(157,70730425570698803507068954),(158,16712081639),(159,9187564034978500591797),(160,1008892088639684641),(164,75264524660123815982522562),(165,8892384612299746959554),(168,6899902025021552533650),(169,60150082105389812032584132286841421858),(170,6937198172229634782358807857717270),(172,120409006760070),(174,871582331249792817666055667744),(177,4746653354684074017435684610555951),(178,76171477058514956459630617),(179,1013430327245815961),(180,1008908581314101281),(181,132503769120814),(182,47834259308566),(184,1013376444195987512),(185,1121528814071767155),(186,544998782669348889),(187,9150666048180263010419),(188,74960263689506202833051695),(190,114856217842505488968540251),(191,8892384612299747049679),(192,1695879),(193,15705309290),(198,11437526291493953937430),(201,16175120430),(202,69521278336101100448047126),(203,837755302262349857),(204,1085491219684516034),(206,767597784620625276640290070575),(208,203417369329699),(209,873790146729820294),(210,463918595677175822),(211,873796743799586950),(212,8892384609550565236930),(213,14905419600110310195234),(214,873793445264703622),(215,873797843311214726),(217,6936818043812565958807),(219,98967791960206),(222,13208413748962376736809),(225,15705333875),(228,8043708259922432843818),(229,8523359635189950996526),(230,698121170335785047),(231,100067236438150),(232,1753174),(233,136355616325777),(234,563003285842837578),(236,119861196939379),(240,896306371617738378730550288463),(242,11879456814),(243,14020088512500382474269),(244,15101190289),(246,1794162),(247,11437526309087280939033),(248,623996741243946144036853047321),(250,1058472368484507787),(251,770195809891303502),(253,1053937981860438154),(259,1013429777355882610),(262,7707625169460437423101979533148232),(263,10402971676),(265,8264825971336050040848),(275,517967839459205205),(276,1396146674501730326),(277,1585320401323098144),(280,413),(286,1693419988130267192),(288,343044507239979076405511127419818387103776),(289,13577348635934796931113),(296,12618117929805699014681),(303,9150666027836277719184),(306,1396146674501828646),(307,1824019978203594769),(309,14429937839),(310,6899879516919020281999),(314,116561924391106),(316,517963990832963606),(317,132506252230801),(320,563012083009683516),(323,3800385102591084068911),(324,63140865398124028221031242144504447048),(326,1711436585662906428),(330,9150512902148935393304),(336,126455582449809),(338,1135035763589070963),(340,6936868843000473018281953585455155),(342,416),(343,264949393471234821048244518918),(344,563016481593032760),(346,139103321997465),(347,13892821131),(349,53332488683552),(351,104576695600647841765367834),(352,517973337956999210),(363,32342566095827116572925966),(365,563003285842886688),(366,139104932864194),(372,420),(376,424),(377,481935743771099215),(379,14942407690241203429452),(396,9187491978484712587378),(399,114861530230044503286054969),(403,616528899539132577154924429334),(404,1135025313731919996),(405,118211392782471),(411,4243215057748501389391),(416,103916399624367),(419,123708749922457),(420,136904298741917),(421,123708078530713),(422,12081004715),(424,2072690),(425,9187460451637516640371),(431,12685050027),(432,194621209362531),(434,136129065503743931046655107892832507150342),(436,131953744543791),(441,963883583378350214),(444,623997044287575771271648575603),(449,1135041810500395123),(450,1049465171377447046),(453,1121498023853416620),(455,121510599188622),(457,16617317566374689351388726445239181338),(458,13651153627726985224245),(460,842269348727054478),(463,7896134300738774040720),(465,131951798304880),(468,12617941163),(470,1053962173263995018),(473,7896026203902222459014),(474,123709890879630),(479,842270997390508185),(484,517972787932479526),(486,1504245711217672206),(489,1824012830304206920),(508,123709756555417),(510,68727262249052),(511,136904298946754),(513,517964540790104090),(515,139103322169538),(516,69823768112991732306780275),(519,463901001410535438),(520,74962256293707715812933770),(525,7140032177226189398194071995605024),(526,136904298823874),(527,34760565381070958293868591),(529,7140032177226632345236223594078240),(531,59487983428382150590640564383324520527),(534,66527433523256),(535,15772278923),(537,136355549880545),(540,8855364977177434046481),(542,247603725516224686323537100806),(545,995394484165582994),(546,8043748803866770071667),(551,1540279456911474710),(552,1540279456911376406),(553,309519165997517732022256468002),(554,1558330689396105290),(556,463901001343385614),(565,5050894460773731803735194545209366),(579,297135835857889432578000748568),(580,563016481593065532),(583,1067476269674209376),(587,50583642456090),(590,563003285909995552),(592,1612416773058781282),(601,91282754655808581957632014),(603,563016481593196636),(604,1558296054712647754),(605,463919145969901590),(606,1558296054712582170),(607,544999332492271641),(619,4612167953621134778447),(620,14020088509751939129436),(623,579425458335449234233570484240),(625,8486186900221437157409),(632,14765547616),(635,1666451723256750181),(653,4612167953620597448730),(661,194620672491619),(667,968354193495605302),(670,13892771975),(679,108202698242195238399959087),(695,9150593986729276547159),(699,13282196226605859799080),(701,104580384913433786791354394),(716,1139543211977072834),(736,136128068501605072126751663333406916403206),(761,102266662264977),(762,12987070831177165439005),(771,136904835866809),(776,13724918087124272185396),(784,132503634870449),(840,14698127502),(849,3547439),(863,11745312907),(877,1135039612953886941),(879,3547447),(882,80273610948709),(885,3285347),(889,1035908187906162790),(894,15100256345),(896,3514703),(899,118203473354823),(905,3514711),(908,9150593984536293769305),(910,3416411),(912,3514715),(915,1080944184179867760),(917,1080990368231719014),(919,3514721),(920,702641815480746012),(922,1116972981198831736),(923,1053922586415644778),(926,856730678146176996341057290266),(927,1117015867253014617),(928,3449191),(929,1135039612953886923),(935,932341339932147846),(936,3416427),(938,3481963),(945,14429593735),(952,3449203),(957,123708951339206),(1002,684627416971264024),(1047,927821796849270862),(1049,981864992377716826),(1051,1008886590141939808),(1052,1080987068086222902),(1060,16711590045),(1063,138550546104444),(1075,111829881547431942942285874),(1079,74962293200719308108980422),(1098,132506252230832),(1115,963870386151424146),(1196,9150666047626010296409),(1198,109412029908202684592807978),(1201,13892796561),(1204,9298240005718076661856),(1206,14698537099),(1208,1080990364070625377),(1210,3481959),(1212,12617949363),(1223,13892788359),(1227,16174653597),(1236,16711950489),(1238,14429667481),(1239,1080977172481187894),(1240,13892968602),(1242,1013428123927216264),(1247,109412398870107956041179215),(1248,1134987379708313724),(1249,102264380407942),(1250,102265118744710),(1256,102264245985359),(1261,8264798949191549976654),(1266,3449175),(1269,819735405792378934),(1273,1044962119693811886),(1278,113811198787734),(1279,1695883),(1287,10336018579),(1288,12550611091),(1289,96217603448967),(1290,15101255833),(1291,102814740168794),(1298,127008023109774),(1307,123708951339183),(1309,16980517037),(1312,1035945575462789254),(1316,13208413754460270542886),(1318,68010047157495888950247560),(1319,8634112177563386011744),(1321,8855364977177434046561),(1326,1135030266030686301),(1334,1695939),(1341,113809588076679),(1347,131956429406394),(1352,7158178969948368552070),(1360,10335928343),(1363,13892763783),(1372,9150666050929376960608),(1373,981886983818158173),(1374,16175136817),(1378,14020088508102268911676),(1408,16711950551),(1410,1482928),(1420,10335953035),(1422,128654941454442),(1423,1117016417008984216),(1449,99516339609744),(1455,12765664862997775466522),(1459,13892763793),(1461,16980582641),(1482,8560329705974331457736),(1483,1540340479873966102),(1485,12617964804669589348377),(1487,1843289),(1488,1843293),(1489,1974445),(1490,614085967264501865862003212471),(1492,113261778665550),(1498,136905372786883),(1499,1228939),(1503,37783396502000237560561704),(1504,120958829699220),(1507,1558366973212639306),(1520,127000640020519),(1530,107212048482320),(1531,1441853),(1539,12618009843415447429145),(1545,12765628834750780792858),(1546,12765664863547799822362),(1547,16617195862012337906097615151594356742),(1548,103367400792108542871592982),(1550,69518621698681120282239015),(1553,1261591),(1565,16174776465),(1567,12618090910408166268950),(1574,12618090910408166268998),(1575,16174743697),(1587,16175136913),(1588,16174424169),(1592,13318999609771288756258),(1595,1135039612953878729),(1598,72543814282106352517783641),(1603,1044962122311057582),(1608,1117010367815549017),(1615,1117016417008943256),(1616,136904768684185),(1620,1612416766616059942),(1626,1597518),(1628,8486322025257252274310),(1632,13893157039),(1634,12617949337),(1635,12147990681),(1636,12349513885),(1652,14429937811),(1655,873796744135131270),(1668,981902926401323098),(1669,8523413684433464967302),(1673,1040455773166624934),(1676,69823804979453883109982342),(1679,96217066496016),(1686,963870386017198219),(1690,8486511180284925698087),(1692,1121528813870399654),(1702,1080990369440186470),(1710,102264245854287),(1711,113262181089377),(1712,8523413693231168536710),(1714,11745280135),(1715,11745304711),(1716,14698094739),(1719,56826413423925238221193362),(1725,1135026963334570077),(1728,123155705282656),(1729,8265069166819131080838),(1732,12483723436),(1736,13208386729564038815782),(1747,1035927981665935530),(1749,968374534997622918),(1762,981897974974726161),(1766,131956429406352),(1768,1135030815786868892),(1774,131957033476281),(1779,1116994972370542679),(1785,1117015867252736089),(1799,4746653365566915461945481910894726),(1800,16711647385),(1807,10268844167),(1818,1035907085978312783),(1822,9298194954321929101383),(1840,11745280145),(1841,114852565058373786857340957),(1887,842270998262947987),(1891,103367622207080622914215958),(1899,9187564043226314096814),(1905,8265123242997524987979),(1917,67707889381477186628796509),(1918,1008926175781945437),(1920,126455918198886),(1921,47153494062834282639663137),(1927,12617900177),(1929,12617883793),(1932,10537345171),(1933,11745312913),(1936,8523413693231168536719),(1969,136905574064281),(1986,842269349196734606),(1987,127006680727726),(1995,131955221282913),(2001,131953476337776),(2008,108203104088588605979025455),(2017,12550774929),(2020,119858848432218),(2029,9298122867041077305433),(2045,98967590502428)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577496 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4360e88c9101f5 0xa3401082ff08a5 0x15c4266840907fa 0x11f4242823d0a4a) (w 0x59430182cd08ce 0x209c45188a9114e 0x8c43c7877d0c92 0x144450a80b3024a)) (q (w 0xac41518c3e8167 0xa4295873905ee 0x225c30180cb01c6 0x1c4c45188a9114e) (w 0x2cc0e884f70216 0x161c2a382e90ee2 0x2ce32481250caa 0x48a065c21f039d))) (q (q (w 0x87c053409f813e 0x5ee1278122814f 0x48a0cdc21f03f5 0x24c09140998132) (w 0x29605281228127 0x9620dac2470245 0x87c64341b9843e 0x71e6608122838b)) (q (w 0x34620e7c21f1a15 0x359c09141d1843e 0x7761cc812283af 0x48a0f5c2390245) (w 0x347c09141f384da 0x7ee4fe812283f3 0x48a0fec3410245 0x87c76b41ff9cc2)))) (q (q (q (w 0x8167c281228407 0x48a104c6bf0245 0x369c091420b9e1e 0x85e78d81228423) (w 0x48a0dbc1b70245 0x26c409142198716 0x88610f89f28437 0x48a111ca130245)) (q (w 0x32e409142258542 0x27604e8122845b 0x48a063c0c70245 0x87c12f40cf819e) (w 0x8ce10f839e845f 0x48a09ac21f0269 0x22c09142359522 0x7d60fa81228117))) (q (q (w 0x48a11bc74f0245 0x1d4091423984d6 0x8ee6b2812280eb 0x48a11eca370245) (w 0x49c091405180a2 0x87e10f8f86824f 0x48a03bc0770245 0x44c091406b80d6)) (q (w 0x3b607681228227 0x2ba054c0a90245 0x2ac07040af803e 0x2343d940ab815a) (w 0x195408786df07ee 0xadc4e1408d9132 0x23445140ad9e32 0x229c05a88a2811b))))) (q (q (q (q (w 0x2d644d88271132 0x82c0b0830d036d 0x14410b82250126 0x2d2028c01103ea) (w 0x2346a6800b0c92 0x8740b78316811b 0x30ec58280b90bba 0x2e604a896304ae)) (q (w 0x2ac3e680d10f4d 0x65a068c1c1015e 0x48e4c789c31e32 0x1a8c05c842f01a2) (w 0x234089810f0dbe 0x34644c800b0c92 0x263c4098f190de5 0x243c3e284e30322))) (q (q (w 0x2c21780b901a2 0xe4a05cc649011a 0x1b947e48ba90e32 0x16e42478143002e) (w 0x3cc2ee8185176e 0x9941148e1f033e 0xb0c08786df033a 0x1441928b050382)) (q (w 0x2bc00f82571876 0x195405c808d0016 0x357405587b880a3 0x226408786a30382) (w 0x23400580510326 0x31a421640518172 0x11c412b83250586 0x243c49a88d91c6a)))) (q (q (q (w 0x2bc04680b900a2 0x101419340518016 0x58442485f2811b 0x19544b18b6701a6) (w 0x5a2028c051085e 0x2c028842f0246 0x7340c240519132 0x65445480f309a6)) (q (w 0x14444c8125112e 0x2c05786490caa 0x79404981ea80a3 0x7941058b0506be) (w 0x440358dcd0173 0x45a035c0510326 0x1d0400881ed0256 0x144035864b05d2))) (q (q (w 0x44e20f889e81a3 0x344091c89303da 0x60c035800b015e 0x45c1a840d180a2) (w 0x227a095c06b00a2 0x2bc095805d02f2 0x2a095c06b0016 0x263c4e140b5816a)) (q (w 0x17408641619ad2 0x227a02ec351022e 0xe1205ac12b016a 0x2d4633886f0a7a) (w 0x144005801f16ce 0x134c09740b581a2 0xab438e88971152 0x224c44c889f022f)))))) (q (q (q (q (q (w 0x14403580d1016a 0x2d6095800b015e 0x1a8c0e080ab0f65 0x2c05a889f021e) (w 0x1fc25940ab80d6 0x94079818916ce 0x227c45188930382 0x445b583510226)) (q (w 0x1f6a012c10f0d46 0x564400898f031e 0x258c34880b59132 0x1ac091800b012a) (w 0x2c05780510306 0x225c161817c812b 0x8c43c781c10452 0x60c035810f0dbe))) (q (q (w 0x224a068c09500a2 0x2264079811716ce 0x9404a889f01a2 0x1440c1806b0156) (w 0x5a2012c00b015e 0x2b2028c96d02c2 0x1ae0b48197131e 0x2c01288991abe)) (q (w 0x3c6406389c2804b 0x22640b4819703ae 0xa204ac00b0172 0x180c1588c3f0546) (w 0x1cfc45388a9112e 0x7c2014c2e913ca 0x192401440ab88e6 0x195400580af003e)))) (q (q (q (w 0x2244e14029824a 0xb94084810306d2 0x50c3ed8185030e 0x134c2028403180e) (w 0x25444c88a9112e 0x4943248655027a 0x2bc17489e5004a 0x224a014c0290016)) (q (w 0x3bf41cb89c5154e 0x6140a1840316be 0x2bc44b827901e6 0x36246648196812b) (w 0xbf410a8137189e 0xac41618321064a 0x229c04a864b1152 0xab438e873f1132))) (q (q (w 0x2c0148183003e 0x7b2056c351012b 0x34c2084095812a 0x1ac15b896316ce) (w 0x2244012800b1f2e 0x95c0b440c79132 0x265c6c48b05198e 0x228a063c00b018e)) (q (w 0x87417e8071158a 0x1f6c16f8d891e26 0x65c400817d031e 0x225c45484d3018e) (w 0x2b4118878f1132 0x25400580290306 0x25600f88b680e3 0x146005896300a1))))) (q (q (q (q (w 0x1c4012813d150d 0x31e0a78051015b 0x31c00580b500a1 0x1c4012813d150e) (w 0xb9404883b280a3 0x1ac0be896316ce 0x7c0088899112e 0x1c4118878f0306)) (q (w 0x94028800b0052 0x8c003400b815a 0x1e008800b10ea 0x59c08681a90209) (w 0x70c448852307fe 0x2dc003865503da 0x80412e843c8017 0x362404681bf0376))) (q (q (w 0x3f40a281470452 0x1f6c15f82c305c2 0xd244d4880106d2 0x225c07580b301f2) (w 0x209c44d88911152 0x1b7c08587210022 0x192407681e9021e 0x2c00380b7024a)) (q (w 0x30fc15382b0804b 0x1c4c4548897114e 0xa603f80e10216 0x3e4233823f071e) (w 0x148c44a81270a42 0x9465a80eb027a 0x49408786a30c92 0x2dc1e280070022)))) (q (q (q (w 0x41406140258016 0x2c15a82dd0b32 0x2dc01283510386 0xa94028c891000e) (w 0x8f2035c00b004a 0xc041a381ab0486 0x136414082670c1e 0xd2c4008abb03ce)) (q (w 0x169444d8827000e 0x9445f081ee80e3 0x229c3ed8de700ca 0x6bc081813880cb) (w 0x26c66282930532 0x2e8c1da804f1b12 0x263c0388dd11146 0x229c032834b0a42))) (q (q (w 0x1c0f487b31152 0xa245cb40719142 0xfd41f78521023e 0x2aec3ed85a501fa) (w 0x4f41a489a91146 0x1c4c36f80710c52 0x43c3b0877d0f1e 0x25c07c82310216)) (q (w 0x22a43d988a100d6 0x9400580111136 0x14400380b703d2 0x114415380e08017) (w 0x15941a7807f085a 0xed44538467047e 0x9629086db023e 0x1ea005ca6d0015))))))) (q (q (q (q (q (q (w 0x1c32a8649006a 0xd402f802c806b 0xa2016c649000e 0x14841da8467047e) (w 0x3140938523112a 0x1954324810f0d46 0xb4092800b015e 0x4643ed4029800e)) (q (w 0xa4016c3491352 0x29b4005800703d2 0x119c07d83508053 0x1c16e82b50a46) (w 0xa01ac00b015e 0x146003814b0176 0x1c4003817703d9 0x8c43c7877d0ec2))) (q (q (w 0x43c36f810b0e26 0xa401a8051015e 0x9444a40518016 0x1440d481270a46) (w 0x43c351810b0e26 0xa401a80af000e 0x1c0f4802d0016 0x15c005c8910016)) (q (w 0x96003812d000e 0xbf466286210645 0x133445488a70912 0x49405986490a42) (w 0x832014c025000e 0x594266847d090a 0x229c3ed86030a42 0x172c2c3889b1152)))) (q (q (q (w 0x2cc32482310f1e 0xa40128007024a 0xa65808006804b 0x98428f8c17178d) (w 0x234098835908da 0x101407e816d089e 0x224c3ed802901f2 0x44413889b112e)) (q (w 0x1c8438980070016 0x19544d480298216 0x22440038025024a 0xb60368006804b) (w 0xb451d805d0265 0xb605b801f004a 0x1c01280e50005 0x2742001c891005a))) (q (q (w 0xb600588930172 0x1c15a84070219 0xac201ac89106a2 0x7b4028c4b70dfa) (w 0x8c43b0878f063e 0x229c45088a30b4a 0x1c01280351152 0x10cc6e88b9480af)) (q (w 0xff202ec0070152 0x78c2908bbf099a 0x151c50a805d0486 0x72445382310ec2) (w 0x225c4df85270b4a 0x1c15687511126 0x17645088a91146 0x38c23e848507a5))))) (q (q (q (q (w 0x90c0f18bbf097e 0x1ce402e87db005a 0x225c0e489bf06c2 0x169418f805100ae) (w 0x228445388a31126 0x1d84005889b1152 0xab43a882310f1e 0x9400180350a8e)) (q (w 0xf7c088402d800e 0x5140c3807f079a 0x135c28d8143028e 0x225c40080f9072e) (w 0x441fc834b01b6 0x226c413810b0e02 0x182028c0071126 0xb4001803518ee))) (q (q (w 0x10a02bc007004a 0x14402b82a500ca 0x22a4450827b0f66 0x1c4c118877d0016) (w 0x4408786df0216 0x9401a8007005a 0x2e8c09940038006 0xe4488002805b)) (q (w 0xa01ac00705ba 0xe0a021c00707fe 0x14847b18e110882 0xd400380030052) (w 0xbfc30840298086 0x1334400828109b2 0x18a400385210692 0x26fc1b086eb0eee)))) (q (q (q (w 0x8c4156878f0ea2 0xa418c80f909ae 0x228c4498043112e 0x9400588a91142) (w 0xd405d85470022 0x17a005c0070006 0x1c012800b020e 0xfa45fa40038006)) (q (w 0xe4488002800f 0x21c2005c4db0501 0x15da001c0110006 0x32a43a1402598e2) (w 0xa61eb83d5069e 0xf5201ace0f07ad 0x2640c440438e86 0x20cc60c882e80a3))) (q (q (w 0x1f9460c87ec80af 0x1c4c034405d8fc2 0x1934001405f8216 0x243c4b482c080c3) (w 0xc1400140659222 0x1ae32b800280d3 0xa036c15f0005 0x534001407182b6)) (q (w 0x23617c800280f7 0xa048c1570005 0xbec00140978612 0x2b632c80028153) (w 0xa040c0810005 0xc1c001403d807a 0x2d650880028167 0xa05bca170005)))))) (q (q (q (q (q (w 0x77400140b99782 0x3166b780028177 0xa063cce90005 0x3afc00140d183e6) (w 0x36e0fe800281a7 0xa070c2050005 0x88400140e39f86 0x3ae1df800281cb)) (q (w 0xa04ec09d0005 0x21400140cf819e 0x3b611a8002810b 0xa07dc1510005) (w 0x22c00141058366 0x41e11c80028117 0xa03ac0750005 0x109c48140038396))) (q (q (w 0x36c0b5410d91a6 0x121a06dc17b0432 0x7541d784050802 0xf5a088c391075a) (w 0x10e29480430942 0x7ea089c4d50805 0xd4020803f0176 0x45e052809d038e)) (q (w 0x46608380ad00d6 0x3e4030802d01cd 0x39e08382310e52 0xd5c43384050551) (w 0x23e4488811f91aa 0x1dc4073887d121e 0x3e408c82e913ca 0x39e08380ad00d6)))) (q (q (q (w 0x3c0a08bc107022d 0x2d4028818500f6 0xa5407981ff03ae 0x3e401180ab00be) (w 0x146083806b022e 0x11c428a840501bd 0x3e403080510ade 0x1ac07381170062)) (q (w 0x23e2028c0ad020e 0x1dc4028890f023e 0x8c08b82e913ca 0x2b403580e70062) (w 0x8e040810701f2 0x1da018c4d51825 0x20ba028c117019e 0x50c10780b70a36))) (q (q (w 0x62203bc09100e2 0x8a028c0a500a2 0xc440440238022 0xc647788e511a2) (w 0x2ae4698113100d 0x1ac0e3803f0069 0x41c052809d03f6 0xfe239804a806b)) (q (w 0x26404ec0570de5 0x17408180ed045a 0x3e401f818501e6 0xd4083810b0e26) (w 0x17204cc081015a 0x3cc040805d807e 0x1c4c04f82230316 0x3e401a810b0132))))) (q (q (q (q (w 0x2ea01ac0ad020e 0x8dc0e38041014a 0x10601a80710122 0x50c05b8efb1829) (w 0x266048807100f6 0x8ec079810900b9 0x42c39080990e26 0x3e405680350082)) (q (w 0x387c3de4035820e 0x202020c3e70fca 0x89c03c4035806a 0x40407e80ff06fe) (w 0x5b417987010e42 0xcdc488810b149e 0x242c43e806b080a 0x23541ab88f9106a))) (q (q (w 0xd408c8081121e 0x18a408380f9015a 0x3312011c0110046 0x2e7c02f403580d2) (w 0xf4042834c80f3 0x26605980c4807b 0x8ec03b80910e6d 0x31340798e3d030a)) (q (w 0x10142918467089e 0x18403a8051021a 0x25d4085871301f2 0x8c083806b05e2) (w 0x5ec1084075815a 0x308c02f408d811a 0x1d4046852308ce 0x1ac07c8023022e)))) (q (q (q (w 0x7e2011c107015a 0x27c09040758872 0x2360838185030e 0x61a011c0230101) (w 0x2d40eb820900ea 0x234068821080eb 0x8c03a8187007a 0x22c06d403d8436)) (q (w 0x213a01ec023007a 0x2c747d18ba903c2 0xc8a03acfc91e02 0x1d4045c0b3036a) (w 0x14417887550102 0x1b403080850326 0x2da011c02300d6 0x8c01e40518806))) (q (q (w 0x22c00140238022 0x382011c023020e 0x8c040403d8126 0x3f247318ffa8047) (w 0x99203acb1d109e 0x92045c25d058e 0x103c22c81db03c6 0x1a44bc80a8804b)) (q (w 0x17ac13082ae811b 0x11640128603037a 0xdf41748771072a 0x25d47d881c10792) (w 0x2af4207402585e2 0xbc44ba8fb10aca 0x27e2e9840e8127 0x2894689803903a1)))))))) (q (q (q (q (q (q (q (w 0x252c76387f6814b 0xdc05340bb9212 0x14a067c187030a 0x32c6b040d186e2) (w 0x23e04781868197 0x26bc05e8c7d02b9 0x2f607c872f0e26 0x2a206dc41f1221)) (q (w 0x111206fc1f7034e 0x80c01140e18236 0x134c1b284b881cf 0x4041f08337080a) (w 0x1f843f687e50fee 0xfc02e87d30fb2 0x17608587210e26 0x235443e80db121d))) (q (q (w 0x3e46f9812881b7 0x58c1a7805281db 0x28453d811c81ff 0x24403680d08143) (w 0x11cc02040d18236 0x8ac01884030156 0x42c39787210276 0x61c0448a528063)) (q (w 0x2cc009404180fa 0x1f60c28085020a 0x26600881b10131 0xf32020c0411b99) (w 0x23543df8ee30106 0x1c0439781d30846 0x1841a780ad0216 0x4402081cf01ce)))) (q (q (q (w 0x1ac0c180230386 0x19c03e4083935a 0x3074114407d830e 0xb0c07980ef0112) (w 0x95c1928185030e 0x1f46c140898022 0x43c36f80410112 0xaba055c0230106)) (q (w 0x6f4024835b0816 0x24641e4808b12ba 0x34d44878a4f122e 0x242c46a887d11f2) (w 0x22405580ad0846 0x1d043a8804100c2 0xba4156872f0dbe 0x44041810b021e))) (q (q (w 0x26b403581830046 0x2c640394041818e 0x32c04440499b9a 0x4408786df0386) (w 0x32c01140838046 0x1bca044c1c30022 0x20bc4f580f505ae 0x3ec03e841a8157)) (q (w 0x2ac06d803f01b2 0x2b402480830112 0x3e4118872900c2 0x60c01180110082) (w 0x32c06d403f80d6 0x8c00880f90386 0x2f4073805c8093 0x2b407684f70092))))) (q (q (q (q (w 0x1dc401f80bf016a 0x18407c810b05d2 0x8c03581c30082 0x23c067403f8022) (w 0x26011803f0012 0x213c03b806b004d 0x36040d781ad00c2 0x9e004809100e2)) (q (w 0xfec26f84971b89 0x119c0298461069e 0x297439e813b093a 0x1c843b1806b00c2) (w 0x8c068811b0216 0x24403d81430022 0xfe013800900da 0x18452e806b0061))) (q (q (w 0x1b403d8027007e 0xde2004c0090286 0x423389710182 0x43c36f810b0e5e) (w 0x9e1a982e90e82 0x77c04282fd0189 0x24640328913158a 0x2974118878f004e)) (q (w 0x440c1883901ae 0xfdc05187cc804f 0x6000804d12b2 0x9c0008ab90065) (w 0x1d04085872f01ae 0x6008818305d2 0xf1415b809701bd 0x1840568000804f)))) (q (q (q (w 0x4401181c303a2 0x9c4b1806b135a 0x4fa000c0090656 0x26c00983d50742) (w 0x1bcc0e0802a8063 0x1d0408786df01fe 0xcac0e181d105d2 0x1bc04c80308057)) (q (w 0xc401589ea8063 0xcac01182bb08ce 0xa4487402b8022 0xf1401589db1a6a) (w 0x9c52e82e90e82 0x70c0e88061015a 0xcac03580110046 0x58a014c0010012))) (q (q (w 0x21bc021834f0136 0xba43a082bb009a 0x632015c1c303a2 0x34d448b87e71542) (w 0xa4015887d13b6 0xf140138a5d0002 0x2b40c1810f0dbe 0x8c0e181d100c2)) (q (w 0x1ac4d6832b0022 0xaea000c0c70012 0x3bec0b184970e0e 0x1c40a180b71b02) (w 0x294036809100f6 0x1b403580e10386 0x2400880230002 0x34e41c28ca08003)))))) (q (q (q (q (q (w 0x1c9c3ea811107a2 0x11bc07b84670e32 0x20cc15d83f708e6 0x68c41b89c10036) (w 0x297427b81ad035e 0x258c03080ad004e 0x1dc411887290386 0x4407c806b05d2)) (q (w 0x6e004800113fe 0x1f641fb80930089 0xaec2398213010e 0x9e00880f90306) (w 0x37cc3f282030481 0xa607c82bb08e6 0x23e43f384051735 0x3340c2402b90fa))) (q (q (w 0xc62668d7b0172 0x73c1a7802b0052 0x70c004896300c2 0x1ac011810b0e26) (w 0x283c008800101f2 0x1f92014c0ad0036 0x11cc23783d50222 0xaec07b807f1fb6)) (q (w 0x8c43948061004e 0x3e4174877109ee 0x3f423540278022 0x159420284671be6) (w 0xcc47c80dd0fce 0x1c4c43e8d35149e 0x9a015c0f90216 0x2b4014802b0062)))) (q (q (q (w 0x184008801b141e 0x27fc011806b12c6 0x2405080090002 0x4402880f88037) (w 0x1b403d8a5d0286 0x9e00080610036 0x202c3f284730be9 0x100c39488f91212)) (q (w 0x2974013898f0462 0x6c0a1806d00f6 0x24000806101f2 0x38c00b40018022) (w 0x34b407680cf010a 0x7c0308011012a 0xdc09a4009830a 0x238200bc185030e))) (q (q (w 0x17c03e847102aa 0x5c79080db013a 0x42c38980090206 0x8c03581c3015a) (w 0x3cc057801f0022 0x40c28187006e 0x2d4c1d480d28013 0x2540a08017812e)) (q (w 0x3c0c4ed401b8022 0x33bc00d810301d6 0x241e289ff12c6 0x40c28187006e) (w 0x202c0c887bc8013 0x1f9200dc0af0806 0x202c00d818f1c3e 0x297420180b711f2))))) (q (q (q (q (w 0x240a1806d00f6 0x600080af00c2 0x37441b981cf00f1 0x5d4483400981f2) (w 0x1cc200dc87b0fca 0x342419487370016 0x9ec00480b1022a 0x2a405682fd012e)) (q (w 0x38c67780610336 0x4401189631632 0x6140c3803701e6 0x2603581c30002) (w 0x19c04c808d0025 0x61408a8037014e 0xb9c1b4400b830e 0x27fc0cc81af1602))) (q (q (w 0x4401181150016 0x40c28187006e 0x181c1b4400b8012 0x107200fc011038a) (w 0x8c00f8a410ef6 0x7e00080611ba2 0x400f81730295 0x5c05680c30386)) (q (w 0x2c090823301aa 0x44011806b0012 0x40c28187006e 0x19c04c80128017) (w 0x1222009c035014e 0x270439a84cd05fa 0xf144ff852101be 0x1844d480090026)))) (q (q (q (w 0x61c01b800b016a 0x260008023030a 0x1c439b80771381 0xafc3fb400b8122) (w 0x16402580550fca 0x2c0429180f908ce 0x1a8c08587210022 0x2e8c0064013821e)) (q (w 0x214071800c802f 0xda46ee80e4801b 0x50c01185230026 0x1ac005800d00f6) (w 0x2403680610022 0x1ac00580170002 0x360308009010a 0x1f82009c2bf0175))) (q (q (w 0x7c413c8c4d0b82 0x1334292846700b2 0x10145af84030342 0x1c843b884f70036) (w 0x3e408582e90e26 0x2c7c13a84250022 0x1ec0008dd10286 0x1ac005801d001a)) (q (w 0x764004806d00c2 0x1b4030806b0016 0x157c395400d8012 0xc8c219823f081e) (w 0x4e400280b31746 0x293424f805901e2 0x1fc01d802f0072 0x42470f81891352))))))) (q (q (q (q (q (w 0x18403581c30016 0x8c008800d006a 0x24048807b0002 0x1d40dc8bf6800b) (w 0x1ec03881ad0746 0x8c118878f0122 0x604006c00900da 0x1ec002804700d6)) (q (w 0x24000808500da 0x4f40a4817e802f 0x1b400080170332 0x5e03080050012) (w 0x5c0028199193d 0x1b400080611ba2 0x6a00ec00900f6 0x3cc08d80f90026))) (q (q (w 0x42c55387130e42 0x8bc0358069001a 0x44023801d0042 0x40118061002e) (w 0x24036807b0286 0x100c07c400d800a 0x37440278443136a 0x136c00880470a42)) (q (w 0x2dc10781af1382 0x1400682b5131e 0x1c4036807b0122 0x20400080090286) (w 0x2002c3350003 0xcec0004009801e 0x3e1998000801b 0x2008c32f0001)))) (q (q (q (w 0x540004013867e 0x5e00c8000802b 0x200cc3310001 0x22d4000401b9056) (w 0x5400b8072803b 0xa7c0e7401f8012 0x8600280110012 0xbcc26683e509e1)) (q (w 0x14dc4578081080a 0x1ac45f87270042 0x405688b11156 0x8600a80170012) (w 0xf4005800306a1 0x24083806b042e 0x1c9c4558021000e 0x5c00a80090002))) (q (q (w 0xc9416181708007 0x1c11f8286800f 0x22ac45780631492 0xba43a0801f0e4e) (w 0x400188bb0382 0x1e00b80150012 0x62407980570101 0x1c2a7809f00fe)) (q (w 0x1c4c05687271156 0x22ec17487410216 0x2400a80170006 0x2e7c19b40078002) (w 0x1c29b88af0102 0xc45d88ab003e 0x2400a80ad1162 0x12ea003c001002e))))) (q (q (q (q (w 0x85c07981430af6 0xfa44598bf503fe 0x22bc085872107ca 0x1c0358107117e) (w 0xc45d80ad1162 0x400488ab0e4e 0x87a001c015002e 0x440008bb5174a)) (q (w 0x1e0078013001a 0xbcc25e80c90575 0x3a445d8efb00b6 0x1c8405788af000e) (w 0xf9c5fa83db07c2 0x2b445883970216 0x22ac001806b117e 0x5400d801d1166))) (q (q (w 0x1e00080170012 0x22c416d8061119d 0x44598471015a 0xbcc20280808017) (w 0x2ed4465800b0a2e 0xe5c00381a51176 0x22fc45580ad1162 0x4459800300d6)) (q (w 0x1ec77d8c12800f 0x1c03f81870286 0x42c39080ad1162 0x54455806b117e) (w 0x1e00080170012 0x440028009039d 0x940a9858e800b 0x3644294808b0ada)))) (q (q (q (w 0x1d0408786df0b96 0x18c156875105d2 0xe5c1e6835b000e 0x42c38080ad1162) (w 0x11640f181c11156 0x14dc6d580051176 0x6c001806b117e 0x5c00a8001003a)) (q (w 0x2b400382070012 0x10145d082f2800b 0x22c400288af0102 0x22ac03588bf015a) (w 0x1152002c001000e 0x1fc2908187099a 0x42c3908007000a 0x22ac05688b1072e))) (q (w 0xb4000806b117e 0x4400c83d10006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h29 h40 h55 h59 h61 h79 h80 h84 h95 h96 h111 h123 h125 h128
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3945 u29 29),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1076,Z2070,Z2965⟩,⟨⟨Z306,Z4043,Z306,Z306⟩,(R u18 Z1290 18),Z2241,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z532,Z4128,Z532,Z532⟩,Z1520,Z2379,Z3686⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u40 (R u34 Z1811 34) 40),(R Z2696 u84 84),Z3860⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3982,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1140,Z2115,Z3013⟩,⟨⟨(R u79 Z344 79),(R Z4060 u29 29),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1342,Z2265,Z3337⟩,⟨⟨Z562,Z4145,Z562,Z562⟩,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3739⟩,⟨(R u18 (R u1 Z840 1) 18),Z1882,(R Z2749 u119 119),Z3884⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4008,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1186,(R u98 Z2160 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z414 1),Z4095,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1393 u95 95) u123 123),Z2309,Z3498⟩,⟨⟨(R Z617 u80 80),Z4162,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u98 Z1735 98),(R u98 (R u82 Z2583 82) 98),Z3787⟩,⟨Z935,(R u98 Z1950 98),Z2799,Z3910⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4026,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1251,(R (R Z2219 u111 111) u123 123),Z3194⟩,⟨⟨Z460,Z4112,Z460,Z460⟩,(R u96 Z1433 96),Z2345,Z3586⟩,⟨Z669,Z1769,(R (R Z2645 u119 119) u123 123),Z3826⟩,⟨Z1026,(R u40 Z2016 40),(R (R Z2911 u104 104) u128 128),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3950,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1087 18),Z2080,Z2971⟩,⟨⟨(R u79 Z328 79),Z4047,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u18 Z1306 18),Z2249,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z543 79),Z4132,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u96 Z1529 96),(R u63 Z2390 63),Z3706⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z1839 98),Z2706,Z3864⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3986 u29 29),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1154 u55 55),(R u34 Z2122 34),Z3071⟩,⟨⟨Z353,(R Z4064 u29 29),Z353,Z353⟩,Z1355,Z2269,Z3432⟩,⟨⟨Z590,Z4150,Z590,Z590⟩,(R u34 (R u1 Z1666 1) 34),Z2499,Z3758⟩,⟨(R u82 (R u65 Z866 65) 82),Z1894,Z2761,Z3896⟩⟩,⟨⟨⟨Z159,Z4012,Z159,Z159⟩,Z1211,Z2171,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨(R u1 Z424 1),Z4099,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1402,(R u125 Z2319 125),Z3540⟩,⟨⟨(R u79 Z645 79),Z4166,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u98 Z1740 98),Z2604,Z3795⟩,⟨Z961,(R u40 Z1962 40),Z2805,Z3914⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4030,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1264,Z2224,(R Z3200 u61 61)⟩,⟨⟨Z491,Z4116,Z491,Z491⟩,Z1479,Z2357,Z3632⟩,⟨Z702,Z1780,Z2654,Z3830⟩,⟨Z1051,(R u40 Z2021 40),(R (R Z2933 u59 59) u61 61),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3954,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1107 82),Z2091,Z2989⟩,⟨⟨Z333,(R Z4052 u29 29),Z333,Z333⟩,(R u82 Z1323 82),Z2254,Z3318⟩,⟨⟨Z548,Z4136,Z548,Z548⟩,(R u96 Z1540 96),Z2435,Z3721⟩,⟨Z792,Z1852,(R (R Z2722 u55 55) u61 61),Z3874⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3996,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1161,(R u34 Z2134 34),(R Z3093 u59 59)⟩,⟨⟨Z385,Z4084,Z385,Z385⟩,(R Z1367 u59 59),Z2273,Z3471⟩,⟨⟨Z601,Z4154,Z601,Z601⟩,(R u98 (R u65 Z1692 65) 98),Z2537,Z3763⟩,⟨(R u82 Z910 82),(R u40 (R u34 Z1906 34) 40),Z2776,Z3901⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4017,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1218,(R Z2195 u59 59),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u65 Z440 65),Z4103,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1414,Z2331,Z3559⟩,⟨Z650,Z1751,(R (R Z2620 u55 55) u59 59),Z3803⟩,⟨(R Z966 u84 84),(R (R (R Z2005 u104 104) u111 111) u119 119),(R u40 Z2873 40),Z3918⟩⟩,⟨⟨⟨Z275,(R Z4034 u29 29),Z275,Z275⟩,Z1274,Z2229,(R u125 Z3212 125)⟩,⟨⟨(R Z510 u66 66),Z4120,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u125 Z1483 125),Z2367,Z3641⟩,⟨Z716,Z1792,Z2665,Z3837⟩,⟨Z1063,(R u40 Z2028 40),(R u125 Z2943 125),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3958,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1115 82),Z2103,Z3001⟩,⟨⟨(R u79 Z340 79),(R Z4056 u29 29),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u82 Z1331 82),Z2258,Z3327⟩,⟨⟨(R u79 Z555 79),Z4140,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u63 Z1571 63),(R u40 Z2453 40),Z3726⟩,⟨Z830,Z1867,(R u125 Z2734 125),Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4003,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2152 98),Z3113⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4091,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,(R Z1388 u95 95),(R Z2297 u61 61),Z3491⟩,⟨⟨(R Z612 u80 80),Z4158,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2557 18) 34),Z3773⟩,⟨Z917,(R u98 Z1936 98),Z2783,Z3906⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4022,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1231 u84 84),Z2205,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u65 Z449 65),Z4108,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1426 96),Z2337,Z3575⟩,⟨(R u79 Z657 79),Z1764,Z2636,Z3813⟩,⟨(R u18 Z974 18),(R (R Z2010 u111 111) u119 119),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3923⟩⟩,⟨⟨⟨Z289,Z4039,Z289,Z289⟩,Z1285,Z2235,(R Z3229 u128 128)⟩,⟨⟨Z520,Z4124,Z520,Z520⟩,(R u125 Z1493 125),Z2371,Z3661⟩,⟨(R Z721 u80 80),Z1799,Z2678,Z3848⟩,⟨Z1071,(R u40 Z2037 40),(R u125 Z2956 125),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3947,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 Z1077 18),Z2074,Z2966⟩,⟨⟨Z310,Z4044,Z310,Z310⟩,(R u18 Z1293 18),Z2242,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z539 79),Z4129,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R Z1521 u29 29) u32 32),Z2380,Z3689⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u98 Z1827 98),(R Z2697 u84 84),Z3861⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3983,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1141,Z2116,Z3015⟩,⟨⟨Z345,(R Z4061 u29 29),Z345,Z345⟩,Z1344,Z2266,Z3339⟩,⟨⟨Z565,Z4146,Z565,Z565⟩,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3741⟩,⟨(R u82 (R u65 Z859 65) 82),Z1887,Z2753,Z3885⟩⟩,⟨⟨⟨Z139,Z4009,Z139,Z139⟩,Z1189,(R u98 Z2161 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4096,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1394,(R u125 Z2310 125),Z3517⟩,⟨⟨Z618,Z4163,Z618,Z618⟩,(R u98 Z1736 98),(R u98 (R u82 Z2586 82) 98),Z3789⟩,⟨Z937,(R Z1955 u104 104),Z2801,Z3911⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4027,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1256 u29 29),(R (R Z2221 u111 111) u123 123),Z3195⟩,⟨⟨Z471,Z4113,Z471,Z471⟩,Z1436,Z2348,Z3604⟩,⟨Z671,Z1777,(R (R Z2646 u119 119) u123 123),Z3827⟩,⟨Z1027,(R u40 Z2017 40),Z2912,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3951,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1089 18),Z2083,Z2972⟩,⟨⟨Z329,Z4048,Z329,Z329⟩,(R u82 Z1316 82),Z2250,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z544 79),Z4133,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u96 Z1530 96),(R u63 Z2394 63),Z3716⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1840 98),Z2707,Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3990,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1155 u55 55),(R u34 Z2125 34),Z3085⟩,⟨⟨(R u40 Z362 40),Z4080,(R u40 Z362 40),(R u40 Z362 40)⟩,(R Z1363 u59 59),Z2270,Z3437⟩,⟨⟨Z594,Z4151,Z594,Z594⟩,(R u34 (R u1 Z1668 1) 34),Z2511,Z3759⟩,⟨(R u18 (R Z900 u2 2) 18),Z1900,Z2762,Z3898⟩⟩,⟨⟨⟨Z172,Z4014,Z172,Z172⟩,Z1212,Z2175,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨(R u1 Z426 1),Z4100,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1403,(R Z2324 u111 111),Z3542⟩,⟨⟨(R u79 Z646 79),Z4167,(R u79 Z646 79),(R u79 Z646 79)⟩,(R u98 Z1742 98),(R (R Z2615 u55 55) u59 59),Z3799⟩,⟨Z962,(R u40 Z1965 40),Z2859,Z3915⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4031,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1265,Z2226,(R Z3201 u61 61)⟩,⟨⟨Z497,Z4117,Z497,Z497⟩,(R u125 Z1480 125),Z2358,Z3633⟩,⟨Z703,Z1789,Z2655,Z3832⟩,⟨Z1052,(R u40 Z2025 40),(R (R Z2934 u59 59) u61 61),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3955,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1109 82),Z2093,Z2992⟩,⟨⟨(R u79 Z334 79),(R Z4053 u29 29),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u82 Z1325 82),Z2255,Z3323⟩,⟨⟨(R u79 Z550 79),Z4137,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u96 Z1541 96),(R u40 Z2446 40),Z3722⟩,⟨Z795,Z1854,(R (R Z2724 u55 55) u61 61),Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3998,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1167,(R u98 Z2145 98),(R Z3094 u59 59)⟩,⟨⟨(R Z400 u80 80),Z4086,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1370,Z2274,Z3475⟩,⟨⟨Z605,Z4155,Z605,Z605⟩,(R u98 (R u65 Z1694 65) 98),Z2538,Z3764⟩,⟨(R u82 Z912 82),(R u34 Z1911 34),Z2779,(R Z3902 u29 29)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),(R Z4018 u29 29),(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,(R u96 Z1222 96),(R Z2196 u59 59),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u65 Z443 65),Z4104,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1415 u32 32),Z2332,Z3560⟩,⟨Z651,Z1752,Z2623,Z3805⟩,⟨(R Z967 u84 84),(R (R Z2006 u104 104) u111 111),(R u40 Z2878 40),Z3920⟩⟩,⟨⟨⟨Z276,Z4036,Z276,Z276⟩,Z1277,Z2230,(R u125 Z3213 125)⟩,⟨⟨Z512,Z4121,Z512,Z512⟩,Z1490,Z2368,Z3642⟩,⟨(R Z718 u80 80),Z1794,Z2666,Z3840⟩,⟨Z1064,(R u40 Z2029 40),(R u125 Z2944 125),Z3937⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3959,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1119 82),Z2106,Z3003⟩,⟨⟨(R u79 Z341 79),(R Z4057 u29 29),(R u79 Z341 79),(R u79 Z341 79)⟩,(R u82 Z1332 82),Z2259,Z3328⟩,⟨⟨(R u79 Z556 79),Z4142,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u96 Z1643 96),Z2458,Z3733⟩,⟨(R u18 (R u1 Z833 1) 18),Z1875,(R u125 Z2735 125),Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4004,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2154 98),Z3117⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4092,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,(R (R Z1389 u95 95) u123 123),(R Z2299 u61 61),Z3493⟩,⟨⟨(R Z613 u80 80),Z4159,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u98 Z1730 98),(R u34 (R u18 Z2560 18) 34),Z3774⟩,⟨Z922,(R u98 Z1937 98),Z2793,Z3907⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4023,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1235,Z2211,(R u125 Z3175 125)⟩,⟨⟨(R u65 Z450 65),Z4109,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1427 96),Z2339,Z3577⟩,⟨(R u79 Z658 79),Z1765,(R (R Z2641 u119 119) u123 123),Z3816⟩,⟨(R u18 Z983 18),(R u40 Z2013 40),(R (R Z2907 u119 119) u128 128),(R Z3924 u29 29)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4040,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1286,Z2236,(R u63 Z3235 63)⟩,⟨⟨Z521,Z4125,Z521,Z521⟩,(R Z1494 u95 95),Z2374,Z3670⟩,⟨Z722,(R u40 (R u34 Z1800 34) 40),Z2679,Z3854⟩,⟨Z1072,Z2064,(R u125 Z2957 125),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3948,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z1081 18),Z2076,Z2968⟩,⟨⟨Z316,Z4045,Z316,Z316⟩,(R u18 Z1297 18),Z2243,(R u63 Z3266 63)⟩,⟨⟨Z541,Z4130,Z541,Z541⟩,(R u96 Z1527 96),(R u63 Z2385 63),Z3691⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z1828 98),(R Z2699 u84 84),Z3862⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3984,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1151 u55 55),Z2117,Z3016⟩,⟨⟨(R u79 Z346 79),(R Z4062 u29 29),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1347,Z2267,Z3341⟩,⟨⟨Z587,Z4147,Z587,Z587⟩,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128),Z3745⟩,⟨(R u82 (R u65 Z862 65) 82),Z1892,Z2755,Z3886⟩⟩,⟨⟨⟨Z146,Z4010,Z146,Z146⟩,Z1192,Z2166,(R Z3123 u128 128)⟩,⟨⟨(R u1 Z420 1),Z4097,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1397,Z2311,Z3538⟩,⟨⟨Z625,Z4164,Z625,Z625⟩,(R u98 Z1737 98),(R u98 (R u82 Z2587 82) 98),Z3792⟩,⟨Z941,Z1958,Z2802,Z3912⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4028,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1260 u29 29),(R (R Z2222 u111 111) u123 123),(R Z3198 u61 61)⟩,⟨⟨Z472,Z4114,Z472,Z472⟩,(R u96 Z1439 96),Z2354,Z3613⟩,⟨Z674,Z1778,Z2647,Z3828⟩,⟨Z1039,(R u40 Z2019 40),Z2920,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3952,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1094 18),Z2086,Z2977⟩,⟨⟨Z330,Z4049,Z330,Z330⟩,(R u82 Z1319 82),Z2252,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z545 79),Z4134,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u96 Z1538 96),(R u63 Z2396 63),Z3718⟩,⟨Z788,(R u98 Z1841 98),Z2719,Z3868⟩⟩,⟨⟨⟨Z113,Z3992,Z113,Z113⟩,Z1156,(R u34 Z2126 34),Z3086⟩,⟨⟨(R u40 Z373 40),Z4081,(R u40 Z373 40),(R u40 Z373 40)⟩,(R Z1364 u59 59),Z2271,Z3439⟩,⟨⟨Z599,Z4152,Z599,Z599⟩,(R u34 (R u1 Z1669 1) 34),Z2512,Z3760⟩,⟨(R u82 Z902 82),Z1903,Z2767,Z3899⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4015,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,(R u96 Z1216 96),(R Z2191 u59 59),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨(R u65 Z434 65),Z4101,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1404,Z2329,Z3543⟩,⟨(R u79 Z647 79),(R u98 (R Z1745 u66 66) 98),(R (R Z2616 u55 55) u59 59),Z3800⟩,⟨Z963,(R Z1984 u55 55),(R u40 Z2871 40),Z3916⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4032,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1267,Z2227,(R u125 Z3210 125)⟩,⟨⟨(R Z507 u66 66),Z4118,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1481,Z2359,Z3635⟩,⟨Z704,Z1790,Z2656,Z3833⟩,⟨Z1053,(R u40 Z2026 40),(R (R Z2935 u59 59) u61 61),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3956,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1113 82),Z2094,Z2994⟩,⟨⟨(R u79 Z335 79),(R Z4054 u29 29),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u82 Z1328 82),Z2256,Z3324⟩,⟨⟨(R u79 Z551 79),Z4138,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u96 Z1542 96),Z2448,Z3724⟩,⟨(R (R Z801 u15 15) u32 32),Z1860,(R (R Z2726 u55 55) u61 61),Z3876⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3999,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1176 u95 95),(R u98 Z2148 98),(R Z3096 u59 59)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4089,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,Z1375,Z2275,Z3488⟩,⟨⟨Z607,Z4156,Z607,Z607⟩,(R u98 (R u65 Z1695 65) 98),Z2539,Z3765⟩,⟨(R u82 Z914 82),(R u40 (R u34 Z1916 34) 40),Z2781,Z3904⟩⟩,⟨⟨⟨Z194,Z4020,Z194,Z194⟩,(R u96 Z1223 96),Z2198,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R u65 Z446 65),Z4105,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 Z1421 96),Z2333,Z3572⟩,⟨Z652,Z1754,Z2624,Z3806⟩,⟨(R u18 Z971 18),(R (R (R Z2008 u104 104) u111 111) u119 119),(R Z2881 u55 55),Z3921⟩⟩,⟨⟨⟨Z277,Z4037,Z277,Z277⟩,Z1282,Z2231,Z3222⟩,⟨⟨Z515,Z4122,Z515,Z515⟩,(R u125 Z1491 125),Z2369,Z3644⟩,⟨(R Z719 u80 80),Z1795,Z2670,Z3842⟩,⟨Z1065,(R u40 Z2030 40),(R u125 Z2945 125),Z3938⟩⟩⟩,⟨⟨⟨⟨Z88,Z3960,Z88,Z88⟩,(R u82 Z1120 82),Z2112,Z3004⟩,⟨⟨Z342,(R Z4058 u29 29),Z342,Z342⟩,Z1337,Z2261,Z3333⟩,⟨⟨(R u79 Z557 79),Z4143,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3735⟩,⟨(R u18 (R u1 Z836 1) 18),Z1880,(R u125 Z2744 125),Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4006,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2157 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4093,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,(R (R Z1390 u95 95) u123 123),(R Z2300 u61 61),Z3495⟩,⟨⟨(R Z614 u80 80),Z4160,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u98 Z1731 98),(R u34 (R u18 Z2561 18) 34),Z3784⟩,⟨Z926,(R u98 Z1948 98),Z2794,Z3908⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4024,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1239,(R (R Z2217 u111 111) u123 123),Z3177⟩,⟨⟨(R u65 Z452 65),Z4110,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1430,Z2341,Z3578⟩,⟨(R u79 Z659 79),Z1766,(R (R Z2642 u119 119) u123 123),Z3817⟩,⟨(R u18 Z985 18),(R u40 Z2014 40),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3926⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4041,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1287,Z2239,(R u63 Z3236 63)⟩,⟨⟨Z522,Z4126,Z522,Z522⟩,Z1500,Z2375,Z3682⟩,⟨(R Z723 u80 80),(R u34 Z1802 34),Z2681,Z3858⟩,⟨Z1074,Z2065,Z2958,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3949,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1083 18),Z2077,Z2969⟩,⟨⟨Z319,Z4046,Z319,Z319⟩,(R u18 Z1299 18),Z2247,(R u63 Z3267 63)⟩,⟨⟨Z542,Z4131,Z542,Z542⟩,(R u96 Z1528 96),(R u63 Z2388 63),Z3697⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1829 98),Z2700,Z3863⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3985 u29 29),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1153 u55 55),(R u34 Z2119 34),Z3017⟩,⟨⟨Z349,(R Z4063 u29 29),Z349,Z349⟩,Z1349,Z2268,Z3349⟩,⟨⟨Z588,Z4148,Z588,Z588⟩,(R u34 (R u1 Z1663 1) 34),Z2488,Z3756⟩,⟨(R u82 (R u65 Z864 65) 82),Z1893,Z2757,Z3895⟩⟩,⟨⟨⟨Z158,Z4011,Z158,Z158⟩,(R u96 Z1210 96),Z2170,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨(R u1 Z423 1),Z4098,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1398,(R u125 Z2312 125),Z3539⟩,⟨⟨Z627,Z4165,Z627,Z627⟩,(R u98 Z1739 98),Z2594,Z3794⟩,⟨Z960,(R u40 Z1959 40),Z2804,Z3913⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4029,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1262,Z2223,(R Z3199 u61 61)⟩,⟨⟨Z486,Z4115,Z486,Z486⟩,(R Z1444 u84 84),Z2356,Z3620⟩,⟨Z675,Z1779,Z2652,Z3829⟩,⟨(R Z1044 u29 29),(R u40 Z2020 40),Z2922,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3953,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1103 82),Z2088,Z2978⟩,⟨⟨(R u79 Z331 79),(R Z4051 u29 29),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u82 Z1322 82),Z2253,Z3317⟩,⟨⟨Z546,Z4135,Z546,Z546⟩,(R u96 Z1539 96),(R u63 Z2399 63),Z3719⟩,⟨Z790,(R Z1850 u104 104),(R (R Z2721 u55 55) u61 61),Z3873⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3994,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1158,(R u34 Z2131 34),(R Z3092 u59 59)⟩,⟨⟨Z382,Z4082,Z382,Z382⟩,(R Z1366 u59 59),Z2272,Z3469⟩,⟨⟨Z600,Z4153,Z600,Z600⟩,(R u98 (R u65 Z1689 65) 98),Z2525,Z3762⟩,⟨(R u82 Z903 82),Z1905,Z2768,Z3900⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4016,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R u96 Z1217 96),(R Z2193 u59 59),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨(R u65 Z437 65),Z4102,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1410,Z2330,Z3553⟩,⟨(R u79 Z648 79),Z1746,(R (R Z2619 u55 55) u59 59),Z3801⟩,⟨(R Z964 u84 84),Z1997,Z2872,Z3917⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4033,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1273,Z2228,(R u125 Z3211 125)⟩,⟨⟨(R Z509 u66 66),Z4119,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u125 Z1482 125),Z2365,Z3639⟩,⟨Z705,Z1791,Z2664,Z3835⟩,⟨Z1059,(R u40 Z2027 40),(R (R Z2938 u59 59) u61 61),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3957,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1114 82),Z2102,Z2995⟩,⟨⟨Z336,(R Z4055 u29 29),Z336,Z336⟩,(R u82 Z1329 82),Z2257,Z3325⟩,⟨⟨Z554,Z4139,Z554,Z554⟩,Z1551,(R u40 Z2450 40),Z3725⟩,⟨(R (R Z802 u15 15) u32 32),Z1866,(R u125 Z2731 125),Z3879⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4000,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2151 98),Z3111⟩,⟨⟨(R Z402 u104 104),Z4090,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1381,Z2276,Z3489⟩,⟨⟨Z611,Z4157,Z611,Z611⟩,(R u34 Z1719 34),(R u34 (R u18 Z2551 18) 34),Z3771⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),(R u40 (R u34 Z1917 34) 40),Z2782,Z3905⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4021,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1228 96),Z2200,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R u65 Z447 65),Z4107,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1424,Z2335,Z3574⟩,⟨(R u79 Z656 79),Z1763,Z2630,Z3810⟩,⟨(R u18 Z972 18),(R (R (R Z2009 u104 104) u111 111) u119 119),Z2898,Z3922⟩⟩,⟨⟨⟨Z287,Z4038,Z287,Z287⟩,Z1283,Z2233,Z3223⟩,⟨⟨Z516,Z4123,Z516,Z516⟩,(R u125 Z1492 125),Z2370,Z3649⟩,⟨(R Z720 u80 80),Z1796,Z2673,Z3847⟩,⟨Z1070,(R u40 Z2031 40),Z2948,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3981,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1129,Z2114,Z3007⟩,⟨⟨(R u79 Z343 79),(R Z4059 u29 29),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1341,Z2262,Z3335⟩,⟨⟨Z558,Z4144,Z558,Z558⟩,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3737⟩,⟨(R u18 (R u1 Z838 1) 18),Z1881,(R u125 Z2746 125),Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4007,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1182,(R u98 Z2158 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z406,Z4094,Z406,Z406⟩,(R (R Z1392 u95 95) u123 123),(R Z2302 u61 61),Z3496⟩,⟨⟨(R Z616 u80 80),Z4161,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u98 Z1732 98),(R u98 (R u82 Z2577 82) 98),Z3786⟩,⟨Z934,(R u98 Z1949 98),Z2795,Z3909⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4025,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1245,(R Z2218 u111 111),Z3188⟩,⟨⟨Z459,Z4111,Z459,Z459⟩,(R u96 Z1432 96),Z2343,Z3579⟩,⟨(R u79 Z660 79),Z1768,(R Z2644 u123 123),Z3823⟩,⟨Z1023,(R u40 Z2015 40),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3927⟩⟩,⟨⟨⟨Z300,Z4042,Z300,Z300⟩,Z1288,Z2240,(R u63 Z3246 63)⟩,⟨⟨Z528,Z4127,Z528,Z528⟩,Z1519,Z2378,Z3684⟩,⟨(R u79 Z761 79),(R u40 (R u34 Z1810 34) 40),Z2690,Z3859⟩,⟨Z1075,Z2067,(R Z2962 u123 123),Z3944⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
